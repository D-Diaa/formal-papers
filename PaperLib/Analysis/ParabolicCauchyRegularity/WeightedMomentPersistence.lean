/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution

import PaperLib.Analysis.ParabolicCauchyRegularity.WeakEnergyDissipation
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Normed.Lp.SmoothApprox

/-!
# Weighted Moment Persistence, Mass Conservation, and Tempered Continuity

This module proves the density of $C_c^\infty(\mathbb{R}^d)$ in $\mathcal{L}_\gamma(\mathbb{R}^d)$,
bridges regular coupled parabolic–ODE solutions into exponentially decaying classical solutions and
weighted $L^1_\gamma$ Grönwall estimates, and establishes $L^1$ mass conservation,
$\mathcal{L}_\gamma$ moment persistence and continuity on $[0, T)$ (including initial trace
continuity at $0^+$), and continuity of tempered moment pairings
$t \mapsto \int_{\mathbb{R}^d} \chi(t, v) u(t, v)\,dv$. All results are proved unconditionally
under standard Lean axioms.

## Main declarations

- `TauCeti.PDE.exists_smooth_compactSupport_approx_weightedSpaceL`: density of
  $C_c^\infty(\mathbb{R}^d)$ in $\mathcal{L}_\gamma(\mathbb{R}^d)$ for all $\gamma \ge 0$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_timeDep_diffusion_bounds`:
  time-dependent diffusion bounds `(Lam, L_t)` and regularity for `t ↦ A (y t)` on `(0, T₁)`.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_classicalExpDecaySolution`:
  existence of an exponentially decaying classical solution on `[0, T₁]` for the frozen-ODE
  parabolic operator with $C_c^\infty$ initial data.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_classical_weightedL1_gronwall`:
  uniform weighted $L^1_\gamma$ Grönwall estimate for signed `ClassicalExpDecaySolution`s
  along the frozen-ODE trajectory.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.weightedL1_regularity_and_approx`: persistence of
  $\mathcal{L}_\gamma$ regularity on $[0, T_1)$ and uniform weighted $L^1_\gamma$ error estimate
  against any `ClassicalExpDecaySolution`.
- `PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalExpDecaySolution.integral_eq_init`:
  classical mass conservation $\int w(t) = \int g$ on $[0, T_1]$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.integral_eq_init`: mass conservation
  $\int u(t) = \int u_0$ on $[0, T)$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.memWeightedSpaceL_on_Ico`:
  $\mathcal{L}_\gamma$ persistence on $[0, T)$.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.tendsto_weightedSpaceLENorm_on_Ico`:
  $\mathcal{L}_\gamma$ continuity on $[0, T)$ (including initial trace continuity at $0^+$).
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.continuousOn_integral_temperedMomentWeight`:
  continuity of $t \mapsto \int \chi(t, v) u(t, v)\,dv$ on $[0, T)$ for every tempered moment
  weight $\chi$.

## References

- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2010), doi:10.1007/978-0-387-70914-7.
- A. M. Il'in, A. S. Kalashnikov, O. A. Oleinik (1962), Russian Math. Surveys 17, 1–143,
  doi:10.1070/rm1962v017n03abeh004115.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva (1968), AMS, doi:10.1090/mmono/023.
- J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Springer (1973), doi:10.1007/978-3-642-65393-3.
- T. Roubíček, *Nonlinear Partial Differential Equations with Applications*,
  Springer (2012), doi:10.1007/978-3-0348-0513-1.
-/

public section

open MeasureTheory Filter Topology
open PaperLib.Analysis.ParabolicCauchyRegularity
open scoped ENNReal NNReal ContDiff

namespace TauCeti.PDE

variable {d m : ℕ}

/-! ### Section 1: Density of $C_c^\infty(\mathbb{R}^d)$ in $\mathcal{L}_\gamma(\mathbb{R}^d)$ -/

private lemma eLpNorm_weighted_sub_comm (γ : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (fun v ↦ japaneseBracket v ^ γ * (f v - g v)) 1 volume =
      eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g v - f v)) 1 volume := by
  rw [← eLpNorm_neg]
  exact eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by
    simp only [Pi.neg_apply]; ring)

private lemma eLpNorm_weighted_sub_le (γ : ℝ) (f g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (fun v ↦ japaneseBracket v ^ γ * (f v - h v)) 1 volume ≤
      eLpNorm (fun v ↦ japaneseBracket v ^ γ * (f v - g v)) 1 volume +
        eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g v - h v)) 1 volume := by
  have heq : (fun v ↦ japaneseBracket v ^ γ * (f v - h v)) =
      (fun v ↦ japaneseBracket v ^ γ * (f v - g v)) +
        (fun v ↦ japaneseBracket v ^ γ * (g v - h v)) := funext fun v ↦ by
    simp only [Pi.add_apply]; ring
  rw [heq]
  exact eLpNorm_add_le le_rfl

private lemma weightedSpaceLENorm_add_le (γ : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLENorm γ (f + g) ≤ weightedSpaceLENorm γ f + weightedSpaceLENorm γ g := by
  rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply, weightedSpaceLENorm_apply]
  have h1 : eLpNorm (fun x ↦ japaneseBracket x ^ γ * (f + g) x) 1 volume ≤
      eLpNorm (fun x ↦ japaneseBracket x ^ γ * f x) 1 volume +
        eLpNorm (fun x ↦ japaneseBracket x ^ γ * g x) 1 volume := by
    have heq : (fun x ↦ japaneseBracket x ^ γ * (f + g) x) =
        (fun x ↦ japaneseBracket x ^ γ * f x) + (fun x ↦ japaneseBracket x ^ γ * g x) :=
      funext fun x ↦ by simp only [Pi.add_apply]; ring
    rw [heq]
    exact eLpNorm_add_le le_rfl
  have h2 : eLpNorm (f + g) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
    eLpNorm_add_le one_le_two
  calc eLpNorm (fun x ↦ japaneseBracket x ^ γ * (f + g) x) 1 volume + eLpNorm (f + g) 2 volume
      ≤ (eLpNorm (fun x ↦ japaneseBracket x ^ γ * f x) 1 volume +
          eLpNorm (fun x ↦ japaneseBracket x ^ γ * g x) 1 volume) +
        (eLpNorm f 2 volume + eLpNorm g 2 volume) := add_le_add h1 h2
    _ = (eLpNorm (fun x ↦ japaneseBracket x ^ γ * f x) 1 volume + eLpNorm f 2 volume) +
        (eLpNorm (fun x ↦ japaneseBracket x ^ γ * g x) 1 volume + eLpNorm g 2 volume) := by ring

private lemma weightedSpaceLENorm_sub_comm (γ : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLENorm γ (f - g) = weightedSpaceLENorm γ (g - f) := by
  rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply]
  congr 1
  · exact eLpNorm_weighted_sub_comm γ f g
  · rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by
      simp only [Pi.neg_apply, Pi.sub_apply]; ring)

private lemma tendsto_weightedSpaceLENorm_radialCutoff_sub {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedSpaceL γ f) :
    Tendsto (fun R : ℝ ↦ weightedSpaceLENorm γ ((fun x ↦ radialCutoff R x * f x) - f))
      atTop (𝓝 0) := by
  have hf_L1 : Integrable (fun x ↦ japaneseBracket x ^ γ * f x) volume :=
    memWeightedL1_iff.mp hf.1
  have hf_L2 : MemLp f 2 volume := hf.2
  have htrunc_L1 : Tendsto (fun R : ℝ ↦
      eLpNorm (fun x ↦ japaneseBracket x ^ γ * (radialCutoff R x * f x - f x))
        1 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_one_zero_of_dominated
      (bound := fun x ↦ |japaneseBracket x ^ γ * f x|)
      (Filter.Eventually.of_forall fun R ↦
        ((continuous_japaneseBracket_rpow γ).aestronglyMeasurable).mul
          ((((contDiff_radialCutoff R).continuous.aestronglyMeasurable).mul
            hf_L2.aestronglyMeasurable).sub hf_L2.aestronglyMeasurable))
      hf_L1.norm
      (Filter.Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, show japaneseBracket x ^ γ * (radialCutoff R x * f x - f x) =
            (radialCutoff R x - 1) * (japaneseBracket x ^ γ * f x) by ring, abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [abs_le]
        exact ⟨by linarith [radialCutoff_nonneg R x], by linarith [radialCutoff_le_one R x]⟩)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        (Filter.eventually_ge_atTop (max ‖x‖ 1) |>.mono fun R hR ↦ by
          have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
          have hle : ‖x‖ ≤ R := le_trans (le_max_left _ _) hR
          dsimp only
          rw [radialCutoff_eq_one_of_norm_le hR_pos hle, one_mul, sub_self, mul_zero]))
  have htrunc_L2 : Tendsto (fun R : ℝ ↦
      eLpNorm (fun x ↦ radialCutoff R x * f x - f x) 2 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_zero_of_dominated
      (bound := fun x ↦ ‖f x‖ ^ 2)
      (Filter.Eventually.of_forall fun R ↦
        (((contDiff_radialCutoff R).continuous.aestronglyMeasurable).mul
          hf_L2.aestronglyMeasurable).sub hf_L2.aestronglyMeasurable)
      hf_L2.norm.integrable_sq
      (Filter.Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
        rw [show radialCutoff R x * f x - f x = (radialCutoff R x - 1) * f x by ring,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
        refine mul_le_of_le_one_left (sq_nonneg _) ?_
        have habs : |radialCutoff R x - 1| ≤ 1 := abs_le.mpr
          ⟨by linarith [radialCutoff_nonneg R x], by linarith [radialCutoff_le_one R x]⟩
        nlinarith [abs_nonneg (radialCutoff R x - 1)])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr'
        (Filter.eventually_ge_atTop (max ‖x‖ 1) |>.mono fun R hR ↦ by
          have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
          have hle : ‖x‖ ≤ R := le_trans (le_max_left _ _) hR
          dsimp only
          rw [radialCutoff_eq_one_of_norm_le hR_pos hle, one_mul, sub_self]))
  have hadd := htrunc_L1.add htrunc_L2
  rw [add_zero] at hadd
  exact hadd.congr fun R ↦ by rw [weightedSpaceLENorm_apply]; rfl

private lemma exists_smooth_compactSupport_approx_radialCutoff {γ R ε : ℝ} (hγ : 0 ≤ γ)
    (hR : 0 < R) (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_L2 : MemLp f 2 volume) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        weightedSpaceLENorm γ (g - fun x ↦ radialCutoff R x * f x) < ENNReal.ofReal ε := by
  set fR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * f x
  have hfR_L2 : MemLp fR 2 volume := by
    refine hf_L2.norm.mono' (((contDiff_radialCutoff R).continuous.aestronglyMeasurable).mul
      hf_L2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x)
  set s : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R)
  set t : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R + 1)
  have ht_nhds : t ∈ 𝓝ˢ s := mem_nhdsSet_iff_forall.mpr fun x hx ↦
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith))
      Metric.ball_subset_closedBall
  have hfs : ∀ᵐ y ∂volume, y ∉ s → fR y = 0 := Eventually.of_forall fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    push Not at hy
    simp [fR, radialCutoff_eq_zero_of_le_norm hR hy.le]
  set M_R : ℝ := (1 + (2 * R + 1) ^ 2) ^ (γ / 2)
  have hMR_pos : 0 < M_R := Real.rpow_pos_of_pos (by positivity) _
  set V_B : ℝ := (volume t).toReal ^ ((1 : ℝ) / 2)
  have hVB_nn : 0 ≤ V_B := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set η : ℝ := ε / (M_R * V_B + 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨g, hgc, hg_cd, hgsupp, hgL2_rev⟩ :=
    hfR_L2.exist_contDiff_tsupport_subset_eLpNorm_sub_le (p := 2) (by norm_num) one_le_two
      Metric.isClosed_closedBall ht_nhds hfs hη_pos
  have hgL2 : eLpNorm (g - fR) 2 volume ≤ ENNReal.ofReal η := by
    rw [← eLpNorm_neg]
    exact (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.neg_apply, Pi.sub_apply]; ring)).le.trans hgL2_rev
  have hgm_aesm : AEStronglyMeasurable (g - fR) volume :=
    hg_cd.continuous.aestronglyMeasurable.sub hfR_L2.aestronglyMeasurable
  have hzero_off : ∀ x, x ∉ t → (g - fR) x = 0 := fun x hx ↦ by
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgsupp hmem)
    have hfR0 : fR x = 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      push Not at hx
      simp [fR, radialCutoff_eq_zero_of_le_norm hR (by linarith)]
    simp [Pi.sub_apply, hg0, hfR0]
  have hg_L1 : eLpNorm (g - fR) 1 volume ≤ ENNReal.ofReal η * ENNReal.ofReal V_B := by
    have hres_eq : eLpNorm (g - fR) 1 volume = eLpNorm (g - fR) 1 (volume.restrict t) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hgm_aesm,
        eLpNorm_one_eq_lintegral_eNorm hgm_aesm.restrict,
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ t
      · simp [t, Set.indicator_of_mem hx]
      · have hx' : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R + 1) := hx
        simp [Set.indicator_of_notMem hx', hzero_off x hx]
    rw [hres_eq]
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := g - fR)
      (μ := volume.restrict t) one_le_two zero_lt_one
    have hvol : (volume.restrict t Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal V_B := by
      have hfin : volume t ≠ ⊤ := measure_closedBall_lt_top.ne
      have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 : ℝ) / 2 := by norm_num
      rw [Measure.restrict_apply_univ, hexp, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
    rw [hvol] at hcmp
    calc eLpNorm (g - fR) 1 (volume.restrict t)
        ≤ eLpNorm (g - fR) 2 (volume.restrict t) * ENNReal.ofReal V_B := hcmp
      _ ≤ eLpNorm (g - fR) 2 volume * ENNReal.ofReal V_B :=
          mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
      _ ≤ ENNReal.ofReal η * ENNReal.ofReal V_B := mul_le_mul_left hgL2 _
  have hg_wL1 : eLpNorm (fun x ↦ japaneseBracket x ^ γ * (g - fR) x) 1 volume ≤
      ENNReal.ofReal M_R * (ENNReal.ofReal η * ENNReal.ofReal V_B) := by
    have hle : ∀ x, ‖japaneseBracket x ^ γ * (g - fR) x‖ ≤ ‖M_R • (g - fR) x‖ := fun x ↦ by
      rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) γ), abs_of_pos hMR_pos]
      by_cases hx : x ∈ t
      · rw [Metric.mem_closedBall, dist_zero_right] at hx
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hjb : japaneseBracket x ≤ (1 + (2 * R + 1) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [japaneseBracket_apply, ← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
        calc japaneseBracket x ^ γ ≤ ((1 + (2 * R + 1) ^ 2) ^ ((1 : ℝ) / 2)) ^ γ :=
              Real.rpow_le_rpow (japaneseBracket_nonneg x) hjb hγ
          _ = M_R := by
              rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (2 * R + 1) ^ 2)]
              congr 1; ring
      · simp [hzero_off x hx]
    calc eLpNorm (fun x ↦ japaneseBracket x ^ γ * (g - fR) x) 1 volume
        ≤ eLpNorm (M_R • (g - fR)) 1 volume :=
          eLpNorm_mono (((continuous_japaneseBracket_rpow γ).aestronglyMeasurable).mul hgm_aesm)
            hle
      _ = ENNReal.ofReal M_R * eLpNorm (g - fR) 1 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMR_pos.le]
      _ ≤ ENNReal.ofReal M_R * (ENNReal.ofReal η * ENNReal.ofReal V_B) :=
          mul_le_mul_right hg_L1 _
  refine ⟨g, hg_cd, hgc, ?_⟩
  rw [weightedSpaceLENorm_apply]
  calc eLpNorm (fun x ↦ japaneseBracket x ^ γ * (g - fR) x) 1 volume + eLpNorm (g - fR) 2 volume
      ≤ ENNReal.ofReal M_R * (ENNReal.ofReal η * ENNReal.ofReal V_B) + ENNReal.ofReal η :=
        add_le_add hg_wL1 hgL2
    _ = ENNReal.ofReal ((M_R * V_B + 1) * η) := by
        rw [← ENNReal.ofReal_mul hη_pos.le, ← ENNReal.ofReal_mul hMR_pos.le,
          ← ENNReal.ofReal_add (by positivity) hη_pos.le]
        congr 1; ring
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
        calc (M_R * V_B + 1) * η < (M_R * V_B + 2) * η :=
              mul_lt_mul_of_pos_right (by linarith) hη_pos
          _ = ε := by dsimp only [η]; field_simp

/-- **Density of $C_c^\infty(\mathbb{R}^d)$ in $\mathcal{L}_\gamma(\mathbb{R}^d)$**: every
$f \in \mathcal{L}_\gamma(\mathbb{R}^d)$ ($\gamma \ge 0$) is the limit in `weightedSpaceLENorm γ`
of a sequence of smooth compactly supported functions. -/
theorem exists_smooth_compactSupport_approx_weightedSpaceL {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedSpaceL γ f) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n ↦ weightedSpaceLENorm γ (g n - f)) atTop (𝓝 0) := by
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        weightedSpaceLENorm γ (g - f) < ENNReal.ofReal ε := by
    intro ε hε
    have htrunc_tot := tendsto_weightedSpaceLENorm_radialCutoff_sub hf
    obtain ⟨R, hR1, hR_lt⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
      (htrunc_tot.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))).exists
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    obtain ⟨g, hg_cd, hgc, hg_tot⟩ :=
      exists_smooth_compactSupport_approx_radialCutoff hγ hR (half_pos hε) hf.2
    refine ⟨g, hg_cd, hgc, ?_⟩
    set fR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * f x
    have htri : weightedSpaceLENorm γ (g - f) ≤
        weightedSpaceLENorm γ (g - fR) + weightedSpaceLENorm γ (fR - f) := by
      have heq : g - f = (g - fR) + (fR - f) := by ext x; simp
      rw [heq]
      exact weightedSpaceLENorm_add_le γ (g - fR) (fR - f)
    calc weightedSpaceLENorm γ (g - f)
        ≤ weightedSpaceLENorm γ (g - fR) + weightedSpaceLENorm γ (fR - f) := htri
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hg_tot hR_lt
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  choose g hg_cd hg_cs hg_lt using fun n : ℕ ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨g, fun n ↦ ⟨hg_cd n, hg_cs n⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) (fun n ↦ (hg_lt n).le)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### Section 2: Passage to regular solutions, mass conservation, and tempered continuity -/

/-- Time-dependent diffusion bounds `(Lam, L_t)` and regularity for `t ↦ A (y t)` on
`(0, T₁)`. -/
theorem IsRegularParabolicODESolutionOn.exists_timeDep_diffusion_bounds
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T) :
    ∃ Lam L_t : ℝ, 0 ≤ Lam ∧ 0 ≤ L_t ∧
      (∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, 0 ≤ inner ℝ ξ ((A (y t) v).toEuclideanLin ξ)) ∧
      (∀ t ∈ Set.Ioo 0 T₁, ∀ v ξ, ‖(A (y t) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (y p.1) p.2 i j)
        (Set.Ioo 0 T₁ ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Ioo 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y t) w i j)) ∧
      (∀ t₁ ∈ Set.Ioo 0 T₁, ∀ t₂ ∈ Set.Ioo 0 T₁, ∀ v ξ,
        ‖(A (y t₁) v - A (y t₂) v).toEuclideanLin ξ‖ ≤ L_t * |t₁ - t₂| * ‖ξ‖) := by
  obtain ⟨lam, _, C_A, M_y, a, _, _, _, hCA_nn, hMy_nn, ha_parab, ha_eq, _, hA_lip⟩ :=
    hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
  have hy_cont : ContinuousOn y (Set.Icc 0 T₁) :=
    hsol.continuousOn_ode.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have hy_mem : ∀ s ∈ Set.Icc 0 T₁, y s ∈ U :=
    fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  obtain ⟨Lam, _, hLam_pos, _, hA_op, _, _, hA_c1⟩ :=
    exists_slab_A_bounds hsys.2.2.1 hy_cont hy_mem
  refine ⟨Lam, (d : ℝ) * (C_A * M_y), hLam_pos.le, by positivity, ?_,
    fun t ht ↦ hA_op t ⟨ht.1.le, ht.2.le⟩, ?_, fun t ht ↦ hA_c1 t ⟨ht.1.le, ht.2.le⟩, ?_⟩
  · intro t ht v ξ
    have hq := ha_parab.nonneg_quadraticForm
      (TauCeti.ParabolicSpaceTime.slabMk v ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) ξ
    have heq : (Matrix.of fun i j ↦ a i j (TauCeti.ParabolicSpaceTime.slabMk v
        ⟨t, ⟨ht.1.le, ht.2.le⟩⟩)).toQuadraticForm' ξ =
        inner ℝ ξ ((A (y t) v).toEuclideanLin ξ) := by
      simp [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, ha_eq, mul_comm]
    rwa [heq] at hq
  · intro i j
    exact (hsys.2.2.1.2.1 i j).continuousOn.comp
      ((hsol.continuousOn_ode.comp continuous_fst.continuousOn
        (fun (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : p ∈ Set.Ioo 0 T₁ ×ˢ Set.univ) ↦
          ⟨hp.1.1.le, hp.1.2.trans hT₁_lt⟩)).prodMk continuous_snd.continuousOn)
      fun (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : p ∈ Set.Ioo 0 T₁ ×ˢ Set.univ) ↦
        ⟨hsol.2.2.2.1 p.1 ⟨hp.1.1.le, hp.1.2.trans hT₁_lt⟩, trivial⟩
  · intro t₁ ht₁ t₂ ht₂ v ξ
    have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square
      (A := A (y t₁) v - A (y t₂) v) (ε := C_A * M_y * |t₁ - t₂|)
      (fun i j ↦ by
        rw [Real.norm_eq_abs, Matrix.sub_apply]
        exact hA_lip t₁ ⟨ht₁.1.le, ht₁.2.le⟩ t₂ ⟨ht₂.1.le, ht₂.2.le⟩ v i j) ξ
    simpa [mul_assoc] using h

/-- Existence of an exponentially decaying classical solution on `[0, T₁]` (`0 < T₁ < T`) for
the frozen-ODE parabolic operator `∂_t w = div_x (A (y t) x ∇w)` with `C_c^∞` initial data. -/
theorem IsRegularParabolicODESolutionOn.exists_classicalExpDecaySolution
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    ∃ (a : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
      (b : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ),
      Nonempty (ClassicalExpDecaySolution (α := (1 / 2 : ℝ≥0)) (by norm_num)
        (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c) := by
  obtain ⟨lam, _, _, _, a, b, hlam_pos, _, _, _, ha_parab, ha_apply, hb_apply, _⟩ :=
    hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
  obtain ⟨_, _, _, _, _, _, _, hA_c1⟩ := exists_slab_A_bounds hsys.2.2.1
    (hsol.continuousOn_ode.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩)
    fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  exact ⟨a, b, exists_classicalExpDecaySolution_of_coeffs (α := (1 / 2 : ℝ≥0)) (by norm_num)
    (by norm_num) (A := fun t v ↦ A (y t) v) hT₁_pos hlam_pos a b ha_parab ha_apply hb_apply
    (fun t ht ↦ hA_c1 t ⟨ht.1.le, ht.2.le⟩) hg hgc x₀ hc⟩

/-- **Uniform weighted $L^1_\gamma$ Grönwall estimate** for any `ClassicalExpDecaySolution` with
smooth compactly supported (possibly signed) initial data $g$. The growth exponent $M_\gamma \ge 0$
depends only on $(A, y, T_1, \gamma, d)$, not on $g, x_0, c, \alpha$. -/
theorem IsRegularParabolicODESolutionOn.exists_classical_weightedL1_gronwall
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ M_γ ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {α : ℝ≥0} {hα : α ≤ 1}
      {a : Fin d → Fin d → TauCeti.HolderSpace α
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d → TauCeti.HolderSpace α
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution hα (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c),
      ∀ t ∈ Set.Icc 0 T₁,
        ∫ v, japaneseBracket v ^ γ * |S.w t v| ≤
          Real.exp (M_γ * t) * ∫ v, japaneseBracket v ^ γ * |g v| := by
  obtain ⟨lam, _, _, _, a₀, b₀, hlam, _, _, _, ha_parab, ha_apply, hb_apply, _⟩ :=
    hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
  have hy_cont : ContinuousOn y (Set.Icc 0 T₁) :=
    hsol.continuousOn_ode.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have hy_mem : ∀ s ∈ Set.Icc 0 T₁, y s ∈ U :=
    fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  obtain ⟨Lam, C_A, hLam, hCA, hA_op, _, hA_der, hA_c1⟩ :=
    exists_slab_A_bounds hsys.2.2.1 hy_cont hy_mem
  have hA_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (y p.1) p.2 i j)
      (Set.Icc 0 T₁ ×ˢ Set.univ) := fun i j ↦
    (hsys.2.2.1.2.1 i j).continuousOn.comp
      ((hy_cont.comp continuous_fst.continuousOn
        fun (p : ℝ × EuclideanSpace ℝ (Fin d))
          (hp : p ∈ Set.Icc 0 T₁ ×ˢ Set.univ) ↦ hp.1).prodMk
        continuous_snd.continuousOn)
      fun (p : ℝ × EuclideanSpace ℝ (Fin d))
        (hp : p ∈ Set.Icc 0 T₁ ×ˢ Set.univ) ↦ ⟨hy_mem p.1 hp.1, trivial⟩
  exact PaperLib.Analysis.ParabolicCauchyRegularity.exists_classical_weightedL1_gronwall
    hT₁_pos hlam hLam.le hCA a₀ b₀ ha_parab ha_apply hb_apply
    (fun r hr v ↦ hsys.2.2.1.isSymm (hy_mem r hr) v)
    hA_op hA_der hA_c1 hA_cont hγ

private lemma exists_classicalExpDecay_weightedL1_sub_le
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C_γ : ℝ, 1 ≤ C_γ ∧
      ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ ∞ g₁ → HasCompactSupport g₁ →
        ContDiff ℝ ∞ g₂ → HasCompactSupport g₂ →
        ∀ {a₁ b₁ x₁ c₁ a₂ b₂ x₂ c₂}
          (S₁ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (fun t v ↦ A (y t) v) g₁ hT₁_pos a₁ b₁ x₁ c₁)
          (S₂ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (fun t v ↦ A (y t) v) g₂ hT₁_pos a₂ b₂ x₂ c₂),
        ∀ t ∈ Set.Icc 0 T₁,
          eLpNorm (fun v ↦ japaneseBracket v ^ γ * (S₁.w t v - S₂.w t v)) 1 volume ≤
            ENNReal.ofReal C_γ *
              eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g₁ v - g₂ v)) 1 volume := by
  obtain ⟨M_γ, hMγ, hgron⟩ :=
    hsol.exists_classical_weightedL1_gronwall hsys hinit hT₁_pos hT₁_lt hγ
  obtain ⟨Lam, L_t, hLam, hLt, hA_nn, hA_bdd, hA_cont, hA_c1, hA_lip⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  set C_γ : ℝ := Real.exp (M_γ * T₁)
  have hCγ_ge1 : 1 ≤ C_γ := Real.one_le_exp (mul_nonneg hMγ hT₁_pos.le)
  refine ⟨C_γ, hCγ_ge1, fun {g₁ g₂} hg₁ hgc₁ hg₂ hgc₂ {a₁ b₁ x₁ c₁ a₂ b₂ x₂ c₂} S₁ S₂ t ht ↦ ?_⟩
  obtain ⟨a₀, b₀, ⟨S₀⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
    (hg₁.sub hg₂) (hgc₁.sub hgc₂) 0 one_pos
  have hdiff_eq := S₀.eq_linear_comb hLam hLt hA_nn hA_bdd hA_cont hA_c1 hA_lip S₁ S₂ 1 (-1)
    (fun x ↦ by simp [sub_eq_add_neg]) t ht
  have hbd := hgron (hg₁.sub hg₂) (hgc₁.sub hgc₂) one_pos S₀ t ht
  have hexp_le : Real.exp (M_γ * t) ≤ C_γ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hMγ)
  have hbd_T1 : ∫ v, japaneseBracket v ^ γ * |S₁.w t v - S₂.w t v| ≤
      C_γ * ∫ v, japaneseBracket v ^ γ * |g₁ v - g₂ v| := by
    have hlhs : (fun v ↦ japaneseBracket v ^ γ * |S₁.w t v - S₂.w t v|) =
        fun v ↦ japaneseBracket v ^ γ * |S₀.w t v| := funext fun v ↦ by
      have := hdiff_eq v; simp only [one_mul, neg_one_mul] at this
      rw [← sub_eq_add_neg] at this; rw [this]
    rw [hlhs]
    exact hbd.trans (mul_le_mul_of_nonneg_right hexp_le (integral_nonneg fun v ↦
      mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ) (abs_nonneg _)))
  have hi_lhs : Integrable (fun v ↦ japaneseBracket v ^ γ * (S₁.w t v - S₂.w t v)) volume := by
    have := (memWeightedL1_iff.mp (S₁.memWeightedSpaceL γ hγ t ht).1).sub
      (memWeightedL1_iff.mp (S₂.memWeightedSpaceL γ hγ t ht).1)
    exact this.congr (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
  have hi_rhs : Integrable (fun v ↦ japaneseBracket v ^ γ * (g₁ v - g₂ v)) volume :=
    ((continuous_japaneseBracket_rpow γ).mul
      (hg₁.continuous.sub hg₂.continuous)).integrable_of_hasCompactSupport
      (hgc₁.sub hgc₂).mul_left
  rw [eLpNorm_one_eq_lintegral_eNorm hi_lhs.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hi_rhs.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi_lhs,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi_rhs,
    ← ENNReal.ofReal_mul (zero_le_one.trans hCγ_ge1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (fun v ↦ ‖japaneseBracket v ^ γ * (S₁.w t v - S₂.w t v)‖) =
      fun v ↦ japaneseBracket v ^ γ * |S₁.w t v - S₂.w t v| := funext fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
  have h2 : (fun v ↦ ‖japaneseBracket v ^ γ * (g₁ v - g₂ v)‖) =
      fun v ↦ japaneseBracket v ^ γ * |g₁ v - g₂ v| := funext fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
  rwa [h1, h2]

private lemma memWeightedSpaceL_and_tendsto_of_weightedL1_cauchy
    {γ C : ℝ} (hC : 0 < C)
    {u₀ u_t : EuclideanSpace ℝ (Fin d) → ℝ} (hu_L2 : MemLp u_t 2 volume)
    {g w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_wL1 : ∀ n, MemWeightedL1 γ (w n))
    (hg_L1 : Tendsto (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume)
      atTop (𝓝 0))
    (hw_L2 : Tendsto (fun n ↦ eLpNorm (w n - u_t) 2 volume) atTop (𝓝 0))
    (hdiff : ∀ n k, eLpNorm (fun v ↦ japaneseBracket v ^ γ * (w n v - w k v)) 1 volume ≤
      ENNReal.ofReal C * eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - g k v)) 1 volume) :
    MemWeightedSpaceL γ u_t ∧
    Tendsto (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u_t v - w n v)) 1 volume)
      atTop (𝓝 0) := by
  have hmem_F : ∀ n, MemLp (fun v ↦ japaneseBracket v ^ γ * w n v) 1 volume := fun n ↦
    memLp_one_iff_integrable.mpr (memWeightedL1_iff.mp (hw_wL1 n))
  let F_lp : ℕ → Lp ℝ 1 volume := fun n ↦ (hmem_F n).toLp _
  have hF_cauchy : CauchySeq F_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (2 * C) := by positivity
    obtain ⟨N, hN⟩ :=
      (hg_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists_forall_of_atTop
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hcongr : eLpNorm (⇑(F_lp n - F_lp k)) 1 volume =
        eLpNorm (fun v ↦ japaneseBracket v ^ γ * (w n v - w k v)) 1 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F_lp n) (F_lp k), (hmem_F n).coeFn_toLp,
        (hmem_F k).coeFn_toLp] with v hsub hfn hfk
      rw [hsub, Pi.sub_apply, hfn, hfk]; ring
    rw [hcongr]
    have htri : eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - g k v)) 1 volume ≤
        eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume +
          eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g k v - u₀ v)) 1 volume := by
      rw [← eLpNorm_weighted_sub_comm γ u₀ (g k)]
      exact eLpNorm_weighted_sub_le γ (g n) u₀ (g k)
    have hbound : eLpNorm (fun v ↦ japaneseBracket v ^ γ * (w n v - w k v))
          1 volume < ENNReal.ofReal ε := by
      calc eLpNorm (fun v ↦ japaneseBracket v ^ γ * (w n v - w k v)) 1 volume
          ≤ ENNReal.ofReal C *
              eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - g k v)) 1 volume := hdiff n k
        _ ≤ ENNReal.ofReal C *
              (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume +
                eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g k v - u₀ v)) 1 volume) :=
            mul_le_mul_right htri _
        _ < ENNReal.ofReal C * (ENNReal.ofReal (ε / (2 * C)) +
              ENNReal.ofReal (ε / (2 * C))) := by
            rw [mul_comm (ENNReal.ofReal C), mul_comm (ENNReal.ofReal C)]
            exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hC).ne'
              ENNReal.ofReal_ne_top (ENNReal.add_lt_add (hN n hn) (hN k hk))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_mul hC.le]
            congr 1; field_simp; ring
    exact ENNReal.toReal_lt_of_lt_ofReal hbound
  obtain ⟨F, hF_tend⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  have hF_eLp : Tendsto (fun n ↦ eLpNorm
      ((fun v ↦ japaneseBracket v ^ γ * w n v) - (F : EuclideanSpace ℝ (Fin d) → ℝ))
      1 volume) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F_lp F).mp hF_tend).congr fun n ↦
      eLpNorm_congr_ae ?_
    filter_upwards [(hmem_F n).coeFn_toLp] with v hv
    simp only [Pi.sub_apply, F_lp, hv]
  have hmeas1 : TendstoInMeasure volume
      (fun n v ↦ japaneseBracket v ^ γ * w n v) atTop
      (F : EuclideanSpace ℝ (Fin d) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hF_eLp
  have hmeas2 : TendstoInMeasure volume w atTop u_t :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hw_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas1.exists_seq_tendsto_ae
  obtain ⟨ns', hns'_mono, hns'_ae⟩ := (hmeas2.comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  have hF_ae : (F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ japaneseBracket v ^ γ * u_t v := by
    filter_upwards [hns_ae, hns'_ae] with v h1 h2
    have h1' : Tendsto (fun k ↦ japaneseBracket v ^ γ * w (ns (ns' k)) v)
        atTop (𝓝 (F v)) := h1.comp hns'_mono.tendsto_atTop
    have h2' : Tendsto (fun k ↦ japaneseBracket v ^ γ * w (ns (ns' k)) v) atTop
        (𝓝 (japaneseBracket v ^ γ * u_t v)) := tendsto_const_nhds.mul h2
    exact tendsto_nhds_unique h1' h2'
  have hu_wL1 : MemWeightedL1 γ u_t :=
    memWeightedL1_iff.mpr ((memLp_one_iff_integrable.mp (Lp.memLp F)).congr hF_ae)
  have htend_u : Tendsto (fun n ↦
      eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u_t v - w n v)) 1 volume)
      atTop (𝓝 0) := by
    refine hF_eLp.congr fun n ↦ ?_
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hF_ae] with v hv
    simp only [Pi.neg_apply, Pi.sub_apply, hv]; ring
  exact ⟨⟨hu_wL1, hu_L2⟩, htend_u⟩

/-- Persistence of $\mathcal{L}_\gamma$ regularity on $[0, T_1)$ and uniform weighted $L^1_\gamma$
approximation error between a regular solution $u$ and any `ClassicalExpDecaySolution` $S$. -/
theorem IsRegularParabolicODESolutionOn.weightedL1_regularity_and_approx
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) :
    (∀ t ∈ Set.Ico 0 T₁, MemWeightedSpaceL γ (u t)) ∧
    ∃ C_γ ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {a : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c),
      ∀ t ∈ Set.Ico 0 T₁,
        eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - S.w t v)) 1 volume ≤
          ENNReal.ofReal C_γ * eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g v)) 1 volume := by
  obtain ⟨C_γ, hCγ_ge1, hgron_eLp⟩ :=
    exists_classicalExpDecay_weightedL1_sub_le hsys hinit hsol hT₁_pos hT₁_lt hγ
  obtain ⟨_, _, _, _, _, _, hA_cont, hA_c1, _⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  obtain ⟨g, hg_reg, hg_tend⟩ := exists_smooth_compactSupport_approx_weightedSpaceL hγ hu₀
  have hg_L1 : Tendsto (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ zero_le) (fun n ↦ by rw [weightedSpaceLENorm_apply]; exact le_self_add)
  have hg_L2 : Tendsto (fun n ↦ eLpNorm (g n - u₀) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ zero_le) (fun n ↦ by rw [weightedSpaceLENorm_apply]; exact le_add_self)
  choose a_n b_n hS_n using fun n ↦ hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
    (hg_reg n).1 (hg_reg n).2 0 one_pos
  let S_n := fun n ↦ Classical.choice (hS_n n)
  have hmain_oo : ∀ t ∈ Set.Ioo 0 T₁,
      MemWeightedSpaceL γ (u t) ∧
      Tendsto (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - (S_n n).w t v)) 1 volume)
        atTop (𝓝 0) := by
    intro t ht
    have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht.2.le⟩
    have hL2_tend : Tendsto (fun n ↦ eLpNorm ((S_n n).w t - u t) 2 volume) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_L2
        (fun _ ↦ zero_le) (fun n ↦ ?_)
      have hsym1 : eLpNorm ((S_n n).w t - u t) 2 volume = eLpNorm (u t - (S_n n).w t) 2 volume := by
        simpa only [neg_sub] using eLpNorm_neg (u t - (S_n n).w t) 2 volume
      have hsym2 : eLpNorm (u₀ - g n) 2 volume = eLpNorm (g n - u₀) 2 volume := by
        simpa only [neg_sub] using eLpNorm_neg (g n - u₀) 2 volume
      rw [hsym1, ← hsym2]
      have hgn_L2 : MemLp (g n) 2 volume := by
        rw [← show (S_n n).w 0 = g n from funext (S_n n).w_zero]
        exact ((S_n n).memWholeSpaceSobolevH1 0 (⟨le_rfl, hT₁_pos.le⟩)).1
      exact hsol.eLpNorm_two_sub_le hsys hinit hT₁_pos hT₁_lt
        ((S_n n).isWeakParabolicDivSolutionOn hA_cont hA_c1) hgn_L2
        (S_n n).tendsto_H1 (S_n n).tendsto_zero_L2 t ht
    exact memWeightedSpaceL_and_tendsto_of_weightedL1_cauchy (zero_lt_one.trans_le hCγ_ge1)
      (hsol.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans hT₁_lt⟩).1.1.2
      (fun n ↦ ((S_n n).memWeightedSpaceL γ hγ t ht_cc).1) hg_L1 hL2_tend
      (fun n k ↦ hgron_eLp (hg_reg n).1 (hg_reg n).2 (hg_reg k).1 (hg_reg k).2
        (S_n n) (S_n k) t ht_cc)
  refine ⟨fun t ht ↦ ?_, C_γ, zero_le_one.trans hCγ_ge1,
    fun {g₀} hg₀ hgc₀ {a b x₀ c} _ S t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rwa [hsol.2.2.1]
    · exact (hmain_oo t ⟨ht_pos, ht.2⟩).1
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hsol.2.2.1]
      have h0 : (fun v ↦ japaneseBracket v ^ γ * (u₀ v - S.w 0 v)) =
          fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₀ v) := funext fun v ↦ by rw [S.w_zero]
      rw [h0]
      exact le_mul_of_one_le_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hCγ_ge1)
    · have ht_oo : t ∈ Set.Ioo 0 T₁ := ⟨ht_pos, ht.2⟩
      have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht.1, ht.2.le⟩
      have htend_u := (hmain_oo t ht_oo).2
      have hstep_n : ∀ n, eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - S.w t v)) 1 volume ≤
          eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - (S_n n).w t v)) 1 volume +
            ENNReal.ofReal C_γ *
              (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume +
                eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₀ v)) 1 volume) := fun n ↦ by
        calc eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - S.w t v)) 1 volume
            ≤ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - (S_n n).w t v)) 1 volume +
                eLpNorm (fun v ↦ japaneseBracket v ^ γ * ((S_n n).w t v - S.w t v)) 1 volume :=
              eLpNorm_weighted_sub_le γ (u t) ((S_n n).w t) (S.w t)
          _ ≤ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - (S_n n).w t v)) 1 volume +
                ENNReal.ofReal C_γ *
                  eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - g₀ v)) 1 volume :=
              add_le_add le_rfl (hgron_eLp (hg_reg n).1 (hg_reg n).2 hg₀ hgc₀ (S_n n) S t ht_cc)
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (eLpNorm_weighted_sub_le γ (g n) u₀ g₀) _)
      have hrhs_tend : Tendsto (fun n ↦
          eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t v - (S_n n).w t v)) 1 volume +
            ENNReal.ofReal C_γ *
              (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume +
                eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₀ v)) 1 volume))
          atTop (𝓝 (ENNReal.ofReal C_γ *
            eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₀ v)) 1 volume)) := by
        have hadd := hg_L1.add (tendsto_const_nhds (x :=
          eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₀ v)) 1 volume))
        rw [zero_add] at hadd
        have hmul := ENNReal.Tendsto.const_mul hadd
          (Or.inr ENNReal.ofReal_ne_top : _ ∨ ENNReal.ofReal C_γ ≠ ⊤)
        simpa only [zero_add] using htend_u.add hmul
      exact ge_of_tendsto' hrhs_tend hstep_n

end TauCeti.PDE

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open TauCeti.PDE

/-- **Classical mass conservation**: $\int w(t, v)\,dv = \int g(v)\,dv$ for every
`ClassicalExpDecaySolution` and every $t \in [0, T_1]$. -/
theorem ClassicalExpDecaySolution.integral_eq_init
    {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ g : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {hT₁_pos : 0 < T₁} (hT₁_lt : T₁ < T)
    {α : ℝ≥0} {hα : α ≤ 1}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace α
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (S : ClassicalExpDecaySolution hα (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    ∫ v, S.w t v = ∫ v, g v := by
  obtain ⟨Lam, _, hLam, _, hA_op, _, _, hA_c1⟩ := exists_slab_A_bounds hsys.2.2.1
    (hsol.continuousOn_ode.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩)
    fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have h := S.integral_sub_eq_neg_intervalIntegral_inner hLam.le hA_op hA_c1
    (η := fun _ ↦ (1 : ℝ)) (c' := 0) (C_η := 1) hc zero_le_one contDiff_const
    (fun x ↦ by simp) (fun x ↦ by simp [gradient]) le_rfl ht.1 ht.2
  have hgrad0 : ∀ v : EuclideanSpace ℝ (Fin d),
      gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) v = 0 := fun v ↦ by simp [gradient]
  simp only [one_mul, S.w_zero, hgrad0, inner_zero_left, integral_zero,
    intervalIntegral.integral_zero, neg_zero] at h
  linarith

end PaperLib.Analysis.ParabolicCauchyRegularity

namespace TauCeti.PDE

variable {d m : ℕ}

/-- **Mass conservation**: for every regular coupled parabolic–ODE solution,
$\int_{\mathbb{R}^d} u(t, v)\,dv = \int_{\mathbb{R}^d} u_0(v)\,dv$ for all $t \in [0, T)$. -/
theorem IsRegularParabolicODESolutionOn.integral_eq_init
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∫ v, u t v = ∫ v, u₀ v := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hsol.2.2.1]
  set T₁ : ℝ := (t + T) / 2
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith [ht.2]
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith [ht.2]
  have ht_Ico : t ∈ Set.Ico 0 T₁ := ⟨ht.1, by dsimp only [T₁]; linarith [ht.2]⟩
  have ht_Icc : t ∈ Set.Icc 0 T₁ := ⟨ht.1, by dsimp only [T₁]; linarith [ht.2]⟩
  have hu₀_0 : MemWeightedSpaceL 0 u₀ := ⟨hinit.1.1.1.mono zero_le_one, hinit.1.1.2⟩
  obtain ⟨hu_0, C₀, hC₀, happrox⟩ :=
    hsol.weightedL1_regularity_and_approx hsys hinit hT₁_pos hT₁_lt le_rfl hu₀_0
  obtain ⟨g, hg_reg, hg_tend⟩ := exists_smooth_compactSupport_approx_weightedSpaceL le_rfl hu₀_0
  have hg_L1 : Tendsto (fun n ↦ eLpNorm (g n - u₀) 1 volume) atTop (𝓝 0) := by
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ zero_le) (fun n ↦ by rw [weightedSpaceLENorm_apply]; exact le_self_add)).congr
      fun n ↦ eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by simp [Real.rpow_zero])
  have hdist : ∀ ε > 0, |(∫ v, u t v) - ∫ v, u₀ v| < ε := by
    intro ε hε
    have hδ : 0 < ε / (C₀ + 2) := by positivity
    obtain ⟨n, hn⟩ := (hg_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
    obtain ⟨a, b, ⟨S⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      (hg_reg n).1 (hg_reg n).2 0 one_pos
    have hmass := S.integral_eq_init hsys hsol hT₁_lt one_pos ht_Icc
    have h1 := happrox (hg_reg n).1 (hg_reg n).2 one_pos S t ht_Ico
    simp only [Real.rpow_zero, one_mul] at h1
    have hu_int : Integrable (u t) volume := (hu_0 t ht_Ico).1.integrable le_rfl
    have hu0_int : Integrable u₀ volume := hu₀_0.1.integrable le_rfl
    have hSw_int : Integrable (S.w t) volume :=
      (S.memWeightedSpaceL 0 le_rfl t ht_Icc).1.integrable le_rfl
    have hg_int : Integrable (g n) volume :=
      (hg_reg n).1.continuous.integrable_of_hasCompactSupport (hg_reg n).2
    have hsym : eLpNorm (fun v ↦ u₀ v - g n v) 1 volume = eLpNorm (g n - u₀) 1 volume := by
      rw [← eLpNorm_neg]
      exact eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by
        simp only [Pi.neg_apply, Pi.sub_apply]; ring)
    rw [hsym] at h1
    have hI1 : ∫ v, |u t v - S.w t v| ≤ C₀ * (ε / (C₀ + 2)) := by
      have hlt : eLpNorm (u t - S.w t) 1 volume ≤ ENNReal.ofReal (C₀ * (ε / (C₀ + 2))) := by
        rw [ENNReal.ofReal_mul hC₀]
        exact h1.trans (mul_le_mul_right hn.le _)
      rw [eLpNorm_one_eq_lintegral_eNorm (hu_int.sub hSw_int).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hu_int.sub hSw_int)] at hlt
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlt
    have hI2 : ∫ v, |g n v - u₀ v| < ε / (C₀ + 2) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hg_int.sub hu0_int).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hg_int.sub hu0_int)] at hn
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (ENNReal.ofReal_lt_ofReal_iff hδ).mp hn
    have hdiff : (∫ v, u t v) - (∫ v, u₀ v) =
        (∫ v, (u t v - S.w t v)) + (∫ v, (g n v - u₀ v)) := by
      rw [integral_sub hu_int hSw_int, integral_sub hg_int hu0_int, hmass]; ring
    calc |(∫ v, u t v) - (∫ v, u₀ v)|
        ≤ |∫ v, (u t v - S.w t v)| + |∫ v, (g n v - u₀ v)| := by rw [hdiff]; exact abs_add_le _ _
      _ ≤ (∫ v, |u t v - S.w t v|) + (∫ v, |g n v - u₀ v|) :=
          add_le_add
            (by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun v ↦ u t v - S.w t v))
            (by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun v ↦ g n v - u₀ v))
      _ < C₀ * (ε / (C₀ + 2)) + ε / (C₀ + 2) := add_lt_add_of_le_of_lt hI1 hI2
      _ = (C₀ + 1) * (ε / (C₀ + 2)) := by ring
      _ < (C₀ + 2) * (ε / (C₀ + 2)) := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := by field_simp
  have hzero : |(∫ v, u t v) - (∫ v, u₀ v)| = 0 := by
    by_contra hne
    have hpos : 0 < |(∫ v, u t v) - (∫ v, u₀ v)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    exact (hdist _ hpos).ne rfl
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- **$\mathcal{L}_\gamma$ persistence**: if $u_0 \in \mathcal{L}_\gamma(\mathbb{R}^d)$ with
$\gamma \ge 0$, then $u(t) \in \mathcal{L}_\gamma(\mathbb{R}^d)$ for all $t \in [0, T)$. -/
theorem IsRegularParabolicODESolutionOn.memWeightedSpaceL_on_Ico
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) :
    ∀ t ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u t) := by
  intro t ht
  set T₁ : ℝ := (t + T) / 2
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith [ht.1, ht.2]
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith [ht.2]
  exact (hsol.weightedL1_regularity_and_approx hsys hinit hT₁_pos hT₁_lt hγ hu₀).1 t
    ⟨ht.1, by dsimp only [T₁]; linarith [ht.2]⟩

/-- **$\mathcal{L}_\gamma$ continuity**: if $u_0 \in \mathcal{L}_\gamma(\mathbb{R}^d)$ with
$\gamma \ge 0$, then $t \mapsto u(t)$ is continuous on $[0, T)$ in `weightedSpaceLENorm γ`
(in particular right-continuous at $0$). -/
theorem IsRegularParabolicODESolutionOn.tendsto_weightedSpaceLENorm_on_Ico
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T) :
    Tendsto (fun t ↦ weightedSpaceLENorm γ (u t - u t₀)) (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
  set T₁ : ℝ := (t₀ + T) / 2
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith [ht₀.1, ht₀.2]
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith [ht₀.2]
  have ht₀_Ico : t₀ ∈ Set.Ico 0 T₁ := ⟨ht₀.1, by dsimp only [T₁]; linarith [ht₀.2]⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T₁ := ⟨ht₀_Ico.1, ht₀_Ico.2.le⟩
  obtain ⟨hu_mem, C_γ, hCγ, happrox⟩ :=
    hsol.weightedL1_regularity_and_approx hsys hinit hT₁_pos hT₁_lt hγ hu₀
  obtain ⟨g, hg_reg, hg_tend⟩ := exists_smooth_compactSupport_approx_weightedSpaceL hγ hu₀
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
      calc ENNReal.ofReal (ε.toReal / 2)
          < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr
              (half_lt_self (ENNReal.toReal_pos hε.ne' htop))
        _ = ε := ENNReal.ofReal_toReal htop
  have hη : 0 < δ / (4 * (C_γ + 1)) := by positivity
  obtain ⟨n, hn⟩ := (hg_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  obtain ⟨a, b, ⟨S⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
    (hg_reg n).1 (hg_reg n).2 0 one_pos
  obtain ⟨_, _, _, _, _, _, hA_cont, hA_c1, _⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  have hS_cont := S.tendsto_weightedSpaceL γ hγ t₀ ht₀_Icc
  have hmem_Ico : Set.Ico 0 T₁ ∈ 𝓝[Set.Ico 0 T] t₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio T₁, isOpen_Iio, ht₀_Ico.2,
      fun t ⟨ht_lt, ht_Ico⟩ ↦ ⟨ht_Ico.1, ht_lt⟩⟩
  have hle_filt : 𝓝[Set.Ico 0 T₁] t₀ ≤ 𝓝[Set.Icc 0 T₁] t₀ :=
    nhdsWithin_mono t₀ Set.Ico_subset_Icc_self
  have hS_ev : ∀ᶠ t in 𝓝[Set.Ico 0 T] t₀,
      weightedSpaceLENorm γ (S.w t - S.w t₀) ≤ ENNReal.ofReal (δ / 2) := by
    have h1 := ((hS_cont.mono_left hle_filt).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))))
    have h2 : 𝓝[Set.Ico 0 T] t₀ = 𝓝[Set.Ico 0 T₁] t₀ := by
      refine le_antisymm ?_ (nhdsWithin_mono t₀ (Set.Ico_subset_Ico_right hT₁_lt.le))
      exact nhdsWithin_le_iff.mpr hmem_Ico
    rw [h2]
    exact h1.mono fun t ht ↦ ht.le
  filter_upwards [hmem_Ico, hS_ev] with t ht_Ico ht_S
  have herr : ∀ r ∈ Set.Ico 0 T₁, weightedSpaceLENorm γ (u r - S.w r) ≤
      ENNReal.ofReal (C_γ + 1) * weightedSpaceLENorm γ (g n - u₀) := by
    intro r hr
    have h1 := happrox (hg_reg n).1 (hg_reg n).2 one_pos S r hr
    have hsym1 : eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g n v)) 1 volume =
        eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n - u₀) v) 1 volume :=
      eLpNorm_weighted_sub_comm γ u₀ (g n)
    rw [hsym1] at h1
    have h2 : eLpNorm (u r - S.w r) 2 volume ≤ eLpNorm (g n - u₀) 2 volume := by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [hsol.2.2.1, show S.w 0 = g n from funext S.w_zero]
        rw [← eLpNorm_neg]
        exact (eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply]; ring)).le
      · have hgn_L2 : MemLp (g n) 2 volume := by
          rw [← show S.w 0 = g n from funext S.w_zero]
          exact (S.memWholeSpaceSobolevH1 0 (⟨le_rfl, hT₁_pos.le⟩)).1
        have := hsol.eLpNorm_two_sub_le hsys hinit hT₁_pos hT₁_lt
          (S.isWeakParabolicDivSolutionOn hA_cont hA_c1) hgn_L2
          S.tendsto_H1 S.tendsto_zero_L2 r ⟨hr_pos, hr.2⟩
        refine this.trans_eq ?_
        rw [← eLpNorm_neg]
        exact eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply]; ring)
    rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply]
    have hC1 : ENNReal.ofReal C_γ ≤ ENNReal.ofReal (C_γ + 1) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C_γ + 1) := by
      simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ C_γ + 1)
    calc eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u r - S.w r) v) 1 volume +
            eLpNorm (u r - S.w r) 2 volume
        ≤ ENNReal.ofReal (C_γ + 1) *
              eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n - u₀) v) 1 volume +
            ENNReal.ofReal (C_γ + 1) * eLpNorm (g n - u₀) 2 volume :=
          add_le_add (h1.trans (mul_le_mul_left hC1 _))
            (h2.trans (le_mul_of_one_le_left zero_le h1_le))
      _ = ENNReal.ofReal (C_γ + 1) *
            (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n - u₀) v) 1 volume +
              eLpNorm (g n - u₀) 2 volume) := (mul_add _ _ _).symm
  have htri : weightedSpaceLENorm γ (u t - u t₀) ≤
      weightedSpaceLENorm γ (u t - S.w t) +
        (weightedSpaceLENorm γ (S.w t - S.w t₀) + weightedSpaceLENorm γ (u t₀ - S.w t₀)) := by
    have hdecomp : u t - u t₀ = (u t - S.w t) + ((S.w t - S.w t₀) + (S.w t₀ - u t₀)) := by
      ext v; simp
    rw [hdecomp, ← weightedSpaceLENorm_sub_comm γ (S.w t₀) (u t₀)]
    exact (weightedSpaceLENorm_add_le γ _ _).trans
      (add_le_add le_rfl (weightedSpaceLENorm_add_le γ _ _))
  have h1 := (herr t ht_Ico).trans (mul_le_mul_right hn.le _)
  have h2 := (herr t₀ ht₀_Ico).trans (mul_le_mul_right hn.le _)
  have hcalc : ENNReal.ofReal (C_γ + 1) * ENNReal.ofReal (δ / (4 * (C_γ + 1))) =
      ENNReal.ofReal (δ / 4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [hcalc] at h1 h2
  calc weightedSpaceLENorm γ (u t - u t₀)
      ≤ ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4)) :=
        htri.trans (add_le_add h1 (add_le_add ht_S h2))
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ε := hδ_lt.le

/-- **Continuity of tempered moment pairings**: if $u_0 \in \mathcal{L}_\gamma(\mathbb{R}^d)$
($\gamma \ge 0$) and $\chi$ is a tempered moment weight of order $\gamma$, then
$t \mapsto \int_{\mathbb{R}^d} \chi(t, v) u(t, v)\,dv$ is continuous on $[0, T)$. -/
theorem IsRegularParabolicODESolutionOn.continuousOn_integral_temperedMomentWeight
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    {χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTemperedMomentWeightOn A y T γ χ) :
    ContinuousOn (fun t ↦ ∫ v, χ t v * u t v) (Set.Ico 0 T) := by
  intro t₀ ht₀
  set t₁ : ℝ := (t₀ + T) / 2
  have ht₁_Ico : t₁ ∈ Set.Ico 0 T :=
    ⟨by dsimp only [t₁]; linarith [ht₀.1, ht₀.2], by dsimp only [t₁]; linarith [ht₀.2]⟩
  have ht₀_lt : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀.2]
  obtain ⟨C₀, hC₀, hχ_bd⟩ := hχ.2.2.2.2.1 t₁ ht₁_Ico
  have hu_mem := hsol.memWeightedSpaceL_on_Ico hsys hinit hγ hu₀
  have hint_prod : ∀ t ∈ Set.Icc 0 t₁, ∀ r ∈ Set.Ico 0 T,
      Integrable (fun v ↦ χ t v * u r v) volume := fun t ht r hr ↦ by
    have hu_w : Integrable (fun v ↦ japaneseBracket v ^ γ * u r v) volume :=
      memWeightedL1_iff.mp (hu_mem r hr).1
    refine Integrable.mono' (hu_w.norm.const_mul C₀)
      (((hχ.2.1 t ⟨ht.1, ht.2.trans_lt ht₁_Ico.2⟩).continuous.aestronglyMeasurable).mul
        (hu_mem r hr).2.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    calc |χ t v| * |u r v| ≤ (C₀ * japaneseBracket v ^ γ) * |u r v| :=
          mul_le_mul_of_nonneg_right (hχ_bd t ht v) (abs_nonneg _)
      _ = C₀ * (japaneseBracket v ^ γ * |u r v|) := mul_assoc _ _ _
  have hmem_Icc : Set.Icc 0 t₁ ∈ 𝓝[Set.Ico 0 T] t₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio t₁, isOpen_Iio, ht₀_lt,
      fun t ⟨ht_lt, ht_Ico⟩ ↦ ⟨ht_Ico.1, ht_lt.le⟩⟩
  have htend1 : Tendsto (fun t ↦ ∫ v, (χ t v - χ t₀ v) * u t₀ v) (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ ∫ v, (χ t v - χ t₀ v) * u t₀ v) (𝓝[Set.Ico 0 T] t₀)
        (𝓝 (∫ _v : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun v ↦ (2 * C₀) * (japaneseBracket v ^ γ * |u t₀ v|))
        (Filter.eventually_of_mem hmem_Icc fun t ht ↦
          ((((hχ.2.1 t ⟨ht.1, ht.2.trans_lt ht₁_Ico.2⟩).continuous.sub
            (hχ.2.1 t₀ ht₀).continuous).aestronglyMeasurable).mul
              (hu_mem t₀ ht₀).2.aestronglyMeasurable))
        (Filter.eventually_of_mem hmem_Icc fun t ht ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hsub : |χ t v - χ t₀ v| ≤ 2 * C₀ * japaneseBracket v ^ γ := by
            calc |χ t v - χ t₀ v| ≤ |χ t v| + |χ t₀ v| := abs_sub _ _
              _ ≤ C₀ * japaneseBracket v ^ γ + C₀ * japaneseBracket v ^ γ :=
                  add_le_add (hχ_bd t ht v) (hχ_bd t₀ ⟨ht₀.1, ht₀_lt.le⟩ v)
              _ = 2 * C₀ * japaneseBracket v ^ γ := by ring
          calc |χ t v - χ t₀ v| * |u t₀ v| ≤ (2 * C₀ * japaneseBracket v ^ γ) * |u t₀ v| :=
                mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
            _ = (2 * C₀) * (japaneseBracket v ^ γ * |u t₀ v|) := mul_assoc _ _ _)
        (by
          have hi := (memWeightedL1_iff.mp (hu_mem t₀ ht₀).1).norm.const_mul (2 * C₀)
          refine hi.congr (Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
        (Eventually.of_forall fun v ↦ by
          have hc := ((hχ.2.2.1 v t₀ ht₀).tendsto.sub (tendsto_const_nhds (x := χ t₀ v))).mul
            (tendsto_const_nhds (x := u t₀ v))
          simpa only [sub_self, zero_mul] using hc)
    simpa only [integral_zero] using hlim
  have hL1_tend : Tendsto (fun t ↦ ∫ v, japaneseBracket v ^ γ * |u t v - u t₀ v|)
      (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t - u t₀) v) 1 volume)
        (𝓝[Set.Ico 0 T] t₀) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hsol.tendsto_weightedSpaceLENorm_on_Ico hsys hinit hγ hu₀ ht₀)
        (fun _ ↦ zero_le) (fun t ↦ by rw [weightedSpaceLENorm_apply]; exact le_self_add)
    have h2 : Tendsto (fun t ↦
        (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u t - u t₀) v) 1 volume).toReal)
        (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    refine h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hi : Integrable (fun v ↦ japaneseBracket v ^ γ * (u t v - u t₀ v)) volume :=
      ((memWeightedL1_iff.mp (hu_mem t ht).1).sub
        (memWeightedL1_iff.mp (hu_mem t₀ ht₀).1)).congr
        (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
    dsimp only
    simp only [Pi.sub_apply]
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
  have htend2 : Tendsto (fun t ↦ ∫ v, χ t v * (u t v - u t₀ v)) (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (Filter.inter_mem hmem_Icc self_mem_nhdsWithin)
        fun t ⟨ht_cc, ht_Ico⟩ ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C₀)).mul hL1_tend))
    have hi : Integrable (fun v ↦ japaneseBracket v ^ γ * |u t v - u t₀ v|) volume := by
      have hsub := ((memWeightedL1_iff.mp (hu_mem t ht_Ico).1).sub
        (memWeightedL1_iff.mp (hu_mem t₀ ht₀).1)).norm
      refine hsub.congr (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    calc ‖∫ v, χ t v * (u t v - u t₀ v)‖
        ≤ ∫ v, ‖χ t v * (u t v - u t₀ v)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, C₀ * (japaneseBracket v ^ γ * |u t v - u t₀ v|) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hi.const_mul C₀) (Eventually.of_forall fun v ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul]
              calc |χ t v| * |u t v - u t₀ v| ≤ (C₀ * japaneseBracket v ^ γ) * |u t v - u t₀ v| :=
                    mul_le_mul_of_nonneg_right (hχ_bd t ht_cc v) (abs_nonneg _)
                _ = C₀ * (japaneseBracket v ^ γ * |u t v - u t₀ v|) := mul_assoc _ _ _)
      _ = C₀ * ∫ v, japaneseBracket v ^ γ * |u t v - u t₀ v| := integral_const_mul _ _
  have hsub_tend : Tendsto (fun t ↦ (∫ v, χ t v * u t v) - (∫ v, χ t₀ v * u t₀ v))
      (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
    have hadd : Tendsto (fun t ↦ (∫ v, (χ t v - χ t₀ v) * u t₀ v) +
        ∫ v, χ t v * (u t v - u t₀ v)) (𝓝[Set.Ico 0 T] t₀) (𝓝 0) := by
      simpa only [add_zero] using htend1.add htend2
    refine hadd.congr' (Filter.eventually_of_mem (Filter.inter_mem hmem_Icc self_mem_nhdsWithin)
      fun t ⟨ht_cc, ht_Ico⟩ ↦ ?_)
    have h1 := hint_prod t ht_cc t₀ ht₀
    have h2 := hint_prod t₀ ⟨ht₀.1, ht₀_lt.le⟩ t₀ ht₀
    have h3 := hint_prod t ht_cc t ht_Ico
    have heq1 : (∫ v, (χ t v - χ t₀ v) * u t₀ v) =
        (∫ v, χ t v * u t₀ v) - ∫ v, χ t₀ v * u t₀ v := by
      rw [← integral_sub h1 h2]; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    have heq2 : (∫ v, χ t v * (u t v - u t₀ v)) =
        (∫ v, χ t v * u t v) - ∫ v, χ t v * u t₀ v := by
      rw [← integral_sub h3 h1]; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    dsimp only
    rw [heq1, heq2]; ring
  rw [ContinuousWithinAt]
  simpa only [sub_add_cancel, zero_add] using
    hsub_tend.add (tendsto_const_nhds (x := ∫ v, χ t₀ v * u t₀ v))

end TauCeti.PDE
