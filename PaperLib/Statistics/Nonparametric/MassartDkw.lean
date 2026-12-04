module

public import PaperLib.Statistics.Nonparametric.BirnbaumTingey
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality

This module establishes Massart's (1990) tight constant-`2` exponential tail inequality for the
one-sided and two-sided empirical cumulative distribution function deviations and the empirical
Kolmogorov–Smirnov distance of independent and identically distributed real random variables, under
standard Lean axioms.

Starting from Abel's binomial identity and the exact Birnbaum–Tingey finite-sample formula in
`PaperLib.Statistics.Nonparametric.BirnbaumTingey`, we prove `birnbaumTingeySum n ε ≤
Real.exp (-2 * n * ε ^ 2)` for all `n : ℕ` and `ε ∈ [0, 1]` by tilting `1 - ε ↦ 1 + c - ε` at the
tangent point `s = 4 * ε` of `t ↦ t / (Real.exp t - 1)`. Reflection symmetry `u ↦ 1 - u` and
quantile coupling via `Measure.quantile` (`TauCeti.Probability.Quantile`) extend both one-sided and
two-sided bounds to arbitrary Borel probability measures `Q` on `ℝ`.

## Main results

- `PaperLib.ProbabilityTheory.birnbaumTingeySum_zero_right`,
  `PaperLib.ProbabilityTheory.birnbaumTingeySum_one_right`,
  `PaperLib.ProbabilityTheory.birnbaumTingeySum_nonneg`,
  `PaperLib.ProbabilityTheory.birnbaumTingeySum_le_one`,
  `PaperLib.ProbabilityTheory.birnbaumTingeySum_le_exp`: boundary values and sharp exponential bound
  for `birnbaumTingeySum`.
- `PaperLib.ProbabilityTheory.kolmogorovSmirnovDist_empiricalMeasureOfFintype_quantile_le`:
  deterministic quantile-coupling contraction for empirical Kolmogorov–Smirnov distance.
- `PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdf_sub_cdf_gt_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdf_sub_cdf_ge_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdf_gt_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdf_ge_le_exp`: one-sided
  Massart–Smirnov tail inequalities for arbitrary Borel probability measures on `ℝ`.
- `PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_abs_empiricalCdf_sub_cdf_gt_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sSup_abs_empiricalCdf_sub_cdf_ge_le_two_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_empiricalMeasure_ge_le`:
  Massart's tight constant-`2` Dvoretzky–Kiefer–Wolfowitz inequality.
- `PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_hundred_fifth_lt_one`: concrete
  non-vacuity witness at `n = 100` and `ε = 1 / 5` giving tail probability `≤ 2 * exp (-8) < 1`.

## References

- Z. W. Birnbaum and F. H. Tingey (1951), *One-Sided Confidence Contours for Probability
  Distribution Functions*, Ann. Math. Statist. 22(4), 592–596,
  `doi:10.1214/aoms/1177729550`.
- A. Dvoretzky, J. Kiefer, and J. Wolfowitz (1956), *Asymptotic Minimax Character of the Sample
  Distribution Function and of the Classical Multinomial Estimator*, Ann. Math. Statist. 27(3),
  642–669, `doi:10.1214/aoms/1177728174`.
- P. Massart (1990), *The Tight Constant in the Dvoretzky–Kiefer–Wolfowitz Inequality*,
  Ann. Probab. 18(3), 1269–1283, `doi:10.1214/aop/1176990746`.
- A. W. van der Vaart and J. A. Wellner (1996), *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer, `ISBN 0-387-94640-3`, `doi:10.1007/978-1-4757-2545-2`.
- G. R. Shorack and J. A. Wellner (2009), *Empirical Processes with Applications to Statistics*,
  SIAM, `doi:10.1137/1.9780898719017`.
- S. Boucheron, G. Lugosi, and P. Massart (2013), *Concentration Inequalities: A Nonasymptotic
  Theory of Independence*, Oxford University Press, `ISBN 978-0-19-953525-5`,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

section AnalyticBound

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ (hd x).deriv.symm ▸ hnn x (interior_subset hx)
  exact h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs)

private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 < x → 0 < f' x)
    {s : ℝ} (hs : 0 < s) : 0 < f s := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx; exact (hd x).deriv.symm ▸ hpos x hx
  simpa [h0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs.le hs

private lemma sub_one_mul_exp_add_one_pos {s : ℝ} (hs : 0 < s) :
    0 < (s - 1) * Real.exp s + 1 :=
  pos_of_hasDerivAt_pos (f := fun x ↦ (x - 1) * Real.exp x + 1) (by simp)
    (fun x ↦ ((((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1
      ).congr_deriv (by ring))
    (fun x hx ↦ mul_pos hx (Real.exp_pos x)) hs

private lemma sub_two_mul_exp_add_add_two_pos {s : ℝ} (hs : 0 < s) :
    0 < (s - 2) * Real.exp s + s + 2 :=
  pos_of_hasDerivAt_pos (f := fun x ↦ (x - 2) * Real.exp x + x + 2) (by simp)
    (fun x ↦ (((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2).congr_deriv (by ring))
    (fun _ hx ↦ sub_one_mul_exp_add_one_pos hx) hs

private lemma exp_sub_one_sq_gt_two_mul {s : ℝ} (hs : 0 < s) :
    2 * ((s - 1) * Real.exp s + 1) < (Real.exp s - 1) ^ 2 := by
  have hg : 0 < Real.exp s - Real.exp (-s) - 2 * s :=
    pos_of_hasDerivAt_pos (f := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x)
      (f' := fun x ↦ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2) (by simp)
      (fun x ↦ by
        refine (((Real.hasDerivAt_exp x).sub (hasDerivAt_neg x).exp).sub
          ((hasDerivAt_id' x).const_mul 2)).congr_deriv ?_
        have he1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
        have he2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; ring_nf
        have he3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
        linear_combination -he1 - he2 + 2 * he3)
      (fun x hx ↦ sq_pos_of_ne_zero
        (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (show -(x / 2) < x / 2 by linarith)).ne')) hs
  have hexp : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have hmul : 0 < Real.exp s * (Real.exp s - Real.exp (-s) - 2 * s) := mul_pos (Real.exp_pos s) hg
  nlinarith

private def bernoulliKernel (t : ℝ) : ℝ := t / (Real.exp t - 1)

private def bernoulliKernelDeriv (t : ℝ) : ℝ :=
  ((1 - t) * Real.exp t - 1) / (Real.exp t - 1) ^ 2

private lemma hasDerivAt_bernoulliKernel {t : ℝ} (ht : 0 < t) :
    HasDerivAt bernoulliKernel (bernoulliKernelDeriv t) t := by
  have hne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
  exact ((hasDerivAt_id' t).div ((Real.hasDerivAt_exp t).sub_const 1) hne).congr_deriv
    (by unfold bernoulliKernelDeriv; ring)

private lemma hasDerivAt_bernoulliKernelDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt bernoulliKernelDeriv
      (Real.exp t * ((t - 2) * Real.exp t + t + 2) / (Real.exp t - 1) ^ 3) t := by
  have hpos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hd_num : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.exp x - 1) (-t * Real.exp t) t :=
    ((((hasDerivAt_id' t).const_sub 1).mul (Real.hasDerivAt_exp t)).sub_const 1).congr_deriv
      (by ring)
  have hd_den : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) ^ 2)
      (2 * (Real.exp t - 1) ^ 1 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).sub_const 1).pow 2
  refine (hd_num.div hd_den (pow_ne_zero 2 hpos.ne')).congr_deriv ?_
  field_simp [hpos.ne']; ring

private lemma strictMonoOn_bernoulliKernelDeriv :
    StrictMonoOn bernoulliKernelDeriv (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ bernoulliKernelDeriv (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_bernoulliKernelDeriv hx).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_bernoulliKernelDeriv hx).deriv]
  have h1 : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have h2 := sub_two_mul_exp_add_add_two_pos hx
  positivity

private lemma bernoulliKernel_tangent_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s ^ 2 * Real.exp s - ((s - 1) * Real.exp s + 1) * t) / (Real.exp s - 1) ^ 2 ≤
      bernoulliKernel t := by
  let ψ : ℝ → ℝ := fun x ↦ bernoulliKernel x - bernoulliKernel s - bernoulliKernelDeriv s * (x - s)
  have hdψ : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ψ (bernoulliKernelDeriv x - bernoulliKernelDeriv s) x := fun x hx ↦
    (((hasDerivAt_bernoulliKernel hx).sub_const _).sub
      (((hasDerivAt_id' x).sub_const s).const_mul _)).congr_deriv (by ring)
  have hψs : ψ s = 0 := by simp [ψ]
  have hψ_nn : 0 ≤ ψ t := by
    rcases le_total t s with hts | hst
    · have hsub : Set.Icc t s ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ht hx.1
      have hdiff : DifferentiableOn ℝ ψ (Set.Icc t s) := fun x hx ↦
        (hdψ x (hsub hx)).differentiableAt.differentiableWithinAt
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t s) hdiff.continuousOn
        (hdiff.mono interior_subset) fun x hx ↦ by
          have hxp : 0 < x := hsub (interior_subset hx); rw [interior_Icc] at hx
          rw [(hdψ x hxp).deriv]
          exact sub_nonpos.mpr (strictMonoOn_bernoulliKernelDeriv hxp hs hx.2).le
      simpa [hψs] using hanti ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    · have hsub : Set.Icc s t ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hs hx.1
      have hdiff : DifferentiableOn ℝ ψ (Set.Icc s t) := fun x hx ↦
        (hdψ x (hsub hx)).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t) hdiff.continuousOn
        (hdiff.mono interior_subset) fun x hx ↦ by
          have hxp : 0 < x := hsub (interior_subset hx); rw [interior_Icc] at hx
          rw [(hdψ x hxp).deriv]
          exact sub_nonneg.mpr (strictMonoOn_bernoulliKernelDeriv hs hxp hx.1).le
      simpa [hψs] using hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hne : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hs).ne'
  have hlin : bernoulliKernel s + bernoulliKernelDeriv s * (t - s) =
      (s ^ 2 * Real.exp s - ((s - 1) * Real.exp s + 1) * t) / (Real.exp s - 1) ^ 2 := by
    unfold bernoulliKernel bernoulliKernelDeriv; field_simp [hne]; ring
  linarith [hψ_nn, hlin]

private abbrev QuarticCoeffs := ℝ × ℝ × ℝ × ℝ × ℝ

private def evalQuartic (p : QuarticCoeffs) (s : ℝ) : ℝ :=
  let (a0, a1, a2, a3, a4) := p
  a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4

private def stepQuartic (c : ℝ) (p : QuarticCoeffs) : QuarticCoeffs :=
  let (a0, a1, a2, a3, a4) := p
  (c * a0 + a1, c * a1 + 2 * a2, c * a2 + 3 * a3, c * a3 + 4 * a4, c * a4)

private lemma hasDerivAt_evalQuartic_mul_exp (c : ℝ) (p : QuarticCoeffs) (s : ℝ) :
    HasDerivAt (fun x ↦ evalQuartic p x * Real.exp (c * x))
      (evalQuartic (stepQuartic c p) s * Real.exp (c * s)) s := by
  rcases p with ⟨a0, a1, a2, a3, a4⟩
  have hdp : HasDerivAt (evalQuartic (a0, a1, a2, a3, a4))
      (a1 + 2 * a2 * s + 3 * a3 * s ^ 2 + 4 * a4 * s ^ 3) s := by
    unfold evalQuartic
    exact (((((hasDerivAt_const s a0).add ((hasDerivAt_id' s).const_mul a1)).add
      ((hasDerivAt_pow 2 s).const_mul a2)).add ((hasDerivAt_pow 3 s).const_mul a3)).add
      ((hasDerivAt_pow 4 s).const_mul a4)).congr_deriv (by ring)
  exact (hdp.mul ((hasDerivAt_id' s).const_mul c).exp).congr_deriv
    (by simp only [evalQuartic, stepQuartic]; ring)

private structure ExpQuarticCombo where
  p2 : QuarticCoeffs
  p1 : QuarticCoeffs
  p0 : QuarticCoeffs
  pm1 : QuarticCoeffs
  pm2 : QuarticCoeffs

private def evalCombo (C : ExpQuarticCombo) (s : ℝ) : ℝ :=
  evalQuartic C.p2 s * Real.exp (2 * s) + evalQuartic C.p1 s * Real.exp (1 * s) +
    evalQuartic C.p0 s * Real.exp (0 * s) + evalQuartic C.pm1 s * Real.exp ((-1) * s) +
    evalQuartic C.pm2 s * Real.exp ((-2) * s)

private def stepCombo (C : ExpQuarticCombo) : ExpQuarticCombo where
  p2 := stepQuartic 2 C.p2
  p1 := stepQuartic 1 C.p1
  p0 := stepQuartic 0 C.p0
  pm1 := stepQuartic (-1) C.pm1
  pm2 := stepQuartic (-2) C.pm2

private def comboAtZero (C : ExpQuarticCombo) : ℝ :=
  C.p2.1 + C.p1.1 + C.p0.1 + C.pm1.1 + C.pm2.1

private lemma hasDerivAt_evalCombo (C : ExpQuarticCombo) (s : ℝ) :
    HasDerivAt (evalCombo C) (evalCombo (stepCombo C) s) s := by
  unfold evalCombo stepCombo
  exact ((((hasDerivAt_evalQuartic_mul_exp 2 C.p2 s).add
    (hasDerivAt_evalQuartic_mul_exp 1 C.p1 s)).add
    (hasDerivAt_evalQuartic_mul_exp 0 C.p0 s)).add
    (hasDerivAt_evalQuartic_mul_exp (-1) C.pm1 s)).add
    (hasDerivAt_evalQuartic_mul_exp (-2) C.pm2 s)

private lemma evalCombo_nonneg_of_step {C : ExpQuarticCombo}
    (h0 : 0 ≤ comboAtZero C) (hd : ∀ s : ℝ, 0 ≤ s → 0 ≤ evalCombo (stepCombo C) s)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ evalCombo C s :=
  nonneg_of_hasDerivAt_nonneg (by simpa [evalCombo, evalQuartic, comboAtZero] using h0)
    (hasDerivAt_evalCombo C) hd hs

private def tiltGapNumerCombo : ExpQuarticCombo where
  p2 := (-4, 0, 7, -5, 1)
  p1 := (16, 4, -8, -5, 3)
  p0 := (-24, -12, -6, 5, 3)
  pm1 := (16, 12, 8, 5, 1)
  pm2 := (-4, -4, -1, 0, 0)

private lemma evalCombo_tiltGapNumerCombo_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ evalCombo tiltGapNumerCombo s := by
  have h10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ evalCombo (stepCombo^[10] tiltGapNumerCombo) x := by
    intro x hx
    have hdef : evalCombo (stepCombo^[10] tiltGapNumerCombo) x =
        (18944 + 94720 * x + 68608 * x ^ 2 + 15360 * x ^ 3 + 1024 * x ^ 4) * Real.exp (2 * x) +
        (10856 + 7134 * x + 1462 * x ^ 2 + 115 * x ^ 3 + 3 * x ^ 4) * Real.exp (1 * x) +
        (2056 - 1678 * x + 398 * x ^ 2 - 35 * x ^ 3 + x ^ 4) * Real.exp ((-1) * x) +
        (-6656 + 6144 * x - 1024 * x ^ 2) * Real.exp ((-2) * x) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        tiltGapNumerCombo, stepCombo, stepQuartic, evalCombo, evalQuartic]
      ring
    rw [hdef]
    have he1_pos : 0 < Real.exp ((-1) * x) := Real.exp_pos _
    have he2_pos : 0 < Real.exp ((-2) * x) := Real.exp_pos _
    have he1_le : Real.exp ((-1) * x) ≤ Real.exp (1 * x) := Real.exp_le_exp.mpr (by linarith)
    have he2_le : Real.exp ((-2) * x) ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx 4
    have hb1 : -(1678 * x + 35 * x ^ 3) * Real.exp (1 * x) ≤
        (2056 - 1678 * x + 398 * x ^ 2 - 35 * x ^ 3 + x ^ 4) * Real.exp ((-1) * x) := by nlinarith
    have hb2 : -(6656 + 1024 * x ^ 2) * Real.exp (2 * x) ≤
        (-6656 + 6144 * x - 1024 * x ^ 2) * Real.exp ((-2) * x) := by nlinarith
    have hp1 : 0 < Real.exp (1 * x) := Real.exp_pos _
    have hp2 : 0 < Real.exp (2 * x) := Real.exp_pos _
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 10856 + 5456 * x + 1462 * x ^ 2 +
        80 * x ^ 3 + 3 * x ^ 4) hp1.le,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 12288 + 94720 * x + 67584 * x ^ 2 +
        15360 * x ^ 3 + 1024 * x ^ 4) hp2.le]
  have hall : ∀ k ≤ 10, ∀ x : ℝ, 0 ≤ x →
      0 ≤ evalCombo (stepCombo^[10 - k] tiltGapNumerCombo) x := by
    intro k
    induction k with
    | zero => exact fun _ x hx ↦ h10 x hx
    | succ k ih =>
      intro hk x hx
      have hstep : stepCombo (stepCombo^[10 - (k + 1)] tiltGapNumerCombo) =
          stepCombo^[10 - k] tiltGapNumerCombo := by
        rw [show 10 - k = 10 - (k + 1) + 1 by omega, Function.iterate_succ_apply']
      refine evalCombo_nonneg_of_step ?_ (fun y hy ↦ hstep.symm ▸ ih (by omega) y hy) hx
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals norm_num [tiltGapNumerCombo, stepCombo, stepQuartic, comboAtZero]
  exact hall 10 le_rfl s hs

private lemma tilt_gap_nonneg {s : ℝ} (hs : 0 < s) :
    s ^ 2 / 8 ≤
      s ^ 3 * Real.exp s / (4 * ((s - 1) * Real.exp s + 1)) -
        Real.log (1 + s * (Real.exp s - 1) ^ 2 / (4 * ((s - 1) * Real.exp s + 1))) := by
  let D : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp x + 1
  let Q : ℝ → ℝ := fun x ↦ 4 * D x + x * (Real.exp x - 1) ^ 2
  let G : ℝ → ℝ := fun x ↦ x ^ 3 * Real.exp x / (4 * D x) - Real.log (Q x / (4 * D x)) - x ^ 2 / 8
  have hD_pos : ∀ x > 0, 0 < D x := fun _ hx ↦ sub_one_mul_exp_add_one_pos hx
  have hQ_pos : ∀ x > 0, 0 < Q x := fun x hx ↦ by have := hD_pos x hx; positivity
  have hdD : ∀ x : ℝ, HasDerivAt D (x * Real.exp x) x := fun x ↦
    ((((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1).congr_deriv
      (by ring)
  have hdQ : ∀ x : ℝ, HasDerivAt Q
      (4 * (x * Real.exp x) + (Real.exp x - 1) ^ 2 + 2 * x * (Real.exp x - 1) * Real.exp x) x :=
    fun x ↦ by
      have he1 := (Real.hasDerivAt_exp x).sub_const 1
      have hsq : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 2)
          (2 * (Real.exp x - 1) * Real.exp x) x :=
        (he1.pow 2).congr_deriv (by ring)
      exact (((hdD x).const_mul 4).add ((hasDerivAt_id' x).mul hsq)).congr_deriv (by ring)
  have hdG : ∀ x > 0, HasDerivAt G
      (Real.exp (2 * x) * evalCombo tiltGapNumerCombo x / (4 * D x ^ 2 * Q x)) x := by
    intro x hx
    have hDx := hD_pos x hx
    have hQx := hQ_pos x hx
    have h4D_ne : 4 * D x ≠ 0 := by positivity
    have hdA : HasDerivAt (fun y : ℝ ↦ y ^ 3 * Real.exp y) ((x ^ 3 + 3 * x ^ 2) * Real.exp x) x :=
      ((hasDerivAt_pow 3 x).mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun y ↦ y ^ 3 * Real.exp y / (4 * D y))
        (((x ^ 3 + 3 * x ^ 2) * Real.exp x * (4 * D x) -
          x ^ 3 * Real.exp x * (4 * (x * Real.exp x))) / (4 * D x) ^ 2) x :=
      hdA.div ((hdD x).const_mul 4) h4D_ne
    have hd_rat : HasDerivAt (fun y ↦ Q y / (4 * D y))
        (((4 * (x * Real.exp x) + (Real.exp x - 1) ^ 2 +
            2 * x * (Real.exp x - 1) * Real.exp x) * (4 * D x) -
          Q x * (4 * (x * Real.exp x))) / (4 * D x) ^ 2) x :=
      (hdQ x).div ((hdD x).const_mul 4) h4D_ne
    have hd2 := hd_rat.log (by positivity : Q x / (4 * D x) ≠ 0)
    have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 8) (x / 4) x :=
      ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have he1 : Real.exp ((-1) * x) = (Real.exp x)⁻¹ := by rw [neg_one_mul, Real.exp_neg]
    have he2 : Real.exp ((-2) * x) = (Real.exp x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * x = -((2 : ℕ) * x) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
    have hp1 : Real.exp (1 * x) = Real.exp x := by rw [one_mul]
    have hp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [show (2 : ℝ) * x = (2 : ℕ) * x by push_cast; rfl, Real.exp_nat_mul]
    have hp0 : Real.exp (0 * x) = 1 := by simp
    have hex_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    simp only [evalCombo, tiltGapNumerCombo, evalQuartic, he1, he2, hp1, hp2, hp0]
    field_simp [hDx.ne', hQx.ne', hex_ne]
    dsimp only [Q, D]
    ring
  have h0_id : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have h_e1 : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.exp x - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have h_D : Tendsto (fun x : ℝ ↦ D x / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hub : Tendsto (fun x : ℝ ↦ Real.exp x / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp h0_id).div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [le_div_iff₀ (sq_pos_of_pos hx)]
      have hr : 0 ≤ D x - x ^ 2 / 2 := nonneg_of_hasDerivAt_nonneg (f := fun y ↦ D y - y ^ 2 / 2)
        (by simp [D]) (fun y ↦ ((hdD y).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv
          (by ring)) (fun y hy ↦ mul_nonneg hy (sub_nonneg.mpr (Real.one_le_exp hy))) hx.le
      linarith
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [div_le_iff₀ (sq_pos_of_pos hx)]
      have hr : 0 ≤ Real.exp x * x ^ 2 / 2 - D x :=
        nonneg_of_hasDerivAt_nonneg (f := fun y ↦ Real.exp y * y ^ 2 / 2 - D y)
          (f' := fun y ↦ Real.exp y * y ^ 2 / 2) (by simp [D])
          (fun y ↦ by
            have hem : HasDerivAt (fun z ↦ Real.exp z * z ^ 2)
                (Real.exp y * y ^ 2 + Real.exp y * (2 * y ^ 1)) y :=
              (Real.hasDerivAt_exp y).mul (hasDerivAt_pow 2 y)
            exact ((hem.div_const 2).sub (hdD y)).congr_deriv (by ring))
          (fun _ _ ↦ by positivity) hx.le
      linarith
  have h_t1 : Tendsto (fun x : ℝ ↦ x ^ 3 * Real.exp x / (4 * D x)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' (f₁ := fun x ↦ x * Real.exp x / (4 * (D x / x ^ 2))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      field_simp [hx.ne']
    · have hlim := (h0_id.mul ((Real.continuous_exp.tendsto 0).comp h0_id)).div
        (h_D.const_mul 4) (by norm_num)
      change Tendsto (fun x ↦ x * Real.exp x / (4 * (D x / x ^ 2))) _ _ at hlim
      simpa using hlim
  have h_t2 : Tendsto (fun x : ℝ ↦ Q x / (4 * D x)) (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.congr'
      (f₁ := fun x ↦ 1 + x * (x⁻¹ * (Real.exp x - 1)) ^ 2 / (4 * (D x / x ^ 2))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hDx : D x ≠ 0 := (hD_pos x hx).ne'
      dsimp only [Q]; field_simp [hx.ne', hDx]
    · have hlim := ((h0_id.mul (h_e1.pow 2)).div (h_D.const_mul 4) (by norm_num)).const_add 1
      change Tendsto (fun x ↦ 1 + x * (x⁻¹ * (Real.exp x - 1)) ^ 2 / (4 * (D x / x ^ 2))) _ _
        at hlim
      simpa using hlim
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h_log : Tendsto (fun x : ℝ ↦ Real.log (Q x / (4 * D x))) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h_t2
    rw [Real.log_one] at h_log
    have h_t3 : Tendsto (fun x : ℝ ↦ x ^ 2 / (8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h0_id.pow 2).div_const 8
    simpa [G] using (h_t1.sub h_log).sub h_t3
  have hG_mono : MonotoneOn G (Set.Ioi 0) := by
    have hdiff : DifferentiableOn ℝ G (Set.Ioi 0) := fun x hx ↦
      (hdG x hx).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff.continuousOn
      (hdiff.mono interior_subset) fun x hx ↦ ?_
    rw [interior_Ioi] at hx; rw [(hdG x hx).deriv]
    have := hD_pos x hx; have := hQ_pos x hx
    have := evalCombo_tiltGapNumerCombo_nonneg hx.le
    positivity
  have hG_nn : 0 ≤ G s := by
    refine le_of_tendsto hG_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with δ hδ
    exact hG_mono hδ.1 hs hδ.2.le
  have hQ_eq : Q s / (4 * D s) = 1 + s * (Real.exp s - 1) ^ 2 / (4 * D s) := by
    have hDs : D s ≠ 0 := (hD_pos s hs).ne'
    dsimp only [Q]; field_simp [hDs]
  dsimp only [G, D] at hG_nn hQ_eq
  rw [hQ_eq] at hG_nn
  linarith

private lemma exists_abel_tilt_param {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ε < c ∧ ∀ u : ℝ, 0 < u →
      Real.log (1 + c) + 2 * ε ^ 2 ≤ (u + ε) * Real.log (1 + c / u) := by
  let s : ℝ := 4 * ε
  have hs : 0 < s := by positivity
  let D : ℝ := (s - 1) * Real.exp s + 1
  have hD : 0 < D := sub_one_mul_exp_add_one_pos hs
  let c : ℝ := ε * (Real.exp s - 1) ^ 2 / D
  have hc_gt : ε < c := by
    have h2ε : 2 * ε < c := (lt_div_iff₀ hD).mpr (by nlinarith [exp_sub_one_sq_gt_two_mul hs])
    linarith
  refine ⟨c, hc_gt, fun u hu ↦ ?_⟩
  have hc_pos : 0 < c := hε.trans hc_gt
  have hcu_pos : 0 < c / u := div_pos hc_pos hu
  let t : ℝ := Real.log (1 + c / u)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have het_sub : Real.exp t - 1 = c / u := by linarith [Real.exp_log (by linarith : 0 < 1 + c / u)]
  have hu_eq : u = c / (Real.exp t - 1) := by rw [het_sub]; field_simp [hc_pos.ne', hu.ne']
  have hprod : (u + ε) * Real.log (1 + c / u) = c * bernoulliKernel t + ε * t := by
    change (u + ε) * t = c * (t / (Real.exp t - 1)) + ε * t; rw [hu_eq]; ring
  have hmul := mul_le_mul_of_nonneg_left (bernoulliKernel_tangent_le hs ht_pos) hc_pos.le
  have hex_ne : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hs).ne'
  have hsimp : c * ((s ^ 2 * Real.exp s - D * t) / (Real.exp s - 1) ^ 2) + ε * t =
      s ^ 3 * Real.exp s / (4 * D) := by
    dsimp only [c]; field_simp [hD.ne', hex_ne]; dsimp only [D, s]; ring
  have hc_eq : c = s * (Real.exp s - 1) ^ 2 / (4 * D) := by
    dsimp only [c, s]; field_simp [hD.ne']
  have hgap := tilt_gap_nonneg hs
  have hs2 : s ^ 2 / 8 = 2 * ε ^ 2 := by dsimp only [s]; ring
  rw [hprod]
  linarith [hmul, hsimp, hc_eq ▸ hgap, hs2]

/-- At threshold `ε = 0`, the Birnbaum–Tingey sum over all `0 ≤ k ≤ n` equals `1`. -/
@[simp, grind =]
theorem birnbaumTingeySum_zero_right (n : ℕ) : birnbaumTingeySum n 0 = 1 := by
  rw [birnbaumTingeySum_def, show Nat.floor ((n : ℝ) * (1 - 0)) = n by simp]
  simpa [birnbaumTingeyTerm_def, abelBinomialSum_def] using
    abel_binomial_identity (0 : ℝ) 1 (1 / (n : ℝ)) n

/-- At threshold `ε = 1` and sample size `n ≥ 1`, the Birnbaum–Tingey sum vanishes. -/
@[simp, grind =]
theorem birnbaumTingeySum_one_right {n : ℕ} (hn : 0 < n) : birnbaumTingeySum n 1 = 0 := by
  rw [birnbaumTingeySum_def]; simp [hn.ne']

/-- Every Birnbaum–Tingey sum is nonnegative for `n : ℕ` and `ε ∈ [0, 1]`. -/
theorem birnbaumTingeySum_nonneg (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ birnbaumTingeySum n ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birnbaumTingeySum_def]
  · rw [birnbaumTingeySum_def]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_le : k ≤ Nat.floor ((n : ℝ) * (1 - ε)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_real : (k : ℝ) ≤ (n : ℝ) * (1 - ε) := (Nat.cast_le.mpr hk_le).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hε.2)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrem : 0 ≤ 1 - ε - (k : ℝ) * (1 / (n : ℝ)) := by
      have : (k : ℝ) / (n : ℝ) ≤ 1 - ε := (div_le_iff₀ hn_pos).mpr (by linarith)
      simpa [one_div, ← div_eq_mul_inv] using sub_nonneg.mpr this
    rcases k with _ | r
    · simp only [birnbaumTingeyTerm_zero]; exact pow_nonneg (sub_nonneg.mpr hε.2) n
    · rw [birnbaumTingeyTerm_succ]
      have : 0 ≤ ε := hε.1
      have : 0 ≤ 1 - ε - ((r + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := hrem
      positivity

private lemma abelBinomialTerm_tilt_nonneg {n k : ℕ} {ε c : ℝ} (hε0 : 0 ≤ ε) (hc : ε < c)
    (hk : k ≤ n) :
    0 ≤ abelBinomialTerm ε (1 + c - ε) (1 / (n : ℝ)) n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0; simp [abelBinomialTerm_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv_le : (k : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
    rw [one_div, ← div_eq_mul_inv, div_le_one hn_pos]; exact Nat.cast_le.mpr hk
  have hy_nn : 0 ≤ (1 + c - ε) - (k : ℝ) * (1 / (n : ℝ)) := by linarith
  rcases k with _ | r
  · simp only [abelBinomialTerm_zero]; exact pow_nonneg (by linarith) n
  · rw [abelBinomialTerm_succ]; positivity

private lemma birnbaumTingeyTerm_mul_le_abelBinomialTerm {n k : ℕ} {ε c : ℝ}
    (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : ε < c)
    (hm_lt_n : Nat.floor ((n : ℝ) * (1 - ε)) < n)
    (hk_le_m : k ≤ Nat.floor ((n : ℝ) * (1 - ε)))
    (hkl : ∀ u : ℝ, 0 < u → Real.log (1 + c) + 2 * ε ^ 2 ≤ (u + ε) * Real.log (1 + c / u)) :
    birnbaumTingeyTerm n ε k * ((1 + c) ^ n * Real.exp (2 * (n : ℝ) * ε ^ 2)) ≤
      abelBinomialTerm ε (1 + c - ε) (1 / (n : ℝ)) n k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < c := hε0.trans hc
  have h1c_pos : 0 < 1 + c := by linarith
  have hk_lt_n : k < n := hk_le_m.trans_lt hm_lt_n
  let W : ℝ := (1 + c) ^ n * Real.exp (2 * (n : ℝ) * ε ^ 2)
  let u : ℝ := 1 - ε - (k : ℝ) * (1 / (n : ℝ))
  have hu_nn : 0 ≤ u := by
    have hm_le := Nat.floor_le (mul_nonneg hn_pos.le (sub_nonneg.mpr hε1.le))
    have hk_real : (k : ℝ) ≤ (n : ℝ) * (1 - ε) := (Nat.cast_le.mpr hk_le_m).trans hm_le
    have : (k : ℝ) / (n : ℝ) ≤ 1 - ε := (div_le_iff₀ hn_pos).mpr (by linarith)
    simpa [u, one_div, ← div_eq_mul_inv] using sub_nonneg.mpr this
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have hbt0 : birnbaumTingeyTerm n ε k = 0 := by
      rcases k with _ | r
      · exfalso; simp [u] at hu0; linarith
      · rw [birnbaumTingeyTerm_succ]
        have hbase : 1 - ε - ((r + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = 0 := hu0.symm
        rw [hbase, zero_pow (by omega), mul_zero]
    rw [hbt0, zero_mul]
    exact abelBinomialTerm_tilt_nonneg hε0.le hc hk_lt_n.le
  · have hpow_bound : W ≤ (1 + c / u) ^ (n - k) := by
      have h1cu_pos : 0 < 1 + c / u := by positivity
      have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) * (u + ε) := by
        rw [Nat.cast_sub hk_lt_n.le]; dsimp only [u, one_div]; field_simp [hn_pos.ne']; ring
      have hW_eq : W = Real.exp ((n : ℝ) * (Real.log (1 + c) + 2 * ε ^ 2)) := by
        dsimp only [W]
        rw [mul_add, Real.exp_add, ← Real.rpow_natCast (1 + c) n, Real.rpow_def_of_pos h1c_pos]
        congr 2 <;> ring
      have hR_eq : (1 + c / u) ^ (n - k) =
          Real.exp ((n : ℝ) * ((u + ε) * Real.log (1 + c / u))) := by
        rw [← Real.rpow_natCast (1 + c / u) (n - k), Real.rpow_def_of_pos h1cu_pos, hnk_eq]
        ring_nf
      rw [hW_eq, hR_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hkl u hu_pos) hn_pos.le)
    have hmul_u : u ^ (n - k) * W ≤ (u + c) ^ (n - k) := by
      rw [show u + c = u * (1 + c / u) by field_simp [hu_pos.ne'], mul_pow]
      exact mul_le_mul_of_nonneg_left hpow_bound (pow_nonneg hu_pos.le (n - k))
    rcases k with _ | r
    · simp only [birnbaumTingeyTerm_zero, abelBinomialTerm_zero]
      have hu0_eq : u = 1 - ε := by simp [u]
      rw [← hu0_eq, show 1 + c - ε = u + c by rw [hu0_eq]; ring]
      simpa [W] using hmul_u
    · rw [birnbaumTingeyTerm_succ, abelBinomialTerm_succ]
      have hpref : 0 ≤ (n.choose (r + 1) : ℝ) * ε *
          (ε + ((r + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) ^ r := by have := hε0.le; positivity
      have hu_r : 1 - ε - ((r + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = u := rfl
      have huc_r : 1 + c - ε - ((r + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = u + c := by dsimp [u]; ring
      rw [hu_r, huc_r, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul_u hpref

/-- **Massart–Smirnov Analytic Birnbaum–Tingey Upper Bound**: for every `n : ℕ` and every
`ε ∈ [0, 1]`, `birnbaumTingeySum n ε ≤ Real.exp (-2 * n * ε ^ 2)`. -/
theorem birnbaumTingeySum_le_exp (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    birnbaumTingeySum n ε ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  -- Step 1: Handle the boundary cases `n = 0`, `ε = 0`, and `ε = 1`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birnbaumTingeySum_def]
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · simp [birnbaumTingeySum_zero_right]
  rcases eq_or_lt_of_le hε.2 with rfl | hε1
  · rw [birnbaumTingeySum_one_right hn]; exact (Real.exp_pos _).le
  -- Step 2: Choose the Abel tilting parameter `c > ε` and bound each Birnbaum–Tingey term.
  obtain ⟨c, hc_gt, hkl⟩ := exists_abel_tilt_param hε0
  have h1c_pos : 0 < 1 + c := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m := Nat.floor ((n : ℝ) * (1 - ε))
  have hm_lt_n : m < n := by
    have hm_le := Nat.floor_le (mul_nonneg hn_pos.le (sub_nonneg.mpr hε1.le))
    by_contra hge
    have hn_le : (n : ℝ) ≤ m := Nat.cast_le.mpr (not_lt.mp hge)
    nlinarith
  let W : ℝ := (1 + c) ^ n * Real.exp (2 * (n : ℝ) * ε ^ 2)
  have hterm_le : ∀ k ∈ Finset.range (m + 1),
      birnbaumTingeyTerm n ε k * W ≤ abelBinomialTerm ε (1 + c - ε) (1 / (n : ℝ)) n k :=
    fun k hk ↦ birnbaumTingeyTerm_mul_le_abelBinomialTerm hn hε0 hε1 hc_gt hm_lt_n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkl
  -- Step 3: Sum over `0 ≤ k ≤ m`, extend to the full Abel identity, and divide by `W`.
  have hsum_le : birnbaumTingeySum n ε * W ≤ (1 + c) ^ n := by
    calc
      birnbaumTingeySum n ε * W
        = ∑ k ∈ Finset.range (m + 1), birnbaumTingeyTerm n ε k * W := by
          rw [birnbaumTingeySum_def, Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.range (m + 1), abelBinomialTerm ε (1 + c - ε) (1 / (n : ℝ)) n k :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.range (n + 1), abelBinomialTerm ε (1 + c - ε) (1 / (n : ℝ)) n k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm_lt_n.le))
            (fun k hk _ ↦ abelBinomialTerm_tilt_nonneg hε0.le hc_gt
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = (ε + (1 + c - ε)) ^ n := abel_binomial_identity _ _ _ _
      _ = (1 + c) ^ n := by ring
  have hexp_mul : Real.exp (2 * (n : ℝ) * ε ^ 2) * Real.exp (-2 * (n : ℝ) * ε ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hmul_end : birnbaumTingeySum n ε * (1 + c) ^ n ≤
      (1 + c) ^ n * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    calc
      birnbaumTingeySum n ε * (1 + c) ^ n
        = birnbaumTingeySum n ε * W * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
          dsimp only [W]
          linear_combination birnbaumTingeySum n ε * (1 + c) ^ n * hexp_mul.symm
      _ ≤ (1 + c) ^ n * Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
  exact le_of_mul_le_mul_right (by linarith) (pow_pos h1c_pos n)

/-- Every Birnbaum–Tingey sum is bounded above by `1` for `n : ℕ` and `ε ∈ [0, 1]`. -/
theorem birnbaumTingeySum_le_one (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    birnbaumTingeySum n ε ≤ 1 :=
  (birnbaumTingeySum_le_exp n hε).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ε, Nat.cast_nonneg (α := ℝ) n]))

end AnalyticBound

section QuantileCoupling

private lemma cdf_uniformMeasure_zero_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdf (uniformMeasure 0 1) u = u := by
  rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith [hu.1, hu.2]

private lemma empiricalCdfOfFintype_quantile_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) {u : κ → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    empiricalCdfOfFintype (fun i ↦ Q.quantile (u i)) t =
      empiricalCdfOfFintype u (cdf Q t) := by
  simp only [empiricalCdfOfFintype_apply, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Q.quantile_le_iff (hu i).1 (hu i).2]

/-- **Deterministic Quantile Coupling Inequality**: for any nonempty finite sample `u : κ → ℝ`
taking values in `(0, 1)` and any Borel measure `Q` on `ℝ`, pushing `u` through `Q.quantile`
never increases the empirical Kolmogorov–Smirnov distance relative to `uniformMeasure 0 1`. -/
theorem kolmogorovSmirnovDist_empiricalMeasureOfFintype_quantile_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) {u : κ → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ Q.quantile (u i)) : Measure ℝ) Q ≤
      kolmogorovSmirnovDist (empiricalMeasureOfFintype u : Measure ℝ) (uniformMeasure 0 1) := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_quantile_eq Q hu t,
    empiricalCdfOfFintype_def]
  have hu_eq := cdf_uniformMeasure_zero_one_of_mem_Icc ⟨cdf_nonneg Q t, cdf_le_one Q t⟩
  calc
    |cdf (empiricalMeasureOfFintype u : Measure ℝ) (cdf Q t) - cdf Q t|
      = |cdf (empiricalMeasureOfFintype u : Measure ℝ) (cdf Q t) -
          cdf (uniformMeasure 0 1) (cdf Q t)| := by rw [hu_eq]
    _ ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype u : Measure ℝ) (uniformMeasure 0 1) :=
        abs_cdf_sub_le_kolmogorovSmirnovDist _ _ (cdf Q t)

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul]; norm_num
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma ae_mem_Ioo_pi_uniformMeasure {κ : Type*} [Fintype κ] :
    ∀ᵐ u : κ → ℝ ∂(Measure.pi fun _ : κ ↦ uniformMeasure 0 1),
      ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [MeasureTheory.ae_all_iff]; intro i
  refine (MeasureTheory.measurePreserving_eval
    (fun _ : κ ↦ uniformMeasure 0 1) i).quasiMeasurePreserving.ae ?_
  rw [ae_iff]
  change (uniformMeasure 0 1) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo.compl]
  simp

private lemma map_pi_quantile_uniformMeasure {κ : Type*} [Fintype κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (Measure.pi fun _ : κ ↦ uniformMeasure 0 1).map (fun (u : κ → ℝ) i ↦ Q.quantile (u i)) =
      Measure.pi fun _ : κ ↦ Q := by
  let μU : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ uniformMeasure 0 1
  let Y : κ → (κ → ℝ) → ℝ := fun i u ↦ Q.quantile (u i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ Q.measurable_quantile.comp (measurable_pi_apply i)
  have hY_indep : iIndepFun Y μU := (iIndepFun_pi fun _ : κ ↦ measurable_id.aemeasurable).comp
    (fun _ ↦ Q.quantile) (fun _ ↦ Q.measurable_quantile)
  have hY_law : ∀ i, μU.map (Y i) = Q := fun i ↦ by
    change μU.map (Q.quantile ∘ fun u : κ → ℝ ↦ u i) = Q
    rw [← Measure.map_map Q.measurable_quantile (measurable_pi_apply i),
      (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ uniformMeasure 0 1) i).map_eq,
      uniformMeasure_zero_one_eq_restrict_Ioo, Measure.map_quantile_volume_Ioo]
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY_meas i).aemeasurable)] at hY_indep
  change μU.map (fun u i ↦ Y i u) = Measure.pi fun _ : κ ↦ Q
  rw [hY_indep]; congr 1; exact funext hY_law

private lemma hasLaw_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure ℝ} {κ : Type*} [Fintype κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) :
    HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : κ ↦ Q) P where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hX_law i).aemeasurable
  map_eq := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_law i).aemeasurable)).mp hX_indep]
    congr 1; exact funext fun i ↦ (hX_law i).map_eq

end QuantileCoupling

section TightDkw

private lemma bddAbove_range_of_le_one {ι : Type*} {f : ι → ℝ} (hf : ∀ i, f i ≤ 1) :
    BddAbove (Set.range f) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hf i⟩

private lemma sSup_cdf_sub_eq_sSup_rat (μ ν : Measure ℝ) :
    sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) =
      sSup (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) := by
  have hbddR : BddAbove (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) :=
    bddAbove_range_of_le_one fun t : ℝ ↦ by linarith [cdf_le_one μ t, cdf_nonneg ν t]
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) :=
    bddAbove_range_of_le_one fun q : ℚ ↦ by linarith [cdf_le_one μ q, cdf_nonneg ν q]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto
      ((((cdf μ).right_continuous t).tendsto.comp hq_lim).sub
        (((cdf ν).right_continuous t).tendsto.comp hq_lim))
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · rintro _ ⟨q, rfl⟩; exact le_csSup hbddR ⟨q, rfl⟩

private lemma measurable_sSup_empiricalCdf_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, sSup_range]
  exact Measurable.iSup fun q : ℚ ↦ (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub
    measurable_const

private lemma measurable_sSup_cdf_sub_empiricalCdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, sSup_range]
  exact Measurable.iSup fun q : ℚ ↦ measurable_const.sub
    (measurable_empiricalCdfOfFintype_apply (q : ℝ))

private lemma exists_reflect_gt_of_cdf_sub_gt {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : κ → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {ε t : ℝ} (hε : 0 < ε)
    (ht : ε < cdf (uniformMeasure 0 1) t - empiricalCdfOfFintype u t) :
    ∃ r : ℝ, ε < empiricalCdfOfFintype (fun i ↦ 1 - u i) r - cdf (uniformMeasure 0 1) r := by
  classical
  have ht0 : 0 < t := by
    by_contra hle
    have hc : cdf (uniformMeasure 0 1) t = 0 := by
      rw [cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
    linarith [empiricalCdfOfFintype_nonneg u t]
  have hemp_lt_one : empiricalCdfOfFintype u t < 1 := by
    linarith [cdf_le_one (uniformMeasure 0 1) t]
  have ht1 : t < 1 := by
    by_contra hge
    have h1t : 1 ≤ t := not_lt.mp hge
    have hemp1 : empiricalCdfOfFintype u t = 1 := by
      rw [empiricalCdfOfFintype_apply]
      have hsum : ∑ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = Fintype.card κ := by
        trans ∑ _i : κ, (1 : ℝ)
        · exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem
            (Set.mem_Iic.mpr ((hu i).2.le.trans h1t)) _
        · simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    linarith
  have hcdf_t : cdf (uniformMeasure 0 1) t = t :=
    cdf_uniformMeasure_zero_one_of_mem_Icc ⟨ht0.le, ht1.le⟩
  let A := Finset.univ.filter fun i : κ ↦ t < u i
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hemp1 : empiricalCdfOfFintype u t = 1 := by
      rw [empiricalCdfOfFintype_apply]
      have hsum : ∑ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = Fintype.card κ := by
        trans ∑ _i : κ, (1 : ℝ)
        · refine Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (Set.mem_Iic.mpr ?_) _
          by_contra hgt
          have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩
          simp [hempty] at hiA
        · simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    linarith
  let r : ℝ := A.sup' hA_ne fun i ↦ 1 - u i
  obtain ⟨i₀, hi₀A⟩ := id hA_ne
  have hr_pos : 0 < r :=
    lt_of_lt_of_le (sub_pos.mpr (hu i₀).2) (Finset.le_sup' (fun i ↦ 1 - u i) hi₀A)
  have hr_lt : r < 1 - t := (Finset.sup'_lt_iff hA_ne).mpr fun i hi ↦ by
    linarith [(Finset.mem_filter.mp hi).2]
  refine ⟨r, ?_⟩
  rw [cdf_uniformMeasure_zero_one_of_mem_Icc ⟨hr_pos.le, (hr_lt.trans (by linarith)).le⟩]
  have hcard_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos (α := κ)
  have hemp_u : empiricalCdfOfFintype u t = ((Aᶜ).card : ℝ) / (Fintype.card κ : ℝ) := by
    rw [empiricalCdfOfFintype_apply, inv_mul_eq_div]; congr 1
    trans ∑ _i ∈ Aᶜ, (1 : ℝ)
    · rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact Set.indicator_of_mem (Set.mem_Iic.mpr hi) _
      · intro i _ hi
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          not_le] at hi
        exact Set.indicator_of_notMem (by simp [not_le.mpr hi]) _
    · simp
  have hemp_v : (A.card : ℝ) / (Fintype.card κ : ℝ) ≤
      empiricalCdfOfFintype (fun i ↦ 1 - u i) r := by
    rw [empiricalCdfOfFintype_apply, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    rw [show (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) by simp]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ ↦ by
        by_cases h : 1 - u i ≤ r <;> simp [h])
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr (Finset.le_sup' (fun j ↦ 1 - u j) hi)), Pi.one_apply]
  have hcards : (A.card : ℝ) / (Fintype.card κ : ℝ) + ((Aᶜ).card : ℝ) / (Fintype.card κ : ℝ) = 1 :=
    by rw [← add_div, ← Nat.cast_add, Finset.card_add_card_compl, div_self hcard_pos.ne']
  linarith

private lemma measureReal_pi_uniform_sSup_sub_gt_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ uniformMeasure 0 1).real
      {u : κ → ℝ | ε < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype u t - cdf (uniformMeasure 0 1) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp [measureReal_le_one]
  rcases lt_or_ge 1 ε with hε1 | hε1
  · have hempty : {u : κ → ℝ | ε < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype u t - cdf (uniformMeasure 0 1) t)} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine (csSup_le (Set.range_nonempty _) ?_).trans hε1.le
      rintro _ ⟨t, rfl⟩
      linarith [empiricalCdfOfFintype_le_one u t, cdf_nonneg (uniformMeasure 0 1) t]
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · let n := Fintype.card κ
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Fintype.card_pos (α := κ))
    let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let X : Fin n → (κ → ℝ) → ℝ := fun i u ↦ u (e i)
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply (e i)
    have hX_law : ∀ i, (Measure.pi fun _ : κ ↦ uniformMeasure 0 1).map (X i) =
        uniformMeasure 0 1 := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ uniformMeasure 0 1) (e i)).map_eq
    have hX_indep : iIndepFun X (Measure.pi fun _ : κ ↦ uniformMeasure 0 1) :=
      (iIndepFun_pi fun _ : κ ↦ (measurable_id (α := ℝ)).aemeasurable).precomp e.injective
    have hset : {u : κ → ℝ | ε < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype u t - cdf (uniformMeasure 0 1) t)} =
        {u : κ → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype (fun i ↦ X i u) t -
          cdf (uniformMeasure 0 1) t} := by
      ext u
      have hbdd : BddAbove (Set.range fun t : ℝ ↦
          empiricalCdfOfFintype u t - cdf (uniformMeasure 0 1) t) :=
        bddAbove_range_of_le_one fun t : ℝ ↦ by
          linarith [empiricalCdfOfFintype_le_one u t, cdf_nonneg (uniformMeasure 0 1) t]
      have hcomp : (fun i ↦ X i u) = u ∘ e := rfl
      simp only [Set.mem_ofPred_eq, lt_csSup_iff hbdd (Set.range_nonempty _), Set.mem_range,
        exists_exists_eq_and, hcomp, empiricalCdfOfFintype_comp_equiv e u]
    rw [hset, measureReal_oneSidedUniformSup_gt_eq_birnbaumTingeySum hX_meas hX_law hX_indep
      hε_pos hε1]
    exact birnbaumTingeySum_le_exp n ⟨hε_pos.le, hε1⟩

private lemma measureReal_pi_uniform_sSup_cdf_sub_gt_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ uniformMeasure 0 1).real
      {u : κ → ℝ | ε < sSup (Set.range fun t : ℝ ↦
        cdf (uniformMeasure 0 1) t - empiricalCdfOfFintype u t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp [measureReal_le_one]
  let μU : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ uniformMeasure 0 1
  have hmp_1 : MeasurePreserving (fun x : ℝ ↦ 1 - x) (uniformMeasure 0 1) (uniformMeasure 0 1) := by
    have hm : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
    refine ⟨hm, Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
    rw [Measure.map_apply hm measurableSet_Iic, uniformMeasure_zero_one_eq_restrict_Ioo,
      show (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t = Set.Ici (1 - t) by ext; exact sub_le_comm,
      Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Iic,
      ← ((volume : Measure ℝ).measurePreserving_sub_left 1).measure_preimage
        (measurableSet_Ici.inter measurableSet_Ioo).nullMeasurableSet]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo,
      Set.mem_Iic]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have hmp_pi : MeasurePreserving (fun (u : κ → ℝ) i ↦ 1 - u i) μU μU := by
    have hm : Measurable (fun (u : κ → ℝ) i ↦ 1 - u i) :=
      Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
      show (fun (u : κ → ℝ) i ↦ 1 - u i) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ (fun x : ℝ ↦ 1 - x) ⁻¹' s i by ext; simp, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ hmp_1.measure_preimage (hs i).nullMeasurableSet
  let E_low : Set (κ → ℝ) := {u | ε < sSup (Set.range fun t : ℝ ↦
    cdf (uniformMeasure 0 1) t - empiricalCdfOfFintype u t)}
  let E_up : Set (κ → ℝ) := {v | ε < sSup (Set.range fun t : ℝ ↦
    empiricalCdfOfFintype v t - cdf (uniformMeasure 0 1) t)}
  have hms_up : MeasurableSet E_up :=
    measurableSet_lt measurable_const (measurable_sSup_empiricalCdf_sub_cdf (uniformMeasure 0 1))
  have hae_sub : E_low ≤ᵐ[μU] (fun (u : κ → ℝ) i ↦ 1 - u i) ⁻¹' E_up := by
    filter_upwards [ae_mem_Ioo_pi_uniformMeasure (κ := κ)] with u hu hlow
    have hbdd_l : BddAbove (Set.range fun t : ℝ ↦
        cdf (uniformMeasure 0 1) t - empiricalCdfOfFintype u t) :=
      bddAbove_range_of_le_one fun t : ℝ ↦ by
        linarith [cdf_le_one (uniformMeasure 0 1) t, empiricalCdfOfFintype_nonneg u t]
    have hbdd_u : BddAbove (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ 1 - u i) t - cdf (uniformMeasure 0 1) t) :=
      bddAbove_range_of_le_one fun t : ℝ ↦ by
        linarith [empiricalCdfOfFintype_le_one (fun i ↦ 1 - u i) t,
          cdf_nonneg (uniformMeasure 0 1) t]
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (lt_csSup_iff hbdd_l (Set.range_nonempty _)).mp hlow
    obtain ⟨r, hr⟩ := exists_reflect_gt_of_cdf_sub_gt hu hε_pos ht
    exact (lt_csSup_iff hbdd_u (Set.range_nonempty _)).mpr ⟨_, ⟨r, rfl⟩, hr⟩
  have hle_m : μU E_low ≤ μU E_up := (measure_mono_ae hae_sub).trans_eq
    (hmp_pi.measure_preimage hms_up.nullMeasurableSet)
  exact (ENNReal.toReal_mono (measure_ne_top μU E_up) hle_m).trans
    (measureReal_pi_uniform_sSup_sub_gt_le hε)

private lemma measureReal_ge_le_of_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 ≤ ε) {n : ℝ}
    (hgt : ∀ δ : ℝ, 0 ≤ δ → P.real {ω | δ < Z ω} ≤ c * Real.exp (-2 * n * δ ^ 2)) :
    P.real {ω | ε ≤ Z ω} ≤ c * Real.exp (-2 * n * ε ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simpa using measureReal_le_one.trans hc
  · let δ : ℕ → ℝ := fun k ↦ ε * (1 - 1 / ((k : ℝ) + 2))
    have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ mul_nonneg hε_pos.le (sub_nonneg.mpr
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)))
    have hδ_lt : ∀ k : ℕ, δ k < ε := fun k ↦ by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    have hstep : ∀ k : ℕ, P.real {ω | ε ≤ Z ω} ≤ c * Real.exp (-2 * n * (δ k) ^ 2) := fun k ↦
      (measureReal_mono (show {ω | ε ≤ Z ω} ⊆ {ω | δ k < Z ω} from
        fun _ hω ↦ (hδ_lt k).trans_le hω)).trans (hgt (δ k) (hδ_nn k))
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hδ_lim : Tendsto δ atTop (𝓝 ε) := by
      simpa [δ] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul ε
    have hrhs_lim : Tendsto (fun k : ℕ ↦ c * Real.exp (-2 * n * (δ k) ^ 2)) atTop
        (𝓝 (c * Real.exp (-2 * n * ε ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((hδ_lim.pow 2).const_mul (-2 * n))).const_mul c
    exact ge_of_tendsto hrhs_lim (Eventually.of_forall hstep)

private lemma measureReal_quantile_sSup_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P)
    {F_Q F_U : (κ → ℝ) → ℝ} {ε : ℝ}
    (hF_meas : Measurable F_Q)
    (hbound : ∀ u : κ → ℝ, (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) →
      F_Q (fun i ↦ Q.quantile (u i)) ≤ F_U u)
    (hU : (Measure.pi fun _ : κ ↦ uniformMeasure 0 1).real {u | ε < F_U u} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2)) :
    P.real {ω | ε < F_Q (fun i ↦ X i ω)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let S_Q : Set (κ → ℝ) := {x | ε < F_Q x}
  let S_U : Set (κ → ℝ) := {u | ε < F_U u}
  have hms : MeasurableSet S_Q := measurableSet_lt measurable_const hF_meas
  have hm_q : Measurable (fun (u : κ → ℝ) i ↦ Q.quantile (u i)) :=
    Measurable.of_eval fun i ↦ Q.measurable_quantile.comp (measurable_pi_apply i)
  rw [(hasLaw_pi_of_iIndepFun hX_law hX_indep).measureReal_eq hms,
    ← map_pi_quantile_uniformMeasure (κ := κ) Q, map_measureReal_apply hm_q hms]
  let μU : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ uniformMeasure 0 1
  have hae : (fun (u : κ → ℝ) i ↦ Q.quantile (u i)) ⁻¹' S_Q ≤ᵐ[μU] S_U := by
    filter_upwards [ae_mem_Ioo_pi_uniformMeasure (κ := κ)] with u hu hmem
    exact lt_of_lt_of_le hmem (hbound u hu)
  exact (ENNReal.toReal_mono (measure_ne_top μU S_U) (measure_mono_ae hae)).trans hU

/-- **One-Sided Massart–Smirnov Empirical CDF Inequality** (upper strict tail): for mutually
independent random variables `(X_i)_{i ∈ κ}` with common marginal law `Q` on `ℝ` and any `ε ≥ 0`,
`P.real {ω | ε < sup_t (F_X(t) - F_Q(t))} ≤ exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_empiricalCdf_sub_cdf_gt_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine measureReal_quantile_sSup_tail_le hX_law hX_indep
    (measurable_sSup_empiricalCdf_sub_cdf Q) (fun u hu ↦ ?_)
    (measureReal_pi_uniform_sSup_sub_gt_le hε)
  have hbdd : BddAbove (Set.range fun s : ℝ ↦
      empiricalCdfOfFintype u s - cdf (uniformMeasure 0 1) s) :=
    bddAbove_range_of_le_one fun s : ℝ ↦ by
      linarith [empiricalCdfOfFintype_le_one u s, cdf_nonneg (uniformMeasure 0 1) s]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  dsimp only
  have hu_eq := cdf_uniformMeasure_zero_one_of_mem_Icc ⟨cdf_nonneg Q t, cdf_le_one Q t⟩
  rw [empiricalCdfOfFintype_quantile_eq Q hu t]
  exact (sub_le_sub_left hu_eq.le _).trans (le_csSup hbdd ⟨cdf Q t, rfl⟩)

/-- **One-Sided Massart–Smirnov Empirical CDF Inequality** (upper non-strict tail): for mutually
independent random variables `(X_i)_{i ∈ κ}` with common marginal law `Q` on `ℝ` and any `ε ≥ 0`,
`P.real {ω | ε ≤ sup_t (F_X(t) - F_Q(t))} ≤ exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_empiricalCdf_sub_cdf_ge_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  simpa using measureReal_ge_le_of_gt_le (c := 1) le_rfl hε fun δ hδ ↦ by
    simpa using measureReal_sSup_empiricalCdf_sub_cdf_gt_le_exp hX_law hX_indep hδ

/-- **One-Sided Massart–Smirnov Empirical CDF Inequality** (lower strict tail): for mutually
independent random variables `(X_i)_{i ∈ κ}` with common marginal law `Q` on `ℝ` and any `ε ≥ 0`,
`P.real {ω | ε < sup_t (F_Q(t) - F_X(t))} ≤ exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_cdf_sub_empiricalCdf_gt_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < sSup (Set.range fun t : ℝ ↦
        cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine measureReal_quantile_sSup_tail_le hX_law hX_indep
    (measurable_sSup_cdf_sub_empiricalCdf Q) (fun u hu ↦ ?_)
    (measureReal_pi_uniform_sSup_cdf_sub_gt_le hε)
  have hbdd : BddAbove (Set.range fun s : ℝ ↦
      cdf (uniformMeasure 0 1) s - empiricalCdfOfFintype u s) :=
    bddAbove_range_of_le_one fun s : ℝ ↦ by
      linarith [cdf_le_one (uniformMeasure 0 1) s, empiricalCdfOfFintype_nonneg u s]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  dsimp only
  have hu_eq := cdf_uniformMeasure_zero_one_of_mem_Icc ⟨cdf_nonneg Q t, cdf_le_one Q t⟩
  rw [empiricalCdfOfFintype_quantile_eq Q hu t]
  exact (sub_le_sub_right hu_eq.symm.le _).trans (le_csSup hbdd ⟨cdf Q t, rfl⟩)

/-- **One-Sided Massart–Smirnov Empirical CDF Inequality** (lower non-strict tail): for mutually
independent random variables `(X_i)_{i ∈ κ}` with common marginal law `Q` on `ℝ` and any `ε ≥ 0`,
`P.real {ω | ε ≤ sup_t (F_Q(t) - F_X(t))} ≤ exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_cdf_sub_empiricalCdf_ge_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
        cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  simpa using measureReal_ge_le_of_gt_le (c := 1) le_rfl hε fun δ hδ ↦ by
    simpa using measureReal_sSup_cdf_sub_empiricalCdf_gt_le_exp hX_law hX_indep hδ

/-- **Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality** (strict Kolmogorov–Smirnov tail):
for any Borel probability measure `Q` on `ℝ`, mutually independent `(X_i)_{i ∈ κ}` with common law
`Q` under `P`, and `ε ≥ 0`, `P.real {ω | ε < kolmogorovSmirnovDist (empiricalMeasureOfFintype
(X · ω)) Q} ≤ 2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le_two_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let E_up : Set Ω := {ω | ε < sSup (Set.range fun t : ℝ ↦
    empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)}
  let E_low : Set Ω := {ω | ε < sSup (Set.range fun t : ℝ ↦
    cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)}
  have hsub : {ω | ε < kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ⊆ E_up ∪ E_low := by
    intro ω hω
    rw [Set.mem_ofPred_eq, kolmogorovSmirnovDist_def] at hω
    have hbdd_abs : BddAbove (Set.range fun t : ℝ ↦
        |cdf (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t - cdf Q t|) :=
      bddAbove_range_of_le_one fun t : ℝ ↦ abs_le.mpr
        ⟨by linarith [cdf_nonneg (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t,
            cdf_le_one Q t],
         by linarith [cdf_le_one (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t,
            cdf_nonneg Q t]⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (lt_csSup_iff hbdd_abs (Set.range_nonempty _)).mp hω
    rw [← empiricalCdfOfFintype_def, lt_abs] at ht
    rcases ht with ht_pos | ht_neg
    · exact Or.inl ((lt_csSup_iff (bddAbove_range_of_le_one fun s : ℝ ↦ by
        linarith [empiricalCdfOfFintype_le_one (fun i ↦ X i ω) s, cdf_nonneg Q s])
        (Set.range_nonempty _)).mpr ⟨_, ⟨t, rfl⟩, ht_pos⟩)
    · exact Or.inr ((lt_csSup_iff (bddAbove_range_of_le_one fun s : ℝ ↦ by
        linarith [cdf_le_one Q s, empiricalCdfOfFintype_nonneg (fun i ↦ X i ω) s])
        (Set.range_nonempty _)).mpr ⟨_, ⟨t, rfl⟩, by linarith⟩)
  calc
    P.real {ω | ε < kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q}
      ≤ P.real E_up + P.real E_low := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) +
          Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
        add_le_add (measureReal_sSup_empiricalCdf_sub_cdf_gt_le_exp hX_law hX_indep hε)
          (measureReal_sSup_cdf_sub_empiricalCdf_gt_le_exp hX_law hX_indep hε)
    _ = 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by ring

/-- **Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality** (non-strict Kolmogorov–Smirnov tail):
for any Borel probability measure `Q` on `ℝ`, mutually independent `(X_i)_{i ∈ κ}` with common law
`Q` under `P`, and `ε ≥ 0`, `P.real {ω | ε ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype
(X · ω)) Q} ≤ 2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le_two_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_ge_le_of_gt_le (by norm_num) hε fun δ hδ ↦
    measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le_two_mul_exp hX_law hX_indep hδ

/-- **Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality** (strict empirical CDF supremum form):
`P.real {ω | ε < sup_t |F_X(t) - F_Q(t)|} ≤ 2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_abs_empiricalCdf_sub_cdf_gt_le_two_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < sSup (Set.range fun t : ℝ ↦
        |empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  simp_rw [empiricalCdfOfFintype_def, ← kolmogorovSmirnovDist_def]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le_two_mul_exp hX_law hX_indep hε

/-- **Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality** (non-strict empirical CDF supremum
form): `P.real {ω | ε ≤ sup_t |F_X(t) - F_Q(t)|} ≤ 2 * exp (-2 * |κ| * ε ^ 2)`. -/
theorem measureReal_sSup_abs_empiricalCdf_sub_cdf_ge_le_two_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (hX_law : ∀ i, HasLaw (X i) Q P) (hX_indep : iIndepFun X P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ sSup (Set.range fun t : ℝ ↦
        |empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  simp_rw [empiricalCdfOfFintype_def, ← kolmogorovSmirnovDist_def]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le_two_mul_exp hX_law hX_indep hε

/-- Canonical product-measure specialization of Massart's tight Dvoretzky–Kiefer–Wolfowitz
inequality on `Q^κ`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_empiricalMeasure_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le_two_mul_exp
    (fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ Q) i).hasLaw)
    (iIndepFun_pi fun _ : κ ↦ measurable_id.aemeasurable) hε

/-- Concrete non-vacuity witness for Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality:
for `n = 100` independent `Uniform(0, 1)` observations and threshold `ε = 1 / 5`, the empirical
Kolmogorov–Smirnov exceedance probability is at most `2 * exp (-8) < 1`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_hundred_fifth_lt_one :
    (Measure.pi fun _ : Fin 100 ↦ uniformMeasure 0 1).real
      {x : Fin 100 → ℝ | (1 / 5 : ℝ) ≤
        kolmogorovSmirnovDist (empiricalMeasureOfFintype x : Measure ℝ) (uniformMeasure 0 1)} ≤
      2 * Real.exp (-8) ∧
      2 * Real.exp (-8) < 1 := by
  refine ⟨?_, ?_⟩
  · refine (measureReal_pi_kolmogorovSmirnovDist_empiricalMeasure_ge_le
      (κ := Fin 100) (uniformMeasure 0 1) (by positivity)).trans_eq ?_
    simp only [Fintype.card_fin]; norm_num
  · have he8 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hinv : Real.exp (-8 : ℝ) ≤ 1 / 9 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he8
    linarith

end TightDkw

end PaperLib.ProbabilityTheory

end
