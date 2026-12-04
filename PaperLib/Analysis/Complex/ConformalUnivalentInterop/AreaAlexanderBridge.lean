/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AlexanderUnivalence
public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Dirichlet Area, Conformal Biholomorphism, Gronwall, Bieberbach, and Alexander Bridges

This module establishes cross-stack interoperability bridges connecting
`TauCeti.Analysis.Complex.Conformal.{Area,Biholomorph}` with
`PaperLib.Analysis.Complex.AlexanderUnivalence`,
`PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius`,
`PaperLib.Analysis.Complex.UnivalentDistortion`, and
`PaperLib.Analysis.UnivalentFunctions`. All results are proved completely under standard Lean
axioms.

## Main results

* `ComplexAnalysis.ConformalUnivalentInterop.dirichletArea_powerSeries_eq`:
  for a power series $f(z) = \sum_{n=0}^{\infty} a_n z^n$ convergent on the open unit disk
  $B(0, 1)$ and $r \in [0, 1)$, the Dirichlet energy on $B(0, r)$ satisfies
  $\int_{B(0, r)} |f'(z)|^2\,dA(z) = \pi \sum_{n=0}^{\infty} n |a_n|^2 r^{2n}$.
* `ComplexAnalysis.ConformalUnivalentInterop.volume_image_ball_eq_pi_mul_tsum_powerSeries`:
  when $f$ is additionally injective on $B(0, r)$, the planar Lebesgue measure of $f(B(0, r))$
  equals $\pi \sum_{n=0}^{\infty} n |a_n|^2 r^{2n}$.
* `ComplexAnalysis.ConformalUnivalentInterop.dirichletArea_alexander_powerSeries_eq`:
  combines Alexander's univalence criterion with the area formula and conformal biholomorphism
  API.
* `ComplexAnalysis.ConformalUnivalentInterop.gronwall_area_coefficient_sum_le_one`:
  Gronwall's exterior area theorem $\sum_{n=1}^{\infty} n |b_n|^2 \le 1$ for class $\Sigma$,
  together with partial-sum bounds, coefficient decay $|b_n| \le n^{-1/2}$, exterior conformal
  biholomorphism packaging, and Joukowski sharpness.
* `ComplexAnalysis.ConformalUnivalentInterop.bieberbach_secondCoeff_le_two`:
  Bieberbach's sharp inequality $|a_2| \le 2$ in Taylor-coefficient form for class $\mathcal{S}$,
  with rotated-Koebe equality characterization, Pick's bounded refinement
  $|a_2| \le 2(1 - M^{-1})$, logarithmic-coefficient bounds, and Alexander's stronger $|a_2| \le 1$
  bound.
* `ComplexAnalysis.ConformalUnivalentInterop.alexanderTransform` and
  `ComplexAnalysis.ConformalUnivalentInterop.alexander_convex_starlike_biholomorph`:
  the Alexander integral transform $g \mapsto (-\log(1 - \cdot)) \odot g$ and full bidirectional
  Alexander duality between convex and starlike conformal biholomorphisms of the unit disk,
  illustrated by the convex map $z/(1-z)$ and its Koebe dual $z/(1-z)^2$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace ComplexAnalysis.ConformalUnivalentInterop

/-! ### Private power-series regularity helpers -/

private lemma le_radius_ofScalars_of_forall_summable {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
    exact_mod_cast hρ
  have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (ha _ hmem).tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  ext z
  rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private lemma isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr one_pos)
  exact SimplyConnectedSpace.ofContractible _

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := le_radius_ofScalars_of_forall_summable fun _ hz ↦ (hsum _ hz).summable
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy
    rw [zero_add]
    exact (hsum y hy).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma differentiableOn_ball_of_hasSum_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  have hfps := hasFPowerSeriesOnBall_of_hasSum_ball hsum
  simpa [eball_zero_one_eq_ball] using hfps.analyticOnNhd.differentiableOn

private lemma hasSum_zero_based_of_succ {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun q : ℕ ↦ a (q + 1) * z ^ (q + 1)) (f z)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else a n) * z ^ n) (f z) := by
  intro z hz
  rw [← hasSum_nat_add_iff' 1]
  simpa using hsum z hz

/-! ### Section 1: Dirichlet Area, Lebesgue Image Volume, and Power Series Energy Bridge -/

/-- **Dirichlet area in Taylor-coefficient form.** For any holomorphic function $f$ on the open
unit disk $B(0, 1)$ and radius $r \in [0, 1)$,
$\int_{B(0, r)} |f'(z)|^2\,dA(z) = \pi \sum_{n=0}^{\infty} n |c_n|^2 r^{2n}$,
where $c_n = f^{(n)}(0) / n!$ is the $n$-th Taylor coefficient at the origin. -/
theorem dirichletArea_taylorCoeff_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.diskDirichletArea f r =
      Real.pi * ∑' n : ℕ, (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  have hdiv := Complex.diskDirichletArea_div_pi_eq_tsum hf hr
  exact (div_eq_iff Real.pi_ne_zero).mp hdiv |>.trans (mul_comm _ _)

/-- **Dirichlet area Taylor-series identity.** If $f(z) = \sum_{n=0}^{\infty} a_n z^n$ converges on
the open unit disk $B(0, 1)$, then for every radius $r \in [0, 1)$,
$$\int_{B(0, r)} |f'(z)|^2\,dA(z) = \pi \sum_{n=0}^{\infty} n |a_n|^2 r^{2n}.$$ -/
theorem dirichletArea_powerSeries_eq {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.diskDirichletArea f r =
      Real.pi * ∑' n : ℕ, (n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n) := by
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_ball_of_hasSum_ball hsum
  rw [dirichletArea_taylorCoeff_eq hf hr]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n]

/-- Positive-index form of `dirichletArea_powerSeries_eq`, indexing from $n + 1 \ge 1$. -/
theorem dirichletArea_powerSeries_succ_eq {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.diskDirichletArea f r =
      Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_ball_of_hasSum_ball hsum
  have hdiv := Complex.diskDirichletArea_div_pi_eq_tsum_succ hf hr
  have hmul : Complex.diskDirichletArea f r =
      Real.pi * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) :=
    ((div_eq_iff Real.pi_ne_zero).mp hdiv).trans (mul_comm _ _)
  rw [hmul]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)]

/-- **Area–power-series bridge (`toReal` form).** If $f(z) = \sum_{n=0}^{\infty} a_n z^n$ on
$B(0, 1)$ is injective on $B(0, r)$ with $r \in [0, 1)$, then the planar Lebesgue measure of the
conformal image $f(B(0, r))$ equals $\pi \sum_{n=0}^{\infty} n |a_n|^2 r^{2n}$. -/
theorem toReal_volume_image_ball_eq_pi_mul_tsum_powerSeries {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hinj : Set.InjOn f (Metric.ball 0 r)) :
    (volume (f '' Metric.ball (0 : ℂ) r)).toReal =
      Real.pi * ∑' n : ℕ, (n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n) := by
  have hf := differentiableOn_ball_of_hasSum_ball hsum
  have hvol := Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hf ⟨hr.1, hr.2.le⟩ hinj
  rw [← hvol, dirichletArea_powerSeries_eq hsum hr]

/-- **Area–power-series bridge (`ℝ≥0∞` form).** Under the hypotheses of
`toReal_volume_image_ball_eq_pi_mul_tsum_powerSeries`, the extended-real Lebesgue volume of
$f(B(0, r))$ is `ENNReal.ofReal` of $\pi \sum_{n=0}^{\infty} n |a_n|^2 r^{2n}$. -/
theorem volume_image_ball_eq_pi_mul_tsum_powerSeries {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hinj : Set.InjOn f (Metric.ball 0 r)) :
    volume (f '' Metric.ball (0 : ℂ) r) =
      ENNReal.ofReal (Real.pi * ∑' n : ℕ, (n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n)) := by
  have hf := differentiableOn_ball_of_hasSum_ball hsum
  rw [← dirichletArea_powerSeries_eq hsum hr,
    Complex.ofReal_diskDirichletArea_eq_volume_image hf hr hinj]

/-- Monotonicity of Dirichlet area in the subdisk radius $0 \le r_1 \le r_2 < 1$. -/
theorem dirichletArea_mono_radius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.diskDirichletArea f r₁ ≤ Complex.diskDirichletArea f r₂ := by
  rw [dirichletArea_taylorCoeff_eq hf ⟨hr₁, lt_of_le_of_lt h12 hr₂⟩,
    dirichletArea_taylorCoeff_eq hf ⟨le_trans hr₁ h12, hr₂⟩]
  have hs₁ := Complex.summable_mul_norm_taylorCoeffZero_sq_pow hf
    ⟨hr₁, lt_of_le_of_lt h12 hr₂⟩
  have hs₂ := Complex.summable_mul_norm_taylorCoeffZero_sq_pow hf ⟨le_trans hr₁ h12, hr₂⟩
  refine mul_le_mul_of_nonneg_left (hs₁.tsum_le_tsum (fun n ↦ ?_) hs₂) Real.pi_pos.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h12 (2 * n)) (by positivity)

/-- Lower bound on the Dirichlet energy of $f$ on $B(0, r)$ from the linear Taylor term $n = 1$:
$\pi |f'(0)|^2 r^2 \le \int_{B(0, r)} |f'(z)|^2\,dA(z)$. -/
theorem pi_mul_norm_deriv_zero_sq_mul_sq_le_dirichletArea {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Real.pi * ‖deriv f 0‖ ^ 2 * r ^ 2 ≤ Complex.diskDirichletArea f r := by
  rw [dirichletArea_taylorCoeff_eq hf hr]
  have hs := Complex.summable_mul_norm_taylorCoeffZero_sq_pow hf hr
  have hr0 : 0 ≤ r := hr.1
  have h1 := hs.le_tsum 1 (fun n _ ↦ by positivity)
  have h1' : ‖deriv f 0‖ ^ 2 * r ^ 2 ≤
      ∑' n : ℕ, (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
    simpa [Complex.taylorCoeffZero_one] using h1
  calc Real.pi * ‖deriv f 0‖ ^ 2 * r ^ 2
      = Real.pi * (‖deriv f 0‖ ^ 2 * r ^ 2) := by ring
    _ ≤ Real.pi * ∑' n : ℕ, (n : ℝ) * ‖Complex.taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) :=
        mul_le_mul_of_nonneg_left h1' Real.pi_pos.le

/-- **Area excess for class $\mathcal{S}$.** Every schlicht function $f \in \mathcal{S}$ expands
the area of $B(0, r)$ ($r \in [0, 1)$) to at least $\pi r^2$, with
$\pi r^2 \le \int_{B(0, r)} |f'(z)|^2\,dA(z) = \mathrm{vol}(f(B(0, r)))$ and equality for the
identity. -/
theorem pi_mul_sq_le_dirichletArea_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Real.pi * r ^ 2 ≤ Complex.diskDirichletArea f r ∧
      Complex.diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal ∧
      Real.pi * r ^ 2 ≤ (volume (f '' Metric.ball (0 : ℂ) r)).toReal := by
  have hlow := pi_mul_norm_deriv_zero_sq_mul_sq_le_dirichletArea hf.differentiableOn hr
  rw [hf.deriv_zero, norm_one, one_pow, mul_one] at hlow
  have hinjr : Set.InjOn f (Metric.ball 0 r) :=
    hf.injOn.mono (Metric.ball_subset_ball hr.2.le)
  have hvol := Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hf.differentiableOn
    ⟨hr.1, hr.2.le⟩ hinjr
  exact ⟨hlow, hvol, hvol ▸ hlow⟩

/-- Change-of-variables bridge pairing `TauCeti.integral_image_eq_integral_norm_deriv_sq_smul`
with the conformal biholomorphism `DifferentiableOn.toOpenPartialHomeomorph`. -/
theorem integral_image_eq_integral_norm_deriv_sq_smul_biholomorph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : Set.InjOn f U) (g : ℂ → E) :
    ∫ w in (hf.toOpenPartialHomeomorph hU hinj).target, g w =
      ∫ z in (hf.toOpenPartialHomeomorph hU hinj).source, ‖deriv f z‖ ^ 2 • g (f z) := by
  rw [DifferentiableOn.toOpenPartialHomeomorph_target,
    DifferentiableOn.toOpenPartialHomeomorph_source]
  exact TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ (hf z hz).differentiableAt (hU.mem_nhds hz)) hU.measurableSet hinj g

/-- **Alexander univalence + Dirichlet area + conformal biholomorphism bridge.** If
$f(z) = \sum_{q=0}^{\infty} a_{q+1} z^{q+1}$ satisfies Alexander's coefficient criterion
$\sum_{q=0}^{\infty} |(q+1)a_{q+1} - (q+2)a_{q+2}| \le |a_1|$ with $a_1 \ne 0$, then $f$ is a
conformal biholomorphism onto the open simply connected domain $f(B(0, 1))$ and for every
$r \in [0, 1)$, the planar Lebesgue measure of $f(B(0, r))$ equals
$\pi \sum_{n=0}^{\infty} (n + 1) |a_{n+1}|^2 r^{2(n+1)}$. -/
theorem dirichletArea_alexander_powerSeries_eq {a : ℕ → ℂ} {f : ℂ → ℂ}
    (ha1 : a 1 ≠ 0)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun q : ℕ ↦ a (q + 1) * z ^ (q + 1)) (f z))
    (halex : Summable fun q : ℕ ↦
      ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖)
    (hsum_le : (∑' q : ℕ, ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖) ≤ ‖a 1‖) :
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.InjOn f (Metric.ball 0 1) ∧
      IsOpen (f '' Metric.ball 0 1) ∧
      IsSimplyConnected (f '' Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ConformalAt f z) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        (volume (f '' Metric.ball (0 : ℂ) r)).toReal =
          Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  have hsum0 := hasSum_zero_based_of_succ hsum
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_ball_of_hasSum_ball hsum0
  have hinj : Set.InjOn f (Metric.ball 0 1) :=
    Complex.alexander_injectiveOn_ball ha1 hsum halex hsum_le
  refine ⟨hf, hinj,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hf hinj,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      isSimplyConnected_unitBall hf hinj,
    fun z hz ↦ hf.conformalAt_of_isOpen_of_injOn Metric.isOpen_ball hinj hz,
    fun r hr ↦ ?_⟩
  have hinjr : Set.InjOn f (Metric.ball 0 r) := hinj.mono (Metric.ball_subset_ball hr.2.le)
  have hvol := Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hf ⟨hr.1, hr.2.le⟩ hinjr
  rw [← hvol, dirichletArea_powerSeries_succ_eq hsum0 hr]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- Exact Dirichlet area of the identity map on $B(0, r)$ ($r \in [0, 1)$): $\pi r^2$. -/
@[simp]
theorem dirichletArea_id {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.diskDirichletArea id r = Real.pi * r ^ 2 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * z ^ n) (id z) := by
    intro z _
    have h1 : HasSum (fun n : ℕ ↦ if n = 1 then z else 0) z := hasSum_ite_eq 1 z
    refine h1.congr_fun fun n ↦ ?_
    split_ifs with hn <;> simp [hn]
  rw [dirichletArea_powerSeries_eq hsum hr]
  have htsum : (∑' n : ℕ,
      (n : ℝ) * ‖(if n = 1 then (1 : ℂ) else 0)‖ ^ 2 * r ^ (2 * n)) = r ^ 2 := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      simp [hn]
  rw [htsum]

/-- Exact Dirichlet area of the monomial $z \mapsto z^k$ on $B(0, r)$ ($r \in [0, 1)$):
$\pi k r^{2k}$. -/
theorem dirichletArea_monomial (k : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.diskDirichletArea (fun z : ℂ ↦ z ^ k) r = Real.pi * (k : ℝ) * r ^ (2 * k) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = k then (1 : ℂ) else 0) * z ^ n) (z ^ k) := by
    intro z _
    have hk : HasSum (fun n : ℕ ↦ if n = k then z ^ k else 0) (z ^ k) := hasSum_ite_eq k (z ^ k)
    refine hk.congr_fun fun n ↦ ?_
    split_ifs with hn <;> simp [hn]
  rw [dirichletArea_powerSeries_eq hsum hr]
  have htsum : (∑' n : ℕ,
      (n : ℝ) * ‖(if n = k then (1 : ℂ) else 0)‖ ^ 2 * r ^ (2 * n)) = (k : ℝ) * r ^ (2 * k) := by
    rw [tsum_eq_single k]
    · simp
    · intro n hn
      simp [hn]
  rw [htsum, mul_assoc]

/-! ### Section 2: Gronwall's Exterior Area Theorem and Conformal Biholomorphism Bridge -/

/-- **Gronwall's exterior area theorem.** For any exterior univalent function $g \in \Sigma$
satisfying `Complex.HasExteriorSchlichtExpansion g b₀ b`, the weighted squared coefficient
series $\sum_{n=1}^{\infty} n |b_n|^2$ converges and satisfies
$\sum_{n=1}^{\infty} n |b_n|^2 \le 1$. -/
theorem gronwall_area_coefficient_sum_le_one {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ≤ 1 :=
  ⟨Complex.summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hg,
    Complex.tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hg⟩

/-- Finite partial-sum corollary of Gronwall's area theorem: every partial sum
$\sum_{n=0}^{N-1} (n + 1) |b_{n+1}|^2$ is bounded above by $1$. -/
theorem gronwall_area_partialSum_le_one {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ≤ 1 := by
  obtain ⟨hs, hle⟩ := gronwall_area_coefficient_sum_le_one hg
  exact le_trans (hs.sum_le_tsum (Finset.range N) (fun n _ ↦ by positivity)) hle

/-- Individual coefficient decay from Gronwall's area theorem:
$|b_{n+1}| \le (n + 1)^{-1/2}$ for every $n \in \mathbb{N}$. -/
theorem gronwall_coeff_norm_le_inv_sqrt {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) (n : ℕ) :
    ‖b (n + 1)‖ ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
  obtain ⟨hs, hle⟩ := gronwall_area_coefficient_sum_le_one hg
  have hterm : ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 ≤ 1 :=
    le_trans (hs.le_tsum n (fun k _ ↦ by positivity)) hle
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq : ‖b (n + 1)‖ ^ 2 ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀' hpos]
    exact hterm
  have hsq' : ‖b (n + 1)‖ ^ 2 ≤ ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hpos.le]
    exact hsq
  exact le_of_sq_le_sq hsq' (by positivity)

/-- **Exterior schlicht biholomorphism packaging.** Any function $g \in \Sigma$ satisfying
`Complex.HasExteriorSchlichtExpansion g b₀ b` induces a conformal `OpenPartialHomeomorph` on
the exterior disk $\{z \in \mathbb{C} : 1 < |z|\}$ with holomorphic conformal inverse. -/
def exteriorSchlichtBiholomorph {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) : OpenPartialHomeomorph ℂ ℂ :=
  let h := Complex.hasExteriorSchlichtExpansion_iff.mp hg
  h.1.toOpenPartialHomeomorph (isOpen_lt continuous_const continuous_norm) h.2.1

@[simp]
theorem exteriorSchlichtBiholomorph_source {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) :
    (exteriorSchlichtBiholomorph hg).source = {z : ℂ | 1 < ‖z‖} := by
  simp [exteriorSchlichtBiholomorph]

@[simp]
theorem exteriorSchlichtBiholomorph_target {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) :
    (exteriorSchlichtBiholomorph hg).target = g '' {z : ℂ | 1 < ‖z‖} := by
  simp [exteriorSchlichtBiholomorph]

@[simp]
theorem exteriorSchlichtBiholomorph_apply {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) (z : ℂ) :
    exteriorSchlichtBiholomorph hg z = g z := by
  simp [exteriorSchlichtBiholomorph]

theorem exteriorSchlichtBiholomorph_differentiableOn_symm {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) :
    DifferentiableOn ℂ (exteriorSchlichtBiholomorph hg).symm (g '' {z : ℂ | 1 < ‖z‖}) := by
  let h := Complex.hasExteriorSchlichtExpansion_iff.mp hg
  exact h.1.differentiableOn_toOpenPartialHomeomorph_symm
    (isOpen_lt continuous_const continuous_norm) h.2.1

theorem exteriorSchlichtBiholomorph_conformalAt {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : Complex.HasExteriorSchlichtExpansion g b₀ b) {z : ℂ} (hz : 1 < ‖z‖) :
    ConformalAt (exteriorSchlichtBiholomorph hg) z := by
  let h := Complex.hasExteriorSchlichtExpansion_iff.mp hg
  exact h.1.conformalAt_toOpenPartialHomeomorph (isOpen_lt continuous_const continuous_norm)
    h.2.1 hz

/-- **Gronwall equality rigidity and Joukowski biholomorphism witness.** For $g \in \Sigma$,
$|b_1| = 1$ forces $g(\zeta) = \zeta + b_0 + b_1 \zeta^{-1}$ on $\{|\zeta| > 1\}$; conversely,
for every unit $u \in \mathbb{C}$ ($|u| = 1$), the Joukowski map
$\zeta \mapsto \zeta + b_0 + u \zeta^{-1}$ lies in $\Sigma$, attains exact Gronwall area
equality $\sum (n + 1) |b_{n+1}|^2 = 1$, and defines a conformal biholomorphism on
$\{|\zeta| > 1\}$. -/
theorem gronwall_equality_joukowski_biholomorph (b₀ : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    let J : ℂ → ℂ := fun ζ ↦ ζ + b₀ + u * ζ⁻¹
    let b : ℕ → ℂ := fun n ↦ if n = 1 then u else 0
    Complex.HasExteriorSchlichtExpansion J b₀ b ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) = 1 ∧
      (∀ z : ℂ, 1 < ‖z‖ → ConformalAt J z) ∧
      (∀ {g : ℂ → ℂ} {c : ℕ → ℂ}, Complex.HasExteriorSchlichtExpansion g b₀ c → ‖c 1‖ = 1 →
        ∀ ζ : ℂ, 1 < ‖ζ‖ → g ζ = ζ + b₀ + c 1 * ζ⁻¹) := by
  intro J b
  have hJ : Complex.HasExteriorSchlichtExpansion J b₀ b :=
    Complex.hasExteriorSchlichtExpansion_joukowski b₀ hu
  have hJ' := Complex.hasExteriorSchlichtExpansion_iff.mp hJ
  refine ⟨hJ, Complex.tsum_mul_norm_sq_joukowski hu,
    fun z hz ↦ hJ'.1.conformalAt_of_isOpen_of_injOn (isOpen_lt continuous_const continuous_norm)
      hJ'.2.1 hz,
    fun hg hc1 ζ hζ ↦ Complex.eq_joukowski_of_hasExteriorSchlichtExpansion_of_norm_eq_one
      hg hc1 ζ hζ⟩

/-! ### Section 3: Bieberbach's $|a_2| \le 2$ Bound and Taylor/Alexander Bridges -/

/-- **Bieberbach's second-coefficient theorem (Taylor-coefficient form).** Every normalized
univalent function $f \in \mathcal{S}$ on the open unit disk satisfies
$|a_2| = |f''(0)/2| \le 2$. -/
theorem bieberbach_secondCoeff_le_two {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := by
  simpa [Complex.taylorCoeffZero_def, Nat.factorial] using
    Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf

/-- **Bieberbach equality characterization.** A schlicht function $f \in \mathcal{S}$ satisfies
$|a_2| = 2$ if and only if $f$ coincides on $B(0, 1)$ with a rotated Koebe function
$k_\theta(z) = z / (1 - e^{i\theta} z)^2$. -/
theorem bieberbach_secondCoeff_eq_two_iff_rotatedKoebe {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 2‖ = 2 ↔
      ∃ θ : ℝ, Set.EqOn f (Complex.rotatedKoebeFun θ) (Metric.ball 0 1) := by
  simpa [Complex.taylorCoeffZero_def, Nat.factorial] using
    Complex.norm_iteratedDeriv_two_zero_div_two_eq_two_iff hf

/-- **Power-series form of Bieberbach's $|a_2| \le 2$ bound.** If
$f(z) = \sum_{n=0}^{\infty} a_n z^n$ is injective on $B(0, 1)$ with $a_0 = 0$ and $a_1 = 1$,
then $f \in \mathcal{S}$ and $|a_2| \le 2$. -/
theorem bieberbach_secondCoeff_le_two_of_powerSeries {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    (hinj : Set.InjOn f (Metric.ball 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 1) :
    Complex.IsSchlicht f ∧ ‖a 2‖ ≤ 2 := by
  have hf := differentiableOn_ball_of_hasSum_ball hsum
  have hf0 : f 0 = 0 := by
    have h0 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 0
    simpa [Complex.taylorCoeffZero_zero, ha0] using h0
  have hd0 : deriv f 0 = 1 := by
    have h1 := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 1
    simpa [Complex.taylorCoeffZero_one, ha1] using h1
  have hsch : Complex.IsSchlicht f := Complex.isSchlicht_iff.mpr ⟨hf, hinj, hf0, hd0⟩
  have ha2 : Complex.taylorCoeffZero f 2 = a 2 :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  exact ⟨hsch, ha2 ▸ bieberbach_secondCoeff_le_two hsch⟩

/-- **Alexander univalence and Bieberbach coefficient bridge.** Any normalized power series
$f(z) = z + \sum_{n=2}^{\infty} a_n z^n$ satisfying Alexander's summability condition
$\sum_{q=0}^{\infty} |(q+1)a_{q+1} - (q+2)a_{q+2}| \le 1$ lies in class $\mathcal{S}$ and
satisfies both the sharp Alexander bound $|a_2| \le 1$ and Bieberbach's bound $|a_2| \le 2$. -/
theorem bieberbach_secondCoeff_le_one_of_alexander {a : ℕ → ℂ} {f : ℂ → ℂ}
    (ha1 : a 1 = 1)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun q : ℕ ↦ a (q + 1) * z ^ (q + 1)) (f z))
    (halex : Summable fun q : ℕ ↦
      ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖)
    (hsum_le : (∑' q : ℕ, ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖) ≤ 1) :
    Complex.IsSchlicht f ∧ ‖a 2‖ ≤ 1 ∧ ‖a 2‖ ≤ 2 := by
  have ha1_ne : a 1 ≠ 0 := by simp [ha1]
  have hsum_le' : (∑' q : ℕ,
      ‖((q + 1 : ℂ)) * a (q + 1) - ((q + 2 : ℂ)) * a (q + 2)‖) ≤ ‖a 1‖ := by
    simpa [ha1] using hsum_le
  have hinj := Complex.alexander_injectiveOn_ball ha1_ne hsum halex hsum_le'
  have hsum0 := hasSum_zero_based_of_succ hsum
  have hsch_bieb := bieberbach_secondCoeff_le_two_of_powerSeries hsum0 hinj (by simp)
    (by simp [ha1])
  have hq0 := le_trans (halex.le_tsum 0 (fun _ _ ↦ norm_nonneg _)) hsum_le
  have hq0' : ‖(1 : ℂ) - 2 * a 2‖ ≤ 1 := by
    simpa [ha1] using hq0
  have htri : ‖(2 : ℂ) * a 2‖ ≤ ‖(1 : ℂ) - 2 * a 2‖ + ‖(1 : ℂ)‖ := by
    calc ‖(2 : ℂ) * a 2‖ = ‖(1 : ℂ) - ((1 : ℂ) - 2 * a 2)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - 2 * a 2‖ := norm_sub_le _ _
      _ = ‖(1 : ℂ) - 2 * a 2‖ + ‖(1 : ℂ)‖ := add_comm _ _
  have h2 : 2 * ‖a 2‖ ≤ 2 := by
    have hn2 : ‖(2 : ℂ) * a 2‖ = 2 * ‖a 2‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [hn2, norm_one] at htri
    linarith
  have ha2_le_one : ‖a 2‖ ≤ 1 := by linarith
  exact ⟨hsch_bieb.1, ha2_le_one, by linarith⟩

/-- **Pick's bounded Bieberbach refinement.** If $f \in \mathcal{S}$ satisfies $|f(z)| \le M$ on
$B(0, 1)$, then $1 \le M$ and $|a_2| \le 2(1 - M^{-1})$. -/
theorem bieberbach_bounded_secondCoeff_bound {f : ℂ → ℂ} {M : ℝ}
    (hf : Complex.IsSchlicht f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    1 ≤ M ∧ ‖Complex.taylorCoeffZero f 2‖ ≤ 2 * (1 - M⁻¹) := by
  refine ⟨Complex.one_le_of_isSchlicht_of_norm_le hf hb, ?_⟩
  simpa [Complex.taylorCoeffZero_def, Nat.factorial] using
    Complex.norm_iteratedDeriv_two_zero_div_two_le_two_mul_one_sub_inv hf hb

/-- **First logarithmic-coefficient bridge.** For every $f \in \mathcal{S}$, both the first
logarithmic coefficient $\gamma_1(f) = a_2 / 2$ and the first inverse logarithmic coefficient
$\Gamma_1(f) = -a_2 / 2$ have modulus at most $1$. -/
theorem bieberbach_firstLogCoeff_le_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.logCoeff f 1‖ ≤ 1 ∧ ‖Complex.invLogCoeff f 1‖ ≤ 1 := by
  have hna : Complex.IsNormalizedAnalytic f :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp
      (Complex.isNormalizedHolomorphicOn_iff.mpr
        ⟨hf.differentiableOn, hf.map_zero, hf.deriv_zero⟩)
  have hbieb := Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf
  rw [hna.logCoeff_one, hna.invLogCoeff_one]
  constructor
  · rw [norm_div, Complex.norm_ofNat]
    linarith
  · rw [norm_div, norm_neg, Complex.norm_ofNat]
    linarith

/-! ### Section 4: Alexander Transform and Convex–Starlike Biholomorphism Duality -/

/-- **Alexander integral transform** $A[g](z) = \int_0^z \frac{g(\zeta)}{\zeta}\,d\zeta$,
realized canonically on $B(0, 1)$ as the Hadamard product $(-\log(1 - \cdot)) \odot g$. -/
def alexanderTransform (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.hadamardProd (fun w : ℂ ↦ -Complex.log (1 - w)) g z

theorem alexanderTransform_def (g : ℂ → ℂ) :
    alexanderTransform g = Complex.hadamardProd (fun w : ℂ ↦ -Complex.log (1 - w)) g := by
  rfl

@[simp, grind =]
theorem alexanderTransform_apply (g : ℂ → ℂ) (z : ℂ) :
    alexanderTransform g z = Complex.hadamardProd (fun w : ℂ ↦ -Complex.log (1 - w)) g z := by
  rfl

private lemma differentiableOn_neg_log_one_sub_ball :
    DifferentiableOn ℂ (fun w : ℂ ↦ -Complex.log (1 - w)) (Metric.ball 0 1) := by
  intro z hz
  exact (Complex.hasDerivAt_neg_log_one_sub
    (Complex.one_sub_mem_slitPlane_of_mem_ball hz)).differentiableAt.differentiableWithinAt

private lemma hasSum_neg_log_one_sub_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else (n : ℂ)⁻¹) * z ^ n)
      (-Complex.log (1 - z)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
  have h0 := (Complex.hasSum_negLogOneSubDivZ hz).mul_left z
  rw [Complex.mul_negLogOneSubDivZ] at h0
  refine h0.congr_fun fun n ↦ ?_
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [hne, ↓reduceIte, Nat.cast_add, Nat.cast_one, pow_succ, div_eq_mul_inv]
  ring

private lemma taylorCoeffZero_neg_log_one_sub_zero :
    Complex.taylorCoeffZero (fun w : ℂ ↦ -Complex.log (1 - w)) 0 = 0 := by
  simp [Complex.taylorCoeffZero_zero]

private lemma taylorCoeffZero_neg_log_one_sub_succ (n : ℕ) :
    Complex.taylorCoeffZero (fun w : ℂ ↦ -Complex.log (1 - w)) (n + 1) =
      ((n + 1 : ℕ) : ℂ)⁻¹ := by
  have h := Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦
    hasSum_neg_log_one_sub_ball hz) (n + 1)
  simpa using h

/-- The Alexander transform of any holomorphic function on $B(0, 1)$ is holomorphic on $B(0, 1)$. -/
theorem differentiableOn_alexanderTransform {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (alexanderTransform g) (Metric.ball 0 1) :=
  Complex.differentiableOn_hadamardProd differentiableOn_neg_log_one_sub_ball hg

/-- Zero-th Taylor coefficient of `alexanderTransform g` vanishes. -/
theorem taylorCoeffZero_alexanderTransform_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    Complex.taylorCoeffZero (alexanderTransform g) 0 = 0 := by
  rw [alexanderTransform_def,
    Complex.taylorCoeffZero_hadamardProd differentiableOn_neg_log_one_sub_ball hg,
    taylorCoeffZero_neg_log_one_sub_zero, zero_mul]

/-- Value of `alexanderTransform g` at the origin is `0`. -/
theorem alexanderTransform_zero {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    alexanderTransform g 0 = 0 := by
  simpa [Complex.taylorCoeffZero_zero] using taylorCoeffZero_alexanderTransform_zero hg

/-- Taylor coefficients of `alexanderTransform g`: $c_{n+1}(A[g]) = c_{n+1}(g) / (n + 1)$. -/
theorem taylorCoeffZero_alexanderTransform_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (alexanderTransform g) (n + 1) =
      ((n + 1 : ℕ) : ℂ)⁻¹ * Complex.taylorCoeffZero g (n + 1) := by
  rw [alexanderTransform_def,
    Complex.taylorCoeffZero_hadamardProd differentiableOn_neg_log_one_sub_ball hg,
    taylorCoeffZero_neg_log_one_sub_succ]

private lemma ascPochhammer_eval_two_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) / (n.factorial : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hmul : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) :=
      (div_eq_iff hk).mp ih
    rw [hmul]
    push_cast
    field_simp [hk, hk1]
    ring

/-- **Fundamental identity of the Alexander transform.** For any holomorphic function $g$ on
$B(0, 1)$ with $g(0) = 0$, the Alexander transform $h = A[g]$ satisfies
$z h'(z) = g(z)$ for every $z \in B(0, 1)$. -/
theorem mul_deriv_alexanderTransform_eqOn {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) :
    Set.EqOn (fun z : ℂ ↦ z * deriv (alexanderTransform g) z) g (Metric.ball 0 1) := by
  intro z hz
  have hA : DifferentiableOn ℂ (alexanderTransform g) (Metric.ball 0 1) :=
    differentiableOn_alexanderTransform hg
  have hrusch := Complex.ruscheweyhOp_two_eqOn hA hz
  rw [← hrusch]
  have hsum_L := Complex.hasSum_taylorCoeffZero_mul_pow
    (Complex.differentiableOn_ruscheweyhOp 2 hA) hz
  have hsum_R := Complex.hasSum_taylorCoeffZero_mul_pow hg hz
  refine hsum_L.unique (hsum_R.congr_fun fun n ↦ ?_)
  cases n with
  | zero =>
    rw [Complex.taylorCoeffZero_ruscheweyhOp_zero 2 hA, Complex.taylorCoeffZero_zero, hg0]
  | succ m =>
    rw [Complex.taylorCoeffZero_ruscheweyhOp_succ 2 hA m,
      taylorCoeffZero_alexanderTransform_succ hg m,
      ascPochhammer_eval_two_div_factorial m]
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast
    field_simp [hm]

/-- **Left inverse property of the Alexander transform.** For any holomorphic function $f$ on
$B(0, 1)$ with $f(0) = 0$, $A[z \mapsto z f'(z)]$ agrees with $f$ on $B(0, 1)$. -/
theorem alexanderTransform_mul_deriv_eqOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    Set.EqOn (alexanderTransform (fun z : ℂ ↦ z * deriv f z)) f (Metric.ball 0 1) := by
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ z * deriv f z) (Metric.ball 0 1) :=
    differentiableOn_id.mul (hf.deriv Metric.isOpen_ball)
  intro z hz
  have hsum_L := Complex.hasSum_taylorCoeffZero_mul_pow
    (differentiableOn_alexanderTransform hg) hz
  have hsum_R := Complex.hasSum_taylorCoeffZero_mul_pow hf hz
  have hcoeff : ∀ n : ℕ,
      Complex.taylorCoeffZero (alexanderTransform (fun w : ℂ ↦ w * deriv f w)) n =
        Complex.taylorCoeffZero f n := by
    intro n
    cases n with
    | zero =>
      rw [taylorCoeffZero_alexanderTransform_zero hg, Complex.taylorCoeffZero_zero, hf0]
    | succ m =>
      rw [taylorCoeffZero_alexanderTransform_succ hg m]
      have hrusch_eq : Set.EqOn (Complex.ruscheweyhOp 2 f) (fun w : ℂ ↦ w * deriv f w)
          (Metric.ball 0 1) := Complex.ruscheweyhOp_two_eqOn hf
      have hcoeff_g : Complex.taylorCoeffZero (fun w : ℂ ↦ w * deriv f w) (m + 1) =
          Complex.taylorCoeffZero (Complex.ruscheweyhOp 2 f) (m + 1) := by
        have hev : (fun w : ℂ ↦ w * deriv f w) =ᶠ[𝓝 (0 : ℂ)] Complex.ruscheweyhOp 2 f :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
            fun w hw ↦ (hrusch_eq hw).symm
        simp only [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq]
      rw [hcoeff_g, Complex.taylorCoeffZero_ruscheweyhOp_succ 2 hf m,
        ascPochhammer_eval_two_div_factorial m]
      have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      push_cast
      field_simp [hm]
  exact hsum_L.unique (hsum_R.congr_fun fun n ↦ by rw [hcoeff n])

/-- **Alexander equivalence of order $\mu$.** A function $f$ is convex of order $\mu$ on $B(0, 1)$
if and only if $f$ is normalized holomorphic on $B(0, 1)$ and $z \mapsto z f'(z)$ is starlike of
order $\mu$. -/
theorem alexander_convex_starlike_iff {μ : ℝ} {f : ℂ → ℂ} :
    Complex.IsConvexOfOrder μ f ↔
      Complex.IsNormalizedAnalytic f ∧ Complex.IsStarlikeOfOrder μ (fun z ↦ z * deriv f z) :=
  Complex.isConvexOfOrder_iff_isStarlikeOfOrder

/-- **Reverse Alexander theorem of order $\mu$.** If $g$ is starlike of order $\mu$ on $B(0, 1)$,
then its Alexander transform $A[g]$ is convex of order $\mu$ on $B(0, 1)$ and satisfies
$z (A[g])'(z) = g(z)$ on $B(0, 1)$. -/
theorem alexanderTransform_isConvexOfOrder {μ : ℝ} {g : ℂ → ℂ}
    (hg : Complex.IsStarlikeOfOrder μ g) :
    Complex.IsConvexOfOrder μ (alexanderTransform g) ∧
      Set.EqOn (fun z : ℂ ↦ z * deriv (alexanderTransform g) z) g (Metric.ball 0 1) := by
  have hg_norm : Complex.IsNormalizedHolomorphicOn (Metric.ball 0 1) g :=
    (Complex.isStarlikeOfOrder_iff.mp hg).1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (Complex.isNormalizedHolomorphicOn_iff.mp hg_norm).1
  have hg0 : g 0 = 0 := (Complex.isNormalizedHolomorphicOn_iff.mp hg_norm).2.1
  have hgd0 : deriv g 0 = 1 := (Complex.isNormalizedHolomorphicOn_iff.mp hg_norm).2.2
  have heq : Set.EqOn (fun z : ℂ ↦ z * deriv (alexanderTransform g) z) g (Metric.ball 0 1) :=
    mul_deriv_alexanderTransform_eqOn hg_diff hg0
  have hA_diff : DifferentiableOn ℂ (alexanderTransform g) (Metric.ball 0 1) :=
    differentiableOn_alexanderTransform hg_diff
  have hA0 : alexanderTransform g 0 = 0 := alexanderTransform_zero hg_diff
  have hAd0 : deriv (alexanderTransform g) 0 = 1 := by
    have h1 := taylorCoeffZero_alexanderTransform_succ hg_diff 0
    simpa [Complex.taylorCoeffZero_one, hgd0] using h1
  have hA_na : Complex.IsNormalizedAnalytic (alexanderTransform g) :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp
      (Complex.isNormalizedHolomorphicOn_iff.mpr ⟨hA_diff, hA0, hAd0⟩)
  have hstar : Complex.IsStarlikeOfOrder μ (fun z : ℂ ↦ z * deriv (alexanderTransform g) z) :=
    hg.congr heq.symm
  exact ⟨alexander_convex_starlike_iff.mpr ⟨hA_na, hstar⟩, heq⟩

/-- **Alexander's convex–starlike conformal biholomorphism bridge.**
For any convex analytic function $f$ on the open unit disk $B(0, 1)$, its Alexander dual
$g(z) = z f'(z)$ is starlike of order $0$, both $f$ and $g$ are schlicht ($f, g \in \mathcal{S}$),
the image $f(B(0, 1))$ is convex, both $f(B(0, 1))$ and $g(B(0, 1))$ are open and simply
connected, both $f$ and $g$ are conformal at every point of $B(0, 1)$, and $A[g] = f$ on
$B(0, 1)$. (See `alexanderTransform_biholomorph_of_starlike` for the converse direction from
starlike functions of order $0$.) -/
theorem alexander_convex_starlike_biholomorph {f : ℂ → ℂ} (hf : Complex.IsConvexAnalytic f) :
    let g : ℂ → ℂ := fun z ↦ z * deriv f z
    Complex.IsStarlikeOfOrder 0 g ∧
      Complex.IsSchlicht f ∧
      Complex.IsSchlicht g ∧
      Convex ℝ (f '' Metric.ball 0 1) ∧
      IsOpen (f '' Metric.ball 0 1) ∧
      IsSimplyConnected (f '' Metric.ball 0 1) ∧
      IsOpen (g '' Metric.ball 0 1) ∧
      IsSimplyConnected (g '' Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ConformalAt f z ∧ ConformalAt g z) ∧
      Set.EqOn (alexanderTransform g) f (Metric.ball 0 1) := by
  intro g
  have hstar : Complex.IsStarlikeOfOrder 0 g :=
    (Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hf).2
  have hf_sch : Complex.IsSchlicht f := hf.isSchlicht
  have hg_sch : Complex.IsSchlicht g := hstar.isSchlicht le_rfl
  refine ⟨hstar, hf_sch, hg_sch, hf.convex_image_ball,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      hf_sch.differentiableOn hf_sch.injOn,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      isSimplyConnected_unitBall hf_sch.differentiableOn hf_sch.injOn,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      hg_sch.differentiableOn hg_sch.injOn,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      isSimplyConnected_unitBall hg_sch.differentiableOn hg_sch.injOn,
    fun z hz ↦ ⟨hf_sch.differentiableOn.conformalAt_of_isOpen_of_injOn Metric.isOpen_ball
        hf_sch.injOn hz,
      hg_sch.differentiableOn.conformalAt_of_isOpen_of_injOn Metric.isOpen_ball
        hg_sch.injOn hz⟩,
    alexanderTransform_mul_deriv_eqOn hf_sch.differentiableOn hf_sch.map_zero⟩

/-- **Reverse Alexander biholomorphism corollary.** Any starlike function $g$ of order $0$
on $B(0, 1)$ is the Alexander dual of the convex analytic biholomorphism $A[g]$, which maps
$B(0, 1)$ conformally onto an open convex simply connected domain. -/
theorem alexanderTransform_biholomorph_of_starlike {g : ℂ → ℂ}
    (hg : Complex.IsStarlikeOfOrder 0 g) :
    Complex.IsConvexAnalytic (alexanderTransform g) ∧
      Complex.IsSchlicht (alexanderTransform g) ∧
      Convex ℝ (alexanderTransform g '' Metric.ball 0 1) ∧
      Set.EqOn (fun z : ℂ ↦ z * deriv (alexanderTransform g) z) g (Metric.ball 0 1) := by
  obtain ⟨hconv0, heq⟩ := alexanderTransform_isConvexOfOrder hg
  have hconv : Complex.IsConvexAnalytic (alexanderTransform g) :=
    Complex.isConvexOfOrder_zero_iff_isConvexAnalytic.mp hconv0
  exact ⟨hconv, hconv.isSchlicht, hconv.convex_image_ball, heq⟩

/-- **Close-to-convex $-\log(1 - z)$ biholomorphism bridge.** Combining
`Complex.injectiveOn_ball_of_re_one_sub_mul_deriv_pos` with
`TauCeti.Analysis.Complex.Conformal.{Biholomorph,Area}`: if $f$ is holomorphic on $B(0, 1)$ with
$\mathrm{Re}((1 - z) f'(z)) > 0$ on $B(0, 1)$, then $f$ is a conformal biholomorphism onto an
open simply connected domain whose subdisk areas equal the Dirichlet energies. -/
theorem re_one_sub_mul_deriv_pos_biholomorph {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 - z) * deriv f z).re) :
    Set.InjOn f (Metric.ball 0 1) ∧
      IsOpen (f '' Metric.ball 0 1) ∧
      IsSimplyConnected (f '' Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ConformalAt f z) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        Complex.diskDirichletArea f r = (volume (f '' Metric.ball (0 : ℂ) r)).toReal) := by
  have hinj := Complex.injectiveOn_ball_of_re_one_sub_mul_deriv_pos hf hre
  refine ⟨hinj,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hf hinj,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      isSimplyConnected_unitBall hf hinj,
    fun z hz ↦ hf.conformalAt_of_isOpen_of_injOn Metric.isOpen_ball hinj hz,
    fun r hr ↦ Complex.diskDirichletArea_eq_volume_image_of_mem_Icc hf ⟨hr.1, hr.2.le⟩
      (hinj.mono (Metric.ball_subset_ball hr.2.le))⟩

/-! ### Non-degenerate canonical witnesses and sharpness -/

private lemma hasDerivAt_div_one_sub {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w / (1 - w)) ((1 - z) ^ 2)⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z :=
    (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hq := (hasDerivAt_id' z).div h1 hz
  have hval : (1 * (1 - z) - z * -1) / (1 - z) ^ 2 = ((1 - z) ^ 2)⁻¹ := by
    field_simp [hz]
    ring
  rwa [hval] at hq

/-- **Canonical Alexander–Koebe witness.** The convex Möbius map $f(z) = z / (1 - z)$ is convex
analytic on $B(0, 1)$, its Alexander dual $z f'(z) = z / (1 - z)^2$ is the extremal Koebe
function `Complex.koebeFun` (which attains Bieberbach equality $|a_2| = 2$), and
`alexanderTransform Complex.koebeFun` recovers $z / (1 - z)$ on $B(0, 1)$. -/
theorem alexander_koebe_duality_witness :
    let f : ℂ → ℂ := fun z ↦ z / (1 - z)
    Complex.IsConvexAnalytic f ∧
      Set.EqOn (fun z ↦ z * deriv f z) Complex.koebeFun (Metric.ball 0 1) ∧
      Set.EqOn (alexanderTransform Complex.koebeFun) f (Metric.ball 0 1) ∧
      ‖Complex.taylorCoeffZero Complex.koebeFun 2‖ = 2 := by
  intro f
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - z ≠ 0 := fun z hz ↦ by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl _ hz
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun z hz ↦ (hasDerivAt_div_one_sub (hne z hz)).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hfd0 : deriv f 0 = 1 := by
    simpa [f] using (hasDerivAt_div_one_sub (hne 0 (Metric.mem_ball_self zero_lt_one))).deriv
  have hna : Complex.IsNormalizedAnalytic f :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp
      (Complex.isNormalizedHolomorphicOn_iff.mpr ⟨hf_diff, hf0, hfd0⟩)
  have hdual : Set.EqOn (fun z : ℂ ↦ z * deriv f z) Complex.koebeFun (Metric.ball 0 1) := by
    intro z hz
    dsimp only [f]
    rw [(hasDerivAt_div_one_sub (hne z hz)).deriv, Complex.koebeFun_apply, div_eq_mul_inv]
  have hstar : Complex.IsStarlikeOfOrder 0 (fun z : ℂ ↦ z * deriv f z) :=
    Complex.isStarlikeOfOrder_zero_koebeFun.congr hdual.symm
  have hconv : Complex.IsConvexAnalytic f :=
    Complex.isConvexAnalytic_iff_isStarlikeOfOrder_zero.mpr ⟨hna, hstar⟩
  have hinv : Set.EqOn (alexanderTransform Complex.koebeFun) f (Metric.ball 0 1) := by
    have h1 := alexanderTransform_mul_deriv_eqOn hf_diff hf0
    intro z hz
    have hcoeff_eq : ∀ n : ℕ,
        Complex.taylorCoeffZero Complex.koebeFun n =
          Complex.taylorCoeffZero (fun w : ℂ ↦ w * deriv f w) n := by
      intro n
      have hev : Complex.koebeFun =ᶠ[𝓝 (0 : ℂ)] (fun w : ℂ ↦ w * deriv f w) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
          fun w hw ↦ (hdual hw).symm
      simp only [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq]
    have hA_eq : alexanderTransform Complex.koebeFun z =
        alexanderTransform (fun w : ℂ ↦ w * deriv f w) z := by
      simp only [alexanderTransform_apply, Complex.hadamardProd_apply]
      exact tsum_congr fun n ↦ by rw [hcoeff_eq n]
    rw [hA_eq, h1 hz]
  have hkoebe_a2 : ‖Complex.taylorCoeffZero Complex.koebeFun 2‖ = 2 := by
    have hrot := Complex.iteratedDeriv_two_rotatedKoebeFun_zero 0
    have hkeq : Complex.rotatedKoebeFun 0 = Complex.koebeFun :=
      funext Complex.rotatedKoebeFun_zero
    rw [hkeq] at hrot
    have h2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
    rw [Complex.taylorCoeffZero_def, h2, hrot]
    simp
  exact ⟨hconv, hdual, hinv, hkoebe_a2⟩

end ComplexAnalysis.ConformalUnivalentInterop
