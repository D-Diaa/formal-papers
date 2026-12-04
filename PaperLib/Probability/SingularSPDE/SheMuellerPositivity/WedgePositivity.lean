/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.TimeShift

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardNarrowWedge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierGeometry
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.NarrowWedgeApprox
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.SmallTimeBarrier
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Narrow-Wedge (`δ₀`) Strict Positivity Cascade for the Whole-Line Mild SHE

Under standard Lean axioms, stochastic-analytic reduction proving Mueller's strict positivity for
narrow-wedge
($\delta_0$) mild Itô–Walsh solutions `Z_nw` of the 1D whole-line multiplicative stochastic heat
equation $\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$ on $(0, T] \times \mathbb{R}$ from small-time Gaussian bump barriers,
Markov restarts, lower-barrier comparison, and whole-line strict positivity:

1. **Uniform slice $L^4$ sub-exponential bound `exists_narrowWedge_slice_L4_subexp_bound`**:
   transfers the $L^4$ Gaussian moment envelope from `exists_narrowWedge_lp_moments` at any fixed
   time $t_1 \in (0, T]$ to a uniform spatial $L^4$ bound
   $\mathbb{E}[\mathcal{Z}(t_1, x)^4] \le C_4 e^{a_4 |x|}$ (with $a_4 = 0$).
2. **Single-time Markov restart lower barrier `narrowWedge_mildShe_pos_after_time_of_bump`**:
   restarts `Z_nw` at $t_1 \in (0, T)$ via `IsNarrowWedgeMildSheSolution.markov_restart`, bounds
   the nonnegative profile $\mathcal{Z}(t_1, \cdot)$ below on an $\mathcal{F}_{t_1}$-measurable
   bump event $E$ by the deterministic trapezoid bump $u_1 = c_1\,\psi_{0, r_1, r_1/2}$, and
   combines shifted lower-barrier comparison with shifted whole-line strict positivity to deduce
   $\mathcal{Z}(t, x) > 0$ on $(t_1, T] \times \mathbb{R}$ almost surely on $E$.
3. **Dyadic Borel–Cantelli cascade `narrowWedge_mildShe_strict_positivity_of_barriers`**:
   applies `exists_narrowWedge_small_time_bump_event` along the geometric sequence
   $t_k = T / 2^{k + 1} \downarrow 0$, uses the summability $\sum_{k=0}^\infty \mu(E_k^c) < \infty$
   and the first Borel–Cantelli lemma (`ae_eventually_notMem`) to ensure $\omega \in E_k$ for all
   sufficiently large $k$ almost surely, and deduces
   $\forall^{\mathrm{a.e.}}\,\omega,\, \mathrm{IsStrictPositivePath}(\mathcal{Z}(\omega))$.
4. **Under standard Lean axioms, non-vacuity and sharpness witnesses**:
   `exists_narrowWedge_strict_positivity_zero_coupling_nontrivial` discharges all three barrier
   hypotheses unconditionally under standard Lean axioms at $\lambda = 0$ on the canonical
   `[Nontrivial]`
   space-time white-noise probability space, while `not_strictPositivePath_zero_mildShe`
   witnesses failure of strict positivity when the narrow-wedge initial condition is dropped to
   $z_0 \equiv 0$.

## Main declarations

* `ProbabilityTheory.SheCore.exists_narrowWedge_slice_L4_subexp_bound`
* `ProbabilityTheory.SheCore.narrowWedge_mildShe_pos_after_time_of_bump`
* `ProbabilityTheory.SheCore.narrowWedge_mildShe_strict_positivity_of_barriers`
* `ProbabilityTheory.SheCore.exists_narrowWedge_strict_positivity_zero_coupling_nontrivial`
* `ProbabilityTheory.SheCore.not_strictPositivePath_zero_mildShe`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory.SheCore

/-! ### Private Continuity, Bump-Domination, and Zero-Coupling Helpers -/

section PrivateHelpers

private lemma hasSubexpGrowth_smul_trapezoidBump {c : ℝ} (hc : 0 ≤ c) (x₀ a η : ℝ) :
    HasSubexpGrowth (c • trapezoidBump x₀ a η) := by
  refine ⟨c, hc, 0, le_rfl, fun x ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, zero_mul, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right hc (abs_trapezoidBump_le_one x₀ a η x)

private lemma smul_trapezoidBump_le_of_nonneg_of_Icc {c r : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hnn : ∀ x : ℝ, 0 ≤ f x) (hIcc : ∀ x ∈ Icc (-r) r, c ≤ f x) (x : ℝ) :
    (c • trapezoidBump 0 r (r / 2)) x ≤ f x := by
  rw [ContinuousMap.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ Icc (-r) r
  · exact (mul_le_of_le_one_right hc (trapezoidBump_le_one 0 r (r / 2) x)).trans (hIcc x hx)
  · have hge : r ≤ |x - 0| := by
      rw [sub_zero]
      exact (not_le.mp (by rwa [mem_Icc, ← abs_le] at hx)).le
    rw [trapezoidBump_eq_zero_of_abs_ge hge, mul_zero]
    exact hnn x

private lemma ae_forall_nonneg_of_pointwise_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → C(ℝ, ℝ)} (hpt : ∀ x : ℝ, ∀ᵐ ω ∂μ, 0 ≤ Y ω x) :
    ∀ᵐ ω ∂μ, ∀ x : ℝ, 0 ≤ Y ω x := by
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  have : Countable Q := hQ_count.to_subtype
  filter_upwards [ae_all_iff.mpr fun q : Q ↦ hpt q.1] with ω hω x
  let S : Set ℝ := {y | 0 ≤ Y ω y}
  have hS_closed : IsClosed S := isClosed_le continuous_const (Y ω).continuous
  have hQ_sub : Q ⊆ S := fun y hy ↦ hω ⟨y, hy⟩
  exact (hQ_dense.closure_eq ▸ hS_closed.closure_subset_iff.mpr hQ_sub) (mem_univ x)

private lemma ae_event_forall_le_Icc_of_pointwise_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {τ : ℝ} {E : Set Ω} {U Z : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hpt : ∀ (s : Icc (0 : ℝ) τ) (x : ℝ), ∀ᵐ ω ∂μ, ω ∈ E → U ω s x ≤ Z ω s x) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∀ (s : Icc (0 : ℝ) τ) (x : ℝ), U ω s x ≤ Z ω s x := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) τ × ℝ)
  have : Countable D := hD_count.to_subtype
  filter_upwards [ae_all_iff.mpr fun p : D ↦ hpt p.1.1 p.1.2] with ω hω hω_E s x
  let S : Set (Icc (0 : ℝ) τ × ℝ) := {p | U ω p.1 p.2 ≤ Z ω p.1 p.2}
  have hS_closed : IsClosed S :=
    isClosed_le (ContinuousMap.uncurry (U ω)).continuous (ContinuousMap.uncurry (Z ω)).continuous
  have hD_sub : D ⊆ S := fun p hp ↦ hω ⟨p, hp⟩ hω_E
  exact (hD_dense.closure_eq ▸ hS_closed.closure_subset_iff.mpr hD_sub) (mem_univ (s, x))

private lemma lineHeatKernel_pow_four_le {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x ^ 4 ≤ (2 * Real.pi * α * t)⁻¹ ^ 2 := by
  rw [lineHeatKernel_of_pos hα ht, mul_pow]
  have hexp : Real.exp (-(x ^ 2) / (2 * α * t)) ^ 4 ≤ 1 := by
    have h1 : Real.exp (-(x ^ 2) / (2 * α * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity))
    exact pow_le_one₀ (Real.exp_pos _).le h1
  have hpre : ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ))) ^ 4 = (2 * Real.pi * α * t)⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show -(1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  rw [hpre]
  exact mul_le_of_le_one_right (by positivity) hexp

private lemma integrable_lineHeatKernel_mul_subexp {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {u₀ : C(ℝ, ℝ)} (hu₀ : HasSubexpGrowth u₀) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * u₀ y) := by
  obtain ⟨C, _, κ, _, hbd⟩ := hu₀
  have hk_m : Measurable (fun y : ℝ ↦ lineHeatKernel α t (x - y)) := by
    simp_rw [lineHeatKernel_of_pos hα ht]; fun_prop
  refine ((integrable_lineHeatKernel_mul_exp_abs hα ht κ x).const_mul C).mono'
    (hk_m.mul u₀.continuous.measurable).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left (hbd y) (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)

private lemma ae_integrable_lineHeatKernel_mul_randomInit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {Y : Ω → C(ℝ, ℝ)} (hYm : Measurable Y) {C a : ℝ} (ha : 0 ≤ a)
    (hbd : ∀ y : ℝ, MemLp (fun ω ↦ Y ω y) 2 μ ∧ ∫ ω, (Y ω y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|))
    (x : ℝ) : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Y ω y) := by
  have hk_m : Measurable (fun y : ℝ ↦ lineHeatKernel α t (x - y)) := by
    simp_rw [lineHeatKernel_of_pos hα ht]; fun_prop
  let F : ℝ × Ω → ℝ := fun p ↦ lineHeatKernel α t (x - p.1) * Y p.2 p.1
  have hF_m : Measurable F := (hk_m.comp measurable_fst).mul
    (continuous_eval.measurable.comp ((hYm.comp measurable_snd).prodMk measurable_fst))
  refine ((integrable_prod_iff hF_m.aestronglyMeasurable).mpr
    ⟨.of_forall fun y ↦ ((hbd y).1.integrable one_le_two).const_mul (lineHeatKernel α t (x - y)),
      ((integrable_lineHeatKernel_mul_exp_abs hα ht a x).const_mul (C + 1)).mono'
        hF_m.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun y ↦ ?_)⟩).prod_left_ae
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    show ∫ ω, ‖F (y, ω)‖ ∂μ = lineHeatKernel α t (x - y) * ∫ ω, |Y ω y| ∂μ by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp [F, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)])]
  have h1 : ∫ ω, |Y ω y| ∂μ ≤ ∫ ω, ((Y ω y) ^ 2 + 1) ∂μ :=
    integral_mono ((hbd y).1.integrable one_le_two).abs
      ((hbd y).1.integrable_sq.add (integrable_const 1)) fun ω ↦ by
        nlinarith [sq_abs (Y ω y), sq_nonneg (|Y ω y| - 1)]
  rw [integral_add (hbd y).1.integrable_sq (integrable_const 1), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h1
  exact (mul_le_mul_of_nonneg_left
    (show ∫ ω, |Y ω y| ∂μ ≤ (C + 1) * Real.exp (a * |y|) by
      linarith [(hbd y).2, Real.one_le_exp (mul_nonneg ha (abs_nonneg y))])
    (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)

private lemma lineHeatPropagator_pos_of_nonneg_of_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {u₀ : C(ℝ, ℝ)} (hu₀ : HasSubexpGrowth u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x)
    {x₀ : ℝ} (hx₀ : 0 < u₀ x₀) (x : ℝ) :
    0 < lineHeatPropagator α t u₀ x := by
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuous_iff.mp u₀.continuous x₀ (u₀ x₀ / 2) (half_pos hx₀)
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  let m : ℝ := (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((|x - x₀| + δ) ^ 2) / (2 * α * t))
  have hm_pos : 0 < m := by positivity
  have hint := integrable_lineHeatKernel_mul_subexp hα ht hu₀ x
  have hconst : ∫ _ in Icc (x₀ - δ) (x₀ + δ), m * (u₀ x₀ / 2) = (2 * δ) * (m * (u₀ x₀ / 2)) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hpos_lb : 0 < (2 * δ) * (m * (u₀ x₀ / 2)) := by positivity
  refine hpos_lb.trans_le ?_
  rw [← hconst, lineHeatPropagator_def]
  refine (setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
    fun y hy ↦ ?_).trans (setIntegral_le_integral hint (.of_forall fun y ↦
      mul_nonneg (lineHeatKernel_nonneg _ _ _) (hu₀_nn y)))
  have hy_dist : dist y x₀ < δ₁ := by
    rw [Real.dist_eq]
    have habs : |y - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp only [δ] at habs
    linarith
  have hu_lb : u₀ x₀ / 2 ≤ u₀ y := by
    have hlt := hcont y hy_dist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hk_lb : m ≤ lineHeatKernel α t (x - y) := by
    rw [lineHeatKernel_of_pos hα ht]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    have hxy : |x - y| ≤ |x - x₀| + δ := by
      have htri : |x - y| ≤ |x - x₀| + |x₀ - y| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (x - x₀) (x₀ - y)
      have hy_abs : |x₀ - y| ≤ δ := by
        rw [abs_sub_comm]; exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith
    rw [← sq_abs (x - y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  exact mul_le_mul hk_lb hu_lb (by positivity) (lineHeatKernel_nonneg _ _ _)

private lemma zero_coupling_lower_barrier_comparison {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ' : Filtration ℝ mΩ} {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ' : IsLineWalshIntegralFor μ ℱ' τ W' J') {u₀ : C(ℝ, ℝ)} {Z₀ : Ω → C(ℝ, ℝ)}
    {U Z : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} {E : Set Ω}
    (hu₀ : HasSubexpGrowth u₀)
    (hU : IsWholeLineMildSheSolution μ ℱ' τ J' α 0 u₀ U)
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ' τ J' α 0 Z₀ Z)
    (hE_dom : ∀ᵐ ω ∂μ, ω ∈ E → ∀ x : ℝ, u₀ x ≤ Z₀ ω x)
    (s : Icc (0 : ℝ) τ) (x : ℝ) :
    ∀ᵐ ω ∂μ, ω ∈ E → U ω s x ≤ Z ω s x := by
  have : IsProbabilityMeasure μ := hJ'.whiteNoise.isProbabilityMeasure
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) τ := left_mem_Icc.mpr hτ.le
    have hs_eq : s = ⟨0, h0⟩ := Subtype.ext hs0.symm
    filter_upwards [hE_dom] with ω hω hω_E
    rw [hs_eq, hU.init h0 ω x, hZ.init h0 ω x]
    exact hω hω_E x
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) τ := left_mem_Icc.mpr hτ.le
    obtain ⟨C, _, a, ha, hg⟩ := hZ.growth
    have hZ₀_eq : Z₀ = fun ω ↦ Z ω ⟨0, h0⟩ :=
      funext fun ω ↦ ContinuousMap.ext fun y ↦ (hZ.init h0 ω y).symm
    have hZ₀_m : Measurable Z₀ := by
      rw [hZ₀_eq]
      exact (continuous_eval_const (⟨0, h0⟩ : Icc (0 : ℝ) τ)).measurable.comp hZ.measurable
    have hZ₀_int : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α s.1 (x - y) * Z₀ ω y) := by
      refine ae_integrable_lineHeatKernel_mul_randomInit (C := C) hα hs_pos hZ₀_m ha ?_ x
      rw [hZ₀_eq]
      exact fun y ↦ hg ⟨0, h0⟩ y
    have hu₀_int := integrable_lineHeatKernel_mul_subexp hα hs_pos hu₀ x
    have hmU := (hU.mild_eq s hs_pos x).2
    have hmZ := (hZ.mild_eq s hs_pos x).2
    rw [lineSheMildIntegrand_zero_coupling] at hmU hmZ
    filter_upwards [hmU, hmZ, hJ'.map_zero_ae_eq, hZ₀_int, hE_dom] with ω h1 h2 h0J hZi hdom hω_E
    rw [h1, h2, h0J, Pi.zero_apply, add_zero, add_zero, lineHeatPropagator_def,
      lineHeatPropagator_def]
    exact integral_mono hu₀_int hZi fun y ↦
      mul_le_mul_of_nonneg_left (hdom hω_E y) (lineHeatKernel_nonneg _ _ _)

private lemma zero_coupling_wholeLine_strict_positivity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ' : Filtration ℝ mΩ} {α τ : ℝ} (hα : 0 < α)
    {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ' : IsLineWalshIntegralFor μ ℱ' τ W' J') {u₀ : C(ℝ, ℝ)}
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hu₀ : HasSubexpGrowth u₀) (hu₀_nn : ∀ x : ℝ, 0 ≤ u₀ x) (hu₀_pos : ∃ x₀ : ℝ, 0 < u₀ x₀)
    (hU : IsWholeLineMildSheSolution μ ℱ' τ J' α 0 u₀ U) :
    ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos τ (U ω)) := by
  obtain ⟨x₀, hx₀⟩ := hu₀_pos
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) τ × ℝ)
  have : Countable D := hD_count.to_subtype
  let cal : C(Ioc (0 : ℝ) τ, C(ℝ, ℝ)) := restrictContinuousToPos τ (caloricFlowPath hα hu₀)
  have hpt : ∀ p : D, ∀ᵐ ω ∂μ, restrictContinuousToPos τ (U ω) p.1.1 p.1.2 = cal p.1.1 p.1.2 := by
    intro p
    let s : Icc (0 : ℝ) τ := ⟨p.1.1.1, ⟨p.1.1.2.1.le, p.1.1.2.2⟩⟩
    have hm := (hU.mild_eq s p.1.1.2.1 p.1.2).2
    rw [lineSheMildIntegrand_zero_coupling] at hm
    filter_upwards [hm, hJ'.map_zero_ae_eq] with ω hω h0J
    simp only [cal, restrictContinuousToPos_apply, caloricFlowPath_apply,
      caloricFlow_of_pos p.1.1.2.1]
    exact hω.trans (by rw [h0J, Pi.zero_apply, add_zero])
  filter_upwards [ae_all_iff.mpr hpt] with ω hω
  have heq : restrictContinuousToPos τ (U ω) = cal :=
    ContinuousMap.ext fun t ↦ ContinuousMap.ext fun x ↦
      congrFun (Continuous.ext_on hD_dense
        (ContinuousMap.uncurry (restrictContinuousToPos τ (U ω))).continuous
        (ContinuousMap.uncurry cal).continuous
        fun p hp ↦ hω ⟨p, hp⟩) (t, x)
  rw [heq, isStrictPositivePath_iff_forall_pos]
  intro t x
  simp only [cal, restrictContinuousToPos_apply, caloricFlowPath_apply, caloricFlow_of_pos t.2.1]
  exact lineHeatPropagator_pos_of_nonneg_of_pos hα t.2.1 hu₀ hu₀_nn hx₀ x

end PrivateHelpers

/-! ### Uniform Slice `L⁴` Bound and Single-Time Restart Positivity -/

section NarrowWedgePositivity

/-- **Uniform spatial $L^4$ sub-exponential bound at a fixed narrow-wedge time slice**: for any
diffusivity $\alpha > 0$, horizon $T > 0$, causal Walsh integral $J$, coupling
$\lambda \in \mathbb{R}$, narrow-wedge mild SHE solution `Z_nw`, and time $t_1 \in (0, T]$, the
slice $x \mapsto \mathcal{Z}(t_1, x)$ satisfies a uniform $L^4(\mu)$ bound
$\mathbb{E}[\mathcal{Z}(t_1, x)^4] \le C_4 e^{a_4 |x|}$ (with $a_4 = 0$). -/
theorem exists_narrowWedge_slice_L4_subexp_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) {lam : ℝ}
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) (t₁ : Ioc (0 : ℝ) T) :
    ∃ C₄ ≥ (0 : ℝ), ∃ a₄ ≥ (0 : ℝ), ∀ x : ℝ,
      MemLp (fun ω ↦ Z_nw ω t₁ x) 4 μ ∧
      ∫ ω, (Z_nw ω t₁ x) ^ 4 ∂μ ≤ C₄ * Real.exp (a₄ * |x|) := by
  obtain ⟨C₂, hC₂, hL4⟩ := exists_narrowWedge_lp_moments hα hT hJ hZ_nw (p := 2) (by norm_num)
  refine ⟨C₂ * (2 * Real.pi * α * t₁.1)⁻¹ ^ 2, by positivity, 0, le_rfl, fun x ↦ ?_⟩
  obtain ⟨hmem, hbd⟩ := hL4 t₁ x
  refine ⟨by convert hmem using 1; norm_num, ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  have hpow : (fun ω ↦ (Z_nw ω t₁ x) ^ 4) = fun ω ↦ |Z_nw ω t₁ x| ^ (2 * 2) := funext fun ω ↦ by
    rw [pow_mul, sq_abs]; ring
  rw [hpow]
  exact hbd.trans (mul_le_mul_of_nonneg_left (lineHeatKernel_pow_four_le hα t₁.2.1 x) hC₂)

/-- **Single-time Markov restart lower-barrier positivity**: given a narrow-wedge mild SHE
solution `Z_nw`, a restart time $t_1 \in (0, T)$, and an $\mathcal{F}_{t_1}$-measurable event $E$
on which $\mathcal{Z}(t_1, x) \ge c_1 > 0$ on $[-r_1, r_1]$ ($r_1 > 0$) almost surely, combining
pointwise almost-sure nonnegativity of $\mathcal{Z}(t_1, \cdot)$, shifted lower-barrier
comparison, and shifted whole-line strict positivity yields $\mathcal{Z}(t, x) > 0$ simultaneously
for all $(t, x) \in (t_1, T] \times \mathbb{R}$ almost surely on $E$. -/
theorem narrowWedge_mildShe_pos_after_time_of_bump
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    {t₁ : Ioc (0 : ℝ) T} (ht₁_lt : t₁.1 < T) {r₁ c₁ : ℝ} (hr₁ : 0 < r₁) (hc₁ : 0 < c₁)
    {E : Set Ω} (hE_meas : MeasurableSet[ℱ t₁.1] E)
    (hE_lb : ∀ᵐ ω ∂μ, ω ∈ E → ∀ x ∈ Icc (-r₁) r₁, c₁ ≤ Z_nw ω t₁ x)
    (hnw_nn_t₁ : ∀ x : ℝ, ∀ᵐ ω ∂μ, 0 ≤ Z_nw ω t₁ x)
    (hcmp : ∀ {u₀ : C(ℝ, ℝ)} {Z₀ : Ω → C(ℝ, ℝ)}
      {U Z : Ω → C(Icc (0 : ℝ) (T - t₁.1), C(ℝ, ℝ))},
      HasSubexpGrowth u₀ → (∀ x : ℝ, 0 ≤ u₀ x) →
      IsWholeLineMildSheSolution μ (shiftedFiltration ℱ t₁.1) (T - t₁.1)
        (shiftedWalshIntegral J t₁.1) α lam u₀ U →
      IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₁.1) (T - t₁.1)
        (shiftedWalshIntegral J t₁.1) α lam Z₀ Z →
      (∃ C₄ ≥ (0 : ℝ), ∃ a₄ ≥ (0 : ℝ), ∀ x : ℝ,
        MemLp (fun ω ↦ Z₀ ω x) 4 μ ∧ ∫ ω, (Z₀ ω x) ^ 4 ∂μ ≤ C₄ * Real.exp (a₄ * |x|)) →
      MeasurableSet[shiftedFiltration ℱ t₁.1 0] E →
      (∀ᵐ ω ∂μ, ω ∈ E → ∀ x : ℝ, u₀ x ≤ Z₀ ω x) →
      ∀ (s : Icc (0 : ℝ) (T - t₁.1)) (x : ℝ), ∀ᵐ ω ∂μ, ω ∈ E → U ω s x ≤ Z ω s x)
    (hpos : ∀ {u₀ : C(ℝ, ℝ)} {U : Ω → C(Icc (0 : ℝ) (T - t₁.1), C(ℝ, ℝ))},
      HasSubexpGrowth u₀ → (∀ x : ℝ, 0 ≤ u₀ x) → (∃ x₀ : ℝ, 0 < u₀ x₀) →
      IsWholeLineMildSheSolution μ (shiftedFiltration ℱ t₁.1) (T - t₁.1)
        (shiftedWalshIntegral J t₁.1) α lam u₀ U →
      ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos (T - t₁.1) (U ω))) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∀ (t : Ioc (0 : ℝ) T), t₁.1 < t.1 → ∀ x : ℝ, 0 < Z_nw ω t x := by
  let τ : ℝ := T - t₁.1
  have hτ_pos : 0 < τ := sub_pos.mpr ht₁_lt
  have hsum_le : t₁.1 + τ ≤ T := by dsimp only [τ]; linarith
  have hJ_sh : IsLineWalshIntegralFor μ (shiftedFiltration ℱ t₁.1) τ
      (shiftedWhiteNoise W t₁.1) (shiftedWalshIntegral J t₁.1) :=
    IsLineWalshIntegralFor.shift_restrict hJ t₁.2.1.le hsum_le
  let Z_sh : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ)) := fun ω ↦ shiftIocPath t₁.2.1 hsum_le (Z_nw ω)
  have hZ_sh : IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₁.1) τ
      (shiftedWalshIntegral J t₁.1) α lam (fun ω ↦ Z_nw ω t₁) Z_sh :=
    IsNarrowWedgeMildSheSolution.markov_restart hJ hα hZ_nw t₁.2.1 hτ_pos.le hsum_le
  let u₁ : C(ℝ, ℝ) := c₁ • trapezoidBump 0 r₁ (r₁ / 2)
  have hu₁_sub : HasSubexpGrowth u₁ := hasSubexpGrowth_smul_trapezoidBump hc₁.le 0 r₁ (r₁ / 2)
  have hu₁_nn : ∀ x : ℝ, 0 ≤ u₁ x := fun x ↦
    mul_nonneg hc₁.le (trapezoidBump_nonneg 0 r₁ (r₁ / 2) x)
  have hu₁_pos : ∃ x₀ : ℝ, 0 < u₁ x₀ := ⟨0, by
    change 0 < c₁ * trapezoidBump 0 r₁ (r₁ / 2) 0
    rw [trapezoidBump_eq_one_of_abs_le (half_pos hr₁) (by rw [sub_zero, abs_zero]; linarith),
      mul_one]
    exact hc₁⟩
  obtain ⟨U, hU, _⟩ := exists_isWholeLineMildSheSolution hτ_pos.le hJ_sh hα lam hu₁_sub
  have hE_sh : MeasurableSet[shiftedFiltration ℱ t₁.1 0] E := by
    change MeasurableSet[ℱ (t₁.1 + 0)] E
    rwa [add_zero]
  have hnn_all : ∀ᵐ ω ∂μ, ∀ x : ℝ, 0 ≤ Z_nw ω t₁ x :=
    ae_forall_nonneg_of_pointwise_ae (Y := fun ω ↦ Z_nw ω t₁) hnw_nn_t₁
  have hE_dom : ∀ᵐ ω ∂μ, ω ∈ E → ∀ x : ℝ, u₁ x ≤ Z_nw ω t₁ x := by
    filter_upwards [hE_lb, hnn_all] with ω hlb hnn hω_E x
    exact smul_trapezoidBump_le_of_nonneg_of_Icc hc₁.le hnn (hlb hω_E) x
  have hL4 := exists_narrowWedge_slice_L4_subexp_bound hα hT hJ hZ_nw t₁
  have hae_cmp : ∀ᵐ ω ∂μ, ω ∈ E → ∀ (s : Icc (0 : ℝ) τ) (x : ℝ), U ω s x ≤ Z_sh ω s x :=
    ae_event_forall_le_Icc_of_pointwise_ae
      (hcmp hu₁_sub hu₁_nn hU hZ_sh hL4 hE_sh hE_dom)
  have hae_pos : ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos τ (U ω)) :=
    hpos hu₁_sub hu₁_nn hu₁_pos hU
  filter_upwards [hae_cmp, hae_pos] with ω hω_cmp hω_pos hω_E t ht x
  have hs_pos : 0 < t.1 - t₁.1 := sub_pos.mpr ht
  have hs_le : t.1 - t₁.1 ≤ τ := by dsimp only [τ]; linarith [t.2.2]
  let s_pos : Ioc (0 : ℝ) τ := ⟨t.1 - t₁.1, hs_pos, hs_le⟩
  let s_cc : Icc (0 : ℝ) τ := ⟨t.1 - t₁.1, hs_pos.le, hs_le⟩
  have hlt : 0 < U ω s_cc x := by
    simpa only [restrictContinuousToPos_apply] using hω_pos.1 s_pos x
  have hle : U ω s_cc x ≤ Z_nw ω t x := by
    have h1 := hω_cmp hω_E s_cc x
    have ht_eq : (⟨t₁.1 + s_cc.1, ⟨by linarith [t₁.2.1, s_cc.2.1],
        by linarith [s_cc.2.2, hsum_le]⟩⟩ : Ioc (0 : ℝ) T) = t :=
      Subtype.ext (by dsimp only [s_cc]; ring)
    simpa only [Z_sh, shiftIocPath_apply, ht_eq] using h1
  exact hlt.trans_le hle

/-- **Narrow-wedge (`δ₀`) strict positivity from comparison and whole-line positivity barriers**:
for any diffusivity $\alpha > 0$, horizon $T > 0$, causal space-time Walsh integral $J$, coupling
$\lambda \in \mathbb{R}$, and narrow-wedge mild SHE solution `Z_nw`, combining pointwise
almost-sure nonnegativity of `Z_nw` with shifted lower-barrier comparison and shifted whole-line
strict positivity yields $\mathrm{IsStrictPositivePath}(\mathcal{Z}(\omega))$ almost surely via a
dyadic small-time bump cascade and the first Borel–Cantelli lemma. -/
theorem narrowWedge_mildShe_strict_positivity_of_barriers.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    (hnw_nn : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∀ᵐ ω ∂μ, 0 ≤ Z_nw ω t x)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      0 < τ → IsLineWalshIntegralFor μ ℱ' τ W' J' →
      ∀ {u₀ : C(ℝ, ℝ)} {Z₀ : Ω → C(ℝ, ℝ)}
        {U Z : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))} {E : Set Ω},
        HasSubexpGrowth u₀ → (∀ x : ℝ, 0 ≤ u₀ x) →
        IsWholeLineMildSheSolution μ ℱ' τ J' α lam u₀ U →
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ J' α lam Z₀ Z →
        (∃ C₄ ≥ (0 : ℝ), ∃ a₄ ≥ (0 : ℝ), ∀ x : ℝ,
          MemLp (fun ω ↦ Z₀ ω x) 4 μ ∧ ∫ ω, (Z₀ ω x) ^ 4 ∂μ ≤ C₄ * Real.exp (a₄ * |x|)) →
        MeasurableSet[ℱ' 0] E →
        (∀ᵐ ω ∂μ, ω ∈ E → ∀ x : ℝ, u₀ x ≤ Z₀ ω x) →
        ∀ (s : Icc (0 : ℝ) τ) (x : ℝ), ∀ᵐ ω ∂μ, ω ∈ E → U ω s x ≤ Z ω s x)
    (hpos : ∀ {ℱ' : Filtration ℝ mΩ} {τ : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      0 < τ → IsLineWalshIntegralFor μ ℱ' τ W' J' →
      ∀ {u₀ : C(ℝ, ℝ)} {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))},
        HasSubexpGrowth u₀ → (∀ x : ℝ, 0 ≤ u₀ x) → (∃ x₀ : ℝ, 0 < u₀ x₀) →
        IsWholeLineMildSheSolution μ ℱ' τ J' α lam u₀ U →
        ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos τ (U ω))) :
    ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) := by
  obtain ⟨c_det, hc_det, C_tail, hC_tail, hbump⟩ :=
    exists_narrowWedge_small_time_bump_event.{u} hα hT hJ lam hZ_nw
  have htk_lt : ∀ k : ℕ, T / (2 : ℝ) ^ (k + 1) < T := fun k ↦
    div_lt_self hT (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k))
  let tk : ℕ → Ioc (0 : ℝ) T := fun k ↦ ⟨T / (2 : ℝ) ^ (k + 1), by positivity, (htk_lt k).le⟩
  choose E hE_meas hE_tail hE_lb using fun k : ℕ ↦ hbump (tk k)
  have hsum_fin : ∑' k : ℕ, μ (E k)ᶜ ≠ ∞ := by
    have hterm_eq : ∀ k : ℕ, C_tail * (tk k).1 = (C_tail * T / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [tk]
      rw [pow_succ, one_div_pow]
      ring
    have hgeom : Summable (fun k : ℕ ↦ (C_tail * T / 2) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left (C_tail * T / 2)
    have htsum_le : ∑' k : ℕ, μ (E k)ᶜ ≤
        ENNReal.ofReal (∑' k : ℕ, (C_tail * T / 2) * (1 / 2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom]
      exact tsum_le_tsum fun k ↦ (hE_tail k).trans_eq (by rw [hterm_eq k])
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  have hae_E : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∈ E k := by
    filter_upwards [ae_eventually_notMem hsum_fin] with ω hω
    simpa only [mem_compl_iff, not_not] using hω
  have hae_level : ∀ k : ℕ,
      ∀ᵐ ω ∂μ, ω ∈ E k → ∀ (t : Ioc (0 : ℝ) T), (tk k).1 < t.1 → ∀ x : ℝ, 0 < Z_nw ω t x :=
    fun k ↦ by
      have hτ_pos : 0 < T - (tk k).1 := sub_pos.mpr (htk_lt k)
      have hJ_sh := IsLineWalshIntegralFor.shift_restrict hJ (tk k).2.1.le
        (by linarith : (tk k).1 + (T - (tk k).1) ≤ T)
      exact narrowWedge_mildShe_pos_after_time_of_bump hα hT hJ lam hZ_nw (htk_lt k)
        (Real.sqrt_pos.mpr (mul_pos hα (tk k).2.1))
        (by have := (tk k).2.1; positivity) (hE_meas k) (hE_lb k) (hnw_nn (tk k))
        (fun hu₀ hu₀_nn hU hZ hL4 hE hdom ↦ hcmp hτ_pos hJ_sh hu₀ hu₀_nn hU hZ hL4 hE hdom)
        (fun hu₀ hu₀_nn hu₀_pos hU ↦ hpos hτ_pos hJ_sh hu₀ hu₀_nn hu₀_pos hU)
  have htk_tend : Tendsto (fun k : ℕ ↦ (tk k).1) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ (tk k).1) = fun k ↦ (T / 2) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
      dsimp only [tk]
      rw [pow_succ, one_div_pow]
      ring
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T / 2)
  filter_upwards [hae_E, ae_all_iff.mpr hae_level] with ω hω_E hω_all
  rw [isStrictPositivePath_iff_forall_pos]
  intro t x
  obtain ⟨k, hk_E, hk_lt⟩ := (hω_E.and (htk_tend.eventually (gt_mem_nhds t.2.1))).exists
  exact hω_all k hk_E t hk_lt x

end NarrowWedgePositivity

/-! ### standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

section StandardAxiomsWitnesses

/-- **standard Lean axioms Non-Vacuity Witness**: on the canonical `[Nontrivial]` space-time
white-noise
probability space at $\alpha = T = 1$ and $\lambda = 0$, the narrow-wedge mild SHE solution `Z_nw`
satisfies all three barrier hypotheses of `narrowWedge_mildShe_strict_positivity_of_barriers`
unconditionally under standard Lean axioms, yielding
$\mathrm{IsStrictPositivePath}(\mathcal{Z}(\omega))$ almost
surely. -/
theorem exists_narrowWedge_strict_positivity_zero_coupling_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_nw : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 0 Z_nw ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  obtain ⟨Z_nw, hZ_nw, _⟩ := exists_isNarrowWedgeMildSheSolution zero_lt_one zero_lt_one hJ 0
  have hae_cal := isNarrowWedgeMildSheSolution_zero_coupling_ae_eq zero_lt_one hJ hZ_nw
  have hnw_nn : ∀ (t : Ioc (0 : ℝ) 1) (x : ℝ), ∀ᵐ ω ∂μ, 0 ≤ Z_nw ω t x := fun t x ↦ by
    filter_upwards [hae_cal] with ω hω
    rw [hω, lineNarrowWedgeCaloricPath_apply zero_lt_one]
    exact lineHeatKernel_nonneg 1 t.1 x
  have hstrict : ∀ᵐ ω ∂μ, IsStrictPositivePath (Z_nw ω) :=
    narrowWedge_mildShe_strict_positivity_of_barriers.{0} zero_lt_one zero_lt_one hJ 0 hZ_nw
      hnw_nn
      (fun {_ _ _ _} hτ hJ' {_ _ _ _ _} hu₀ _ hU hZ _ _ hdom s x ↦
        zero_coupling_lower_barrier_comparison zero_lt_one hτ hJ' hu₀ hU hZ hdom s x)
      (fun {_ _ _ _} _ hJ' {_ _} hu₀ hu₀_nn hu₀_pos hU ↦
        zero_coupling_wholeLine_strict_positivity zero_lt_one hJ' hu₀ hu₀_nn hu₀_pos hU)
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z_nw, hJ, hZ_nw, hstrict⟩

/-- **Sharpness (under standard Lean axioms) Witness**: dropping the narrow-wedge initial condition
to $z_0 \equiv 0$
produces the zero whole-line mild SHE solution $Z \equiv 0$ for every $\alpha > 0$, $T > 0$, and
$\lambda \in \mathbb{R}$, which fails `IsNarrowWedgeMildSheSolution` and fails
`IsStrictPositivePath` on $(0, T] \times \mathbb{R}$. -/
theorem not_strictPositivePath_zero_mildShe
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ) :
    IsWholeLineMildSheSolution μ ℱ T J α lam 0 0 ∧
      ¬ IsNarrowWedgeMildSheSolution μ ℱ T J α lam 0 ∧
      ¬ IsStrictPositivePath (restrictContinuousToPos T (0 : C(Icc (0 : ℝ) T, C(ℝ, ℝ)))) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨isWholeLineMildSheSolution_zero_init hJ, fun hnw ↦ ?_,
    fun hpos ↦ lt_irrefl (0 : ℝ) (hpos.1 ⟨T, hT, le_rfl⟩ 0)⟩
  let tT : Ioc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  have h0_int :
      lineNarrowWedgeMildIntegrand α lam (0 : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) tT 0 = 0 := by
    ext sz ω
    simp [lineNarrowWedgeMildIntegrand_def]
  have hmild := (hnw.mild_eq tT 0).2
  rw [h0_int] at hmild
  obtain ⟨ω, h1, h2⟩ := (hmild.and hJ.map_zero_ae_eq).exists
  change (0 : ℝ) = lineHeatKernel α tT.1 0 + J 0 ω at h1
  rw [h2, Pi.zero_apply, add_zero] at h1
  exact (lineHeatKernel_pos hα hT 0).ne h1

end StandardAxiomsWitnesses

end ProbabilityTheory.SheCore
