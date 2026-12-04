module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.PicardHeat
public import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feynman–Kac Representation for the Periodic 1D Linear Multiplicative Heat Equation

This module establishes the classical Feynman–Kac formula for solutions of the periodic 1D linear
multiplicative heat equation
$$\partial_t w = \partial_{xx} w + (\xi - c)\,w, \qquad w(0, \cdot) = w_0$$
on $[0, T] \times \mathbb{T}^1$:
$$w(t, x) = \mathbb{E}\!\left[w_0(x + \sqrt{2}\,B_t)
  \exp\!\left(\int_0^t \big(\xi(t - u, x + \sqrt{2}\,B_u) - c\big)\,\mathrm{d}u\right)\right],$$
where $B$ is the canonical continuous standard Brownian motion `gluedWienerProcess` under
`stdWienerInfinitePi`.

## Main definitions and results

* `ProbabilityTheory.torusBM`: periodic Brownian motion $x + \sqrt{2}\,B_t \bmod 1$ on
  $\mathbb{T}^1$ driven by `gluedWienerProcess`.
* `ProbabilityTheory.kpzBM2Measure`: product Wiener measure for two independent Brownian motions.
* `ProbabilityTheory.integral_torusBM_eq_torusHeatFlow1D`: Gaussian expectation identity
  $\mathbb{E}[f(x + \sqrt{2}\,B_t)] = (P_t f)(x)$.
* `ProbabilityTheory.classicalHeatPicard_eq_feynmanKac_term`: term-by-term identity between the
  $n$-th Picard iterate and the $n$-th Taylor term of the Feynman–Kac exponential.
* `ProbabilityTheory.classicalHeatSol_eq_feynmanKac`: global Feynman–Kac representation of
  `classicalHeatSol`.
* `ProbabilityTheory.isClassicalLinearHeatSolution_eq_feynmanKac`: Feynman–Kac representation for
  any classical solution via uniqueness.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open scoped ENNReal NNReal ContDiff

public section

namespace ProbabilityTheory

/-! ### Section 1: Periodic Brownian Motion and Heat Semigroup Identity -/

section TorusBrownianMotion

/-- Periodic Brownian motion on $\mathbb{T}^1$ with diffusivity $\sqrt{2}$ (generator
$\partial_{xx}$) started at $x \in \mathbb{T}^1$, driven by `gluedWienerProcess`. -/
noncomputable def torusBM (x : UnitAddTorus (Fin 1)) (t : ℝ)
    (om : ℕ → C(unitInterval, ℝ)) : UnitAddTorus (Fin 1) :=
  x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerProcess t.toNNReal om

/-- Definitional unfolding lemma for `torusBM`. -/
@[simp] theorem torusBM_apply (x : UnitAddTorus (Fin 1)) (t : ℝ)
    (om : ℕ → C(unitInterval, ℝ)) :
    torusBM x t om =
      x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerProcess t.toNNReal om := by rfl

/-- Product probability measure for two independent copies of `gluedWienerProcess`. -/
noncomputable def kpzBM2Measure :
    Measure ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) :=
  stdWienerInfinitePi.prod stdWienerInfinitePi

/-- Definitional expansion of `kpzBM2Measure` as the product of two Wiener measures. -/
theorem kpzBM2Measure_def :
    kpzBM2Measure = stdWienerInfinitePi.prod stdWienerInfinitePi := by rfl

/-- `kpzBM2Measure` is a probability measure. -/
instance isProbabilityMeasure_kpzBM2Measure : IsProbabilityMeasure kpzBM2Measure := by
  dsimp only [kpzBM2Measure]; infer_instance

/-- At time $t = 0$, `torusBM x 0 om` equals its starting point $x$. -/
theorem torusBM_zero (x : UnitAddTorus (Fin 1)) (om : ℕ → C(unitInterval, ℝ)) :
    torusBM x 0 om = x := by
  have hz : (fun _ : Fin 1 ↦ Real.sqrt 2 * gluedWienerProcess (0 : ℝ).toNNReal om) = 0 := by
    ext _; simp only [Real.toNNReal_zero, gluedWienerProcess_zero, mul_zero, Pi.zero_apply]
  simp only [torusBM, hz, torusQuotient_zero, add_zero]

/-- Sample paths $t \mapsto \mathrm{torusBM}\,x\,t\,\omega$ are continuous on $\mathbb{R}$. -/
theorem continuous_torusBM (x : UnitAddTorus (Fin 1)) (om : ℕ → C(unitInterval, ℝ)) :
    Continuous fun t : ℝ ↦ torusBM x t om := by
  dsimp only [torusBM]
  refine continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp ?_)
  refine continuous_pi fun _ ↦ continuous_const.mul ?_
  exact (continuous_gluedWienerProcess om).comp continuous_real_toNNReal

/-- For every fixed $x$ and $t$, $\omega \mapsto \mathrm{torusBM}\,x\,t\,\omega$ is measurable. -/
theorem measurable_torusBM (x : UnitAddTorus (Fin 1)) (t : ℝ) :
    Measurable fun om ↦ torusBM x t om := by
  dsimp only [torusBM]
  refine measurable_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.measurable.comp ?_)
  refine Measurable.of_eval fun _ ↦ measurable_const.mul ?_
  exact measurable_gluedWienerProcess t.toNNReal

/-- For $t \ge 0$ and continuous $f : \mathbb{T}^1 \to \mathbb{R}$,
$\mathbb{E}[f(x + \sqrt{2}\,B_t)] = (P_t f)(x)$. -/
theorem integral_torusBM_eq_torusHeatFlow1D {t : ℝ} (ht : 0 ≤ t)
    {f : UnitAddTorus (Fin 1) → ℝ} (hf : Continuous f) (x : UnitAddTorus (Fin 1)) :
    ∫ om, f (torusBM x t om) ∂stdWienerInfinitePi = torusHeatFlow1D f t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [torusBM_zero, integral_const, probReal_univ, one_smul]
    exact (torusHeatFlow1D_of_nonpos f le_rfl x).symm
  · let X : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦ Real.sqrt 2 * gluedWienerProcess t.toNNReal om
    have hX_meas : Measurable X := measurable_const.mul (measurable_gluedWienerProcess t.toNNReal)
    have hB_law : HasLaw (gluedWienerProcess t.toNNReal) (gaussianReal 0 t.toNNReal)
        stdWienerInfinitePi := by
      have h0 := hasLaw_sub_gluedWienerProcess (s := 0) (t := t.toNNReal) bot_le
      have heq : gluedWienerProcess t.toNNReal - gluedWienerProcess 0 =
          gluedWienerProcess t.toNNReal := by
        ext om; simp only [Pi.sub_apply, gluedWienerProcess_zero, sub_zero]
      rwa [heq, tsub_zero] at h0
    have hX_map : stdWienerInfinitePi.map X = gaussianReal 0 ⟨2 * t, by positivity⟩ := by
      have hcomp : stdWienerInfinitePi.map X =
          (stdWienerInfinitePi.map (gluedWienerProcess t.toNNReal)).map (Real.sqrt 2 * ·) := by
        rw [Measure.map_map (measurable_const_mul (Real.sqrt 2))
          (measurable_gluedWienerProcess t.toNNReal)]
        rfl
      rw [hcomp, hB_law.map_eq, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.coe_toNNReal t ht_pos.le]
      rfl
    let g : ℝ → ℝ := fun y ↦ f (x + torusQuotient 1 fun _ ↦ y)
    have hg_cont : Continuous g :=
      hf.comp (continuous_const.add
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_id)))
    have hmap_int : ∫ om, g (X om) ∂stdWienerInfinitePi =
        ∫ y, g y ∂(stdWienerInfinitePi.map X) :=
      (integral_map hX_meas.aemeasurable hg_cont.aestronglyMeasurable).symm
    change ∫ om, g (X om) ∂stdWienerInfinitePi = torusHeatFlow1D f t x
    rw [hmap_int, hX_map]
    exact integral_torusQuotient_gaussianReal ht_pos hf x

end TorusBrownianMotion

/-! ### Section 2: Weak Markov Property and Riemann Sum Approximation -/

section MarkovAndRiemann

private lemma integral_prod_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF_meas : AEStronglyMeasurable F (μ.prod ν))
    {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    ∫ p, F p ∂(μ.prod ν) = ∫ x, (∫ y, F (x, y) ∂ν) ∂μ := by
  have hF_int : Integrable F (μ.prod ν) :=
    Integrable.of_bound hF_meas C (.of_forall fun p ↦ Real.norm_eq_abs _ ▸ hC p)
  exact integral_prod F hF_int

private lemma integral_gluedWienerProcess_markov_finset (s₀ : ℝ≥0) (I : Finset ℝ≥0)
    {F : ℝ × (I → ℝ) → ℝ} (hF : Continuous F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    ∫ om, F (gluedWienerProcess s₀ om,
        fun u : I ↦ gluedWienerProcess (s₀ + u.1) om - gluedWienerProcess s₀ om)
      ∂stdWienerInfinitePi =
      ∫ om₁, (∫ om₂, F (gluedWienerProcess s₀ om₁,
          fun u : I ↦ gluedWienerProcess u.1 om₂) ∂stdWienerInfinitePi)
        ∂stdWienerInfinitePi := by
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := gluedWienerProcess s₀
  let Y : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) :=
    fun om u ↦ gluedWienerProcess (s₀ + u.1) om - gluedWienerProcess s₀ om
  let Z : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) := fun om u ↦ gluedWienerProcess u.1 om
  have hX_meas : Measurable X := measurable_gluedWienerProcess s₀
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun u ↦
      (measurable_gluedWienerProcess (s₀ + u.1)).sub (measurable_gluedWienerProcess s₀)
  have hZ_meas : Measurable Z := Measurable.of_eval fun u ↦ measurable_gluedWienerProcess u.1
  have hindep : IndepFun X Y stdWienerInfinitePi := by
    have hshift := isPreBrownianReal_gluedWienerProcess.indepFun_shift s₀
    have h1 : IndepFun Y X stdWienerInfinitePi := by
      have hm1 : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
        Measurable.of_eval fun u ↦ measurable_pi_apply u.1
      have hm2 : Measurable (fun g : Set.Iic s₀ → ℝ ↦ g ⟨s₀, le_rfl⟩) :=
        measurable_pi_apply (⟨s₀, le_rfl⟩ : Set.Iic s₀)
      exact hshift.comp hm1 hm2
    exact h1.symm
  have hY_law : stdWienerInfinitePi.map Y = stdWienerInfinitePi.map Z := by
    have h1 := (isPreBrownianReal_gluedWienerProcess.shift s₀).hasLaw I
    have h2 := isPreBrownianReal_gluedWienerProcess.hasLaw I
    exact h1.map_eq.trans h2.map_eq.symm
  have hprod_law : stdWienerInfinitePi.map (fun om ↦ (X om, Y om)) =
      (stdWienerInfinitePi.map X).prod (stdWienerInfinitePi.map Z) := by
    rw [hindep.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable, hY_law]
  obtain ⟨C, hC⟩ := hF_bdd
  have hlhs : ∫ om, F (X om, Y om) ∂stdWienerInfinitePi =
      ∫ p, F p ∂((stdWienerInfinitePi.map X).prod (stdWienerInfinitePi.map Z)) := by
    rw [← hprod_law]
    exact (integral_map (hX_meas.prodMk hY_meas).aemeasurable hF.aestronglyMeasurable).symm
  rw [hlhs, integral_prod_of_prob hF.aestronglyMeasurable hC]
  have hinner : ∀ x : ℝ, ∫ y, F (x, y) ∂(stdWienerInfinitePi.map Z) =
      ∫ om₂, F (x, Z om₂) ∂stdWienerInfinitePi := fun x ↦
    integral_map hZ_meas.aemeasurable
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp_rw [hinner]
  have hcont_outer : Continuous fun x : ℝ ↦ ∫ om₂, F (x, Z om₂) ∂stdWienerInfinitePi :=
    continuous_of_dominated
      (bound := fun _ ↦ C)
      (fun x ↦ ((hF.comp (continuous_const.prodMk continuous_id)).measurable.comp
        hZ_meas).aestronglyMeasurable)
      (fun x ↦ .of_forall fun om₂ ↦ Real.norm_eq_abs _ ▸ hC (x, Z om₂))
      (integrable_const C)
      (.of_forall fun om₂ ↦ hF.comp (continuous_id.prodMk continuous_const))
  exact integral_map hX_meas.aemeasurable hcont_outer.aestronglyMeasurable

private lemma abs_riemannSum_le {s MV : ℝ} (hs : 0 ≤ s) (N : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range (N + 1), |f k| ≤ MV) :
    |(s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), f k| ≤ MV * s := by
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  rw [abs_mul, abs_of_nonneg (div_nonneg hs hN1_pos.le)]
  have hsum_le : |∑ k ∈ Finset.range (N + 1), f k| ≤ (N + 1 : ℝ) * MV := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (N + 1), |f k|
        ≤ ∑ _ ∈ Finset.range (N + 1), MV := Finset.sum_le_sum hf
      _ = (N + 1 : ℝ) * MV := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  calc (s / (N + 1 : ℝ)) * |∑ k ∈ Finset.range (N + 1), f k|
      ≤ (s / (N + 1 : ℝ)) * ((N + 1 : ℝ) * MV) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hs hN1_pos.le)
    _ = MV * s := by field_simp [hN1_pos.ne']

private lemma tendsto_riemannSum_intervalIntegral {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) :
    Tendsto
      (fun N : ℕ ↦ (a / (N + 1 : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), f ((k : ℝ) / (N + 1 : ℝ) * a))
      atTop (𝓝 (∫ u in (0 : ℝ)..a, f u)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_div, zero_mul, intervalIntegral.integral_same]
    exact tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn f (Icc 0 a) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hclose⟩ := huc (ε / (2 * a)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (a / δ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hstep_lt : a / M < δ := by
    have hlt : a / δ < (M : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    exact (div_lt_iff₀ hM_pos).mpr (by
      have := (div_lt_iff₀ hδ).mp hlt
      linarith)
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (M : ℝ) * a
  have hpts_mem : ∀ k ≤ M, pts k ∈ Icc 0 a := fun k hk ↦ by
    dsimp only [pts]
    have hk_le : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
    refine ⟨by positivity, ?_⟩
    calc (k : ℝ) / (M : ℝ) * a ≤ (M : ℝ) / (M : ℝ) * a :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk_le hM_pos.le) ha
      _ = a := by rw [div_self hM_pos.ne', one_mul]
  have hpts_mono : ∀ k, pts k ≤ pts (k + 1) := fun k ↦ by
    dsimp only [pts]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hM_pos.le) ha
    exact_mod_cast Nat.le_succ k
  have hpts_diff : ∀ k, pts (k + 1) - pts k = a / M := fun k ↦ by
    dsimp only [pts]; push_cast; field_simp [hM_pos.ne']; ring
  have hsplit : ∑ k ∈ Finset.range M, ∫ u in pts k..pts (k + 1), f u =
      ∫ u in (0 : ℝ)..a, f u := by
    have h0 : pts 0 = 0 := by simp [pts]
    have hM_eq : pts M = a := by dsimp only [pts]; rw [div_self hM_pos.ne', one_mul]
    rw [← h0, ← hM_eq]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    refine (hf.mono ?_).intervalIntegrable_of_Icc (hpts_mono k)
    intro u hu
    exact ⟨(hpts_mem k hk.le).1.trans hu.1, hu.2.trans (hpts_mem (k + 1) hk).2⟩
  have hsum_const : (a / M) * ∑ k ∈ Finset.range M, f (pts k) =
      ∑ k ∈ Finset.range M, ∫ _ in pts k..pts (k + 1), f (pts k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hpts_diff k]
  have hdist_eq : dist ((a / (N + 1 : ℝ)) *
      ∑ k ∈ Finset.range (N + 1), f ((k : ℝ) / (N + 1 : ℝ) * a))
      (∫ u in (0 : ℝ)..a, f u) =
      |∑ k ∈ Finset.range M, ∫ u in pts k..pts (k + 1), (f (pts k) - f u)| := by
    have hcast : ((N + 1 : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [Real.dist_eq, hcast]
    change |(a / M) * ∑ k ∈ Finset.range M, f (pts k) - ∫ u in (0 : ℝ)..a, f u| = _
    rw [hsum_const, ← hsplit, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hsub_Icc : Icc (pts k) (pts (k + 1)) ⊆ Icc 0 a := fun u hu ↦
      ⟨(hpts_mem k hk_lt.le).1.trans hu.1, hu.2.trans (hpts_mem (k + 1) hk_lt).2⟩
    have hint_f : IntervalIntegrable f volume (pts k) (pts (k + 1)) :=
      (hf.mono hsub_Icc).intervalIntegrable_of_Icc (hpts_mono k)
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_f]
  rw [hdist_eq]
  have hslice_le : ∀ k ∈ Finset.range M,
      |∫ u in pts k..pts (k + 1), (f (pts k) - f u)| ≤ (ε / (2 * a)) * (a / M) := fun k hk ↦ by
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k)
      (b := pts (k + 1)) (C := ε / (2 * a)) fun u hu ↦ by
        rw [uIoc_of_le (hpts_mono k)] at hu
        have hu_mem : u ∈ Icc 0 a :=
          ⟨(hpts_mem k hk_lt.le).1.trans hu.1.le, hu.2.trans (hpts_mem (k + 1) hk_lt).2⟩
        have hd_lt : dist (pts k) u < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.1), neg_sub]
          linarith [hu.2, hpts_diff k, hstep_lt]
        have hc := hclose (pts k) (hpts_mem k hk_lt.le) u hu_mem hd_lt
        rw [Real.dist_eq] at hc
        exact Real.norm_eq_abs _ ▸ hc.le
    rw [Real.norm_eq_abs, hpts_diff k, abs_of_pos (div_pos ha_pos hM_pos)] at hbound
    exact hbound
  calc |∑ k ∈ Finset.range M, ∫ u in pts k..pts (k + 1), (f (pts k) - f u)|
      ≤ ∑ k ∈ Finset.range M, |∫ u in pts k..pts (k + 1), (f (pts k) - f u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range M, (ε / (2 * a)) * (a / M) := Finset.sum_le_sum hslice_le
    _ = (M : ℝ) * ((ε / (2 * a)) * (a / M)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by field_simp [hM_pos.ne', ha_pos.ne']
    _ < ε := half_lt_self hε

private lemma integral_pow_div_factorial_eq {t : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    ∫ τ in (0 : ℝ)..t, g τ * ((∫ u in τ..t, g u) ^ n / (n.factorial : ℝ)) =
      (∫ u in (0 : ℝ)..t, g u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let G : ℝ → ℝ := fun τ ↦ ∫ u in τ..t, g u
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (-g τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun r ↦ ∫ u in t..r, g u) (g τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t τ)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have h2 : G = fun r ↦ -(∫ u in t..r, g u) := funext fun r ↦
      intervalIntegral.integral_symm t r
    rw [h2]
    exact h1.neg
  let F : ℝ → ℝ := fun τ ↦ -(G τ ^ (n + 1) / ((n + 1).factorial : ℝ))
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (g τ * (G τ ^ n / (n.factorial : ℝ))) τ := fun τ ↦ by
    have hp : HasDerivAt (fun r ↦ G r ^ (n + 1)) ((n + 1 : ℝ) * G τ ^ n * (-g τ)) τ := by
      rw [show (fun r ↦ G r ^ (n + 1)) = G ^ (n + 1) from funext fun r ↦ (Pi.pow_apply G _ r).symm]
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using (hG_deriv τ).pow (n + 1)
    have hd : HasDerivAt F (-(((n + 1 : ℝ) * G τ ^ n * (-g τ)) / ((n + 1).factorial : ℝ))) τ :=
      (hp.div_const _).neg
    refine hd.congr_deriv ?_
    have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]
    push_cast
    ring
  have hcont_integrand : Continuous fun τ ↦ g τ * (G τ ^ n / (n.factorial : ℝ)) := by
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun τ ↦ (hG_deriv τ).continuousAt
    exact hg.mul ((hG_cont.pow n).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun τ _ ↦ hF_deriv τ)
    (hcont_integrand.intervalIntegrable 0 t)]
  dsimp only [F, G]
  rw [intervalIntegral.integral_same, zero_pow (Nat.succ_ne_zero n), zero_div, neg_zero, zero_sub,
    neg_neg]

end MarkovAndRiemann

/-! ### Section 3: Feynman–Kac Representation for Classical Linear Heat Solutions -/

section FeynmanKacFormula

private lemma measurable_pathIntegral_ab {V : ℝ × UnitAddTorus (Fin 1) → ℝ} (hV : Continuous V)
    {a b : ℝ} (hab : a ≤ b) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    Measurable fun om ↦ ∫ u in a..b, V (t - u, torusBM x u om) := by
  have hrew : (fun om ↦ ∫ u in a..b, V (t - u, torusBM x u om)) =
      fun om ↦ ∫ r in (0 : ℝ)..(b - a), V (t - (a + r), torusBM x (a + r) om) := funext fun om ↦ by
    have h := intervalIntegral.integral_comp_add_left
      (f := fun u : ℝ ↦ V (t - u, torusBM x u om)) a (a := 0) (b := b - a)
    rw [add_zero, add_sub_cancel] at h
    exact h.symm
  rw [hrew]
  let R : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun N om ↦
    ((b - a) / (N + 1 : ℝ)) *
      ∑ k ∈ Finset.range (N + 1),
        V (t - (a + (k : ℝ) / (N + 1 : ℝ) * (b - a)),
          torusBM x (a + (k : ℝ) / (N + 1 : ℝ) * (b - a)) om)
  have hR_meas : ∀ N : ℕ, Measurable (R N) := fun N ↦
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hV.measurable.comp (measurable_const.prodMk (measurable_torusBM x _)))
  refine measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr fun om ↦ ?_)
  have hcont_r : Continuous fun r : ℝ ↦ V (t - (a + r), torusBM x (a + r) om) :=
    hV.comp ((continuous_const.sub (continuous_const.add continuous_id)).prodMk
      ((continuous_torusBM x om).comp (continuous_const.add continuous_id)))
  exact tendsto_riemannSum_intervalIntegral (sub_nonneg.mpr hab) hcont_r.continuousOn

private lemma integral_markov_pathIntegral {V : ℝ × UnitAddTorus (Fin 1) → ℝ} (hV : Continuous V)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) (x : UnitAddTorus (Fin 1)) :
    ∫ om₁, V (s, torusBM x (t - s) om₁) *
        (∫ om₂, w₀ (torusBM (torusBM x (t - s) om₁) s om₂) *
          ((∫ r in (0 : ℝ)..s, V (s - r, torusBM (torusBM x (t - s) om₁) r om₂)) ^ n /
            (n.factorial : ℝ)) ∂stdWienerInfinitePi)
      ∂stdWienerInfinitePi =
      ∫ om, w₀ (torusBM x t om) * V (s, torusBM x (t - s) om) *
        ((∫ u in (t - s)..t, V (t - u, torusBM x u om)) ^ n / (n.factorial : ℝ))
      ∂stdWienerInfinitePi := by
  have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨MV₀, hMV₀⟩ := hcomp.exists_bound_of_continuousOn hV.continuousOn
  let MV : ℝ := max 0 MV₀
  have hMV_nn : 0 ≤ MV := le_max_left 0 MV₀
  have hV_le : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |V (r, y)| ≤ MV := fun r hr y ↦
    (Real.norm_eq_abs _ ▸ hMV₀ (r, y) ⟨hr, mem_univ y⟩).trans (le_max_right 0 MV₀)
  obtain ⟨Mw₀, hMw₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  let Mw : ℝ := max 0 Mw₀
  have hMw_nn : 0 ≤ Mw := le_max_left 0 Mw₀
  have hw₀_le : ∀ y : UnitAddTorus (Fin 1), |w₀ y| ≤ Mw := fun y ↦
    (Real.norm_eq_abs _ ▸ hMw₀ y (mem_univ y)).trans (le_max_right 0 Mw₀)
  have hV_grid : ∀ (N k : ℕ), k ∈ Finset.range (N + 1) → ∀ y : UnitAddTorus (Fin 1),
      |V (s - (k : ℝ) / (N + 1 : ℝ) * s, y)| ≤ MV := fun N k hk y ↦ by
    have hN1_pos : (0 : ℝ) < N + 1 := by positivity
    have hk_le : (k : ℝ) / (N + 1 : ℝ) ≤ 1 :=
      (div_le_one hN1_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)
    have hnn : 0 ≤ (k : ℝ) / (N + 1 : ℝ) * s := by positivity
    exact hV_le _ ⟨by nlinarith, by linarith⟩ y
  let s₀ : ℝ≥0 := (t - s).toNNReal
  have hs₀_coe : (s₀ : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)
  let q : ℝ → UnitAddTorus (Fin 1) := fun r ↦ torusQuotient 1 fun _ ↦ Real.sqrt 2 * r
  have hq_cont : Continuous q :=
    (isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul continuous_id)
  have hq_add : ∀ a b : ℝ, q (a + b) = q a + q b := fun a b ↦ by
    dsimp only [q]
    rw [← torusQuotient_add]
    congr 1; ext _; dsimp only [Pi.add_apply]; ring
  let Φ : ℕ → (ℕ → C(unitInterval, ℝ)) → (ℕ → C(unitInterval, ℝ)) → ℝ := fun N om₁ om₂ ↦
    V (s, torusBM x (t - s) om₁) *
      (w₀ (torusBM (torusBM x (t - s) om₁) s om₂) *
        (((s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
          V (s - (k : ℝ) / (N + 1 : ℝ) * s,
            torusBM (torusBM x (t - s) om₁) ((k : ℝ) / (N + 1 : ℝ) * s) om₂)) ^ n /
          (n.factorial : ℝ)))
  let Ψ : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun N om ↦
    w₀ (torusBM x t om) * V (s, torusBM x (t - s) om) *
      (((s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
        V (s - (k : ℝ) / (N + 1 : ℝ) * s,
          torusBM x ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s) om)) ^ n /
        (n.factorial : ℝ))
  let Bnd : ℝ := MV * Mw * ((MV * s) ^ n / (n.factorial : ℝ))
  have hstep_eq : ∀ N : ℕ,
      ∫ om₁, (∫ om₂, Φ N om₁ om₂ ∂stdWienerInfinitePi) ∂stdWienerInfinitePi =
        ∫ om, Ψ N om ∂stdWienerInfinitePi := fun N ↦ by
    let rk : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ) / (N + 1 : ℝ) * s).toNNReal
    let I : Finset ℝ≥0 := insert s.toNNReal ((Finset.range (N + 1)).image rk)
    have hs_mem : s.toNNReal ∈ I := Finset.mem_insert_self _ _
    have hrk_mem : ∀ k ∈ Finset.range (N + 1), rk k ∈ I := fun k hk ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem rk hk)
    let F : ℝ × (I → ℝ) → ℝ := fun p ↦
      V (s, x + q p.1) *
        (w₀ (x + q p.1 + q (p.2 ⟨s.toNNReal, hs_mem⟩)) *
          (((s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
            if hk : k ∈ Finset.range (N + 1) then
              V (s - (k : ℝ) / (N + 1 : ℝ) * s, x + q p.1 + q (p.2 ⟨rk k, hrk_mem k hk⟩))
            else 0) ^ n /
            (n.factorial : ℝ)))
    have hF_cont : Continuous F := by
      refine (hV.comp (continuous_const.prodMk (continuous_const.add
        (hq_cont.comp continuous_fst)))).mul ?_
      refine (hw₀.comp ((continuous_const.add (hq_cont.comp continuous_fst)).add
        (hq_cont.comp ((continuous_apply _).comp continuous_snd)))).mul ?_
      refine ((continuous_const.mul (continuous_finsetSum _ fun k hk ↦ ?_)).pow n).div_const _
      simp only [hk, ↓reduceDIte]
      exact hV.comp (continuous_const.prodMk
        ((continuous_const.add (hq_cont.comp continuous_fst)).add
          (hq_cont.comp ((continuous_apply _).comp continuous_snd))))
    have hF_bdd : ∃ C : ℝ, ∀ p : ℝ × (I → ℝ), |F p| ≤ C := by
      refine ⟨MV * (Mw * ((MV * s) ^ n / (n.factorial : ℝ))), fun p ↦ ?_⟩
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have h3 := abs_riemannSum_le hs N (f := fun k ↦
        if hk : k ∈ Finset.range (N + 1) then
          V (s - (k : ℝ) / (N + 1 : ℝ) * s, x + q p.1 + q (p.2 ⟨rk k, hrk_mem k hk⟩))
        else 0) (fun k hk ↦ by simp only [hk, ↓reduceDIte]; exact hV_grid N k hk _)
      exact mul_le_mul (hV_le s ⟨hs, hst⟩ _)
        (mul_le_mul (hw₀_le _)
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h3 n) (Nat.cast_nonneg _))
          (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) hMw_nn)
        (mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
        hMV_nn
    have hmarkov := integral_gluedWienerProcess_markov_finset s₀ I hF_cont hF_bdd
    have hΦ_eq : ∀ om₁ om₂, Φ N om₁ om₂ =
        F (gluedWienerProcess s₀ om₁, fun u : I ↦ gluedWienerProcess u.1 om₂) := fun om₁ om₂ ↦ by
      dsimp only [Φ, F]
      congr 5
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]; rfl
    have hΨ_eq : ∀ om, Ψ N om =
        F (gluedWienerProcess s₀ om,
          fun u : I ↦ gluedWienerProcess (s₀ + u.1) om - gluedWienerProcess s₀ om) := fun om ↦ by
      dsimp only [Ψ, F]
      have hs0_add_s : s₀ + s.toNNReal = t.toNNReal := by
        ext
        simp only [NNReal.coe_add, hs₀_coe, Real.coe_toNNReal s hs,
          Real.coe_toNNReal t (hs.trans hst), sub_add_cancel]
      have hterm1 : x + q (gluedWienerProcess s₀ om) +
          q (gluedWienerProcess (s₀ + s.toNNReal) om - gluedWienerProcess s₀ om) =
          torusBM x t om := by
        rw [add_assoc, ← hq_add, add_sub_cancel, hs0_add_s]; rfl
      have htermk : ∀ k ∈ Finset.range (N + 1),
          x + q (gluedWienerProcess s₀ om) +
            q (gluedWienerProcess (s₀ + rk k) om - gluedWienerProcess s₀ om) =
            torusBM x ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s) om := fun k _ ↦ by
        have hadd_nn : s₀ + rk k = ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s).toNNReal := by
          ext
          have hnn : 0 ≤ (k : ℝ) / (N + 1 : ℝ) * s := by positivity
          have hnn2 : 0 ≤ (t - s) + (k : ℝ) / (N + 1 : ℝ) * s := by linarith
          simp only [NNReal.coe_add, hs₀_coe, rk, Real.coe_toNNReal _ hnn,
            Real.coe_toNNReal _ hnn2]
        rw [add_assoc, ← hq_add, add_sub_cancel, hadd_nn]; rfl
      rw [hterm1]
      have hsum_eq : ∑ k ∈ Finset.range (N + 1),
          (if hk : k ∈ Finset.range (N + 1) then
            V (s - (k : ℝ) / (N + 1 : ℝ) * s,
              x + q (gluedWienerProcess s₀ om) +
                q (gluedWienerProcess (s₀ + rk k) om - gluedWienerProcess s₀ om))
          else 0) =
          ∑ k ∈ Finset.range (N + 1),
            V (s - (k : ℝ) / (N + 1 : ℝ) * s,
              torusBM x ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s) om) :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceDIte, htermk k hk]
      rw [hsum_eq]
      change w₀ (torusBM x t om) * V (s, torusBM x (t - s) om) * _ =
        V (s, torusBM x (t - s) om) * (w₀ (torusBM x t om) * _)
      ring
    simp_rw [hΦ_eq, hΨ_eq]
    exact hmarkov.symm
  have hΦ_bound : ∀ N om₁ om₂, ‖Φ N om₁ om₂‖ ≤ Bnd := fun N om₁ om₂ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [Φ, Bnd]
    rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h3 := abs_riemannSum_le hs N (f := fun k ↦
      V (s - (k : ℝ) / (N + 1 : ℝ) * s,
        torusBM (torusBM x (t - s) om₁) ((k : ℝ) / (N + 1 : ℝ) * s) om₂))
      (fun k hk ↦ hV_grid N k hk _)
    calc |V (s, torusBM x (t - s) om₁)| * (|w₀ (torusBM (torusBM x (t - s) om₁) s om₂)| *
            (|(s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
              V (s - (k : ℝ) / (N + 1 : ℝ) * s,
                torusBM (torusBM x (t - s) om₁) ((k : ℝ) / (N + 1 : ℝ) * s) om₂)| ^ n /
              (n.factorial : ℝ)))
        ≤ MV * (Mw * ((MV * s) ^ n / (n.factorial : ℝ))) :=
          mul_le_mul (hV_le s ⟨hs, hst⟩ _) (mul_le_mul (hw₀_le _)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h3 n) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) hMw_nn)
            (mul_nonneg (abs_nonneg _)
              (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
            hMV_nn
      _ = MV * Mw * ((MV * s) ^ n / (n.factorial : ℝ)) := by ring
  have hΨ_bound : ∀ N om, ‖Ψ N om‖ ≤ Bnd := fun N om ↦ by
    rw [Real.norm_eq_abs]; dsimp only [Ψ, Bnd]
    rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h3 := abs_riemannSum_le hs N (f := fun k ↦
      V (s - (k : ℝ) / (N + 1 : ℝ) * s,
        torusBM x ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s) om))
      (fun k hk ↦ hV_grid N k hk _)
    calc |w₀ (torusBM x t om)| * |V (s, torusBM x (t - s) om)| *
            (|(s / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
              V (s - (k : ℝ) / (N + 1 : ℝ) * s,
                torusBM x ((t - s) + (k : ℝ) / (N + 1 : ℝ) * s) om)| ^ n /
              (n.factorial : ℝ))
        ≤ Mw * MV * ((MV * s) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul (mul_le_mul (hw₀_le _) (hV_le s ⟨hs, hst⟩ _) (abs_nonneg _) hMw_nn)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h3 n) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
            (mul_nonneg hMw_nn hMV_nn)
      _ = MV * Mw * ((MV * s) ^ n / (n.factorial : ℝ)) := by ring
  have htend_lhs : Tendsto
      (fun N ↦ ∫ om₁, (∫ om₂, Φ N om₁ om₂ ∂stdWienerInfinitePi) ∂stdWienerInfinitePi) atTop
      (𝓝 (∫ om₁, V (s, torusBM x (t - s) om₁) *
        (∫ om₂, w₀ (torusBM (torusBM x (t - s) om₁) s om₂) *
          ((∫ r in (0 : ℝ)..s, V (s - r, torusBM (torusBM x (t - s) om₁) r om₂)) ^ n /
            (n.factorial : ℝ)) ∂stdWienerInfinitePi) ∂stdWienerInfinitePi)) := by
    have hΦ_meas : ∀ N, Measurable (Function.uncurry (Φ N)) := fun N ↦ by
      have hm_bm : ∀ r : ℝ, Measurable
          (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
            torusBM (torusBM x (t - s) p.1) r p.2) := fun r ↦ by
        dsimp only [torusBM]
        refine ((measurable_torusBM x (t - s)).comp measurable_fst).add ?_
        exact ((isOpenQuotientMap_torusQuotient 1).continuous.measurable.comp
          (Measurable.of_eval fun _ ↦
            measurable_const.mul (measurable_gluedWienerProcess r.toNNReal))).comp measurable_snd
      refine (hV.measurable.comp
        (measurable_const.prodMk ((measurable_torusBM x (t - s)).comp measurable_fst))).mul ?_
      refine (hw₀.measurable.comp (hm_bm s)).mul ?_
      refine ((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        hV.measurable.comp (measurable_const.prodMk (hm_bm _)))).pow_const n).div_const _
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd)
      (fun N ↦ ((hΦ_meas N).stronglyMeasurable.integral_prod_right).aestronglyMeasurable)
      (integrable_const Bnd)
      (fun N ↦ .of_forall fun om₁ ↦ by
        calc ‖∫ om₂, Φ N om₁ om₂ ∂stdWienerInfinitePi‖
            ≤ ∫ om₂, ‖Φ N om₁ om₂‖ ∂stdWienerInfinitePi := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : ℕ → C(unitInterval, ℝ), Bnd ∂stdWienerInfinitePi :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const Bnd)
                (.of_forall fun om₂ ↦ hΦ_bound N om₁ om₂)
          _ = Bnd := by simp only [integral_const, probReal_univ, one_smul])
      (.of_forall fun om₁ ↦ ?_)
    have hpull : V (s, torusBM x (t - s) om₁) *
        (∫ om₂, w₀ (torusBM (torusBM x (t - s) om₁) s om₂) *
          ((∫ r in (0 : ℝ)..s, V (s - r, torusBM (torusBM x (t - s) om₁) r om₂)) ^ n /
            (n.factorial : ℝ)) ∂stdWienerInfinitePi) =
        ∫ om₂, V (s, torusBM x (t - s) om₁) *
          (w₀ (torusBM (torusBM x (t - s) om₁) s om₂) *
            ((∫ r in (0 : ℝ)..s, V (s - r, torusBM (torusBM x (t - s) om₁) r om₂)) ^ n /
              (n.factorial : ℝ))) ∂stdWienerInfinitePi :=
      (integral_const_mul _ _).symm
    rw [hpull]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd)
      (fun N ↦ ((hΦ_meas N).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const Bnd)
      (fun N ↦ .of_forall fun om₂ ↦ hΦ_bound N om₁ om₂)
      (.of_forall fun om₂ ↦ ?_)
    have hcont_r : Continuous fun r : ℝ ↦
        V (s - r, torusBM (torusBM x (t - s) om₁) r om₂) :=
      hV.comp ((continuous_const.sub continuous_id).prodMk
        (continuous_torusBM (torusBM x (t - s) om₁) om₂))
    have hriem := tendsto_riemannSum_intervalIntegral hs hcont_r.continuousOn
    exact (((hriem.pow n).div_const _).const_mul _).const_mul _
  have htend_rhs : Tendsto (fun N ↦ ∫ om, Ψ N om ∂stdWienerInfinitePi) atTop
      (𝓝 (∫ om, w₀ (torusBM x t om) * V (s, torusBM x (t - s) om) *
        ((∫ u in (t - s)..t, V (t - u, torusBM x u om)) ^ n / (n.factorial : ℝ))
        ∂stdWienerInfinitePi)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd)
      (fun N ↦ by
        refine (((hw₀.measurable.comp (measurable_torusBM x t)).mul
          (hV.measurable.comp (measurable_const.prodMk (measurable_torusBM x (t - s))))).mul
          (((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
            hV.measurable.comp (measurable_const.prodMk (measurable_torusBM x _)))).pow_const
              n).div_const _)).aestronglyMeasurable)
      (integrable_const Bnd)
      (fun N ↦ .of_forall fun om ↦ hΨ_bound N om)
      (.of_forall fun om ↦ ?_)
    have hcont_r : Continuous fun r : ℝ ↦ V (s - r, torusBM x ((t - s) + r) om) :=
      hV.comp ((continuous_const.sub continuous_id).prodMk
        ((continuous_torusBM x om).comp (continuous_const.add continuous_id)))
    have hriem := tendsto_riemannSum_intervalIntegral hs hcont_r.continuousOn
    have hshift_int : ∫ r in (0 : ℝ)..s, V (s - r, torusBM x ((t - s) + r) om) =
        ∫ u in (t - s)..t, V (t - u, torusBM x u om) := by
      have hsub := intervalIntegral.integral_comp_add_left
        (f := fun u : ℝ ↦ V (t - u, torusBM x u om)) (t - s) (a := 0) (b := s)
      rw [add_zero, sub_add_cancel] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 2; ring
    rw [hshift_int] at hriem
    exact ((hriem.pow n).div_const _).const_mul _
  simp_rw [hstep_eq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Term-by-term Feynman–Kac representation of the $n$-th Picard iterate:
`classicalHeatPicard ξ c w₀ n (t, x)` equals the $n$-th Taylor term of the Feynman–Kac
expectation for every $n \in \mathbb{N}$, $t \ge 0$, and $x \in \mathbb{T}^1$. -/
theorem classicalHeatPicard_eq_feynmanKac_term {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatPicard ξ c w₀ n (t, x) =
      ∫ om, w₀ (torusBM x t om) *
        ((∫ u in (0 : ℝ)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))
      ∂stdWienerInfinitePi := by
  have hV_cont : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    exact (hq.isQuotientMap.continuous_iff.mpr hξ.continuous).sub continuous_const
  have hw₀_cont : Continuous w₀ :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
  induction n generalizing t x with
  | zero =>
    rw [classicalHeatPicard_zero]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact (integral_torusBM_eq_torusHeatFlow1D ht hw₀_cont x).symm
  | succ n ih =>
    rw [classicalHeatPicard_succ, duhamelStep_of_nonneg _ ht x]
    have hslice : ∀ s ∈ Icc (0 : ℝ) t,
        torusHeatFlow1D (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y))
          (t - s) x =
        ∫ om, w₀ (torusBM x t om) * (ξ (s, torusBM x (t - s) om) - c) *
          ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))
        ∂stdWienerInfinitePi := fun s hs ↦ by
      have hcu : Continuous fun y ↦ classicalHeatPicard ξ c w₀ n (s, y) := by
        have h1 : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦
            classicalHeatPicard ξ c w₀ n (s, torusQuotient 1 y) :=
          (contDiff_torus1D_iff (f := fun y ↦ classicalHeatPicard ξ c w₀ n (s, y))).mpr
            ((classicalHeatPicard_regularity hξ c hw₀ n).1 s)
        exact (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr h1.continuous
      have hcprod : Continuous fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y) :=
        (hV_cont.comp (continuous_const.prodMk continuous_id)).mul hcu
      rw [← integral_torusBM_eq_torusHeatFlow1D (sub_nonneg.mpr hs.2) hcprod x]
      simp_rw [ih hs.1]
      exact integral_markov_pathIntegral hV_cont hw₀_cont hs.1 hs.2 n x
    have hcongr : ∫ s in (0 : ℝ)..t,
        torusHeatFlow1D (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y))
          (t - s) x =
        ∫ s in (0 : ℝ)..t,
          ∫ om, w₀ (torusBM x t om) * (ξ (s, torusBM x (t - s) om) - c) *
            ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))
          ∂stdWienerInfinitePi :=
      intervalIntegral.integral_congr fun s hs ↦ hslice s (uIcc_of_le ht ▸ hs)
    rw [hcongr]
    let K : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun s om ↦
      w₀ (torusBM x t om) * (ξ (s, torusBM x (t - s) om) - c) *
        ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))
    have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨MV₀, hMV₀⟩ := hcomp.exists_bound_of_continuousOn hV_cont.continuousOn
    let MV : ℝ := max 0 MV₀
    have hMV_nn : 0 ≤ MV := le_max_left 0 MV₀
    have hV_le : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |ξ (r, y) - c| ≤ MV :=
      fun r hr y ↦ (Real.norm_eq_abs _ ▸ hMV₀ (r, y) ⟨hr, mem_univ y⟩).trans (le_max_right 0 MV₀)
    obtain ⟨Mw₀, hMw₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_cont.continuousOn
    let Mw : ℝ := max 0 Mw₀
    have hMw_nn : 0 ≤ Mw := le_max_left 0 Mw₀
    have hw₀_le : ∀ y : UnitAddTorus (Fin 1), |w₀ y| ≤ Mw := fun y ↦
      (Real.norm_eq_abs _ ▸ hMw₀ y (mem_univ y)).trans (le_max_right 0 Mw₀)
    have hK_cont_s : ∀ om, Continuous fun s : ℝ ↦ K s om := fun om ↦ by
      have hg_cont : Continuous fun u : ℝ ↦ ξ (t - u, torusBM x u om) - c :=
        hV_cont.comp ((continuous_const.sub continuous_id).prodMk (continuous_torusBM x om))
      have hint_cont : Continuous fun s : ℝ ↦ ∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c) :=
        by
          have h1 : Continuous fun r : ℝ ↦ ∫ u in t..r, (ξ (t - u, torusBM x u om) - c) :=
            intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) t
          have h2 : (fun s : ℝ ↦ ∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) =
              fun s ↦ -(∫ u in t..(t - s), (ξ (t - u, torusBM x u om) - c)) :=
            funext fun s ↦ intervalIntegral.integral_symm t (t - s)
          rw [h2]
          exact (h1.comp (continuous_const.sub continuous_id)).neg
      exact (continuous_const.mul (hV_cont.comp (continuous_id.prodMk
        ((continuous_torusBM x om).comp (continuous_const.sub continuous_id))))).mul
        ((hint_cont.pow n).div_const _)
    have hK_meas_om : ∀ s : ℝ, Measurable (K s) := fun s ↦ by
      refine ((hw₀_cont.measurable.comp (measurable_torusBM x t)).mul
        (hV_cont.measurable.comp (measurable_const.prodMk (measurable_torusBM x (t - s))))).mul ?_
      by_cases hs : 0 ≤ s
      · exact ((measurable_pathIntegral_ab hV_cont (by linarith : t - s ≤ t) t x).pow_const
          n).div_const _
      · have hsymm : ∀ om, ∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c) =
            -(∫ u in t..(t - s), (ξ (t - u, torusBM x u om) - c)) :=
          fun om ↦ intervalIntegral.integral_symm t (t - s)
        simp_rw [hsymm]
        exact (((measurable_pathIntegral_ab hV_cont (by linarith : t ≤ t - s) t x).neg).pow_const
          n).div_const _
    have hK_joint_meas : Measurable (Function.uncurry K) :=
      measurable_uncurry_of_continuous_of_measurable hK_cont_s hK_meas_om
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi) := by
      let Bnd : ℝ := Mw * MV * ((MV * t) ^ n / (n.factorial : ℝ))
      refine ⟨hK_joint_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi),
          p.1 ∈ Ioc (0 : ℝ) t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hle_ae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi),
          ‖Function.uncurry K p‖ₑ ≤ ENNReal.ofReal Bnd := by
        filter_upwards [hae] with p hp
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [Function.uncurry, K, Bnd]
        rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast]
        have hint_le : |∫ u in (t - p.1)..t, (ξ (t - u, torusBM x u p.2) - c)| ≤ MV * t := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u : ℝ ↦ ξ (t - u, torusBM x u p.2) - c) (a := t - p.1) (b := t)
            (C := MV) fun u hu ↦ by
              rw [uIoc_of_le (by linarith [hp.1])] at hu
              exact Real.norm_eq_abs _ ▸
                hV_le (t - u) ⟨by linarith [hu.2], by linarith [hu.1, hp.2]⟩ _
          rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hp.1] at hle
          exact hle.trans (mul_le_mul_of_nonneg_left hp.2 hMV_nn)
        exact mul_le_mul (mul_le_mul (hw₀_le _) (hV_le p.1 (Ioc_subset_Icc_self hp) _)
            (abs_nonneg _) hMw_nn)
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hint_le n)
            (Nat.cast_nonneg _))
          (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
          (mul_nonneg hMw_nn hMV_nn)
      calc ∫⁻ p, ‖Function.uncurry K p‖ₑ
              ∂((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi)
          ≤ ∫⁻ _, ENNReal.ofReal Bnd
              ∂((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi) :=
            lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal Bnd *
              ((volume.restrict (Ioc (0 : ℝ) t)).prod stdWienerInfinitePi) univ :=
            lintegral_const _
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
            rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,
              mul_one]
            exact measure_Ioc_lt_top
    rw [intervalIntegral.integral_of_le ht]
    change ∫ s in Ioc (0 : ℝ) t, (∫ om, K s om ∂stdWienerInfinitePi) = _
    rw [integral_integral_swap hK_int]
    refine integral_congr_ae (.of_forall fun om ↦ ?_)
    dsimp only
    rw [← intervalIntegral.integral_of_le ht]
    dsimp only [K]
    have hpull : (∫ s in (0 : ℝ)..t,
        w₀ (torusBM x t om) * (ξ (s, torusBM x (t - s) om) - c) *
          ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))) =
        w₀ (torusBM x t om) * ∫ s in (0 : ℝ)..t,
          (ξ (s, torusBM x (t - s) om) - c) *
            ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ)) := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hpull]
    congr 1
    let g : ℝ → ℝ := fun u ↦ ξ (t - u, torusBM x u om) - c
    have hg_cont : Continuous g :=
      hV_cont.comp ((continuous_const.sub continuous_id).prodMk (continuous_torusBM x om))
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun τ : ℝ ↦ g τ * ((∫ u in τ..t, g u) ^ n / (n.factorial : ℝ))) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    have heq_integrand : (fun s : ℝ ↦ (ξ (s, torusBM x (t - s) om) - c) *
        ((∫ u in (t - s)..t, (ξ (t - u, torusBM x u om) - c)) ^ n / (n.factorial : ℝ))) =
        fun s : ℝ ↦ g (t - s) * ((∫ u in (t - s)..t, g u) ^ n / (n.factorial : ℝ)) :=
      funext fun s ↦ by dsimp only [g]; rw [sub_sub_cancel]
    rw [heq_integrand, hsub]
    exact integral_pow_div_factorial_eq hg_cont n

/-- **Global Feynman–Kac formula for `classicalHeatSol`**: for smooth $\xi$, $c \in \mathbb{R}$,
smooth $w_0$, $t \ge 0$, and $x \in \mathbb{T}^1$,
$$w(t, x) = \mathbb{E}\!\left[w_0(x + \sqrt{2}\,B_t)
  \exp\!\left(\int_0^t (\xi(t - u, x + \sqrt{2}\,B_u) - c)\,\mathrm{d}u\right)\right].$$ -/
theorem classicalHeatSol_eq_feynmanKac {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c w₀ (t, x) =
      ∫ om, w₀ (torusBM x t om) *
        Real.exp (∫ u in (0 : ℝ)..t, (ξ (t - u, torusBM x u om) - c))
      ∂stdWienerInfinitePi := by
  have hV_cont : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    exact (hq.isQuotientMap.continuous_iff.mpr hξ.continuous).sub continuous_const
  have hw₀_cont : Continuous w₀ :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
  have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨MV₀, hMV₀⟩ := hcomp.exists_bound_of_continuousOn hV_cont.continuousOn
  let MV : ℝ := max 0 MV₀
  have hMV_nn : 0 ≤ MV := le_max_left 0 MV₀
  have hV_le : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |ξ (r, y) - c| ≤ MV :=
    fun r hr y ↦ (Real.norm_eq_abs _ ▸ hMV₀ (r, y) ⟨hr, mem_univ y⟩).trans (le_max_right 0 MV₀)
  obtain ⟨Mw₀, hMw₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_cont.continuousOn
  let Mw : ℝ := max 0 Mw₀
  have hMw_nn : 0 ≤ Mw := le_max_left 0 Mw₀
  have hw₀_le : ∀ y : UnitAddTorus (Fin 1), |w₀ y| ≤ Mw := fun y ↦
    (Real.norm_eq_abs _ ▸ hMw₀ y (mem_univ y)).trans (le_max_right 0 Mw₀)
  let Iom : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
    ∫ u in (0 : ℝ)..t, (ξ (t - u, torusBM x u om) - c)
  have hIom_meas : Measurable Iom := measurable_pathIntegral_ab hV_cont ht t x
  have hIom_le : ∀ om, |Iom om| ≤ MV * t := fun om ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ ↦ ξ (t - u, torusBM x u om) - c) (a := 0) (b := t) (C := MV)
      fun u hu ↦ by
        rw [uIoc_of_le ht] at hu
        exact Real.norm_eq_abs _ ▸ hV_le (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hle
    exact hle
  let S : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun N om ↦
    ∑ n ∈ Finset.range N, w₀ (torusBM x t om) * (Iom om ^ n / (n.factorial : ℝ))
  have hS_int : ∀ N : ℕ, ∫ om, S N om ∂stdWienerInfinitePi =
      ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (t, x) := fun N ↦ by
    dsimp only [S]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact (classicalHeatPicard_eq_feynmanKac_term hξ c hw₀ n ht x).symm
    · intro n _
      refine Integrable.of_bound
        (((hw₀_cont.measurable.comp (measurable_torusBM x t)).mul
          ((hIom_meas.pow_const n).div_const _)).aestronglyMeasurable)
        (Mw * ((MV * t) ^ n / (n.factorial : ℝ))) (.of_forall fun om ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      exact mul_le_mul (hw₀_le _)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hIom_le om) n)
          (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) hMw_nn
  have hsum_term : Summable fun n : ℕ ↦ classicalHeatPicard ξ c w₀ n (t, x) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ Mw * ((MV * t) ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (MV * t)).mul_left Mw) fun n ↦ ?_
    rw [classicalHeatPicard_eq_feynmanKac_term hξ c hw₀ n ht x]
    calc ‖∫ om, w₀ (torusBM x t om) * (Iom om ^ n / (n.factorial : ℝ)) ∂stdWienerInfinitePi‖
        ≤ ∫ om, ‖w₀ (torusBM x t om) * (Iom om ^ n / (n.factorial : ℝ))‖ ∂stdWienerInfinitePi :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℕ → C(unitInterval, ℝ),
            Mw * ((MV * t) ^ n / (n.factorial : ℝ)) ∂stdWienerInfinitePi := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun om ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
          exact mul_le_mul (hw₀_le _)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hIom_le om) n)
              (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) hMw_nn
      _ = Mw * ((MV * t) ^ n / (n.factorial : ℝ)) := by
          simp only [integral_const, probReal_univ, one_smul]
  have htend_lhs : Tendsto (fun N ↦ ∫ om, S N om ∂stdWienerInfinitePi) atTop
      (𝓝 (classicalHeatSol ξ c w₀ (t, x))) := by
    simp_rw [hS_int]
    rw [classicalHeatSol_eq_tsum]
    exact hsum_term.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N ↦ ∫ om, S N om ∂stdWienerInfinitePi) atTop
      (𝓝 (∫ om, w₀ (torusBM x t om) * Real.exp (Iom om) ∂stdWienerInfinitePi)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mw * Real.exp (MV * t))
      (fun N ↦ (Finset.measurable_sum _ fun n _ ↦
        (hw₀_cont.measurable.comp (measurable_torusBM x t)).mul
          ((hIom_meas.pow_const n).div_const _)).aestronglyMeasurable)
      (integrable_const _)
      (fun N ↦ .of_forall fun om ↦ ?_)
      (.of_forall fun om ↦ ?_)
    · rw [Real.norm_eq_abs]
      dsimp only [S]
      rw [← Finset.mul_sum, abs_mul]
      have hsum_exp :
          |∑ n ∈ Finset.range N, Iom om ^ n / (n.factorial : ℝ)| ≤ Real.exp (MV * t) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ n ∈ Finset.range N, |Iom om ^ n / (n.factorial : ℝ)|
            ≤ ∑ n ∈ Finset.range N, (MV * t) ^ n / (n.factorial : ℝ) :=
              Finset.sum_le_sum fun n _ ↦ by
                rw [abs_div, abs_pow, Nat.abs_cast]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hIom_le om) n)
                  (Nat.cast_nonneg _)
          _ ≤ ∑' n : ℕ, (MV * t) ^ n / (n.factorial : ℝ) :=
              (Real.summable_pow_div_factorial (MV * t)).sum_le_tsum (Finset.range N)
                fun n _ ↦ div_nonneg (pow_nonneg (mul_nonneg hMV_nn ht) n) (Nat.cast_nonneg _)
          _ = Real.exp (MV * t) := by
              rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact mul_le_mul (hw₀_le _) hsum_exp (abs_nonneg _) hMw_nn
    · dsimp only [S]
      simp_rw [← Finset.mul_sum]
      have hexp : HasSum (fun n : ℕ ↦ Iom om ^ n / (n.factorial : ℝ)) (Real.exp (Iom om)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial (Iom om)).hasSum
      exact hexp.tendsto_sum_nat.const_mul _
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- **Feynman–Kac formula for any classical linear heat solution**: if $w$ satisfies
`IsClassicalLinearHeatSolution T c ξ w₀ w` with smooth $\xi$ and $w_0$, then on
$[0, T] \times \mathbb{T}^1$ it coincides with the Feynman–Kac expectation. -/
theorem isClassicalLinearHeatSolution_eq_feynmanKac {T c : ℝ} (hT : 0 ≤ T)
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {w : ℝ × UnitAddTorus (Fin 1) → ℝ} (hw : IsClassicalLinearHeatSolution T c ξ w₀ w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)) :
    w (t, x) =
      ∫ om, w₀ (torusBM x t om) *
        Real.exp (∫ u in (0 : ℝ)..t, (ξ (t - u, torusBM x u om) - c))
      ∂stdWienerInfinitePi := by
  have hsol := isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₀ T
  have hξ_cont : Continuous ξ := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    exact hq.isQuotientMap.continuous_iff.mpr hξ.continuous
  have huniq := isClassicalLinearHeatSolution_unique hT hξ_cont.continuousOn hw hsol t ht x
  rw [huniq]
  exact classicalHeatSol_eq_feynmanKac hξ c hw₀ ht.1 x

end FeynmanKacFormula

end ProbabilityTheory
