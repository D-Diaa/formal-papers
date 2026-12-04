/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Biased Delayed Projected Online Gradient Descent

Expected regret bounds for biased stochastic delayed projected online gradient descent (OGD) on
finite-dimensional real Hilbert spaces `H`, proved under standard Lean axioms and building on
`PaperLib.Optimization.FirstOrder.DelayedGradient.Basic`:

1. **Stochastic biased delayed OGD expected regret**: for convex differentiable losses `f t` on a
   finite-dimensional real Hilbert space `H` and adapted trajectories with conditional gradient bias
   bounded almost surely by `ε`, expected regret bound
   `PaperLib.Optimization.integral_sum_sub_delayedOGDTraj_le`
   (`2 * ε * R * T + 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T`).
2. **Non-vacuity and delay-sharpness examples**: concrete `EuclideanSpace ℝ (Fin 2)` example
   exercising interior and boundary projections, instantiating both deterministic and stochastic
   bounds, and demonstrating strict violation of the undelayed (`h = 0`) bound when `h = 4`.

## Main results

- `PaperLib.Optimization.integral_sum_sub_delayedOGDTraj_le`: expected cumulative regret bound for
  stochastic biased delayed projected OGD.

## References

* P. Joulani, A. György, and C. Szepesvári, *Online Learning under Delayed Feedback* (2013),
  arXiv:1306.0686.
* A. Beck, *First-Order Methods in Optimization*, Society for Industrial and Applied Mathematics
  (2017), DOI:10.1137/1.9781611974997.

## Tags

online convex optimization, delayed feedback, projected gradient descent, stochastic gradient,
conditional expectation
-/

open Filter MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

public section

namespace PaperLib.Optimization

/-! ### Stochastic biased delayed OGD expected regret -/

section StochasticDelayedOGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hasDerivAt_add_smul (x v : H) : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 :=
  hasDerivAt_iff_isLittleO_nhds_zero.mpr (by simp)

private lemma sub_le_inner_of_convexOn_hasGradientAt {f : H → ℝ} {gradf : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ z, HasGradientAt f (gradf z) z)
    (x y : H) :
    f x - f y ≤ ⟪gradf x, x - y⟫_ℝ := by
  have hslope : ∀ s ∈ Ioo (0 : ℝ) 1, (f (x + s • (y - x)) - f x) / s ≤ f y - f x := by
    intro s hs
    have hmem : (1 - s) • x + s • y = x + s • (y - x) := by module
    have hconv := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    simp only [smul_eq_mul, hmem] at hconv
    rw [div_le_iff₀ hs.1]; linarith
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf x))
      (x + (0 : ℝ) • (y - x)) := by simpa using (hf_grad x).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) ⟪gradf x, y - x⟫_ℝ 0 := by
    convert hf0.comp_hasDerivAt 0 (hasDerivAt_add_smul x (y - x)) using 1 <;> rfl
  have htend : Tendsto (fun s : ℝ ↦ (f (x + s • (y - x)) - f x) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradf x, y - x⟫_ℝ) := by
    simpa [div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
  have hlim := le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  have hneg : ⟪gradf x, x - y⟫_ℝ = -⟪gradf x, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma norm_gradient_le_of_convexOn_closedBall [FiniteDimensional ℝ H]
    {f : H → ℝ} {gradf : H → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ z, HasGradientAt f (gradf z) z) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : H) R, ‖gradf x‖ ≤ C := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_grad z).differentiableAt.continuousAt
  have hcomp : IsCompact (Metric.closedBall (0 : H) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hne : (Metric.closedBall (0 : H) (R + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨zmax, _, hzmax⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  obtain ⟨zmin, _, hzmin⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨f zmax - f zmin, fun x hx ↦ ?_⟩
  by_cases hgx : gradf x = 0
  · simp only [hgx, norm_zero]
    have h0 : (0 : H) ∈ Metric.closedBall (0 : H) (R + 1) :=
      Metric.mem_closedBall_self (by linarith)
    have hle : f zmin ≤ f zmax := (hzmin h0 : f zmin ≤ f 0).trans (hzmax h0)
    linarith
  · set v : H := (‖gradf x‖)⁻¹ • gradf x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx)]
    have hxv_mem : x + v ∈ Metric.closedBall (0 : H) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (norm_add_le x v).trans (by linarith)
    have hx_mem : x ∈ Metric.closedBall (0 : H) (R + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hsub := sub_le_inner_of_convexOn_hasGradientAt hf_conv hf_grad x (x + v)
    have hinner : ⟪gradf x, x - (x + v)⟫_ℝ = -‖gradf x‖ := by
      rw [show x - (x + v) = -v by abel, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hne0 : ‖gradf x‖ ≠ 0 := norm_ne_zero_iff.mpr hgx
      field_simp
    have hmax : f (x + v) ≤ f zmax := hzmax hxv_mem
    have hmin : f zmin ≤ f x := hzmin hx_mem
    linarith

private lemma stronglyMeasurable_gradient_comp [FiniteDimensional ℝ H]
    {Ω : Type*} {m : MeasurableSpace Ω} {f : H → ℝ} {gradf : H → H}
    (hf_grad : ∀ z, HasGradientAt f (gradf z) z)
    {M : Ω → H} (hM : StronglyMeasurable[m] M) :
    StronglyMeasurable[m] (fun ω ↦ gradf (M ω)) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_grad z).differentiableAt.continuousAt
  set b := stdOrthonormalBasis ℝ H
  have hcoord : ∀ i : Fin (Module.finrank ℝ H),
      StronglyMeasurable[m] (fun ω ↦ ⟪b i, gradf (M ω)⟫_ℝ) := by
    intro i
    let φ : ℕ → Ω → ℝ := fun n ω ↦
      (1 / ((n : ℝ) + 1))⁻¹ * (f (M ω + (1 / ((n : ℝ) + 1)) • b i) - f (M ω))
    have hφ_sm : ∀ n : ℕ, StronglyMeasurable[m] (φ n) := fun n ↦
      (by fun_prop : Continuous fun x : H ↦
        (1 / ((n : ℝ) + 1))⁻¹ * (f (x + (1 / ((n : ℝ) + 1)) • b i) - f x)).comp_stronglyMeasurable
        hM
    have hφ_tendsto : Tendsto φ atTop (𝓝 (fun ω ↦ ⟪b i, gradf (M ω)⟫_ℝ)) := by
      rw [tendsto_pi_nhds]
      intro ω
      have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf (M ω)))
          (M ω + (0 : ℝ) • b i) := by simpa using (hf_grad (M ω)).hasFDerivAt
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (M ω + s • b i)) ⟪gradf (M ω), b i⟫_ℝ 0 := by
        convert hf0.comp_hasDerivAt 0 (hasDerivAt_add_smul (M ω) (b i)) using 1 <;> rfl
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity))
      rw [real_inner_comm]
      simpa [φ, Function.comp_def, smul_eq_mul] using hcomp.tendsto_slope_zero.comp hinv
    exact stronglyMeasurable_of_tendsto atTop hφ_sm hφ_tendsto
  have hsum : (fun ω ↦ gradf (M ω)) =
      fun ω ↦ ∑ i : Fin (Module.finrank ℝ H), ⟪b i, gradf (M ω)⟫_ℝ • b i := by
    ext ω; exact (b.sum_repr' (gradf (M ω))).symm
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)

omit [CompleteSpace H] in
private lemma integrable_inner_of_integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → H} (hY : Integrable Y P) (hZ_sm : StronglyMeasurable Z)
    {C : ℝ} (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, Z ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.prodMk hZ_sm.aestronglyMeasurable)
  refine Integrable.mono' (hY.norm.const_mul C) hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |⟪Y ω, Z ω⟫_ℝ| ≤ ‖Y ω‖ * ‖Z ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Y ω‖ * C := mul_le_mul_of_nonneg_left (hZ_bdd ω) (norm_nonneg _)
    _ = C * ‖Y ω‖ := by ring

private lemma integrable_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Stochastic biased delayed OGD expected regret bound**: in a finite-dimensional real Hilbert
space `H`, for convex differentiable losses `f t` with gradients `gradf t`, adapted trajectories
with conditional gradient bias `‖P[g t | F t] ω - gradf t (M t ω)‖ ≤ ε` almost surely, and
bounded stochastic gradients `‖g t ω‖ ≤ G`, expected regret satisfies
`∫ ω, ∑ t < T, (f t (M t ω) - f t Mstar) ∂P ≤`
`2 * ε * R * T + 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T`. -/
theorem integral_sum_sub_delayedOGDTraj_le [FiniteDimensional ℝ H]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ t, F t ≤ m₀)
    (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (f : ℕ → H → ℝ) (gradf : ℕ → H → H)
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_grad : ∀ t x, HasGradientAt (f t) (gradf t x) x)
    (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (hη : 0 < η) (h : ℕ) (g : ℕ → Ω → H)
    (hg_int : ∀ t, Integrable (g t) P)
    {G : ℝ} (hg_bdd : ∀ t ω, ‖g t ω‖ ≤ G)
    {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (Mstar : H) (hMstar : Mstar ∈ K)
    {ε : ℝ}
    (hbias : ∀ t, ∀ᵐ ω ∂P,
      ‖P[g t | F t] ω -
        gradf t (delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t)‖ ≤ ε)
    (hmeas : ∀ t,
      StronglyMeasurable[F t]
        (fun ω ↦ delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t))
    (T : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range T,
      (f t (delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t) - f t Mstar)) ∂P ≤
      2 * ε * R * T + 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T := by
  let M : ℕ → Ω → H := fun t ω ↦ delayedOGDTraj K M₀ η h (fun s ↦ g s ω) t
  have hM_mem : ∀ t ω, M t ω ∈ K := fun t ω ↦
    delayedOGDTraj_mem K hKne hKc hKconv M₀ hM₀ η h (fun s ↦ g s ω) t
  have hR_nonneg : 0 ≤ R := (norm_nonneg Mstar).trans (hR Mstar hMstar)
  have hM_sub_norm : ∀ t ω, ‖M t ω - Mstar‖ ≤ 2 * R := fun t ω ↦
    (norm_sub_le (M t ω) Mstar).trans (by linarith [hR (M t ω) (hM_mem t ω), hR Mstar hMstar])
  have hε_nonneg : 0 ≤ ε := by
    have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω₀, hω₀⟩ := (hbias 0).exists
    exact (norm_nonneg _).trans hω₀
  have h_det : ∀ ω : Ω, ∑ t ∈ Finset.range T, ⟪g t ω, M t ω - Mstar⟫_ℝ ≤
      2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T := fun ω ↦
    sum_inner_delayedOGDTraj_sub_le K hKne hKc hKconv M₀ hM₀ η hη h
      (fun s ↦ g s ω) (fun s ↦ hg_bdd s ω) hR Mstar hMstar T
  have h_ptwise : ∀ ω : Ω,
      ∑ t ∈ Finset.range T, (f t (M t ω) - f t Mstar) ≤
        ∑ t ∈ Finset.range T, ⟪g t ω, M t ω - Mstar⟫_ℝ +
          ∑ t ∈ Finset.range T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ := by
    intro ω; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hconv := sub_le_inner_of_convexOn_hasGradientAt (hf_conv t) (hf_grad t) (M t ω) Mstar
    have hsplit : ⟪gradf t (M t ω), M t ω - Mstar⟫_ℝ =
        ⟪g t ω, M t ω - Mstar⟫_ℝ + ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hφ_int : ∀ t : ℕ, Integrable (fun ω ↦ f t (M t ω) - f t Mstar) P := by
    intro t
    have hf_cont : Continuous (f t) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hf_grad t z).differentiableAt.continuousAt
    have hsm : StronglyMeasurable (fun ω ↦ f t (M t ω) - f t Mstar) :=
      (hf_cont.sub continuous_const).comp_stronglyMeasurable ((hmeas t).mono (hF t))
    obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : H) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ hf_cont.continuousOn
    obtain ⟨zmin, _, hzmin⟩ := (isCompact_closedBall (0 : H) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ hf_cont.continuousOn
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (max |f t zmax - f t Mstar| |f t zmin - f t Mstar|) (Eventually.of_forall fun ω ↦ ?_)
    have hMx : M t ω ∈ Metric.closedBall (0 : H) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR (M t ω) (hM_mem t ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sub_le_sub_right (hzmax hMx) (f t Mstar),
      sub_le_sub_right (hzmin hMx) (f t Mstar), neg_le_abs (f t zmin - f t Mstar),
      le_abs_self (f t zmax - f t Mstar),
      le_max_left |f t zmax - f t Mstar| |f t zmin - f t Mstar|,
      le_max_right |f t zmax - f t Mstar| |f t zmin - f t Mstar|]
  have hgrad_sm : ∀ t : ℕ, StronglyMeasurable[F t] (fun ω ↦ gradf t (M t ω)) := fun t ↦
    stronglyMeasurable_gradient_comp (hf_grad t) (hmeas t)
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω ↦ gradf t (M t ω)) P := by
    intro t
    obtain ⟨C, hC⟩ := norm_gradient_le_of_convexOn_closedBall (hf_conv t) (hf_grad t) hR_nonneg
    refine Integrable.of_bound ((hgrad_sm t).mono (hF t)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ hC (M t ω) ?_)
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR (M t ω) (hM_mem t ω)
  have hY_int : ∀ t : ℕ, Integrable (fun ω ↦ gradf t (M t ω) - g t ω) P := fun t ↦
    (hgrad_int t).sub (hg_int t)
  have hYZ_int : ∀ t : ℕ, Integrable (fun ω ↦ ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) P :=
    fun t ↦ integrable_inner_of_integrable_bdd (hY_int t)
      (((hmeas t).mono (hF t)).sub stronglyMeasurable_const) (hM_sub_norm t)
  have hgZ_int : ∀ t : ℕ, Integrable (fun ω ↦ ⟪g t ω, M t ω - Mstar⟫_ℝ) P := fun t ↦
    integrable_inner_of_integrable_bdd (hg_int t)
      (((hmeas t).mono (hF t)).sub stronglyMeasurable_const) (hM_sub_norm t)
  have hbias_int : ∀ t : ℕ,
      ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P ≤ 2 * ε * R := by
    intro t
    have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
      ((hmeas t).sub stronglyMeasurable_const) (hYZ_int t) (hY_int t)
    have hsub_ce : P[fun ω ↦ gradf t (M t ω) - g t ω | F t] =ᵐ[P]
        fun ω ↦ gradf t (M t ω) - P[g t | F t] ω := by
      have h1 := condExp_sub (hgrad_int t) (hg_int t) (F t)
      change P[fun ω ↦ gradf t (M t ω) - g t ω | F t] =ᵐ[P]
        (fun ω ↦ P[fun ω' ↦ gradf t (M t ω') | F t] ω - P[g t | F t] ω) at h1
      have h2 := condExp_of_stronglyMeasurable (hF t) (hgrad_sm t) (hgrad_int t)
      filter_upwards [h1] with ω hω; simpa [h2] using hω
    have hae_le : (fun ω ↦ ⟪P[fun ω' ↦ gradf t (M t ω') - g t ω' | F t] ω, M t ω - Mstar⟫_ℝ) ≤ᵐ[P]
        fun _ ↦ 2 * ε * R := by
      filter_upwards [hsub_ce, hbias t] with ω hω_ce hω_b
      rw [hω_ce]
      calc
        ⟪gradf t (M t ω) - P[g t | F t] ω, M t ω - Mstar⟫_ℝ
            ≤ ‖gradf t (M t ω) - P[g t | F t] ω‖ * ‖M t ω - Mstar‖ := real_inner_le_norm _ _
        _ = ‖P[g t | F t] ω - gradf t (M t ω)‖ * ‖M t ω - Mstar‖ := by rw [norm_sub_rev]
        _ ≤ ε * (2 * R) := mul_le_mul hω_b (hM_sub_norm t ω) (norm_nonneg _) hε_nonneg
        _ = 2 * ε * R := by ring
    have hint_ce := integrable_inner_of_integrable_bdd
      (integrable_condExp (μ := P) (m := F t) (f := fun ω' ↦ gradf t (M t ω') - g t ω'))
      (((hmeas t).mono (hF t)).sub stronglyMeasurable_const) (hM_sub_norm t)
    calc
      ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P
          = ∫ ω, P[fun ω' ↦ ⟪gradf t (M t ω') - g t ω', M t ω' - Mstar⟫_ℝ | F t] ω ∂P :=
        (integral_condExp (hF t)).symm
      _ = ∫ ω, ⟪P[fun ω' ↦ gradf t (M t ω') - g t ω' | F t] ω, M t ω - Mstar⟫_ℝ ∂P :=
        integral_congr_ae hpull
      _ ≤ ∫ _ : Ω, (2 * ε * R : ℝ) ∂P := integral_mono_ae hint_ce (integrable_const _) hae_le
      _ = 2 * ε * R := by simp
  have hsum_phi := integrable_finset_sum_fun (Finset.range T) fun t _ ↦ hφ_int t
  have hsum_det_int := integrable_finset_sum_fun (Finset.range T) fun t _ ↦ hgZ_int t
  have hsum_yz_int := integrable_finset_sum_fun (Finset.range T) fun t _ ↦ hYZ_int t
  calc
    ∫ ω, (∑ t ∈ Finset.range T, (f t (M t ω) - f t Mstar)) ∂P
        ≤ ∫ ω, ((∑ t ∈ Finset.range T, ⟪g t ω, M t ω - Mstar⟫_ℝ) +
            ∑ t ∈ Finset.range T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) ∂P :=
      integral_mono hsum_phi (hsum_det_int.add hsum_yz_int) h_ptwise
    _ = (∫ ω, (∑ t ∈ Finset.range T, ⟪g t ω, M t ω - Mstar⟫_ℝ) ∂P) +
          ∫ ω, (∑ t ∈ Finset.range T, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ) ∂P :=
      integral_add hsum_det_int hsum_yz_int
    _ ≤ (2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T) +
          ∑ t ∈ Finset.range T, ∫ ω, ⟪gradf t (M t ω) - g t ω, M t ω - Mstar⟫_ℝ ∂P := by
      have h1 : ∫ ω, (∑ t ∈ Finset.range T, ⟪g t ω, M t ω - Mstar⟫_ℝ) ∂P ≤
          2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T :=
        (integral_mono hsum_det_int (integrable_const _) h_det).trans_eq (by simp)
      have h2 := integral_finset_sum_fun (Finset.range T) fun t _ ↦ hYZ_int t
      linarith
    _ ≤ (2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T) + ∑ _t ∈ Finset.range T, (2 * ε * R) := by
      gcongr with t _; exact hbias_int t
    _ = 2 * ε * R * T + 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end StochasticDelayedOGD

end PaperLib.Optimization

end

/-! ### Non-vacuity and delay-sharpness examples on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open PaperLib.Optimization

private noncomputable def e₀2D : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e₀2D : ‖e₀2D‖ = 1 := by simp [e₀2D]

private lemma inner_e₀2D : ⟪e₀2D, e₀2D⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₀2D, one_pow]

private lemma convexProj_closedBall_smul_single {R c : ℝ} (hR : 0 < R) (hc : R ≤ c) :
    convexProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (c • e₀2D) = R • e₀2D := by
  set K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  have hKne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hRe₀ : R • e₀2D ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      norm_e₀2D, mul_one]
  set w := convexProj K (c • e₀2D)
  have hw_norm : ‖w‖ ≤ R := by
    have hw_mem := convexProj_mem hKne Metric.isClosed_closedBall (convex_closedBall 0 R) (c • e₀2D)
    rwa [Metric.mem_closedBall, dist_zero_right] at hw_mem
  have hproj := norm_convexProj_sub_sq_add_norm_sq_le hKne Metric.isClosed_closedBall
    (convex_closedBall 0 R) (c • e₀2D) hRe₀
  have hce_Re : ‖c • e₀2D - R • e₀2D‖ ^ 2 = (c - R) ^ 2 := by
    rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc), norm_e₀2D, mul_one]
  have hrev_le : c - R ≤ ‖w - c • e₀2D‖ := by
    rw [norm_sub_rev]
    have h1 := norm_sub_norm_le (c • e₀2D) w
    have h2 : ‖c • e₀2D‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg (hR.le.trans hc), norm_e₀2D, mul_one]
    linarith
  have hsq_ge : (c - R) ^ 2 ≤ ‖w - c • e₀2D‖ ^ 2 :=
    sq_le_sq' (by linarith [sub_nonneg.mpr hc, norm_nonneg (w - c • e₀2D)]) hrev_le
  have hw_diff_sq : ‖w - R • e₀2D‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (sq_eq_zero_iff.mp (le_antisymm hw_diff_sq (sq_nonneg _))).le)

/-- **Non-vacuity and delay-sharpness example on `EuclideanSpace ℝ (Fin 2)`**:
1. On the closed unit disk `K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with delay
   `h = 1`, step size `η = 3 / 4`, linear loss `f t x = -⟪e₀, x⟫_ℝ`, and exact deterministic
   gradient `g t = -e₀`, the trajectory exhibits both interior (`(3 / 4) • e₀`) and boundary
   (`e₀`) projections and satisfies both `sum_inner_delayedOGDTraj_sub_le` and
   `integral_sum_sub_delayedOGDTraj_le` (with `ε = 0`).
2. **Delay sharpness**: on `K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)` with
   delay `h = 4`, step size `η = 1 / 4`, gradient bound `G = 1`, and horizon `T = 5`, all hypotheses
   of `sum_inner_delayedOGDTraj_sub_le` hold, the exact regret equals `5 / 4`, and it strictly
   exceeds the undelayed (`h = 0`) bound `2 * R ^ 2 / η + η * (0 + 1 / 2) * G ^ 2 * T = 9 / 8`. -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let M₁ := delayedOGDTraj K₁ 0 (3 / 4) 1 (fun _ ↦ -e₀)
    let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 4)
    let M₂ := delayedOGDTraj K₂ 0 (1 / 4) 4 (fun _ ↦ -e₀)
    (M₁ 2 = (3 / 4 : ℝ) • e₀ ∧ M₁ 3 = e₀ ∧
      ∑ t ∈ Finset.range 4, ⟪-e₀, M₁ t - e₀⟫_ℝ ≤
        2 * (1 : ℝ) ^ 2 / (3 / 4) + (3 / 4) * ((1 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 4 ∧
      ∫ _ : Unit, (∑ t ∈ Finset.range 4, (-⟪e₀, M₁ t⟫_ℝ - (-⟪e₀, e₀⟫_ℝ))) ∂(Measure.dirac ()) ≤
        2 * (0 : ℝ) * 1 * 4 + 2 * (1 : ℝ) ^ 2 / (3 / 4) +
          (3 / 4) * ((1 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 4) ∧
    (∑ t ∈ Finset.range 5, ⟪-e₀, M₂ t - (1 / 4 : ℝ) • e₀⟫_ℝ = 5 / 4 ∧
      2 * (1 / 4 : ℝ) ^ 2 / (1 / 4) + (1 / 4) * ((0 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 5 <
        ∑ t ∈ Finset.range 5, ⟪-e₀, M₂ t - (1 / 4 : ℝ) • e₀⟫_ℝ) := by
  change (let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let M₁ := delayedOGDTraj K₁ 0 (3 / 4) 1 (fun _ ↦ -e₀2D)
    let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 4)
    let M₂ := delayedOGDTraj K₂ 0 (1 / 4) 4 (fun _ ↦ -e₀2D)
    (M₁ 2 = (3 / 4 : ℝ) • e₀2D ∧ M₁ 3 = e₀2D ∧
      ∑ t ∈ Finset.range 4, ⟪-e₀2D, M₁ t - e₀2D⟫_ℝ ≤
        2 * (1 : ℝ) ^ 2 / (3 / 4) + (3 / 4) * ((1 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 4 ∧
      ∫ _ : Unit,
          (∑ t ∈ Finset.range 4, (-⟪e₀2D, M₁ t⟫_ℝ - (-⟪e₀2D, e₀2D⟫_ℝ))) ∂(Measure.dirac ()) ≤
        2 * (0 : ℝ) * 1 * 4 + 2 * (1 : ℝ) ^ 2 / (3 / 4) +
          (3 / 4) * ((1 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 4) ∧
    (∑ t ∈ Finset.range 5, ⟪-e₀2D, M₂ t - (1 / 4 : ℝ) • e₀2D⟫_ℝ = 5 / 4 ∧
      2 * (1 / 4 : ℝ) ^ 2 / (1 / 4) + (1 / 4) * ((0 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 5 <
        ∑ t ∈ Finset.range 5, ⟪-e₀2D, M₂ t - (1 / 4 : ℝ) • e₀2D⟫_ℝ))
  let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hK₁ne : K₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK₁R : ∀ x ∈ K₁, ‖x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have he₀_mem : e₀2D ∈ K₁ := by simp [K₁, norm_e₀2D]
  let M₁ := delayedOGDTraj K₁ 0 (3 / 4) 1 (fun _ ↦ -e₀2D)
  have hM₁1 : M₁ 1 = 0 := by
    dsimp only [M₁]; rw [delayedOGDTraj_succ, delayedOGDStep_def, delayedOGDTraj_zero]
    split_ifs with h
    · omega
    · rw [smul_zero, sub_zero]
      exact convexProj_eq_self_of_mem (convex_closedBall 0 1)
        (Metric.mem_closedBall_self zero_le_one)
  have h34_mem : (3 / 4 : ℝ) • e₀2D ∈ K₁ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_e₀2D]; norm_num
  have hM₁2 : M₁ 2 = (3 / 4 : ℝ) • e₀2D := by
    rw [show M₁ 2 = delayedOGDStep K₁ (3 / 4) 1 (fun _ ↦ -e₀2D) 1 (M₁ 1) from rfl,
      hM₁1, delayedOGDStep_def]
    split_ifs with h
    · rw [show (0 : EuclideanSpace ℝ (Fin 2)) - (3 / 4 : ℝ) • (-e₀2D) = (3 / 4 : ℝ) • e₀2D by
        rw [smul_neg, sub_neg_eq_add, zero_add]]
      exact convexProj_eq_self_of_mem (convex_closedBall 0 1) h34_mem
    · omega
  have hM₁3 : M₁ 3 = e₀2D := by
    rw [show M₁ 3 = delayedOGDStep K₁ (3 / 4) 1 (fun _ ↦ -e₀2D) 2 (M₁ 2) from rfl,
      hM₁2, delayedOGDStep_def]
    split_ifs with h
    · rw [show (3 / 4 : ℝ) • e₀2D - (3 / 4 : ℝ) • (-e₀2D) = (3 / 2 : ℝ) • e₀2D by
        rw [smul_neg, sub_neg_eq_add, ← add_smul]; norm_num]
      simpa using convexProj_closedBall_smul_single (R := 1) (c := 3 / 2) zero_lt_one (by norm_num)
    · omega
  have hreg₁ := sum_inner_delayedOGDTraj_sub_le K₁ hK₁ne Metric.isClosed_closedBall
    (convex_closedBall 0 1) 0 (Metric.mem_closedBall_self zero_le_one) (3 / 4) (by norm_num)
    1 (fun _ ↦ -e₀2D) (fun _ ↦ by simp [norm_e₀2D] : ∀ _ : ℕ, ‖-e₀2D‖ ≤ (1 : ℝ))
    hK₁R e₀2D he₀_mem 4
  have hstoch₁ :
      ∫ _ : Unit,
          (∑ t ∈ Finset.range 4, (-⟪e₀2D, M₁ t⟫_ℝ - (-⟪e₀2D, e₀2D⟫_ℝ))) ∂(Measure.dirac ()) ≤
        2 * (0 : ℝ) * 1 * 4 + 2 * (1 : ℝ) ^ 2 / (3 / 4) +
          (3 / 4) * ((1 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 4 := by
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -⟪e₀2D, x⟫_ℝ
    have hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t) := fun _ ↦
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [f, smul_eq_mul, inner_add_right, real_inner_smul_right]; linarith⟩
    have hf_grad : ∀ t x, HasGradientAt (f t) (-e₀2D) x := by
      intro t x
      rw [show f t = fun y ↦ ⟪-e₀2D, y⟫_ℝ from funext fun y ↦ by simp [f, inner_neg_left]]
      have hfd : HasFDerivAt (fun y ↦ ⟪-e₀2D, y⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-e₀2D)) x := by
        convert (innerSL ℝ (-e₀2D)).hasFDerivAt (x := x) using 1 <;> rfl
      exact hasGradientAt_iff_hasFDerivAt.mpr hfd
    have hce : (Measure.dirac ())[fun _ : Unit ↦ -e₀2D | ⊤] = fun _ : Unit ↦ -e₀2D :=
      condExp_of_stronglyMeasurable le_rfl stronglyMeasurable_const (integrable_const _)
    exact integral_sum_sub_delayedOGDTraj_le (m₀ := ⊤) (Measure.dirac ())
      (fun _ ↦ ⊤) (fun _ ↦ le_rfl) K₁ hK₁ne Metric.isClosed_closedBall (convex_closedBall 0 1)
      f (fun _ _ ↦ -e₀2D) hf_conv hf_grad 0 (Metric.mem_closedBall_self zero_le_one)
      (3 / 4) (by norm_num) 1 (fun _ _ ↦ -e₀2D) (fun _ ↦ integrable_const _)
      (fun _ _ ↦ by simp [norm_e₀2D] : ∀ (_ : ℕ) (_ : Unit), ‖-e₀2D‖ ≤ (1 : ℝ))
      hK₁R e₀2D he₀_mem (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [hce])
      (fun _ ↦ stronglyMeasurable_const) 4
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 4)
  let M₂ := delayedOGDTraj K₂ 0 (1 / 4) 4 (fun _ ↦ -e₀2D)
  have hM₂_zero : ∀ t ≤ 4, M₂ t = 0 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [show M₂ (k + 1) = delayedOGDStep K₂ (1 / 4) 4 (fun _ ↦ -e₀2D) k (M₂ k) from rfl,
        ih (Nat.le_of_succ_le ht), delayedOGDStep_def]
      split_ifs with h
      · omega
      · rw [smul_zero, sub_zero]
        exact convexProj_eq_self_of_mem (convex_closedBall 0 (1 / 4))
          (Metric.mem_closedBall_self (by norm_num))
  have hsum₂ : ∑ t ∈ Finset.range 5, ⟪-e₀2D, M₂ t - (1 / 4 : ℝ) • e₀2D⟫_ℝ = 5 / 4 := by
    have hterm : ∀ t ∈ Finset.range 5, ⟪-e₀2D, M₂ t - (1 / 4 : ℝ) • e₀2D⟫_ℝ = (1 / 4 : ℝ) := by
      intro t ht; rw [Finset.mem_range] at ht
      rw [hM₂_zero t (by omega), zero_sub, inner_neg_left, inner_neg_right, neg_neg,
        inner_smul_right, inner_e₀2D, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hsharp : 2 * (1 / 4 : ℝ) ^ 2 / (1 / 4) + (1 / 4) * ((0 : ℕ) + 1 / 2) * (1 : ℝ) ^ 2 * 5 <
      ∑ t ∈ Finset.range 5, ⟪-e₀2D, M₂ t - (1 / 4 : ℝ) • e₀2D⟫_ℝ := by
    rw [hsum₂]; norm_num
  exact ⟨⟨hM₁2, hM₁3, hreg₁, hstoch₁⟩, ⟨hsum₂, hsharp⟩⟩

end Witnesses
