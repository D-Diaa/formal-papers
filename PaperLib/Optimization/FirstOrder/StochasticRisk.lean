/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stochastic Convex Optimization Excess Risk and Heavy-Tailed Subgradient Moments

Reusable definitions and structural theorems for stochastic convex optimization on real inner
product spaces: minimum population risk, expected excess risk for measure-valued and
seed-randomized learning algorithms, quadratic-regularized empirical risk and its strong
convexity, and a three-tier hierarchy of heavy-tailed stochastic subgradient moment conditions
(uniform, pointwise, and coordinatewise) together with Lyapunov moment monotonicity, population
risk Lipschitz continuity, and non-vacuity / separation witnesses.

## Main declarations

- **Minimum population risk, excess risk, and regularized empirical risk**:
  `Optimization.minPopulationRisk`, `Optimization.minPopulationRisk_le`,
  `Optimization.le_minPopulationRisk`, `Optimization.excessRisk`,
  `Optimization.excessRisk_eq_integral_sub`, `Optimization.excessRisk_nonneg`,
  `Optimization.seedExcessRisk`, `Optimization.seedExcessRisk_eq_excessRisk`,
  `Optimization.seedExcessRisk_nonneg`,
  `Optimization.regEmpiricalRisk`, `Optimization.regEmpiricalRisk_zero`,
  `Optimization.convexOn_empiricalRisk`, `Optimization.strongConvexOn_regEmpiricalRisk`,
  `Optimization.convexOn_populationRisk`, `Optimization.strongConvexOn_populationRisk`.
- **Pointwise subgradient supremum and heavy-tailed moment conditions**:
  `Optimization.subgradSupNormPow`, `Optimization.subgradSupNormPow_nonneg`,
  `Optimization.norm_rpow_le_subgradSupNormPow`,
  `Optimization.subgradSupNormPow_le_of_forall_norm_le`,
  `Optimization.HasUniformSubgradMoment`, `Optimization.HasPointwiseSubgradMoment`,
  `Optimization.HasCoordSubgradMoment`.
- **Hierarchy, monotonicity, and regularity theorems**:
  `Optimization.HasUniformSubgradMoment.hasPointwiseSubgradMoment`,
  `Optimization.hasUniformSubgradMoment_of_uniform_bound`,
  `Optimization.HasUniformSubgradMoment.abs_populationRisk_sub_le`,
  `Optimization.HasPointwiseSubgradMoment.lower_moment`,
  `Optimization.HasUniformSubgradMoment.lower_moment`,
  `Optimization.HasCoordSubgradMoment.lower_moment`,
  `Optimization.HasCoordSubgradMoment.integral_norm_grad_sub_rpow_le`,
  `Optimization.HasCoordSubgradMoment.integral_norm_grad_rpow_le`,
  `Optimization.HasCoordSubgradMoment.hasPointwiseSubgradMoment`.
- **Non-vacuity and separation witnesses**:
  `Optimization.exists_hasUniformSubgradMoment_linear`,
  `Optimization.exists_hasCoordSubgradMoment_linear`,
  `Optimization.exists_not_hasUniformSubgradMoment`.
-/

public section

open MeasureTheory Set BigOperators
open scoped InnerProductSpace ENNReal NNReal

namespace Optimization

/-! ### Private analytic helpers -/

private lemma rpow_le_one_add_of_nonneg {y θ : ℝ} (hy : 0 ≤ y) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    y ^ θ ≤ 1 + y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have h1 : y ^ θ ≤ 1 ^ θ := Real.rpow_le_rpow hy hy1 hθ0.le
    rw [Real.one_rpow] at h1
    linarith
  · have h1 : y ^ θ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hθ1
    rw [Real.rpow_one] at h1
    linarith

private lemma integrable_rpow_of_integrable {X : Type*} [MeasurableSpace X] {D : Measure X}
    [IsProbabilityMeasure D] {Y : X → ℝ} (hY0 : ∀ x, 0 ≤ Y x) (hY : Integrable Y D)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun x ↦ (Y x) ^ θ) D := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (Y x) ^ θ) D :=
    (Real.continuous_rpow_const hθ0.le).comp_aestronglyMeasurable hY.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hY).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY0 x) θ)]
  exact rpow_le_one_add_of_nonneg (hY0 x) hθ0 hθ1

private lemma integral_rpow_le_rpow_integral {X : Type*} [MeasurableSpace X] {D : Measure X}
    [IsProbabilityMeasure D] {Y : X → ℝ} (hY0 : ∀ x, 0 ≤ Y x) (hY : Integrable Y D)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ x, (Y x) ^ θ ∂D ≤ (∫ x, Y x ∂D) ^ θ := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθlt
  · simp [Real.rpow_one]
  set M : ℝ := ∫ x, Y x ∂D
  have hM0 : 0 ≤ M := integral_nonneg hY0
  rcases eq_or_lt_of_le hM0 with hMeq | hMpos
  · have hYae : Y =ᵐ[D] 0 :=
      (integral_eq_zero_iff_of_nonneg hY0 hY).mp hMeq.symm
    have hpow_ae : (fun x ↦ (Y x) ^ θ) =ᵐ[D] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hYae] with x hx
      simp [hx, Real.zero_rpow hθ0.ne']
    rw [integral_congr_ae hpow_ae, integral_zero, ← hMeq, Real.zero_rpow hθ0.ne']
  · have hbound : ∀ x, (Y x) ^ θ ≤ M ^ θ * (θ * (Y x / M) + (1 - θ)) := fun x ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.mpr hθlt.le)
        (div_nonneg (hY0 x) hM0) zero_le_one (by ring : θ + (1 - θ) = 1)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (hY0 x) hM0] at hgm
      have hMpow : 0 < M ^ θ := Real.rpow_pos_of_pos hMpos θ
      have hdiv := (div_le_iff₀ hMpow).mp hgm
      linarith [mul_comm (M ^ θ) (θ * (Y x / M) + (1 - θ))]
    have hint_lhs : Integrable (fun x ↦ (Y x) ^ θ) D :=
      integrable_rpow_of_integrable hY0 hY hθ0 hθ1
    have hint_rhs : Integrable (fun x ↦ M ^ θ * (θ * (Y x / M) + (1 - θ))) D :=
      (((hY.div_const M).const_mul θ).add (integrable_const (1 - θ))).const_mul (M ^ θ)
    calc ∫ x, (Y x) ^ θ ∂D
        ≤ ∫ x, M ^ θ * (θ * (Y x / M) + (1 - θ)) ∂D :=
          integral_mono hint_lhs hint_rhs hbound
      _ = M ^ θ * ∫ x, (θ * (Y x / M) + (1 - θ)) ∂D := integral_const_mul _ _
      _ = M ^ θ * ((∫ x, θ * (Y x / M) ∂D) + ∫ _, (1 - θ) ∂D) := by
          rw [integral_add ((hY.div_const M).const_mul θ) (integrable_const _)]
      _ = M ^ θ * (θ * (M / M) + (1 - θ)) := by
          rw [integral_const_mul, integral_div, integral_const]
          simp [M]
      _ = M ^ θ := by
          rw [div_self hMpos.ne', mul_one]
          ring

private lemma add_rpow_le_two_rpow_mul {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ k) := convexOn_rpow hk
  have hhalf := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hhalf
  have hrewrite : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hrewrite, Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at hhalf
  have h2k : 0 < (2 : ℝ) ^ k := Real.rpow_pos_of_pos two_pos k
  have hmul : (a + b) ^ k ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k) := by
    have h := (div_le_iff₀ h2k).mp hhalf
    linarith [mul_comm ((2 : ℝ) ^ k) ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k)]
  have h2split : (2 : ℝ) ^ k * (1 / 2 : ℝ) = (2 : ℝ) ^ (k - 1) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
    ring
  calc (a + b) ^ k
      ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k) := hmul
    _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ)) * (a ^ k + b ^ k) := by ring
    _ = (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by rw [h2split]

private lemma sum_rpow_le_card_rpow_mul_sum {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) {p : ℝ} (hp : 1 ≤ p) :
    (∑ j : ι, a j) ^ p ≤ (Fintype.card ι : ℝ) ^ (p - 1) * ∑ j : ι, (a j) ^ p := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    simp [Real.zero_rpow hp0]
  · have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
    have hw0 : ∀ j ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hdpos.le
    have hw1 : ∑ _j ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
      simp [hdpos.ne']
    have hj := hconv.map_sum_le hw0 hw1 (fun j _ ↦ ha j)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    rw [Real.mul_rpow (inv_nonneg.mpr hdpos.le) (Finset.sum_nonneg fun j _ ↦ ha j),
      Real.inv_rpow hdpos.le] at hj
    have hdp : 0 < (Fintype.card ι : ℝ) ^ p := Real.rpow_pos_of_pos hdpos p
    have hmul : (∑ j : ι, a j) ^ p ≤
        (Fintype.card ι : ℝ) ^ p * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (a j) ^ p) := by
      rwa [inv_mul_le_iff₀ hdp] at hj
    have hsplit : (Fintype.card ι : ℝ) ^ p * (Fintype.card ι : ℝ)⁻¹ =
        (Fintype.card ι : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub hdpos, Real.rpow_one, div_eq_mul_inv]
    calc (∑ j : ι, a j) ^ p
        ≤ (Fintype.card ι : ℝ) ^ p * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (a j) ^ p) := hmul
      _ = ((Fintype.card ι : ℝ) ^ p * (Fintype.card ι : ℝ)⁻¹) * ∑ j : ι, (a j) ^ p := by ring
      _ = (Fintype.card ι : ℝ) ^ (p - 1) * ∑ j : ι, (a j) ^ p := by rw [hsplit]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact hfa.add hft

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum_real t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hft, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] : Nonempty X := by
  by_contra h
  have : IsEmpty X := not_nonempty_iff.mp h
  have h1 : D Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
  exact zero_ne_one h1

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Set E} (hW : Convex ℝ W) (lam : ℝ) (w₀ : E) :
    StrongConvexOn W lam (fun w : E ↦ (lam / 2) * ‖w - w₀‖ ^ 2) := by
  refine ⟨hW, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a • x + b • y - w₀ = a • (x - w₀) + b • (y - w₀) := by
    calc a • x + b • y - w₀
        = a • x + b • y - (a + b) • w₀ := by rw [hab, one_smul]
      _ = a • (x - w₀) + b • (y - w₀) := by module
  have hdiff : x - y = (x - w₀) - (y - w₀) := by abel
  have hsq1 : ‖a • (x - w₀) + b • (y - w₀)‖ ^ 2 =
      a ^ 2 * ‖x - w₀‖ ^ 2 + 2 * a * b * ⟪x - w₀, y - w₀⟫_ℝ + b ^ 2 * ‖y - w₀‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hsq2 : ‖(x - w₀) - (y - w₀)‖ ^ 2 =
      ‖x - w₀‖ ^ 2 - 2 * ⟪x - w₀, y - w₀⟫_ℝ + ‖y - w₀‖ ^ 2 := norm_sub_sq_real _ _
  have heq : (lam / 2) * ‖a • x + b • y - w₀‖ ^ 2 =
      a * ((lam / 2) * ‖x - w₀‖ ^ 2) + b * ((lam / 2) * ‖y - w₀‖ ^ 2) -
        a * b * (lam / 2 * ‖x - y‖ ^ 2) := by
    rw [hcomb, hdiff, hsq1, hsq2]
    have ha' : a - a * b = a ^ 2 := by nlinarith
    have hb' : b - a * b = b ^ 2 := by nlinarith
    rw [← ha', ← hb']
    ring
  exact heq.le

private lemma eq_gradient_of_mem_hilbertSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {w v : H}
    (hd : DifferentiableAt ℝ g w) (hv : v ∈ hilbertSubdiff g w) :
    v = gradient g w := by
  have hgrad : HasGradientAt g (gradient g w) w := hd.hasGradientAt
  have hle : ∀ u : H, ⟪v - gradient g w, u⟫_ℝ ≤ 0 := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ w + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have hgrad0 : HasFDerivAt g (InnerProductSpace.toDual ℝ H (gradient g w))
        (w + (0 : ℝ) • u) := by
      simpa using hgrad.hasFDerivAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ g (w + t • u)) ⟪gradient g w, u⟫_ℝ 0 := by
      have hcomp := hgrad0.comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g (w + t • u) - g w))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪gradient g w, u⟫_ℝ) := by
      simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
    have hconst : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ⟪v, u⟫_ℝ ≤ t⁻¹ * (g (w + t • u) - g w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hsub := mem_hilbertSubdiff_iff.mp hv (w + t • u)
      rw [add_sub_cancel_left, real_inner_smul_right] at hsub
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ htpos).mpr (by linarith)
    have hlim : ⟪v, u⟫_ℝ ≤ ⟪gradient g w, u⟫_ℝ :=
      ge_of_tendsto hslope hconst
    rw [inner_sub_left]
    linarith
  have hnorm : ‖v - gradient g w‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hle (v - gradient g w)
  have hzero : ‖v - gradient g w‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (v - gradient g w)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ### 1. Minimum population risk, excess risk, and regularized empirical risk -/

section RiskAndRegularization

/-- Minimum population risk `inf_{w ∈ W} F(w)` of a loss `f` over a constraint set `W` under data
distribution `D`. -/
noncomputable def minPopulationRisk {E X : Type*} [MeasurableSpace X]
    (D : Measure X) (f : E → X → ℝ) (W : Set E) : ℝ :=
  sInf (ProbabilityTheory.populationRisk D f '' W)

/-- Definitional unfolding of `minPopulationRisk`. -/
theorem minPopulationRisk_def {E X : Type*} [MeasurableSpace X]
    (D : Measure X) (f : E → X → ℝ) (W : Set E) :
    minPopulationRisk D f W = sInf (ProbabilityTheory.populationRisk D f '' W) := by
  unfold minPopulationRisk; rfl

/-- The minimum population risk over `W` is at most the population risk at any feasible `w ∈ W`,
provided the population risk is bounded below on `W`. -/
theorem minPopulationRisk_le {E X : Type*} [MeasurableSpace X]
    {D : Measure X} {f : E → X → ℝ} {W : Set E}
    (hbdd : BddBelow (ProbabilityTheory.populationRisk D f '' W)) {w : E} (hw : w ∈ W) :
    minPopulationRisk D f W ≤ ProbabilityTheory.populationRisk D f w := by
  rw [minPopulationRisk_def]
  exact csInf_le hbdd ⟨w, hw, rfl⟩

/-- Any uniform lower bound on `ProbabilityTheory.populationRisk D f` over a nonempty set `W`
bounds `minPopulationRisk D f W` from below. -/
theorem le_minPopulationRisk {E X : Type*} [MeasurableSpace X]
    {D : Measure X} {f : E → X → ℝ} {W : Set E} {c : ℝ}
    (hW : W.Nonempty) (hc : ∀ w ∈ W, c ≤ ProbabilityTheory.populationRisk D f w) :
    c ≤ minPopulationRisk D f W := by
  rw [minPopulationRisk_def]
  refine le_csInf (hW.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hc w hw

/-- Expected excess population risk of a measure-valued learning algorithm
`A : (Fin n → X) → Measure E` over constraint set `W` on `n` i.i.d. samples from `D`. -/
noncomputable def excessRisk {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {n : ℕ}
    (D : Measure X) (f : E → X → ℝ) (W : Set E) (A : (Fin n → X) → Measure E) : ℝ :=
  (∫ S, (∫ w, ProbabilityTheory.populationRisk D f w ∂(A S))
      ∂(Measure.pi fun _ : Fin n ↦ D)) -
    minPopulationRisk D f W

/-- Definitional unfolding of `excessRisk`. -/
theorem excessRisk_def {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {n : ℕ}
    (D : Measure X) (f : E → X → ℝ) (W : Set E) (A : (Fin n → X) → Measure E) :
    excessRisk D f W A =
      (∫ S, (∫ w, ProbabilityTheory.populationRisk D f w ∂(A S))
          ∂(Measure.pi fun _ : Fin n ↦ D)) -
        minPopulationRisk D f W := by
  unfold excessRisk; rfl

/-- When `D` and every output distribution `A S` are probability measures and the inner and outer
risk expectations are integrable, `excessRisk` equals the expected pointwise excess risk. -/
theorem excessRisk_eq_integral_sub {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {n : ℕ}
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E}
    {A : (Fin n → X) → Measure E} [∀ S, IsProbabilityMeasure (A S)]
    (hint_in : ∀ S, Integrable (ProbabilityTheory.populationRisk D f) (A S))
    (hint_out : Integrable (fun S ↦ ∫ w, ProbabilityTheory.populationRisk D f w ∂(A S))
      (Measure.pi fun _ : Fin n ↦ D)) :
    excessRisk D f W A =
      ∫ S, (∫ w, (ProbabilityTheory.populationRisk D f w - minPopulationRisk D f W) ∂(A S))
        ∂(Measure.pi fun _ : Fin n ↦ D) := by
  rw [excessRisk_def]
  have hinner : ∀ S,
      ∫ w, (ProbabilityTheory.populationRisk D f w - minPopulationRisk D f W) ∂(A S) =
        (∫ w, ProbabilityTheory.populationRisk D f w ∂(A S)) -
          minPopulationRisk D f W := fun S ↦ by
    rw [integral_sub (hint_in S) (integrable_const _), integral_const]
    simp
  simp_rw [hinner]
  rw [integral_sub hint_out (integrable_const _), integral_const]
  simp

/-- Expected excess risk is nonnegative when `D` and every `A S` are probability measures, each
`A S` is almost everywhere supported on `W`, population risk is bounded below on `W`, and the
expectations are integrable. -/
theorem excessRisk_nonneg {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {n : ℕ}
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E}
    {A : (Fin n → X) → Measure E} [∀ S, IsProbabilityMeasure (A S)]
    (hbdd : BddBelow (ProbabilityTheory.populationRisk D f '' W))
    (hsupp : ∀ S, ∀ᵐ w ∂(A S), w ∈ W)
    (hint_in : ∀ S, Integrable (ProbabilityTheory.populationRisk D f) (A S))
    (hint_out : Integrable (fun S ↦ ∫ w, ProbabilityTheory.populationRisk D f w ∂(A S))
      (Measure.pi fun _ : Fin n ↦ D)) :
    0 ≤ excessRisk D f W A := by
  rw [excessRisk_eq_integral_sub hint_in hint_out]
  refine integral_nonneg fun S ↦ integral_nonneg_of_ae ?_
  filter_upwards [hsupp S] with w hw
  exact sub_nonneg.mpr (minPopulationRisk_le hbdd hw)

/-- Expected excess population risk of a seed-randomized learning algorithm
`A : (Fin n → X) → R → E` with internal randomness measure `μR`. -/
noncomputable def seedExcessRisk {E X R : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}
    (D : Measure X) (μR : Measure R) (f : E → X → ℝ) (W : Set E) (A : (Fin n → X) → R → E) : ℝ :=
  (∫ S, (∫ r, ProbabilityTheory.populationRisk D f (A S r) ∂μR)
      ∂(Measure.pi fun _ : Fin n ↦ D)) -
    minPopulationRisk D f W

/-- Definitional unfolding of `seedExcessRisk`. -/
theorem seedExcessRisk_def {E X R : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}
    (D : Measure X) (μR : Measure R) (f : E → X → ℝ) (W : Set E) (A : (Fin n → X) → R → E) :
    seedExcessRisk D μR f W A =
      (∫ S, (∫ r, ProbabilityTheory.populationRisk D f (A S r) ∂μR)
          ∂(Measure.pi fun _ : Fin n ↦ D)) -
        minPopulationRisk D f W := by
  unfold seedExcessRisk; rfl

/-- A seed-randomized algorithm has the same expected excess risk as its pushforward measure-valued
algorithm `S ↦ μR.map (A S)` under measurability. -/
theorem seedExcessRisk_eq_excessRisk {E X R : Type*}
    [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}
    {D : Measure X} {μR : Measure R} {f : E → X → ℝ} {W : Set E} {A : (Fin n → X) → R → E}
    (hA : ∀ S, AEMeasurable (A S) μR)
    (hF : ∀ S, AEStronglyMeasurable (ProbabilityTheory.populationRisk D f) (μR.map (A S))) :
    seedExcessRisk D μR f W A = excessRisk D f W (fun S ↦ μR.map (A S)) := by
  rw [seedExcessRisk_def, excessRisk_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  exact (integral_map (hA S) (hF S)).symm

/-- Expected excess risk of a seed-randomized algorithm is nonnegative when `D` and `μR` are
probability measures, outputs lie in `W` almost surely, population risk is bounded below on `W`,
and the inner and outer expectations are integrable. -/
theorem seedExcessRisk_nonneg {E X R : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}
    {D : Measure X} [IsProbabilityMeasure D] {μR : Measure R} [IsProbabilityMeasure μR]
    {f : E → X → ℝ} {W : Set E} {A : (Fin n → X) → R → E}
    (hbdd : BddBelow (ProbabilityTheory.populationRisk D f '' W))
    (hsupp : ∀ S, ∀ᵐ r ∂μR, A S r ∈ W)
    (hint_in : ∀ S, Integrable (fun r ↦ ProbabilityTheory.populationRisk D f (A S r)) μR)
    (hint_out : Integrable (fun S ↦ ∫ r, ProbabilityTheory.populationRisk D f (A S r) ∂μR)
      (Measure.pi fun _ : Fin n ↦ D)) :
    0 ≤ seedExcessRisk D μR f W A := by
  rw [seedExcessRisk_def]
  have hinner : ∀ S,
      ∫ r, (ProbabilityTheory.populationRisk D f (A S r) - minPopulationRisk D f W) ∂μR =
        (∫ r, ProbabilityTheory.populationRisk D f (A S r) ∂μR) -
          minPopulationRisk D f W := fun S ↦ by
    rw [integral_sub (hint_in S) (integrable_const _), integral_const]
    simp
  have heq : (∫ S, (∫ r, ProbabilityTheory.populationRisk D f (A S r) ∂μR)
        ∂(Measure.pi fun _ : Fin n ↦ D)) - minPopulationRisk D f W =
      ∫ S, (∫ r, (ProbabilityTheory.populationRisk D f (A S r) - minPopulationRisk D f W) ∂μR)
        ∂(Measure.pi fun _ : Fin n ↦ D) := by
    simp_rw [hinner]
    rw [integral_sub hint_out (integrable_const _), integral_const]
    simp
  rw [heq]
  refine integral_nonneg fun S ↦ integral_nonneg_of_ae ?_
  filter_upwards [hsupp S] with r hr
  exact sub_nonneg.mpr (minPopulationRisk_le hbdd hr)

/-- Quadratic-regularized empirical risk `F̂_S(w) + (lam / 2) * ‖w - w₀‖ ^ 2`. -/
noncomputable def regEmpiricalRisk {E X : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (f : E → X → ℝ) (S : Fin n → X) (lam : ℝ) (w₀ w : E) : ℝ :=
  PaperLib.ProbabilityTheory.empiricalRisk f w S + (lam / 2) * ‖w - w₀‖ ^ 2

/-- Definitional unfolding of `regEmpiricalRisk` as a function of the parameter `w`. -/
theorem regEmpiricalRisk_def {E X : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (f : E → X → ℝ) (S : Fin n → X) (lam : ℝ) (w₀ : E) :
    regEmpiricalRisk f S lam w₀ =
      fun w ↦ PaperLib.ProbabilityTheory.empiricalRisk f w S + (lam / 2) * ‖w - w₀‖ ^ 2 := by
  ext w; unfold regEmpiricalRisk; rfl

/-- Pointwise evaluation of `regEmpiricalRisk`. -/
@[simp, grind =] theorem regEmpiricalRisk_apply {E X : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (f : E → X → ℝ) (S : Fin n → X) (lam : ℝ) (w₀ w : E) :
    regEmpiricalRisk f S lam w₀ w =
      PaperLib.ProbabilityTheory.empiricalRisk f w S + (lam / 2) * ‖w - w₀‖ ^ 2 := by
  unfold regEmpiricalRisk; rfl

/-- With zero regularization parameter, `regEmpiricalRisk` equals
`PaperLib.ProbabilityTheory.empiricalRisk`. -/
theorem regEmpiricalRisk_zero {E X : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (f : E → X → ℝ) (S : Fin n → X) (w₀ w : E) :
    regEmpiricalRisk f S 0 w₀ w = PaperLib.ProbabilityTheory.empiricalRisk f w S := by
  simp

/-- The empirical risk of samplewise convex losses is convex on `W`. -/
theorem convexOn_empiricalRisk {E X : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    {f : E → X → ℝ} {S : Fin n → X} {W : Set E}
    (hW : Convex ℝ W) (hconv : ∀ i : Fin n, ConvexOn ℝ W (fun w ↦ f w (S i))) :
    ConvexOn ℝ W (fun w ↦ PaperLib.ProbabilityTheory.empiricalRisk f w S) := by
  refine ⟨hW, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [PaperLib.ProbabilityTheory.empiricalRisk_apply, Fintype.card_fin, smul_eq_mul]
  have hsum : ∑ i : Fin n, f (a • x + b • y) (S i) ≤
      ∑ i : Fin n, (a * f x (S i) + b * f y (S i)) :=
    Finset.sum_le_sum fun i _ ↦ by simpa [smul_eq_mul] using (hconv i).2 hx hy ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f (a • x + b • y) (S i)
      ≤ (n : ℝ)⁻¹ * (a * ∑ i : Fin n, f x (S i) + b * ∑ i : Fin n, f y (S i)) :=
        mul_le_mul_of_nonneg_left hsum hinv
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i)) + b * ((n : ℝ)⁻¹ * ∑ i : Fin n, f y (S i)) := by
        ring

/-- On a real inner product space, the quadratic-regularized empirical risk of samplewise convex
losses is `lam`-strongly convex on `W`. -/
theorem strongConvexOn_regEmpiricalRisk {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {f : E → X → ℝ} {S : Fin n → X} {W : Set E} {lam : ℝ} {w₀ : E}
    (hn : 0 < n) (hconv : ∀ i : Fin n, ConvexOn ℝ W (fun w ↦ f w (S i))) :
    StrongConvexOn W lam (regEmpiricalRisk f S lam w₀) := by
  have hW : Convex ℝ W := (hconv ⟨0, hn⟩).1
  have hemp : ConvexOn ℝ W (fun w ↦ PaperLib.ProbabilityTheory.empiricalRisk f w S) :=
    convexOn_empiricalRisk hW hconv
  have hquad : StrongConvexOn W lam (fun w : E ↦ (lam / 2) * ‖w - w₀‖ ^ 2) :=
    strongConvexOn_half_norm_sq hW lam w₀
  refine ⟨hW, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [regEmpiricalRisk_apply, smul_eq_mul]
  have h1 := hemp.2 hx hy ha hb hab
  have h2 := hquad.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Population risk preserves convexity under a probability distribution `D`. -/
theorem convexOn_populationRisk {E X : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E}
    (hconv : ∀ x, ConvexOn ℝ W (fun w ↦ f w x))
    (hint : ∀ w ∈ W, Integrable (f w) D) :
    ConvexOn ℝ W (ProbabilityTheory.populationRisk D f) := by
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure (D := D)
  have hW : Convex ℝ W := (hconv (Classical.arbitrary X)).1
  refine ⟨hW, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [ProbabilityTheory.populationRisk_apply, smul_eq_mul]
  have hxy : a • x + b • y ∈ W := hW hx hy ha hb hab
  have hpt : ∀ z : X, f (a • x + b • y) z ≤ a * f x z + b * f y z := fun z ↦ by
    simpa [smul_eq_mul] using (hconv z).2 hx hy ha hb hab
  calc ∫ z, f (a • x + b • y) z ∂D
      ≤ ∫ z, (a * f x z + b * f y z) ∂D :=
        integral_mono (hint _ hxy) (((hint x hx).const_mul a).add ((hint y hy).const_mul b)) hpt
    _ = a * (∫ z, f x z ∂D) + b * (∫ z, f y z ∂D) := by
        rw [integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Population risk preserves `μ`-strong convexity under a probability distribution `D`. -/
theorem strongConvexOn_populationRisk {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E}
    {μ : ℝ} (hstrong : ∀ x, StrongConvexOn W μ (fun w ↦ f w x))
    (hint : ∀ w ∈ W, Integrable (f w) D) :
    StrongConvexOn W μ (ProbabilityTheory.populationRisk D f) := by
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure (D := D)
  have hW : Convex ℝ W := (hstrong (Classical.arbitrary X)).1
  refine ⟨hW, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [ProbabilityTheory.populationRisk_apply, smul_eq_mul]
  have hxy : a • x + b • y ∈ W := hW hx hy ha hb hab
  have hpt : ∀ z : X,
      f (a • x + b • y) z ≤ a * f x z + b * f y z - a * b * (μ / 2 * ‖x - y‖ ^ 2) := fun z ↦ by
    simpa [smul_eq_mul] using (hstrong z).2 hx hy ha hb hab
  have hadd_int : Integrable (fun z ↦ a * f x z + b * f y z) D :=
    ((hint x hx).const_mul a).add ((hint y hy).const_mul b)
  have hrhs_int :
      Integrable (fun z ↦ a * f x z + b * f y z - a * b * (μ / 2 * ‖x - y‖ ^ 2)) D :=
    hadd_int.sub (integrable_const _)
  calc ∫ z, f (a • x + b • y) z ∂D
      ≤ ∫ z, (a * f x z + b * f y z - a * b * (μ / 2 * ‖x - y‖ ^ 2)) ∂D :=
        integral_mono (hint _ hxy) hrhs_int hpt
    _ = a * (∫ z, f x z ∂D) + b * (∫ z, f y z ∂D) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        rw [integral_sub hadd_int (integrable_const _),
          integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
          integral_const_mul, integral_const_mul, integral_const]
        simp

end RiskAndRegularization

/-! ### 2. Pointwise subgradient supremum and heavy-tailed moment conditions -/

section SubgradientMoments

/-- Pointwise supremum `sup_{w ∈ W} sup_{v ∈ ∂ f(·, x)(w)} ‖v‖ ^ k` of the `k`-th power of
Hilbert subgradient norms over `W`. -/
noncomputable def subgradSupNormPow {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → X → ℝ) (W : Set E) (k : ℝ) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k}

/-- Definitional unfolding of `subgradSupNormPow` as a function of `x`. -/
theorem subgradSupNormPow_def {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → X → ℝ) (W : Set E) (k : ℝ) :
    subgradSupNormPow f W k =
      fun x ↦ sSup {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k} := by
  ext x; unfold subgradSupNormPow; rfl

/-- Pointwise evaluation of `subgradSupNormPow`. -/
@[simp, grind =] theorem subgradSupNormPow_apply {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → X → ℝ) (W : Set E) (k : ℝ) (x : X) :
    subgradSupNormPow f W k x =
      sSup {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k} := by
  unfold subgradSupNormPow; rfl

/-- The pointwise subgradient supremum is always nonnegative. -/
theorem subgradSupNormPow_nonneg {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → X → ℝ) (W : Set E) (k : ℝ) (x : X) :
    0 ≤ subgradSupNormPow f W k x := by
  rw [subgradSupNormPow_apply]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, v, _, rfl⟩
  exact Real.rpow_nonneg (norm_nonneg v) k

/-- Every Hilbert subgradient norm power `‖v‖ ^ k` at `w ∈ W` is bounded above by
`subgradSupNormPow f W k x`, provided the set of subgradient norm powers at `x` is bounded above. -/
theorem norm_rpow_le_subgradSupNormPow {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → X → ℝ} {W : Set E} {k : ℝ} {x : X}
    (hbdd : BddAbove {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k})
    {w : E} (hw : w ∈ W) {v : E} (hv : v ∈ hilbertSubdiff (fun u ↦ f u x) w) :
    ‖v‖ ^ k ≤ subgradSupNormPow f W k x := by
  rw [subgradSupNormPow_apply]
  exact le_csSup hbdd ⟨w, hw, v, hv, rfl⟩

/-- If every Hilbert subgradient of `f · x` on `W` has norm at most `L ≥ 0`, then
`subgradSupNormPow f W k x ≤ L ^ k` for all `k ≥ 0`. -/
theorem subgradSupNormPow_le_of_forall_norm_le {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → X → ℝ} {W : Set E} {k L : ℝ} {x : X}
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hb : HasBoundedSubgradOn W (fun u ↦ f u x) L) :
    subgradSupNormPow f W k x ≤ L ^ k := by
  rw [subgradSupNormPow_apply]
  refine Real.sSup_le ?_ (Real.rpow_nonneg hL k)
  rintro r ⟨w, hw, v, hv, rfl⟩
  exact Real.rpow_le_rpow (norm_nonneg v) (hb w hw v hv) hk

/-- For exponents `0 < p ≤ k` and a sample `x` whose `k`-th subgradient norm powers are bounded
above, `subgradSupNormPow` scales as a power:
`subgradSupNormPow f W p x = (subgradSupNormPow f W k x) ^ (p / k)`. -/
theorem subgradSupNormPow_rpow_eq {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → X → ℝ} {W : Set E} {p k : ℝ} {x : X}
    (hp : 0 < p) (hpk : p ≤ k)
    (hbdd : BddAbove {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k}) :
    subgradSupNormPow f W p x = (subgradSupNormPow f W k x) ^ (p / k) := by
  have hk : 0 < k := lt_of_lt_of_le hp hpk
  have hpk0 : 0 < p / k := div_pos hp hk
  have hkp0 : 0 < k / p := div_pos hk hp
  have hle1 : subgradSupNormPow f W p x ≤ (subgradSupNormPow f W k x) ^ (p / k) := by
    rw [subgradSupNormPow_apply]
    refine Real.sSup_le ?_ (Real.rpow_nonneg (subgradSupNormPow_nonneg f W k x) _)
    rintro r ⟨w, hw, v, hv, rfl⟩
    have hvk : ‖v‖ ^ k ≤ subgradSupNormPow f W k x :=
      norm_rpow_le_subgradSupNormPow hbdd hw hv
    have heq : ‖v‖ ^ p = (‖v‖ ^ k) ^ (p / k) := by
      rw [← Real.rpow_mul (norm_nonneg v), mul_div_cancel₀ p hk.ne']
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg v) k) hvk hpk0.le
  have hbdd_p : BddAbove
      {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ p} := by
    refine ⟨(subgradSupNormPow f W k x) ^ (p / k), ?_⟩
    rintro r ⟨w, hw, v, hv, rfl⟩
    have hvk : ‖v‖ ^ k ≤ subgradSupNormPow f W k x :=
      norm_rpow_le_subgradSupNormPow hbdd hw hv
    have heq : ‖v‖ ^ p = (‖v‖ ^ k) ^ (p / k) := by
      rw [← Real.rpow_mul (norm_nonneg v), mul_div_cancel₀ p hk.ne']
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg v) k) hvk hpk0.le
  have hle2 : subgradSupNormPow f W k x ≤ (subgradSupNormPow f W p x) ^ (k / p) := by
    rw [subgradSupNormPow_apply]
    refine Real.sSup_le ?_ (Real.rpow_nonneg (subgradSupNormPow_nonneg f W p x) _)
    rintro r ⟨w, hw, v, hv, rfl⟩
    have hvp : ‖v‖ ^ p ≤ subgradSupNormPow f W p x :=
      norm_rpow_le_subgradSupNormPow hbdd_p hw hv
    have heq : ‖v‖ ^ k = (‖v‖ ^ p) ^ (k / p) := by
      rw [← Real.rpow_mul (norm_nonneg v), mul_div_cancel₀ k hp.ne']
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg v) p) hvp hkp0.le
  have hle2' : (subgradSupNormPow f W k x) ^ (p / k) ≤ subgradSupNormPow f W p x := by
    have hstep := Real.rpow_le_rpow (subgradSupNormPow_nonneg f W k x) hle2 hpk0.le
    rw [← Real.rpow_mul (subgradSupNormPow_nonneg f W p x),
      show (k / p) * (p / k) = 1 by field_simp [hp.ne', hk.ne'], Real.rpow_one] at hstep
    exact hstep
  exact le_antisymm hle1 hle2'

/-- **Uniform heavy-tailed subgradient moment condition** of order `k ≥ 2` with moment bound
`rPow > 0`: for every sample `x`, the set `{‖v‖ ^ k | w ∈ W, v ∈ ∂ f(·, x)(w)}` is bounded above,
its supremum `subgradSupNormPow f W k` is `D`-integrable, and
`∫ x, subgradSupNormPow f W k x ∂D ≤ rPow`. -/
def HasUniformSubgradMoment {E X : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (D : Measure X) (f : E → X → ℝ) (W : Set E) (k rPow : ℝ) : Prop :=
  2 ≤ k ∧ 0 < rPow ∧
    (∀ x, BddAbove {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k}) ∧
    Integrable (subgradSupNormPow f W k) D ∧
    ∫ x, subgradSupNormPow f W k x ∂D ≤ rPow

/-- Definitional unfolding of `HasUniformSubgradMoment`. -/
theorem hasUniformSubgradMoment_def {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X]
    (D : Measure X) (f : E → X → ℝ) (W : Set E) (k rPow : ℝ) :
    HasUniformSubgradMoment D f W k rPow =
      (2 ≤ k ∧ 0 < rPow ∧
        (∀ x, BddAbove {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k}) ∧
        Integrable (subgradSupNormPow f W k) D ∧
        ∫ x, subgradSupNormPow f W k x ∂D ≤ rPow) := by
  unfold HasUniformSubgradMoment; rfl

/-- Characterization of `HasUniformSubgradMoment`. -/
@[simp, grind =] theorem hasUniformSubgradMoment_iff {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} {f : E → X → ℝ} {W : Set E} {k rPow : ℝ} :
    HasUniformSubgradMoment D f W k rPow ↔
      2 ≤ k ∧ 0 < rPow ∧
        (∀ x, BddAbove {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ k}) ∧
        Integrable (subgradSupNormPow f W k) D ∧
        ∫ x, subgradSupNormPow f W k x ∂D ≤ rPow := by
  rw [hasUniformSubgradMoment_def]

/-- **Pointwise heavy-tailed subgradient moment condition** of order `k ≥ 2` with bound `rPow > 0`:
for every `w ∈ W` and every subgradient selection `g : X → E` whose norm power `‖g ·‖ ^ k` is
`D`-a.e. strongly measurable, `‖g ·‖ ^ k` is `D`-integrable with integral at most `rPow`. -/
def HasPointwiseSubgradMoment {E X : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] (D : Measure X) (f : E → X → ℝ) (W : Set E) (k rPow : ℝ) : Prop :=
  2 ≤ k ∧ 0 < rPow ∧
    ∀ w ∈ W, ∀ g : X → E, (∀ x, g x ∈ hilbertSubdiff (fun u ↦ f u x) w) →
      AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ k) D →
      Integrable (fun x ↦ ‖g x‖ ^ k) D ∧ ∫ x, ‖g x‖ ^ k ∂D ≤ rPow

/-- Definitional unfolding of `HasPointwiseSubgradMoment`. -/
theorem hasPointwiseSubgradMoment_def {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X]
    (D : Measure X) (f : E → X → ℝ) (W : Set E) (k rPow : ℝ) :
    HasPointwiseSubgradMoment D f W k rPow =
      (2 ≤ k ∧ 0 < rPow ∧
        ∀ w ∈ W, ∀ g : X → E, (∀ x, g x ∈ hilbertSubdiff (fun u ↦ f u x) w) →
          AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ k) D →
          Integrable (fun x ↦ ‖g x‖ ^ k) D ∧ ∫ x, ‖g x‖ ^ k ∂D ≤ rPow) := by
  unfold HasPointwiseSubgradMoment; rfl

/-- Characterization of `HasPointwiseSubgradMoment`. -/
@[simp, grind =] theorem hasPointwiseSubgradMoment_iff {E X : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} {f : E → X → ℝ} {W : Set E} {k rPow : ℝ} :
    HasPointwiseSubgradMoment D f W k rPow ↔
      2 ≤ k ∧ 0 < rPow ∧
        ∀ w ∈ W, ∀ g : X → E, (∀ x, g x ∈ hilbertSubdiff (fun u ↦ f u x) w) →
          AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ k) D →
          Integrable (fun x ↦ ‖g x‖ ^ k) D ∧ ∫ x, ‖g x‖ ^ k ∂D ≤ rPow := by
  rw [hasPointwiseSubgradMoment_def]

/-- **Coordinatewise heavy-tailed subgradient moment condition** on `EuclideanSpace ℝ ι`:
every loss `f · x` and the population risk `F` are differentiable on `W`, the population gradient
satisfies `‖∇F(w)‖ ≤ L ≤ √|ι| * γ ^ (1 / k)`, and every coordinate of the gradient noise
`∇f(w, x) - ∇F(w)` has `k`-th absolute moment at most `γ`. -/
def HasCoordSubgradMoment {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (D : Measure X) (f : EuclideanSpace ℝ ι → X → ℝ) (W : Set (EuclideanSpace ℝ ι))
    (k γ L : ℝ) : Prop :=
  2 ≤ k ∧ 0 < γ ∧ 0 ≤ L ∧ L ≤ Real.sqrt (Fintype.card ι : ℝ) * γ ^ (1 / k) ∧
    (∀ w ∈ W, ∀ x, DifferentiableAt ℝ (fun u ↦ f u x) w) ∧
    (∀ w ∈ W, DifferentiableAt ℝ (ProbabilityTheory.populationRisk D f) w) ∧
    (∀ w ∈ W, ‖gradient (ProbabilityTheory.populationRisk D f) w‖ ≤ L) ∧
    ∀ w ∈ W, ∀ j : ι,
      Integrable (fun x ↦
        |(gradient (fun u ↦ f u x) w -
          gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k) D ∧
      ∫ x, |(gradient (fun u ↦ f u x) w -
        gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k ∂D ≤ γ

/-- Definitional unfolding of `HasCoordSubgradMoment`. -/
theorem hasCoordSubgradMoment_def {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (D : Measure X) (f : EuclideanSpace ℝ ι → X → ℝ) (W : Set (EuclideanSpace ℝ ι))
    (k γ L : ℝ) :
    HasCoordSubgradMoment D f W k γ L =
      (2 ≤ k ∧ 0 < γ ∧ 0 ≤ L ∧ L ≤ Real.sqrt (Fintype.card ι : ℝ) * γ ^ (1 / k) ∧
        (∀ w ∈ W, ∀ x, DifferentiableAt ℝ (fun u ↦ f u x) w) ∧
        (∀ w ∈ W, DifferentiableAt ℝ (ProbabilityTheory.populationRisk D f) w) ∧
        (∀ w ∈ W, ‖gradient (ProbabilityTheory.populationRisk D f) w‖ ≤ L) ∧
        ∀ w ∈ W, ∀ j : ι,
          Integrable (fun x ↦
            |(gradient (fun u ↦ f u x) w -
              gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k) D ∧
          ∫ x, |(gradient (fun u ↦ f u x) w -
            gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k ∂D ≤ γ) := by
  unfold HasCoordSubgradMoment; rfl

/-- Characterization of `HasCoordSubgradMoment`. -/
@[simp, grind =] theorem hasCoordSubgradMoment_iff {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {D : Measure X} {f : EuclideanSpace ℝ ι → X → ℝ} {W : Set (EuclideanSpace ℝ ι)}
    {k γ L : ℝ} :
    HasCoordSubgradMoment D f W k γ L ↔
      2 ≤ k ∧ 0 < γ ∧ 0 ≤ L ∧ L ≤ Real.sqrt (Fintype.card ι : ℝ) * γ ^ (1 / k) ∧
        (∀ w ∈ W, ∀ x, DifferentiableAt ℝ (fun u ↦ f u x) w) ∧
        (∀ w ∈ W, DifferentiableAt ℝ (ProbabilityTheory.populationRisk D f) w) ∧
        (∀ w ∈ W, ‖gradient (ProbabilityTheory.populationRisk D f) w‖ ≤ L) ∧
        ∀ w ∈ W, ∀ j : ι,
          Integrable (fun x ↦
            |(gradient (fun u ↦ f u x) w -
              gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k) D ∧
          ∫ x, |(gradient (fun u ↦ f u x) w -
            gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k ∂D ≤ γ := by
  rw [hasCoordSubgradMoment_def]

end SubgradientMoments

/-! ### 3. Core general theorems: hierarchy, Lipschitz regularity, and Lyapunov monotonicity -/

section CoreTheorems

/-- The uniform heavy-tailed subgradient moment condition implies the pointwise condition with the
same order `k` and moment bound `rPow`. -/
theorem HasUniformSubgradMoment.hasPointwiseSubgradMoment {E X : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} {f : E → X → ℝ} {W : Set E} {k rPow : ℝ}
    (h : HasUniformSubgradMoment D f W k rPow) :
    HasPointwiseSubgradMoment D f W k rPow := by
  obtain ⟨hk, hrPow, hbdd, hint, hle⟩ := hasUniformSubgradMoment_iff.mp h
  refine hasPointwiseSubgradMoment_iff.mpr ⟨hk, hrPow, fun w hw g hg hmeas ↦ ?_⟩
  have hpt : ∀ x, ‖g x‖ ^ k ≤ subgradSupNormPow f W k x := fun x ↦
    norm_rpow_le_subgradSupNormPow (hbdd x) hw (hg x)
  have hint_g : Integrable (fun x ↦ ‖g x‖ ^ k) D :=
    hint.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) k)]
      exact hpt x)
  exact ⟨hint_g, (integral_mono hint_g hint hpt).trans hle⟩

/-- A uniform deterministic subgradient bound `L > 0` across all samples implies the uniform
heavy-tailed subgradient moment condition with `rPow = L ^ k` (so `r̃_k ≤ L`). -/
theorem hasUniformSubgradMoment_of_uniform_bound {E X : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E} {k L : ℝ}
    (hk : 2 ≤ k) (hL : 0 < L)
    (hb : ∀ x, HasBoundedSubgradOn W (fun u ↦ f u x) L)
    (hmeas : AEStronglyMeasurable (subgradSupNormPow f W k) D) :
    HasUniformSubgradMoment D f W k (L ^ k) := by
  have hk0 : 0 ≤ k := by linarith
  refine hasUniformSubgradMoment_iff.mpr ⟨hk, Real.rpow_pos_of_pos hL k, ?_, ?_, ?_⟩
  · intro x
    refine ⟨L ^ k, ?_⟩
    rintro r ⟨w, hw, v, hv, rfl⟩
    exact Real.rpow_le_rpow (norm_nonneg v) (hb x w hw v hv) hk0
  · refine (integrable_const (L ^ k)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (subgradSupNormPow_nonneg f W k x)]
    exact subgradSupNormPow_le_of_forall_norm_le hk0 hL.le (hb x)
  · have hint : Integrable (subgradSupNormPow f W k) D :=
      (integrable_const (L ^ k)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (subgradSupNormPow_nonneg f W k x)]
        exact subgradSupNormPow_le_of_forall_norm_le hk0 hL.le (hb x))
    calc ∫ x, subgradSupNormPow f W k x ∂D
        ≤ ∫ _, L ^ k ∂D :=
          integral_mono hint (integrable_const _) fun x ↦
            subgradSupNormPow_le_of_forall_norm_le hk0 hL.le (hb x)
      _ = L ^ k := by rw [integral_const]; simp

/-- Under the uniform `k`-th subgradient moment condition and samplewise subdifferentiability on
`W`, the population risk is `rPow ^ (1 / k)`-Lipschitz on `W`. -/
theorem HasUniformSubgradMoment.abs_populationRisk_sub_le {E X : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E} {k rPow : ℝ}
    (h : HasUniformSubgradMoment D f W k rPow)
    (hsub : ∀ x, IsSubdifferentiableOn W (fun u ↦ f u x))
    (hint : ∀ w ∈ W, Integrable (f w) D)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    |ProbabilityTheory.populationRisk D f w₁ - ProbabilityTheory.populationRisk D f w₂| ≤
      rPow ^ (1 / k) * ‖w₁ - w₂‖ := by
  obtain ⟨hk, _hrPow, hbdd, hint_sup, hle_sup⟩ := hasUniformSubgradMoment_iff.mp h
  have hkpos : 0 < k := by linarith
  have hθ0 : 0 < 1 / k := one_div_pos.mpr hkpos
  have hθ1 : 1 / k ≤ 1 := by
    rw [div_le_one hkpos]
    linarith
  have honeside : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.populationRisk D f u - ProbabilityTheory.populationRisk D f v ≤
        rPow ^ (1 / k) * ‖u - v‖ := fun u hu v hv ↦ by
    have hpt : ∀ x, f u x - f v x ≤ (subgradSupNormPow f W k x) ^ (1 / k) * ‖u - v‖ := fun x ↦ by
      obtain ⟨g, hg⟩ := hsub x u hu
      have hsub_ineq := mem_hilbertSubdiff_iff.mp hg v
      have hdiff : f u x - f v x ≤ ⟪g, u - v⟫_ℝ := by
        have hneg : -⟪g, v - u⟫_ℝ = ⟪g, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        linarith
      have hcs : ⟪g, u - v⟫_ℝ ≤ ‖g‖ * ‖u - v‖ := real_inner_le_norm g (u - v)
      have hgnorm : ‖g‖ ≤ (subgradSupNormPow f W k x) ^ (1 / k) := by
        have hgk : ‖g‖ ^ k ≤ subgradSupNormPow f W k x :=
          norm_rpow_le_subgradSupNormPow (hbdd x) hu hg
        have heq : ‖g‖ = (‖g‖ ^ k) ^ (1 / k) := by
          rw [← Real.rpow_mul (norm_nonneg g), mul_one_div_cancel hkpos.ne', Real.rpow_one]
        rw [heq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg g) k) hgk hθ0.le
      exact hdiff.trans (hcs.trans (mul_le_mul_of_nonneg_right hgnorm (norm_nonneg _)))
    have hint_pow : Integrable (fun x ↦ (subgradSupNormPow f W k x) ^ (1 / k)) D :=
      integrable_rpow_of_integrable (subgradSupNormPow_nonneg f W k) hint_sup hθ0 hθ1
    have hlyap : ∫ x, (subgradSupNormPow f W k x) ^ (1 / k) ∂D ≤ rPow ^ (1 / k) := by
      have h1 := integral_rpow_le_rpow_integral (subgradSupNormPow_nonneg f W k) hint_sup hθ0 hθ1
      have h2 := Real.rpow_le_rpow (integral_nonneg (subgradSupNormPow_nonneg f W k)) hle_sup hθ0.le
      exact h1.trans h2
    calc ProbabilityTheory.populationRisk D f u - ProbabilityTheory.populationRisk D f v
        = ∫ x, (f u x - f v x) ∂D := by
          rw [ProbabilityTheory.populationRisk_apply, ProbabilityTheory.populationRisk_apply,
            ← integral_sub (hint u hu) (hint v hv)]
      _ ≤ ∫ x, (subgradSupNormPow f W k x) ^ (1 / k) * ‖u - v‖ ∂D :=
          integral_mono ((hint u hu).sub (hint v hv)) (hint_pow.mul_const _) hpt
      _ = (∫ x, (subgradSupNormPow f W k x) ^ (1 / k) ∂D) * ‖u - v‖ :=
          integral_mul_const _ _
      _ ≤ rPow ^ (1 / k) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right hlyap (norm_nonneg _)
  rw [abs_sub_le_iff]
  refine ⟨honeside w₁ hw₁ w₂ hw₂, ?_⟩
  simpa [norm_sub_rev] using honeside w₂ hw₂ w₁ hw₁

/-- Lyapunov monotonicity for `HasPointwiseSubgradMoment`: for a probability distribution `D` and
`2 ≤ p ≤ k`, a `k`-th subgradient moment bound `rPow` implies a `p`-th moment bound
`rPow ^ (p / k)`. -/
theorem HasPointwiseSubgradMoment.lower_moment {E X : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E} {k p rPow : ℝ}
    (h : HasPointwiseSubgradMoment D f W k rPow) (hp : 2 ≤ p) (hpk : p ≤ k) :
    HasPointwiseSubgradMoment D f W p (rPow ^ (p / k)) := by
  obtain ⟨_hk, hrPow, hpt⟩ := hasPointwiseSubgradMoment_iff.mp h
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hθ0 : 0 < p / k := div_pos hp0 hk0
  have hθ1 : p / k ≤ 1 := (div_le_one hk0).mpr hpk
  refine hasPointwiseSubgradMoment_iff.mpr ⟨hp, Real.rpow_pos_of_pos hrPow _,
    fun w hw g hg hmeas_p ↦ ?_⟩
  have hmeas_k : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ k) D := by
    have heq : (fun x ↦ ‖g x‖ ^ k) = fun x ↦ (‖g x‖ ^ p) ^ (k / p) := by
      ext x
      rw [← Real.rpow_mul (norm_nonneg (g x)), mul_div_cancel₀ k hp0.ne']
    rw [heq]
    exact (Real.continuous_rpow_const (div_pos hk0 hp0).le).comp_aestronglyMeasurable hmeas_p
  obtain ⟨hint_k, hle_k⟩ := hpt w hw g hg hmeas_k
  have heq_p : (fun x ↦ ‖g x‖ ^ p) = fun x ↦ (‖g x‖ ^ k) ^ (p / k) := by
    ext x
    rw [← Real.rpow_mul (norm_nonneg (g x)), mul_div_cancel₀ p hk0.ne']
  rw [heq_p]
  have hint_p : Integrable (fun x ↦ (‖g x‖ ^ k) ^ (p / k)) D :=
    integrable_rpow_of_integrable (fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) k) hint_k hθ0 hθ1
  have hlyap : ∫ x, (‖g x‖ ^ k) ^ (p / k) ∂D ≤ rPow ^ (p / k) :=
    (integral_rpow_le_rpow_integral (fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) k)
      hint_k hθ0 hθ1).trans
      (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) k)
        hle_k hθ0.le)
  exact ⟨hint_p, hlyap⟩

/-- Lyapunov monotonicity for `HasUniformSubgradMoment`: for a probability distribution `D` and
`2 ≤ p ≤ k`, a uniform `k`-th subgradient moment bound `rPow` implies a uniform `p`-th moment bound
`rPow ^ (p / k)`. -/
theorem HasUniformSubgradMoment.lower_moment {E X : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : E → X → ℝ} {W : Set E} {k p rPow : ℝ}
    (h : HasUniformSubgradMoment D f W k rPow) (hp : 2 ≤ p) (hpk : p ≤ k) :
    HasUniformSubgradMoment D f W p (rPow ^ (p / k)) := by
  obtain ⟨_hk, hrPow, hbdd, hint_k, hle_k⟩ := hasUniformSubgradMoment_iff.mp h
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hθ0 : 0 < p / k := div_pos hp0 hk0
  have hθ1 : p / k ≤ 1 := (div_le_one hk0).mpr hpk
  have hfun : subgradSupNormPow f W p = fun x ↦ (subgradSupNormPow f W k x) ^ (p / k) := by
    ext x
    exact subgradSupNormPow_rpow_eq hp0 hpk (hbdd x)
  refine hasUniformSubgradMoment_iff.mpr ⟨hp, Real.rpow_pos_of_pos hrPow _, ?_, ?_, ?_⟩
  · intro x
    refine ⟨(subgradSupNormPow f W k x) ^ (p / k), ?_⟩
    rintro r ⟨w, hw, v, hv, rfl⟩
    have hvk : ‖v‖ ^ k ≤ subgradSupNormPow f W k x :=
      norm_rpow_le_subgradSupNormPow (hbdd x) hw hv
    have heq : ‖v‖ ^ p = (‖v‖ ^ k) ^ (p / k) := by
      rw [← Real.rpow_mul (norm_nonneg v), mul_div_cancel₀ p hk0.ne']
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg v) k) hvk hθ0.le
  · rw [hfun]
    exact integrable_rpow_of_integrable (subgradSupNormPow_nonneg f W k) hint_k hθ0 hθ1
  · rw [hfun]
    exact (integral_rpow_le_rpow_integral (subgradSupNormPow_nonneg f W k) hint_k hθ0 hθ1).trans
      (Real.rpow_le_rpow (integral_nonneg (subgradSupNormPow_nonneg f W k)) hle_k hθ0.le)

/-- Lyapunov monotonicity for `HasCoordSubgradMoment`: for a probability distribution `D` and
`2 ≤ p ≤ k`, a coordinatewise `k`-th moment bound `γ` implies a coordinatewise `p`-th moment bound
`γ ^ (p / k)` with the same population gradient norm bound `L`. -/
theorem HasCoordSubgradMoment.lower_moment {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {f : EuclideanSpace ℝ ι → X → ℝ}
    {W : Set (EuclideanSpace ℝ ι)} {k p γ L : ℝ}
    (h : HasCoordSubgradMoment D f W k γ L) (hp : 2 ≤ p) (hpk : p ≤ k) :
    HasCoordSubgradMoment D f W p (γ ^ (p / k)) L := by
  obtain ⟨hk, hγ, hL0, hLbd, hdiff_f, hdiff_F, hnorm_F, hcoord⟩ := hasCoordSubgradMoment_iff.mp h
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hθ0 : 0 < p / k := div_pos hp0 hk0
  have hθ1 : p / k ≤ 1 := (div_le_one hk0).mpr hpk
  have hLbd' : L ≤ Real.sqrt (Fintype.card ι : ℝ) * (γ ^ (p / k)) ^ (1 / p) := by
    rw [← Real.rpow_mul hγ.le, show (p / k) * (1 / p) = 1 / k by field_simp [hp0.ne', hk0.ne']]
    exact hLbd
  refine hasCoordSubgradMoment_iff.mpr
    ⟨hp, Real.rpow_pos_of_pos hγ _, hL0, hLbd', hdiff_f, hdiff_F, hnorm_F, fun w hw j ↦ ?_⟩
  obtain ⟨hint_j, hle_j⟩ := hcoord w hw j
  have heq : (fun x ↦ |(gradient (fun u ↦ f u x) w -
      gradient (ProbabilityTheory.populationRisk D f) w) j| ^ p) =
      fun x ↦ (|(gradient (fun u ↦ f u x) w -
        gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k) ^ (p / k) := by
    ext x
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ p hk0.ne']
  rw [heq]
  have hnonneg : ∀ x, 0 ≤ |(gradient (fun u ↦ f u x) w -
      gradient (ProbabilityTheory.populationRisk D f) w) j| ^ k := fun x ↦
    Real.rpow_nonneg (abs_nonneg _) k
  exact ⟨integrable_rpow_of_integrable hnonneg hint_j hθ0 hθ1,
    (integral_rpow_le_rpow_integral hnonneg hint_j hθ0 hθ1).trans
      (Real.rpow_le_rpow (integral_nonneg hnonneg) hle_j hθ0.le)⟩

/-- From `HasCoordSubgradMoment`, the Euclidean `k`-th central moment of the stochastic gradient
noise at any `w ∈ W` is integrable and bounded by `|ι| ^ (k / 2) * γ`. -/
theorem HasCoordSubgradMoment.integral_norm_grad_sub_rpow_le {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {D : Measure X} {f : EuclideanSpace ℝ ι → X → ℝ}
    {W : Set (EuclideanSpace ℝ ι)} {k γ L : ℝ}
    (h : HasCoordSubgradMoment D f W k γ L) {w : EuclideanSpace ℝ ι} (hw : w ∈ W) :
    Integrable (fun x ↦
      ‖gradient (fun u ↦ f u x) w - gradient (ProbabilityTheory.populationRisk D f) w‖ ^ k) D ∧
    ∫ x,
      ‖gradient (fun u ↦ f u x) w - gradient (ProbabilityTheory.populationRisk D f) w‖ ^ k ∂D ≤
      (Fintype.card ι : ℝ) ^ (k / 2) * γ := by
  obtain ⟨hk, _hγ, _, _, _, _, _, hcoord⟩ := hasCoordSubgradMoment_iff.mp h
  have hk2 : 1 ≤ k / 2 := by linarith
  have hk0 : 0 < k := by linarith
  set g : X → EuclideanSpace ℝ ι :=
    fun x ↦ gradient (fun u ↦ f u x) w - gradient (ProbabilityTheory.populationRisk D f) w
  have hnorm_eq : ∀ x, ‖g x‖ ^ k = (∑ j : ι, |(g x) j| ^ 2) ^ (k / 2) := fun x ↦ by
    have hsq : ‖g x‖ ^ 2 = ∑ j : ι, |(g x) j| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hpow : ‖g x‖ ^ k = (‖g x‖ ^ 2) ^ (k / 2) := by
      rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (k / 2) = k by ring]
    rw [hpow, hsq]
  have hpt : ∀ x, ‖g x‖ ^ k ≤ (Fintype.card ι : ℝ) ^ (k / 2 - 1) * ∑ j : ι, |(g x) j| ^ k :=
    fun x ↦ by
      rw [hnorm_eq x]
      have hj := sum_rpow_le_card_rpow_mul_sum (a := fun j : ι ↦ |(g x) j| ^ 2)
        (fun j ↦ sq_nonneg _) hk2
      have hterm : ∀ j : ι, (|(g x) j| ^ 2) ^ (k / 2) = |(g x) j| ^ k := fun j ↦ by
        rw [← Real.rpow_natCast |(g x) j| 2, ← Real.rpow_mul (abs_nonneg _),
          show ((2 : ℕ) : ℝ) * (k / 2) = k by ring]
      simp_rw [hterm] at hj
      exact hj
  have hmeas_sq : ∀ j : ι, AEStronglyMeasurable (fun x ↦ |(g x) j| ^ 2) D := fun j ↦ by
    have heq : (fun x ↦ |(g x) j| ^ 2) = fun x ↦ (|(g x) j| ^ k) ^ (2 / k) := by
      ext x
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ 2 hk0.ne', ← Real.rpow_natCast]
      norm_num
    rw [heq]
    exact (Real.continuous_rpow_const (div_pos two_pos hk0).le).comp_aestronglyMeasurable
      (hcoord w hw j).1.aestronglyMeasurable
  have hmeas_norm : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ k) D := by
    simp_rw [hnorm_eq]
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ j : ι, |(g x) j| ^ 2) D :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hmeas_sq j
    exact (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ k / 2)).comp_aestronglyMeasurable
      hsum_meas
  have hint_sum : Integrable (fun x ↦ ∑ j : ι, |(g x) j| ^ k) D :=
    integrable_finset_sum_real Finset.univ fun j _ ↦ (hcoord w hw j).1
  have hint_rhs : Integrable
      (fun x ↦ (Fintype.card ι : ℝ) ^ (k / 2 - 1) * ∑ j : ι, |(g x) j| ^ k) D :=
    hint_sum.const_mul _
  have hint_lhs : Integrable (fun x ↦ ‖g x‖ ^ k) D :=
    hint_rhs.mono' hmeas_norm (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) k)]
      exact hpt x)
  refine ⟨hint_lhs, ?_⟩
  change ∫ x, ‖g x‖ ^ k ∂D ≤ (Fintype.card ι : ℝ) ^ (k / 2) * γ
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hg0 : ∀ x, ‖g x‖ ^ k = 0 := fun x ↦ by
      have : g x = 0 := Subsingleton.elim _ _
      simp [this, Real.zero_rpow hk0.ne']
    simp [hg0, Real.zero_rpow (by linarith : k / 2 ≠ 0)]
  · have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum_le : ∫ x, (∑ j : ι, |(g x) j| ^ k) ∂D ≤ (Fintype.card ι : ℝ) * γ := by
      rw [integral_finset_sum_real Finset.univ fun j _ ↦ (hcoord w hw j).1]
      calc ∑ j : ι, ∫ x, |(g x) j| ^ k ∂D
          ≤ ∑ _j : ι, γ := Finset.sum_le_sum fun j _ ↦ (hcoord w hw j).2
        _ = (Fintype.card ι : ℝ) * γ := by simp
    calc ∫ x, ‖g x‖ ^ k ∂D
        ≤ ∫ x, (Fintype.card ι : ℝ) ^ (k / 2 - 1) * ∑ j : ι, |(g x) j| ^ k ∂D :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (Fintype.card ι : ℝ) ^ (k / 2 - 1) * ∫ x, (∑ j : ι, |(g x) j| ^ k) ∂D :=
          integral_const_mul _ _
      _ ≤ (Fintype.card ι : ℝ) ^ (k / 2 - 1) * ((Fintype.card ι : ℝ) * γ) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hdpos.le _)
      _ = ((Fintype.card ι : ℝ) ^ (k / 2 - 1) * (Fintype.card ι : ℝ)) * γ := by ring
      _ = (Fintype.card ι : ℝ) ^ (k / 2) * γ := by
          rw [← Real.rpow_add_one hdpos.ne', sub_add_cancel]

/-- From `HasCoordSubgradMoment` under a probability measure `D`, the `k`-th Euclidean norm moment
of `gradient (fun u ↦ f u x) w` is integrable and bounded by `(2 * √|ι|) ^ k * γ`. -/
theorem HasCoordSubgradMoment.integral_norm_grad_rpow_le {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {D : Measure X} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ ι → X → ℝ} {W : Set (EuclideanSpace ℝ ι)} {k γ L : ℝ}
    (h : HasCoordSubgradMoment D f W k γ L) {w : EuclideanSpace ℝ ι} (hw : w ∈ W)
    (hmeas : AEStronglyMeasurable (fun x ↦ ‖gradient (fun u ↦ f u x) w‖ ^ k) D) :
    Integrable (fun x ↦ ‖gradient (fun u ↦ f u x) w‖ ^ k) D ∧
    ∫ x, ‖gradient (fun u ↦ f u x) w‖ ^ k ∂D ≤
      (2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k * γ := by
  obtain ⟨hk, hγ, hL0, hLbd, _, _, hnorm_F, _⟩ := hasCoordSubgradMoment_iff.mp h
  obtain ⟨hint_diff, hle_diff⟩ := h.integral_norm_grad_sub_rpow_le hw
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  set g : X → EuclideanSpace ℝ ι :=
    fun x ↦ gradient (fun u ↦ f u x) w - gradient (ProbabilityTheory.populationRisk D f) w
  have hpt : ∀ x, ‖gradient (fun u ↦ f u x) w‖ ^ k ≤
      (2 : ℝ) ^ (k - 1) * (‖g x‖ ^ k + L ^ k) := fun x ↦ by
    have htri : ‖gradient (fun u ↦ f u x) w‖ ≤ ‖g x‖ + L := by
      have h1 : gradient (fun u ↦ f u x) w =
          g x + gradient (ProbabilityTheory.populationRisk D f) w := by
        simp [g]
      rw [h1]
      linarith [norm_add_le (g x) (gradient (ProbabilityTheory.populationRisk D f) w), hnorm_F w hw]
    calc ‖gradient (fun u ↦ f u x) w‖ ^ k
        ≤ (‖g x‖ + L) ^ k := Real.rpow_le_rpow (norm_nonneg _) htri hk0.le
      _ ≤ (2 : ℝ) ^ (k - 1) * (‖g x‖ ^ k + L ^ k) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) hL0 hk1
  have hint_rhs : Integrable (fun x ↦ (2 : ℝ) ^ (k - 1) * (‖g x‖ ^ k + L ^ k)) D :=
    (hint_diff.add (integrable_const (L ^ k))).const_mul _
  have hint_lhs : Integrable (fun x ↦ ‖gradient (fun u ↦ f u x) w‖ ^ k) D :=
    hint_rhs.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) k)]
      exact hpt x)
  have hLk : L ^ k ≤ (Fintype.card ι : ℝ) ^ (k / 2) * γ := by
    calc L ^ k
        ≤ (Real.sqrt (Fintype.card ι : ℝ) * γ ^ (1 / k)) ^ k :=
          Real.rpow_le_rpow hL0 hLbd hk0.le
      _ = (Real.sqrt (Fintype.card ι : ℝ)) ^ k * (γ ^ (1 / k)) ^ k :=
          Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hγ.le _)
      _ = (Fintype.card ι : ℝ) ^ (k / 2) * γ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_mul hγ.le, one_div_mul_cancel hk0.ne', Real.rpow_one,
            one_div_mul_eq_div]
  have hcoeff : (2 : ℝ) ^ (k - 1) * ((Fintype.card ι : ℝ) ^ (k / 2) * γ +
      (Fintype.card ι : ℝ) ^ (k / 2) * γ) =
      (2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k * γ := by
    have h2 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
      rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]
    have hsqrt : (2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k =
        (2 : ℝ) ^ k * (Fintype.card ι : ℝ) ^ (k / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
    rw [hsqrt]
    calc (2 : ℝ) ^ (k - 1) * ((Fintype.card ι : ℝ) ^ (k / 2) * γ +
            (Fintype.card ι : ℝ) ^ (k / 2) * γ)
        = ((2 : ℝ) ^ (k - 1) * 2) * ((Fintype.card ι : ℝ) ^ (k / 2) * γ) := by ring
      _ = (2 : ℝ) ^ k * (Fintype.card ι : ℝ) ^ (k / 2) * γ := by rw [h2]; ring
  refine ⟨hint_lhs, ?_⟩
  have hle_diff' : ∫ x, ‖g x‖ ^ k ∂D ≤ (Fintype.card ι : ℝ) ^ (k / 2) * γ := hle_diff
  calc ∫ x, ‖gradient (fun u ↦ f u x) w‖ ^ k ∂D
      ≤ ∫ x, (2 : ℝ) ^ (k - 1) * (‖g x‖ ^ k + L ^ k) ∂D :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (2 : ℝ) ^ (k - 1) * ((∫ x, ‖g x‖ ^ k ∂D) + L ^ k) := by
        rw [integral_const_mul, integral_add hint_diff (integrable_const _), integral_const]
        simp [g]
    _ ≤ (2 : ℝ) ^ (k - 1) * ((Fintype.card ι : ℝ) ^ (k / 2) * γ +
          (Fintype.card ι : ℝ) ^ (k / 2) * γ) :=
        mul_le_mul_of_nonneg_left (add_le_add hle_diff' hLk) (Real.rpow_nonneg two_pos.le _)
    _ = (2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k * γ := hcoeff

/-- On a nonempty finite-dimensional `EuclideanSpace ℝ ι`, the coordinatewise moment condition
`HasCoordSubgradMoment` implies `HasPointwiseSubgradMoment` with bound
`(2 * √|ι|) ^ k * γ`. -/
theorem HasCoordSubgradMoment.hasPointwiseSubgradMoment {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace X] {D : Measure X} [IsProbabilityMeasure D]
    {f : EuclideanSpace ℝ ι → X → ℝ} {W : Set (EuclideanSpace ℝ ι)} {k γ L : ℝ}
    (h : HasCoordSubgradMoment D f W k γ L) :
    HasPointwiseSubgradMoment D f W k ((2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k * γ) := by
  obtain ⟨hk, hγ, _, _, hdiff_f, _, _, _⟩ := hasCoordSubgradMoment_iff.mp h
  have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : 0 < (2 * Real.sqrt (Fintype.card ι : ℝ)) ^ k * γ :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hdpos)) k) hγ
  refine hasPointwiseSubgradMoment_iff.mpr ⟨hk, hrpos, fun w hw g hg hmeas ↦ ?_⟩
  have hgeq : g = fun x ↦ gradient (fun u ↦ f u x) w := by
    ext x
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v _)
      (eq_gradient_of_mem_hilbertSubdiff (hdiff_f w hw x) (hg x))
  rw [hgeq] at hmeas ⊢
  exact h.integral_norm_grad_rpow_le hw hmeas

end CoreTheorems

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

private lemma hilbertSubdiff_mul_left (a w : ℝ) :
    hilbertSubdiff (fun u : ℝ ↦ a * u) w = {a} := by
  ext v
  simp only [mem_hilbertSubdiff_iff, Set.mem_singleton_iff, RCLike.inner_apply,
    conj_trivial]
  constructor
  · intro hv
    have h1 := hv (w + 1)
    have h2 := hv (w - 1)
    linarith
  · rintro rfl y
    linarith

/-- Non-vacuity and strict separation witness on the closed unit ball `W = Metric.closedBall 0 1`:
a stochastic linear loss on `ℝ` with a two-point uniform probability distribution satisfies
`HasUniformSubgradMoment` with `k = 2` and `rPow = 2`, while its tight uniform deterministic
subgradient bound is `L = 2`, giving strict improvement `rPow ^ (1 / 2) = √2 < 2 = L`. -/
theorem exists_hasUniformSubgradMoment_linear :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D) (f : ℝ → Bool → ℝ) (W : Set ℝ)
      (k rPow L : ℝ),
      W = Metric.closedBall (0 : ℝ) 1 ∧
      0 < L ∧
      (∀ x, HasBoundedSubgradOn W (fun u ↦ f u x) L) ∧
      HasUniformSubgradMoment D f W k rPow ∧
      rPow ^ (1 / k) < L := by
  let D : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hDprob : IsProbabilityMeasure D := by
    constructor
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
  let f : ℝ → Bool → ℝ := fun w x ↦ (if x then (2 : ℝ) else 0) * w
  let W : Set ℝ := Metric.closedBall (0 : ℝ) 1
  have hsub_eq : ∀ (x : Bool) (w v : ℝ), v ∈ hilbertSubdiff (fun u ↦ f u x) w →
      v = if x then (2 : ℝ) else 0 := fun x w v hv ↦ by
    have h := hilbertSubdiff_mul_left (if x then (2 : ℝ) else 0) w
    change v ∈ hilbertSubdiff (fun u : ℝ ↦ (if x then (2 : ℝ) else 0) * u) w at hv
    rw [h, Set.mem_singleton_iff] at hv
    exact hv
  have hsup : ∀ x : Bool, subgradSupNormPow f W 2 x = if x then 4 else 0 := fun x ↦ by
    rw [subgradSupNormPow_apply]
    have hset : {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ (2 : ℝ)} =
        {if x then (4 : ℝ) else 0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, _, v, hv, rfl⟩
        rw [hsub_eq x w v hv]
        cases x <;> norm_num
      · rintro rfl
        refine ⟨0, Metric.mem_closedBall_self zero_le_one, if x then (2 : ℝ) else 0, ?_, ?_⟩
        · change (if x then (2 : ℝ) else 0) ∈
            hilbertSubdiff (fun u : ℝ ↦ (if x then (2 : ℝ) else 0) * u) 0
          rw [hilbertSubdiff_mul_left, Set.mem_singleton_iff]
        · cases x <;> norm_num
    rw [hset, csSup_singleton]
  have hbdd : ∀ x : Bool, BddAbove
      {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u x) w, r = ‖v‖ ^ (2 : ℝ)} := fun x ↦ by
    refine ⟨4, ?_⟩
    rintro r ⟨w, _, v, hv, rfl⟩
    rw [hsub_eq x w v hv]
    cases x <;> norm_num
  have hint : Integrable (subgradSupNormPow f W 2) D :=
    Integrable.of_finite
  have hint_val : ∫ x, subgradSupNormPow f W 2 x ∂D = 2 := by
    have hfun : subgradSupNormPow f W 2 = fun x : Bool ↦ if x then (4 : ℝ) else 0 := funext hsup
    rw [hfun]
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    simp only [D]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    norm_num
  refine ⟨D, hDprob, f, W, 2, 2, 2, rfl, two_pos, ?_, ?_, ?_⟩
  · intro x w _ v hv
    rw [hsub_eq x w v hv]
    cases x <;> norm_num
  · exact hasUniformSubgradMoment_iff.mpr ⟨le_rfl, two_pos, hbdd, hint, hint_val.le⟩
  · have hlt : (2 : ℝ) ^ (1 / 2 : ℝ) < (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow two_pos.le (by norm_num) (by norm_num)
    have _h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      norm_num
    linarith

/-- Non-vacuity witness for `HasCoordSubgradMoment` on the 2-dimensional Euclidean closed unit
ball: a Rademacher linear loss on `EuclideanSpace ℝ (Fin 2)` has zero population gradient and unit
coordinatewise second noise moment. -/
theorem exists_hasCoordSubgradMoment_linear :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D)
      (f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ) (W : Set (EuclideanSpace ℝ (Fin 2)))
      (k γ L : ℝ),
      W = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      HasCoordSubgradMoment D f W k γ L := by
  let D : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hDprob : IsProbabilityMeasure D := by
    constructor
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
  let v : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ if x then (1 : ℝ) else -1)
  let f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ := fun w x ↦ ⟪v x, w⟫_ℝ
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hgrad_f : ∀ (w : EuclideanSpace ℝ (Fin 2)) (x : Bool),
      HasGradientAt (fun u ↦ f u x) (v x) w := fun w x ↦ by
    have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪v x, u⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (v x)) w :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (v x)).hasFDerivAt
    exact hlin
  have hF_zero : ProbabilityTheory.populationRisk D f = fun _ ↦ (0 : ℝ) := by
    ext w
    rw [ProbabilityTheory.populationRisk_apply]
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    simp only [D]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [f, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Bool.false_eq_true,
      ↓reduceIte, Fin.sum_univ_two, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  have hFgrad : ∀ w : EuclideanSpace ℝ (Fin 2),
      gradient (ProbabilityTheory.populationRisk D f) w = 0 := fun w ↦ by
    have h0 : HasGradientAt (ProbabilityTheory.populationRisk D f) 0 w := by
      rw [hF_zero]
      change HasFDerivAt (fun _ ↦ (0 : ℝ))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) w
      rw [map_zero]
      exact hasFDerivAt_const (0 : ℝ) w
    exact h0.gradient
  refine ⟨D, hDprob, f, W, 2, 1, 0, rfl, hasCoordSubgradMoment_iff.mpr ?_⟩
  refine ⟨le_rfl, one_pos, le_rfl, by positivity,
    fun w _ x ↦ (hgrad_f w x).differentiableAt,
    fun w _ ↦ by rw [hF_zero]; exact differentiableAt_const 0,
    fun w _ ↦ by simp [hFgrad w],
    fun w _ j ↦ ?_⟩
  have hval : ∀ x : Bool,
      |(gradient (fun u ↦ f u x) w -
        gradient (ProbabilityTheory.populationRisk D f) w) j| ^ (2 : ℝ) = 1 := fun x ↦ by
    rw [(hgrad_f w x).gradient, hFgrad w, sub_zero]
    simp only [v]
    cases x <;> norm_num
  refine ⟨Integrable.of_finite, ?_⟩
  simp_rw [hval]
  rw [integral_const]
  simp

/-- Negative separation witness: there exists a probability distribution `D` on `ℕ` and a
samplewise Lipschitz linear loss `f : ℝ → ℕ → ℝ` on the closed unit ball whose second subgradient
moment diverges, so `HasUniformSubgradMoment D f W 2 rPow` fails for every `rPow : ℝ`. -/
theorem exists_not_hasUniformSubgradMoment :
    ∃ (D : Measure ℕ) (_ : IsProbabilityMeasure D) (f : ℝ → ℕ → ℝ) (W : Set ℝ),
      W = Metric.closedBall (0 : ℝ) 1 ∧
      (∀ n : ℕ, HasBoundedSubgradOn W (fun u ↦ f u n) ((2 : ℝ) ^ n)) ∧
      ∀ rPow : ℝ, ¬ HasUniformSubgradMoment D f W 2 rPow := by
  let D : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n
  have hDprob : IsProbabilityMeasure D := by
    constructor
    simp only [D, Measure.sum_apply_of_countable, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹) =
        ((2 : ℝ≥0∞)⁻¹) * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
      rw [← ENNReal.tsum_mul_left]
      congr 1 with n
      rw [pow_succ', ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.inv_pow]
    rw [hgeom, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  let f : ℝ → ℕ → ℝ := fun w n ↦ (2 : ℝ) ^ n * w
  let W : Set ℝ := Metric.closedBall (0 : ℝ) 1
  have hsub_eq : ∀ (n : ℕ) (w v : ℝ), v ∈ hilbertSubdiff (fun u ↦ f u n) w →
      v = (2 : ℝ) ^ n := fun n w v hv ↦ by
    have h := hilbertSubdiff_mul_left ((2 : ℝ) ^ n) w
    change v ∈ hilbertSubdiff (fun u : ℝ ↦ (2 : ℝ) ^ n * u) w at hv
    rw [h, Set.mem_singleton_iff] at hv
    exact hv
  have hsup : ∀ n : ℕ, subgradSupNormPow f W 2 n = (4 : ℝ) ^ n := fun n ↦ by
    rw [subgradSupNormPow_apply]
    have hset : {r : ℝ | ∃ w ∈ W, ∃ v ∈ hilbertSubdiff (fun u ↦ f u n) w, r = ‖v‖ ^ (2 : ℝ)} =
        {(4 : ℝ) ^ n} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, _, v, hv, rfl⟩
        rw [hsub_eq n w v hv, Real.norm_of_nonneg (pow_nonneg two_pos.le n), Real.rpow_two,
          ← pow_mul, mul_comm, pow_mul]
        norm_num
      · rintro rfl
        refine ⟨0, Metric.mem_closedBall_self zero_le_one, (2 : ℝ) ^ n, ?_, ?_⟩
        · change (2 : ℝ) ^ n ∈ hilbertSubdiff (fun u : ℝ ↦ (2 : ℝ) ^ n * u) 0
          rw [hilbertSubdiff_mul_left, Set.mem_singleton_iff]
        · rw [Real.norm_of_nonneg (pow_nonneg two_pos.le n), Real.rpow_two,
            ← pow_mul, mul_comm, pow_mul]
          norm_num
    rw [hset, csSup_singleton]
  refine ⟨D, hDprob, f, W, rfl, ?_, ?_⟩
  · intro n w _ v hv
    rw [hsub_eq n w v hv, Real.norm_of_nonneg (pow_nonneg two_pos.le n)]
  · intro rPow h
    obtain ⟨_, _, _, hint, hle⟩ := hasUniformSubgradMoment_iff.mp h
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * rPow)
    have hD_sing : D {N} = ((2 : ℝ≥0∞) ^ (N + 1))⁻¹ := by
      simp only [D, Measure.sum_apply_of_countable, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [tsum_eq_single N]
      · simp
      · intro m hm
        simp [Set.mem_singleton_iff, hm]
    have hmono : ∫ x in ({N} : Set ℕ), subgradSupNormPow f W 2 x ∂D ≤
        ∫ x, subgradSupNormPow f W 2 x ∂D :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall (subgradSupNormPow_nonneg f W 2))
    have hsing : ∫ x in ({N} : Set ℕ), subgradSupNormPow f W 2 x ∂D =
        ((2 : ℝ) ^ N) / 2 := by
      rw [integral_singleton, Measure.real, hD_sing, hsup N, smul_eq_mul, ENNReal.toReal_inv,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      have h4 : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      rw [h4, pow_succ]
      field_simp
    have hpow_ge : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      have hnat : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    linarith

end Witnesses

end Optimization
