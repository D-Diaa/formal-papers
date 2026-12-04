module

public import PaperLib.Probability.ParabolicSPDE.CylindricalElem
public import PaperLib.Probability.ParabolicSPDE.HeatTestCutoff

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Predictable Elementary Space-Time-Mode Approximation Tools

This module provides the spatial-box elementary predictable integrand definitions, `L^p` smoothing
and shifted time-averaging convergence tools, sharp `L²` / `L¹` pairing bounds, and `L^q`
approximation stability of `ℱ t`-strong measurability for space-time pairings.

## Main Results
1. `spatialBox`, `spatialBoxPoint`, `spatialBoxGrid`, `spatialElemField`: elementary spatial-box
   predictable integrands and their measurability / pairing reduction to `cylElemIntegrand`.
2. `tendsto_eLpNorm_heatKernel_conv_sub`, `tendsto_lintegral_shiftedTimeAvg_sub`, and
   `heatKernel_shift_le_double`: `L^p` convergence tools for spatial heat smoothing, shifted
   dyadic time averaging, and spatial box discretization.
3. `lintegral_tsum_integral_mul_sq_le` and `lintegral_enorm_setIntegral_mul_le`: sharp `L²` and
   `L¹` pairing bounds controlled by `L^p(ℓ²)` / `L^p` space-time norms and spatial `L^q` norms.
4. `exists_stronglyMeasurable_ae_eq_setIntegral_mul_of_tendsto_Lq`: closure of `ℱ t`-strong
   measurability of space-time pairings under `L^q` test-function convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology TauCeti
open scoped Real ENNReal NNReal Convolution Laplacian

namespace ProbabilityTheory

/-! ### Section 1: Spatial-box elementary predictable integrands -/

section SpatialElemField

variable {d : ℕ} {Ω : Type*}

/-- Half-open dyadic spatial cube of side length `h` indexed by `α : Fin d → ℤ`. -/
def spatialBox (h : ℝ) (α : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (α i : ℝ) * h ≤ x i ∧ x i < ((α i : ℝ) + 1) * h}

/-- Lower-corner reference point of `spatialBox h α`. -/
def spatialBoxPoint (h : ℝ) (α : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => (α i : ℝ) * h)

/-- Finite grid of integer multi-indices covering `[-R, R)^d` at dyadic scale `2⁻ˡ`. -/
def spatialBoxGrid (d R l : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Ico (-(R : ℤ) * 2 ^ l) ((R : ℤ) * 2 ^ l)

/-- Space-time-mode elementary predictable field supported on time intervals `(u j, u (j + 1)]`,
modes `k < K`, and spatial boxes `spatialBox h α` (`α ∈ S`). -/
noncomputable def spatialElemField (u : ℕ → ℝ≥0) (N K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if k < K then
    ∑ j ∈ range N, (Set.Ioc (u j) (u (j + 1))).indicator
      (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) x) r
  else 0

@[simp] theorem mem_spatialBox {h : ℝ} {α : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ spatialBox h α ↔ ∀ i : Fin d, (α i : ℝ) * h ≤ x i ∧ x i < ((α i : ℝ) + 1) * h :=
  Iff.rfl

@[simp] theorem spatialBoxPoint_apply (h : ℝ) (α : Fin d → ℤ) (i : Fin d) :
    spatialBoxPoint h α i = (α i : ℝ) * h := rfl

@[simp] theorem spatialElemField_of_ge (u : ℕ → ℝ≥0) (N K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (r : ℝ≥0) (ω : Ω) {k : ℕ} (hk : K ≤ k)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialElemField u N K h S a r ω k x = 0 :=
  ite_eq_right (not_lt.mpr hk)

theorem spatialElemField_eq_cylElemIntegrand (u : ℕ → ℝ≥0) (N K : ℕ) (h : ℝ)
    (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialElemField u N K h S a r ω k x =
      cylElemIntegrand u N K
        (fun j ω k => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) x) r ω k :=
  rfl

theorem measurableSet_spatialBox (h : ℝ) (α : Fin d → ℤ) :
    MeasurableSet (spatialBox h α) := by
  have heq : spatialBox h α =
      ⋂ i : Fin d, ({x : EuclideanSpace ℝ (Fin d) | (α i : ℝ) * h ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin d) | x i < ((α i : ℝ) + 1) * h}) := by
    ext x; simp [spatialBox]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable
  · exact measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const

theorem pairwise_disjoint_spatialBox {h : ℝ} (hh : 0 < h) :
    Pairwise (fun α β : Fin d → ℤ => Disjoint (spatialBox h α) (spatialBox h β)) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro x hxα hxβ
  apply hne; ext i
  have h1 := hxα i
  have h2 := hxβ i
  have hlt1 : (α i : ℝ) < (β i : ℝ) + 1 := by nlinarith
  have hlt2 : (β i : ℝ) < (α i : ℝ) + 1 := by nlinarith
  have h1' : α i < β i + 1 := by exact_mod_cast hlt1
  have h2' : β i < α i + 1 := by exact_mod_cast hlt2
  omega

theorem norm_sub_spatialBoxPoint_le {h : ℝ} (hh : 0 < h) {α : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ spatialBox h α) :
    ‖x - spatialBoxPoint h α‖ ≤ Real.sqrt d * h := by
  have hsq : ‖x - spatialBoxPoint h α‖ ^ 2 ≤ (Real.sqrt d * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin d) : ‖(x - spatialBoxPoint h α) i‖ ^ 2 ≤ h ^ 2 := by
      have hi := hx i
      rw [Real.norm_eq_abs, sq_abs]
      have hdiff : (x - spatialBoxPoint h α) i = x i - (α i : ℝ) * h := rfl
      rw [hdiff]
      nlinarith
    calc ∑ i : Fin d, ‖(x - spatialBoxPoint h α) i‖ ^ 2
        ≤ ∑ _i : Fin d, h ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * h ^ 2 := by simp
      _ = (Real.sqrt d * h) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hnn : 0 ≤ Real.sqrt d * h := by positivity
  nlinarith [sq_nonneg (‖x - spatialBoxPoint h α‖ - Real.sqrt d * h),
    norm_nonneg (x - spatialBoxPoint h α)]

theorem exists_unique_mem_spatialBoxGrid {R l : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, -(R : ℝ) ≤ x i ∧ x i < (R : ℝ)) :
    ∃ α ∈ spatialBoxGrid d R l, x ∈ spatialBox ((2 : ℝ)⁻¹ ^ l) α := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ l
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hhpos : 0 < h := by positivity
  let α : Fin d → ℤ := fun i => Int.floor (x i * (2 : ℝ) ^ l)
  refine ⟨α, ?_, fun i => ?_⟩
  · simp only [spatialBoxGrid, Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    have hxi := hx i
    constructor
    · refine Int.le_floor.mpr ?_
      push_cast
      nlinarith
    · refine Int.floor_lt.mpr ?_
      push_cast
      nlinarith
  · have h1 : (α i : ℝ) ≤ x i * (2 : ℝ) ^ l := Int.floor_le _
    have h2 : x i * (2 : ℝ) ^ l < (α i : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : (2 : ℝ) ^ l * h = 1 := by
      dsimp only [h]; rw [inv_pow, mul_inv_cancel₀ h2pos.ne']
    constructor
    · calc (α i : ℝ) * h ≤ (x i * (2 : ℝ) ^ l) * h :=
            mul_le_mul_of_nonneg_right h1 hhpos.le
        _ = x i * ((2 : ℝ) ^ l * h) := by ring
        _ = x i := by rw [hmul, mul_one]
    · calc x i = x i * ((2 : ℝ) ^ l * h) := by rw [hmul, mul_one]
        _ = (x i * (2 : ℝ) ^ l) * h := by ring
        _ < ((α i : ℝ) + 1) * h := mul_lt_mul_of_pos_right h2 hhpos

theorem spatialElemField_joint_stronglyMeasurable [MeasurableSpace Ω]
    {u : ℕ → ℝ≥0} {N K : ℕ} {h : ℝ} {S : Finset (Fin d → ℤ)}
    {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ha : ∀ j < N, ∀ k < K, ∀ α ∈ S, StronglyMeasurable (fun ω => a j ω k α)) (k : ℕ) :
    StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
      spatialElemField u N K h S a q.1 q.2.1 k q.2.2) := by
  by_cases hk : k < K
  · simp only [spatialElemField, ite_eq_left hk]
    refine Finset.stronglyMeasurable_fun_sum (range N) fun j hj => ?_
    have hset : MeasurableSet
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (u j) (u (j + 1))} :=
      measurableSet_Ioc.preimage measurable_fst
    have hind : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
        (Set.Ioc (u j) (u (j + 1))).indicator
          (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j q.2.1 k α) q.2.2) q.1) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (u j) (u (j + 1))}.indicator
          (fun q => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j q.2.1 k α) q.2.2) := by
      ext q
      by_cases hq : q.1 ∈ Set.Ioc (u j) (u (j + 1))
      · have hq' : q ∈
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (u j) (u (j + 1))} := hq
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      · have hq' : q ∉
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (u j) (u (j + 1))} := hq
        rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    rw [hind]
    refine StronglyMeasurable.indicator ?_ hset
    refine Finset.stronglyMeasurable_fun_sum S fun α hα => ?_
    have hbox : MeasurableSet
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.2.2 ∈ spatialBox h α} :=
      (measurableSet_spatialBox h α).preimage (measurable_snd.comp measurable_snd)
    have hind2 : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
        (spatialBox h α).indicator (fun _ => a j q.2.1 k α) q.2.2) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.2.2 ∈ spatialBox h α}.indicator
          (fun q => a j q.2.1 k α) := by
      ext q
      by_cases hq : q.2.2 ∈ spatialBox h α
      · have hq' : q ∈ {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.2.2 ∈ spatialBox h α} := hq
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      · have hq' : q ∉ {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.2.2 ∈ spatialBox h α} := hq
        rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    rw [hind2]
    exact ((ha j (mem_range.mp hj) k hk α hα).comp_measurable
      (measurable_fst.comp measurable_snd)).indicator hbox
  · simp only [spatialElemField, ite_eq_right hk]
    exact stronglyMeasurable_const

theorem spatialElemField_sec_stronglyMeasurable (u : ℕ → ℝ≥0) (N K : ℕ) (h : ℝ)
    (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
      spatialElemField u N K h S a r ω k x) := by
  by_cases hk : k < K
  · simp only [spatialElemField, ite_eq_left hk]
    refine Finset.stronglyMeasurable_fun_sum (range N) fun j _ => ?_
    by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1))
    · simp only [Set.indicator_of_mem hr]
      exact Finset.stronglyMeasurable_fun_sum S fun α _ =>
        stronglyMeasurable_const.indicator (measurableSet_spatialBox h α)
    · simp only [Set.indicator_of_notMem hr]
      exact stronglyMeasurable_const
  · simp only [spatialElemField, ite_eq_right hk]
    exact stronglyMeasurable_const

theorem integral_spatialElemField_mul_eq_cylElemIntegrand (u : ℕ → ℝ≥0) (N K : ℕ) (h : ℝ)
    (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ volume)
    (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), spatialElemField u N K h S a r ω k x * ψ x) =
      cylElemIntegrand u N K
        (fun j ω k => ∑ α ∈ S, a j ω k α * ∫ x in spatialBox h α, ψ x) r ω k := by
  by_cases hk : k < K
  · simp only [spatialElemField, cylElemIntegrand_def, ite_eq_left hk]
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        (∑ j ∈ range N, (Set.Ioc (u j) (u (j + 1))).indicator
          (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) x) r) * ψ x =
        ∑ j ∈ range N, (Set.Ioc (u j) (u (j + 1))).indicator
          (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun y => a j ω k α * ψ y) x) r := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1))
      · simp only [Set.indicator_of_mem hr, sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hx : x ∈ spatialBox h α <;> simp [hx]
      · simp [hr]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1))
      · simp only [Set.indicator_of_mem hr]
        rw [integral_finsetSum _ fun α _ =>
          (hψ.const_mul (a j ω k α)).indicator (measurableSet_spatialBox h α)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_indicator (measurableSet_spatialBox h α), integral_const_mul]
      · simp [hr]
    · by_cases hr : r ∈ Set.Ioc (u j) (u (j + 1))
      · simp only [Set.indicator_of_mem hr]
        exact integrable_finsetSum _ fun α _ =>
          (hψ.const_mul (a j ω k α)).indicator (measurableSet_spatialBox h α)
      · simp only [Set.indicator_of_notMem hr]; exact integrable_zero _ _ _
  · simp [spatialElemField, cylElemIntegrand_def, hk]

end SpatialElemField

/-! ### Section 2: $L^p$ smoothing, shifted time averaging, and Gaussian shift bounds -/

section LpApproxTools

variable {d : ℕ}

/-- Spatial heat smoothing converges in `L^p(ℝ^d)` as `t → 0⁺` for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_heatKernel_conv_sub {p : ℝ} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun t : ℝ =>
      eLpNorm (fun x => (heatKernel t ⋆ f) x - f x) (ENNReal.ofReal p) volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq1⟩
  have hlim := tendsto_convolutionLp_heatKernel (E := EuclideanSpace ℝ (Fin d))
    ENNReal.ofReal_ne_top (hf.toLp f)
  have hed : Tendsto (fun t : ℝ =>
      edist (convolutionLp ENNReal.ofReal_ne_top (heatKernel t) volume (hf.toLp f))
        (hf.toLp f)) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_dist_tendsto_zero.1 hlim)
    simpa only [Function.comp_def, ← edist_dist, ENNReal.ofReal_zero] using h
  refine hed.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [convolutionLp_ae_eq_convolution ENNReal.ofReal_ne_top
    (integrable_heatKernel ht) hf, hf.coeFn_toLp] with x h1 h2
  simp only [Pi.sub_apply, h1, h2]

/-- Uniform Gaussian shift domination: for `‖x - y‖ ≤ R` and `ε > 0`,
`K_ε(y - z) ≤ 2^{d/2} exp(R² / (4 ε)) K_{2 ε}(x - z)` for all `z`. -/
theorem heatKernel_shift_le_double {ε R : ℝ} (hε : 0 < ε) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ‖x - y‖ ≤ R) (z : EuclideanSpace ℝ (Fin d)) :
    heatKernel ε (y - z) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε)) * heatKernel (2 * ε) (x - z) := by
  rw [heatKernel_apply, heatKernel_apply]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  rw [hfin]
  have hpref : (4 * π * ε) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (2 * ε)) ^ (-(d : ℝ) / 2) := by
    have h4 : 4 * π * (2 * ε) = 2 * (4 * π * ε) := by ring
    rw [h4, Real.mul_rpow two_pos.le (by positivity), ← mul_assoc,
      ← Real.rpow_add two_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  have htri : ‖x - z‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * R ^ 2 := by
    have h1 : ‖x - z‖ ≤ ‖y - z‖ + ‖x - y‖ := by
      simpa [add_comm, sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
    have h2 : ‖x - z‖ ≤ ‖y - z‖ + R := h1.trans (by linarith)
    nlinarith [sq_nonneg (‖y - z‖ - R), norm_nonneg (x - z)]
  have hexp : -‖y - z‖ ^ 2 / (4 * ε) ≤ R ^ 2 / (4 * ε) + -‖x - z‖ ^ 2 / (4 * (2 * ε)) := by
    have hnum : -‖y - z‖ ^ 2 ≤ R ^ 2 - ‖x - z‖ ^ 2 / 2 := by linarith
    calc -‖y - z‖ ^ 2 / (4 * ε)
        ≤ (R ^ 2 - ‖x - z‖ ^ 2 / 2) / (4 * ε) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = R ^ 2 / (4 * ε) + -‖x - z‖ ^ 2 / (4 * (2 * ε)) := by ring
  rw [hpref, mul_assoc ((2 : ℝ) ^ ((d : ℝ) / 2)), mul_assoc ((2 : ℝ) ^ ((d : ℝ) / 2)),
    mul_left_comm (Real.exp (R ^ 2 / (4 * ε))), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)) (by positivity)

/-- Dyadic time grid `u(T, m, j) = j * T / 2^m`. -/
noncomputable def dyadicTimeGrid (T : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * T / (2 : ℝ≥0) ^ m

@[simp] theorem dyadicTimeGrid_zero (T : ℝ≥0) (m : ℕ) : dyadicTimeGrid T m 0 = 0 := by
  simp [dyadicTimeGrid]

@[simp] theorem dyadicTimeGrid_end (T : ℝ≥0) (m : ℕ) :
    dyadicTimeGrid T m (2 ^ m) = T := by
  simp only [dyadicTimeGrid, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ T (pow_ne_zero m two_ne_zero)

theorem dyadicTimeGrid_monotone (T : ℝ≥0) (m : ℕ) : Monotone (dyadicTimeGrid T m) := fun _ _ hij =>
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

theorem dyadicTimeGrid_le_T (T : ℝ≥0) (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicTimeGrid T m j ≤ T :=
  (dyadicTimeGrid_monotone T m hj).trans_eq (dyadicTimeGrid_end T m)

theorem dyadicTimeGrid_step (T : ℝ≥0) (m j : ℕ) :
    ((dyadicTimeGrid T m (j + 1) : ℝ) - (dyadicTimeGrid T m j : ℝ)) = (T : ℝ) / (2 : ℝ) ^ m := by
  simp only [dyadicTimeGrid]
  push_cast
  ring

/-- Shifted dyadic time-averaging operator on `(0, T]`: on `(u_{j+1}, u_{j+2}]`, takes the average
of `F` over the preceding interval `(u_j, u_{j+1}]`, and vanishes on `(0, u_1]`. -/
noncomputable def shiftedTimeAvg (T : ℝ≥0) (m : ℕ) (F : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ :=
  ∑ j ∈ range (2 ^ m - 1),
    (Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))).indicator
      (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
        ∫ s in Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)), F s ∂nnvolume) r

theorem shiftedTimeAvg_sub (T : ℝ≥0) (m : ℕ) {F G : ℝ≥0 → ℝ}
    (hF : IntegrableOn F (Set.Ioc (0 : ℝ≥0) T) nnvolume)
    (hG : IntegrableOn G (Set.Ioc (0 : ℝ≥0) T) nnvolume) (r : ℝ≥0) :
    shiftedTimeAvg T m (fun s => F s - G s) r =
      shiftedTimeAvg T m F r - shiftedTimeAvg T m G r := by
  simp only [shiftedTimeAvg, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : j + 1 ≤ 2 ^ m := by
    have := mem_range.mp hj
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hsub : Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
    Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m hj2)
  by_cases hr : r ∈ Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))
  · simp only [Set.indicator_of_mem hr, integral_sub (hF.mono_set hsub) (hG.mono_set hsub), mul_sub]
  · simp [hr]

/-- Contraction of `shiftedTimeAvg` in `L^p(0, T]` (`1 ≤ p`, `0 < T`). -/
theorem lintegral_enorm_shiftedTimeAvg_rpow_le {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp1 : 1 ≤ p)
    (m : ℕ) {F : ℝ≥0 → ℝ} (hF : AEStronglyMeasurable F (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))) :
    ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m F r‖ₑ ^ p ∂nnvolume ≤
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖F r‖ₑ ^ p ∂nnvolume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let u := dyadicTimeGrid T m
  set dt : ℝ := (T : ℝ) / (2 : ℝ) ^ m
  have hdt_pos : 0 < dt := by positivity
  have hdisj : Pairwise fun i j : ℕ =>
      Disjoint (Set.Ioc (u (i + 1)) (u (i + 2))) (Set.Ioc (u (j + 1)) (u (j + 2))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))
    · exact (Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))).symm
  have hdisj0 : Pairwise fun i j : ℕ =>
      Disjoint (Set.Ioc (u i) (u (i + 1))) (Set.Ioc (u j) (u (j + 1))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))
    · exact (Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))).symm
  have hpt (r : ℝ≥0) : ‖shiftedTimeAvg T m F r‖ₑ ^ p =
      ∑ j ∈ range (2 ^ m - 1),
        (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
          (fun _ => ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ^ p) r := by
    by_cases hex : ∃ j ∈ range (2 ^ m - 1), r ∈ Set.Ioc (u (j + 1)) (u (j + 2))
    · obtain ⟨j₀, hj₀, hr₀⟩ := hex
      have huniq (j : ℕ) (hj : j ≠ j₀) : r ∉ Set.Ioc (u (j + 1)) (u (j + 2)) := fun h =>
        Set.disjoint_left.mp (hdisj hj) h hr₀
      have hsum1 : shiftedTimeAvg T m F r =
          dt⁻¹ * ∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), F s ∂nnvolume := by
        rw [shiftedTimeAvg, Finset.sum_eq_single j₀]
        · simp only [u, Set.indicator_of_mem hr₀, dt, inv_div]
        · intro j _ hne; exact Set.indicator_of_notMem (huniq j hne) _
        · intro h; exact absurd hj₀ h
      rw [hsum1, Finset.sum_eq_single j₀]
      · simp [Set.indicator_of_mem hr₀]
      · intro j _ hne; exact Set.indicator_of_notMem (huniq j hne) _
      · intro h; exact absurd hj₀ h
    · push Not at hex
      have h0 : shiftedTimeAvg T m F r = 0 :=
        Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _
      rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
      exact (Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _).symm
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun _ _ => measurable_const.indicator measurableSet_Ioc]
  have hterm (j : ℕ) (hj : j ∈ range (2 ^ m - 1)) :
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
          (fun _ => ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ^ p) r ∂nnvolume ≤
      ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by
    have hj_lt : j < 2 ^ m - 1 := mem_range.mp hj
    have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hj2_le : j + 2 ≤ 2 ^ m := by omega
    have hsub2 : Set.Ioc (u (j + 1)) (u (j + 2)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m hj2_le)
    have hsub1 : Set.Ioc (u j) (u (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))
    have hvol (k : ℕ) : nnvolume (Set.Ioc (u k) (u (k + 1))) = ENNReal.ofReal dt := by
      rw [nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_sub (dyadicTimeGrid_monotone T m (Nat.le_succ k))]
      exact congrArg ENNReal.ofReal (dyadicTimeGrid_step T m k)
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub2, lintegral_const, Measure.restrict_apply_univ,
      hvol (j + 1)]
    have hint_le : ‖∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ≤
        ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ∂nnvolume :=
      eNorm_integral_le_lintegral_eNorm _
    have havg_le : ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ^ p ≤
        (ENNReal.ofReal dt)⁻¹ * ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by
      have hmul_en : ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ =
          (ENNReal.ofReal dt)⁻¹ * ‖∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ := by
        rw [eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hdt_pos.le),
          ENNReal.ofReal_inv_of_pos hdt_pos]
      rw [hmul_en]
      have h1 := ENNReal.rpow_le_rpow (mul_le_mul_right hint_le (ENNReal.ofReal dt)⁻¹) hp0.le
      refine h1.trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rcases hp1.eq_or_lt with rfl | hp_gt
      · simp
      · set q : ℝ := p / (p - 1)
        have hconj : p.HolderConjugate q := by
          refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
          have hp1' : p - 1 ≠ 0 := by linarith
          dsimp only [q]; field_simp; ring
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq
          (nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))) hconj
          (hF.mono_measure (Measure.restrict_mono hsub1 le_rfl)).eNorm
          aemeasurable_const (f := fun s => ‖F s‖ₑ) (g := fun _ => (1 : ℝ≥0∞))
        simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
          Measure.restrict_apply_univ, hvol j] at hhol
        have hpow := ENNReal.rpow_le_rpow hhol hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul] at hpow
        have hexp : 1 / q * p = p - 1 := by
          have hp1' : p - 1 ≠ 0 := by linarith
          dsimp only [q]; field_simp
        rw [hexp] at hpow
        calc (ENNReal.ofReal dt)⁻¹ ^ p * (∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ∂nnvolume) ^ p
            ≤ (ENNReal.ofReal dt)⁻¹ ^ p *
                ((∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume) *
                  ENNReal.ofReal dt ^ (p - 1)) := mul_le_mul_right hpow _
          _ = ((ENNReal.ofReal dt)⁻¹ ^ p * ENNReal.ofReal dt ^ (p - 1)) *
                ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by ring
          _ = (ENNReal.ofReal dt)⁻¹ * ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by
                congr 1
                rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg,
                  ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hdt_pos).ne' ENNReal.ofReal_ne_top,
                  show -p + (p - 1) = -1 by ring, ENNReal.rpow_neg_one]
    calc ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ^ p * ENNReal.ofReal dt
        ≤ ((ENNReal.ofReal dt)⁻¹ * ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume) *
            ENNReal.ofReal dt := mul_le_mul_left havg_le _
      _ = ((ENNReal.ofReal dt)⁻¹ * ENNReal.ofReal dt) *
            ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by ring
      _ = ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by
            rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hdt_pos).ne' ENNReal.ofReal_ne_top,
              one_mul]
  calc ∑ j ∈ range (2 ^ m - 1), ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
            (fun _ => ‖dt⁻¹ * ∫ s in Set.Ioc (u j) (u (j + 1)), F s ∂nnvolume‖ₑ ^ p) r ∂nnvolume
      ≤ ∑ j ∈ range (2 ^ m - 1), ∫⁻ s in Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume :=
          Finset.sum_le_sum fun j hj => hterm j hj
    _ = ∫⁻ s in ⋃ j ∈ range (2 ^ m - 1), Set.Ioc (u j) (u (j + 1)), ‖F s‖ₑ ^ p ∂nnvolume := by
          rw [lintegral_biUnion_finset (fun i _ j _ hij => hdisj0 hij)
            (fun _ _ => measurableSet_Ioc)]
    _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ‖F s‖ₑ ^ p ∂nnvolume := by
          refine lintegral_mono_set (Set.iUnion₂_subset fun j hj => ?_)
          have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have hj1 : j + 1 ≤ 2 ^ m := by have := mem_range.mp hj; omega
          exact Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m hj1)

/-- Shifted dyadic time averages converge in `L^p(0, T]` as `m → ∞` for `1 ≤ p` and `0 < T`. -/
theorem tendsto_lintegral_shiftedTimeAvg_sub {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp1 : 1 ≤ p)
    {F : ℝ≥0 → ℝ} (hF : MemLp F (ENNReal.ofReal p) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))) :
    Tendsto (fun m : ℕ =>
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m F r - F r‖ₑ ^ p ∂nnvolume)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hcont_case : ∀ g : ℝ≥0 → ℝ, Continuous g →
      Tendsto (fun m : ℕ =>
        ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p ∂nnvolume)
        atTop (𝓝 0) := by
    intro g hg
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hg.continuousOn
    set M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hMg : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, |g s| ≤ M := fun s hs => by
      rw [← Real.norm_eq_abs]; exact (hM₀ s hs).trans (le_max_left M₀ 0)
    have huc : UniformContinuousOn g (Set.Icc (0 : ℝ≥0) T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨δr, hδr_pos, hδr_le⟩ : ∃ δr : ℝ, 0 < δr ∧
        ENNReal.ofReal ((T : ℝ) * δr ^ p + (2 * M) ^ p * δr) ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, zero_lt_one, le_top⟩
      · set c : ℝ := min 1 (ε.toReal / (2 * ((T : ℝ) + (2 * M) ^ p + 1)))
        have hc_pos : 0 < c := by
          have : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
          positivity
        refine ⟨c, hc_pos, ?_⟩
        have hc1 : c ≤ 1 := min_le_left _ _
        have hcp : c ^ p ≤ c := by
          calc c ^ p ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc_pos hc1 hp1
            _ = c := Real.rpow_one c
        have hsum : (T : ℝ) * c ^ p + (2 * M) ^ p * c ≤ ε.toReal := by
          have h1 : (T : ℝ) * c ^ p + (2 * M) ^ p * c ≤ ((T : ℝ) + (2 * M) ^ p + 1) * c := by
            have hTnn : 0 ≤ (T : ℝ) := hT_pos.le
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) p]
          have h2 : c ≤ ε.toReal / (2 * ((T : ℝ) + (2 * M) ^ p + 1)) := min_le_right _ _
          have hden : 0 < (T : ℝ) + (2 * M) ^ p + 1 := by
            have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) p
            linarith
          have h3 : ((T : ℝ) + (2 * M) ^ p + 1) * c ≤ ε.toReal / 2 := by
            calc ((T : ℝ) + (2 * M) ^ p + 1) * c
                ≤ ((T : ℝ) + (2 * M) ^ p + 1) * (ε.toReal / (2 * ((T : ℝ) + (2 * M) ^ p + 1))) :=
                  mul_le_mul_of_nonneg_left h2 hden.le
              _ = ε.toReal / 2 := by field_simp
          linarith [ENNReal.toReal_nonneg (a := ε)]
        exact (ENNReal.ofReal_le_ofReal hsum).trans (by rw [ENNReal.ofReal_toReal hne])
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc δr hδr_pos
    have hpow_lim : Tendsto (fun m : ℕ => (T : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (T : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 ((T : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa [one_div, inv_pow, div_eq_mul_inv] using h1
    have hev : ∀ᶠ m : ℕ in atTop,
        (T : ℝ) / (2 : ℝ) ^ m < min (η / 2) δr ∧ 1 ≤ m := by
      refine (hpow_lim.eventually (gt_mem_nhds (lt_min (half_pos hη_pos) hδr_pos))).and
        (eventually_ge_atTop 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀, fun m hm => ?_⟩
    obtain ⟨hdt_lt, hm1⟩ := hN₀ m hm
    let u := dyadicTimeGrid T m
    set dt : ℝ := (T : ℝ) / (2 : ℝ) ^ m
    have hdt_pos : 0 < dt := by positivity
    have hdt_lt_η : 2 * dt < η := by linarith [hdt_lt.trans_le (min_le_left _ _)]
    have hdt_lt_δ : dt < δr := hdt_lt.trans_le (min_le_right _ _)
    have hpow2 : 2 ≤ 2 ^ m :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm1)
    have hdisj : Pairwise fun i j : ℕ =>
        Disjoint (Set.Ioc (u (i + 1)) (u (i + 2))) (Set.Ioc (u (j + 1)) (u (j + 2))) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))
      · exact (Set.Ioc_disjoint_Ioc_of_le (dyadicTimeGrid_monotone T m (by omega))).symm
    have hpt_bd (r : ℝ≥0) (hr : r ∈ Set.Ioc (0 : ℝ≥0) T) :
        ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p ≤
          (Set.Ioc (0 : ℝ≥0) (u 1)).indicator (fun _ => ENNReal.ofReal ((2 * M) ^ p)) r +
          ENNReal.ofReal (δr ^ p) := by
      by_cases hr1 : r ≤ u 1
      · have hzero : shiftedTimeAvg T m g r = 0 := by
          refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hrj => ?_) _
          have hle : u 1 ≤ u (j + 1) := dyadicTimeGrid_monotone T m (by omega)
          exact not_lt_of_ge (hr1.trans hle) hrj.1
        have hr_mem : r ∈ Set.Ioc (0 : ℝ≥0) (u 1) := ⟨hr.1, hr1⟩
        rw [hzero, zero_sub, eNorm_neg, Set.indicator_of_mem hr_mem]
        refine le_add_right ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
          ((hMg r ⟨hr.1.le, hr.2⟩).trans (by linarith)) hp0.le)
      · push Not at hr1
        have hex : ∃ j ∈ range (2 ^ m - 1), r ∈ Set.Ioc (u (j + 1)) (u (j + 2)) := by
          have hr_div_gt : (1 : ℝ) < (r : ℝ) / dt := by
            rw [one_lt_div hdt_pos]
            have hu1 : (u 1 : ℝ) = dt := by simp [u, dyadicTimeGrid, dt]
            rw [← hu1]; exact NNReal.coe_lt_coe.mpr hr1
          have hr_div_le : (r : ℝ) / dt ≤ (2 : ℝ) ^ m := by
            rw [div_le_iff₀ hdt_pos]
            have : (2 : ℝ) ^ m * dt = (T : ℝ) := by dsimp only [dt]; field_simp
            rw [this]; exact NNReal.coe_le_coe.mpr hr.2
          have hceil_ge : 2 ≤ Nat.ceil ((r : ℝ) / dt) := by
            have : (1 : ℕ) < Nat.ceil ((r : ℝ) / dt) := Nat.lt_ceil.mpr (by simpa using hr_div_gt)
            omega
          have hceil_le : Nat.ceil ((r : ℝ) / dt) ≤ 2 ^ m :=
            Nat.ceil_le.mpr (by simpa using hr_div_le)
          refine ⟨Nat.ceil ((r : ℝ) / dt) - 2, mem_range.mpr (by omega), ?_, ?_⟩
          · rw [← NNReal.coe_lt_coe]
            have h1 : (Nat.ceil ((r : ℝ) / dt) - 2 + 1 : ℕ) =
                Nat.ceil ((r : ℝ) / dt) - 1 := by omega
            rw [h1]
            have hlt : ((Nat.ceil ((r : ℝ) / dt) - 1 : ℕ) : ℝ) < (r : ℝ) / dt := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
            have heq : (u (Nat.ceil ((r : ℝ) / dt) - 1) : ℝ) =
                ((Nat.ceil ((r : ℝ) / dt) - 1 : ℕ) : ℝ) * dt := by
              simp only [u, dyadicTimeGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
                NNReal.coe_pow, NNReal.coe_ofNat, dt]; ring
            rw [heq]; exact (lt_div_iff₀ hdt_pos).mp hlt
          · rw [← NNReal.coe_le_coe]
            have h2 : (Nat.ceil ((r : ℝ) / dt) - 2 + 2 : ℕ) = Nat.ceil ((r : ℝ) / dt) := by omega
            rw [h2]
            have hle : (r : ℝ) / dt ≤ (Nat.ceil ((r : ℝ) / dt) : ℝ) := Nat.le_ceil _
            have heq : (u (Nat.ceil ((r : ℝ) / dt)) : ℝ) = (Nat.ceil ((r : ℝ) / dt) : ℝ) * dt := by
              simp only [u, dyadicTimeGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
                NNReal.coe_pow, NNReal.coe_ofNat, dt]; ring
            rw [heq]; exact (div_le_iff₀ hdt_pos).mp hle
        obtain ⟨j₀, hj₀, hr₀⟩ := hex
        have huniq (j : ℕ) (hj : j ≠ j₀) : r ∉ Set.Ioc (u (j + 1)) (u (j + 2)) := fun h =>
          Set.disjoint_left.mp (hdisj hj) h hr₀
        have hval : shiftedTimeAvg T m g r =
            dt⁻¹ * ∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), g s ∂nnvolume := by
          rw [shiftedTimeAvg, Finset.sum_eq_single j₀]
          · simp only [u, Set.indicator_of_mem hr₀, dt, inv_div]
          · intro j _ hne; exact Set.indicator_of_notMem (huniq j hne) _
          · intro h; exact absurd hj₀ h
        have hvol0 : nnvolume.real (Set.Ioc (u j₀) (u (j₀ + 1))) = dt := by
          rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
            NNReal.coe_sub (dyadicTimeGrid_monotone T m (Nat.le_succ j₀)),
            dyadicTimeGrid_step T m j₀]
        have hsub0 : Set.Ioc (u j₀) (u (j₀ + 1)) ⊆ Set.Icc (0 : ℝ≥0) T :=
          (Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m
            (by have := mem_range.mp hj₀; omega))).trans Set.Ioc_subset_Icc_self
        have hg_int : IntegrableOn g (Set.Ioc (u j₀) (u (j₀ + 1))) nnvolume :=
          (hg.continuousOn.integrableOn_Icc).mono_set hsub0
        have hfin_u : nnvolume (Set.Ioc (u j₀) (u (j₀ + 1))) ≠ ⊤ := by
          rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
        have hdiff_le : |shiftedTimeAvg T m g r - g r| ≤ δr := by
          rw [hval]
          have hsub_eq : dt⁻¹ * (∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), g s ∂nnvolume) - g r =
              dt⁻¹ * ∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), (g s - g r) ∂nnvolume := by
            rw [integral_sub hg_int (integrableOn_const hfin_u),
              setIntegral_const, smul_eq_mul, hvol0, mul_sub, inv_mul_cancel_left₀ hdt_pos.ne']
          rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hdt_pos)]
          have hbd : |∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), (g s - g r) ∂nnvolume| ≤ dt * δr := by
            have hnorm := norm_integral_le_integral_norm
              (f := fun s => g s - g r) (μ := nnvolume.restrict (Set.Ioc (u j₀) (u (j₀ + 1))))
            rw [Real.norm_eq_abs] at hnorm
            refine hnorm.trans ?_
            have hpt_s : ∀ s ∈ Set.Ioc (u j₀) (u (j₀ + 1)), ‖g s - g r‖ ≤ δr := fun s hs => by
              have hdist : dist s r < η := by
                rw [NNReal.dist_eq, abs_lt]
                have h1 : (u j₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1.le
                have h2 : (s : ℝ) ≤ (u (j₀ + 1) : ℝ) := NNReal.coe_le_coe.mpr hs.2
                have h3 : (u (j₀ + 1) : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr₀.1.le
                have h4 : (r : ℝ) ≤ (u (j₀ + 2) : ℝ) := NNReal.coe_le_coe.mpr hr₀.2
                have hst1 := dyadicTimeGrid_step T m j₀
                have hst2 := dyadicTimeGrid_step T m (j₀ + 1)
                constructor <;> linarith
              have hd := hη s (hsub0 hs) r ⟨hr.1.le, hr.2⟩ hdist
              simpa [Real.dist_eq, Real.norm_eq_abs] using hd.le
            have hconst := setIntegral_mono_on
              (hg_int.sub (integrableOn_const hfin_u)).norm
              (integrableOn_const hfin_u) measurableSet_Ioc hpt_s
            simpa [setIntegral_const, smul_eq_mul, hvol0] using hconst
          calc dt⁻¹ * |∫ s in Set.Ioc (u j₀) (u (j₀ + 1)), (g s - g r) ∂nnvolume|
              ≤ dt⁻¹ * (dt * δr) := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hdt_pos).le
            _ = δr := inv_mul_cancel_left₀ hdt_pos.ne' δr
        refine le_add_left ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hp0.le)
    have hvolT : nnvolume (Set.Ioc (0 : ℝ≥0) T) = ENNReal.ofReal (T : ℝ) := by
      rw [nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]
    have hvol1 : nnvolume (Set.Ioc (0 : ℝ≥0) (u 1)) = ENNReal.ofReal dt := by
      rw [nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal]
      congr 1; simp [u, dyadicTimeGrid, dt]
    have hsub1 : Set.Ioc (0 : ℝ≥0) (u 1) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc_right (dyadicTimeGrid_le_T T m (by omega))
    calc ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p ∂nnvolume
        ≤ ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
            ((Set.Ioc (0 : ℝ≥0) (u 1)).indicator (fun _ => ENNReal.ofReal ((2 * M) ^ p)) r +
              ENNReal.ofReal (δr ^ p)) ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc hpt_bd
      _ = ENNReal.ofReal ((2 * M) ^ p) * ENNReal.ofReal dt +
            ENNReal.ofReal (δr ^ p) * ENNReal.ofReal (T : ℝ) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub1,
            lintegral_const, lintegral_const, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ, hvol1, hvolT]
      _ = ENNReal.ofReal ((T : ℝ) * δr ^ p + (2 * M) ^ p * dt) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) p),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hδr_pos.le p),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((T : ℝ) * δr ^ p + (2 * M) ^ p * δr) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left hdt_lt_δ.le
            (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) p)
          linarith
      _ ≤ ε := hδr_le
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have h3p : ENNReal.ofReal ((3 : ℝ) ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set η_enn : ℝ≥0∞ := (ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p))) ^ (1 / p)
  have hη_ne0 : η_enn ≠ 0 := by
    have hdiv : ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) ≠ 0 :=
      (ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)).ne'
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hdiv) (by positivity)).ne'
  have hF_ext : MemLp ((Set.Ioc (0 : ℝ≥0) T).indicator F) (ENNReal.ofReal p) nnvolume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hF
  obtain ⟨g, _, hg_le, hg_cont, _⟩ :=
    hF_ext.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hη_ne0
  have hFg_pow : ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖F r - g r‖ₑ ^ p ∂nnvolume ≤
      ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) := by
    have hsub : eLpNorm (F - g) (ENNReal.ofReal p) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) ≤
        η_enn := by
      have h1 : eLpNorm (F - g) (ENNReal.ofReal p) (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) =
          eLpNorm ((Set.Ioc (0 : ℝ≥0) T).indicator F - g) (ENNReal.ofReal p)
            (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp [Pi.sub_apply, Set.indicator_of_mem hr]
      rw [h1]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hg_le
    have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        (hF.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable),
      ENNReal.toReal_ofReal hp0.le] at hsub
    have hpow := ENNReal.rpow_le_rpow hsub hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    dsimp only [η_enn] at hpow
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hg_lim := (ENNReal.tendsto_atTop_zero.mp (hcont_case g hg_cont))
    (ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)))
    (ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
  obtain ⟨N₀, hN₀⟩ := hg_lim
  refine ⟨N₀, fun m hm => ?_⟩
  have hF_int : IntegrableOn F (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    exact hF.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ≥0) T) nnvolume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htri (a b c : ℝ≥0∞) :
      (a + b + c) ^ p ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * (a ^ p + b ^ p + c ^ p) := by
    set M := max a (max b c)
    have hle : a + b + c ≤ 3 * M := by
      have ha : a ≤ M := le_max_left _ _
      have hb : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hc : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      calc a + b + c ≤ M + M + M := add_le_add (add_le_add ha hb) hc
        _ = 3 * M := by ring
    calc (a + b + c) ^ p ≤ (3 * M) ^ p := ENNReal.rpow_le_rpow hle hp0.le
      _ = ENNReal.ofReal ((3 : ℝ) ^ p) * M ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            show (3 : ℝ≥0∞) ^ p = ENNReal.ofReal ((3 : ℝ) ^ p) by
              rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * (a ^ p + b ^ p + c ^ p) := by
          refine mul_le_mul_right ?_ _
          rcases le_total a (max b c) with h1 | h1
          · rw [show M = max b c from max_eq_right h1]
            rcases le_total b c with h2 | h2
            · rw [max_eq_right h2]; exact le_add_left le_rfl
            · rw [max_eq_left h2]; exact le_add_right (le_add_left le_rfl)
          · rw [show M = a from max_eq_left h1]; exact le_add_right (le_add_right le_rfl)
  have havg_meas (h : ℝ≥0 → ℝ) :
      AEMeasurable (fun r => ‖shiftedTimeAvg T m h r‖ₑ ^ p)
        (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) := by
    have hsm : StronglyMeasurable (shiftedTimeAvg T m h) :=
      Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
        stronglyMeasurable_const.indicator measurableSet_Ioc
    exact hsm.aestronglyMeasurable.eNorm.pow_const p
  have hpt_le (r : ℝ≥0) : ‖shiftedTimeAvg T m F r - F r‖ₑ ^ p ≤
      ENNReal.ofReal ((3 : ℝ) ^ p) *
        (‖shiftedTimeAvg T m (fun s => F s - g s) r‖ₑ ^ p +
          ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p + ‖F r - g r‖ₑ ^ p) := by
    have hsplit : shiftedTimeAvg T m F r - F r =
        shiftedTimeAvg T m (fun s => F s - g s) r +
          (shiftedTimeAvg T m g r - g r) - (F r - g r) := by
      rw [shiftedTimeAvg_sub T m hF_int hg_int r]; ring
    rw [hsplit]
    have h1 : ‖shiftedTimeAvg T m (fun s => F s - g s) r +
        (shiftedTimeAvg T m g r - g r) - (F r - g r)‖ₑ ≤
        ‖shiftedTimeAvg T m (fun s => F s - g s) r‖ₑ +
          ‖shiftedTimeAvg T m g r - g r‖ₑ + ‖F r - g r‖ₑ :=
      (eNorm_sub_le).trans (add_le_add_left (eNorm_add_le _ _) _)
    exact (ENNReal.rpow_le_rpow h1 hp0.le).trans (htri _ _ _)
  have hterm1 : ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ‖shiftedTimeAvg T m (fun s => F s - g s) r‖ₑ ^ p ∂nnvolume ≤
      ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) :=
    (lintegral_enorm_shiftedTimeAvg_rpow_le hT hp1 m
      (hF.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable)).trans hFg_pow
  have hterm2 := hN₀ m hm
  have hm_all : AEMeasurable (fun r => ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p)
      (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) := by
    have hsm : StronglyMeasurable (shiftedTimeAvg T m g) :=
      Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
        stronglyMeasurable_const.indicator measurableSet_Ioc
    exact (hsm.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable).eNorm.pow_const p
  have hFg_am : AEMeasurable (fun r => ‖F r - g r‖ₑ ^ p)
      (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
    (hF.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable).eNorm.pow_const p
  calc ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m F r - F r‖ₑ ^ p ∂nnvolume
      ≤ ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal ((3 : ℝ) ^ p) *
          (‖shiftedTimeAvg T m (fun s => F s - g s) r‖ₑ ^ p +
            ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p + ‖F r - g r‖ₑ ^ p) ∂nnvolume :=
        lintegral_mono hpt_le
    _ = ENNReal.ofReal ((3 : ℝ) ^ p) *
          ((∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
              ‖shiftedTimeAvg T m (fun s => F s - g s) r‖ₑ ^ p ∂nnvolume) +
           (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖shiftedTimeAvg T m g r - g r‖ₑ ^ p ∂nnvolume) +
           (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖F r - g r‖ₑ ^ p ∂nnvolume)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ hFg_am, lintegral_add_right' _ hm_all]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) *
          (ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) + ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) +
            ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p))) :=
        mul_le_mul_right (add_le_add (add_le_add hterm1 hterm2) hFg_pow) _
    _ = (3 * ENNReal.ofReal ((3 : ℝ) ^ p)) * (ε / (3 * ENNReal.ofReal ((3 : ℝ) ^ p))) := by ring
    _ ≤ ε := ENNReal.mul_div_le

end LpApproxTools

/-! ### Section 3: Pairing bounds and `L^q` stability of adaptedness -/

section PairingAndAdaptedness

variable {d : ℕ} {Ω : Type*}

/-- The coordinate permutation `((ω, r), x) ↦ (r, (ω, x))` is quasi-measure-preserving for any
time measure `μ ≤ nnvolume`. -/
lemma quasiMeasurePreserving_swap_assoc [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ≥0} (hμ : μ ≤ nnvolume) :
    QuasiMeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (z.1.2, (z.1.1, z.2)))
      ((P.prod μ).prod volume) (nnvolume.prod (P.prod volume)) := by
  have hmp : MeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (z.1.2, (z.1.1, z.2)))
      ((P.prod nnvolume).prod volume) (nnvolume.prod (P.prod volume)) :=
    (measurePreserving_prodAssoc (μa := nnvolume) (μb := P) (μc := volume)).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := nnvolume)).prod
        (MeasurePreserving.id volume))
  exact hmp.quasiMeasurePreserving.mono
    (Measure.prod_mono (Measure.prod_mono le_rfl hμ) le_rfl).absolutelyContinuous
    Measure.AbsolutelyContinuous.rfl

/-- Sharp `L²` pairing bound: for `p ≥ 2`, `q = p / (p - 1)`, and `η ∈ L^q(ℝ^d)`, the `L²`
space-time-mode pairing energy against `η` is controlled by the `L^p(ℓ²)` norm of `D` and the
`L^q` norm of `η`. -/
theorem lintegral_tsum_integral_mul_sq_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp : 2 ≤ p)
    {D : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hD_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => D q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hD_sec : ∀ r ω k, AEStronglyMeasurable (D r ω k) volume)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : AEStronglyMeasurable η volume) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ∂nnvolume ∂P ≤
      ENNReal.ofReal ((T : ℝ) ^ (1 - 2 / p)) *
        (∫⁻ x, ‖η x‖ₑ ^ (p / (p - 1))) ^ (2 / (p / (p - 1))) *
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  set q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    have hp1' : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp; ring
  have hpt (r : ℝ≥0) (ω : Ω) :
      (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ≤
        (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) *
          (∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (2 / p) := by
    let A : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x => (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    have hA_am : AEMeasurable A volume :=
      (AEMeasurable.tsum fun k => (hD_sec r ω k).eNorm.pow_const 2).pow_const _
    have hDη (k : ℕ) : AEMeasurable (fun x => ‖D r ω k x‖ₑ * ‖η x‖ₑ) volume :=
      (hD_sec r ω k).eNorm.mul hη.eNorm
    have hAη : AEMeasurable (fun x => A x * ‖η x‖ₑ) volume := hA_am.mul hη.eNorm
    have hcs (x y : EuclideanSpace ℝ (Fin d)) :
        (∑' k : ℕ, ‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) ≤ A x * A y := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
        (f := fun k => ‖D r ω k x‖ₑ) (g := fun k => ‖D r ω k y‖ₑ)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
      simpa only [lintegral_count, Pi.mul_apply, A] using h
    have hsq_le : (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ≤
        (∫⁻ x, A x * ‖η x‖ₑ) ^ (2 : ℝ) := by
      have h1 : (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ≤
          ∑' k : ℕ, (∫⁻ x, ‖D r ω k x‖ₑ * ‖η x‖ₑ) ^ (2 : ℝ) := by
        refine tsum_le_tsum fun k => ENNReal.rpow_le_rpow ?_ (by norm_num)
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        congr 1; ext x; exact eNorm_mul _ _
      have h2 (k : ℕ) : (∫⁻ x, ‖D r ω k x‖ₑ * ‖η x‖ₑ) ^ (2 : ℝ) =
          ∫⁻ x, ∫⁻ y, (‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ) := by
        rw [ENNReal.rpow_two, sq, ← lintegral_mul_const'' _ (hDη k)]
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul'' _ (hDη k)]
        refine lintegral_congr fun y => by ring
      have h3 : (∑' k : ℕ, ∫⁻ x, ∫⁻ y, (‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ)) =
          ∫⁻ x, ∫⁻ y, (∑' k : ℕ, ‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ) := by
        have hmeas_x (k : ℕ) : AEMeasurable
            (fun x => ∫⁻ y, (‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ)) volume := by
          have heq : (fun x => ∫⁻ y, (‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ)) =
              fun x => (‖D r ω k x‖ₑ * ‖η x‖ₑ) * ∫⁻ y, ‖D r ω k y‖ₑ * ‖η y‖ₑ := by
            ext x
            rw [← lintegral_const_mul'' _ (hDη k)]
            exact lintegral_congr fun y => by ring
          rw [heq]
          exact (hDη k).mul_const _
        rw [← lintegral_tsum hmeas_x]
        refine lintegral_congr fun x => ?_
        have hmeas_y (k : ℕ) : AEMeasurable
            (fun y => (‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ)) volume :=
          ((aemeasurable_const.mul (hD_sec r ω k).eNorm).mul (aemeasurable_const.mul hη.eNorm))
        rw [← lintegral_tsum hmeas_y]
        refine lintegral_congr fun y => ENNReal.tsum_mul_right
      have h4 : (∫⁻ x, ∫⁻ y, (A x * A y) * (‖η x‖ₑ * ‖η y‖ₑ)) =
          (∫⁻ x, A x * ‖η x‖ₑ) ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two, sq, ← lintegral_mul_const'' _ hAη]
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul'' _ hAη]
        exact lintegral_congr fun y => by ring
      calc (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ))
          ≤ ∑' k : ℕ, (∫⁻ x, ‖D r ω k x‖ₑ * ‖η x‖ₑ) ^ (2 : ℝ) := h1
        _ = ∫⁻ x, ∫⁻ y, (∑' k : ℕ, ‖D r ω k x‖ₑ * ‖D r ω k y‖ₑ) * (‖η x‖ₑ * ‖η y‖ₑ) := by
              simp_rw [h2]; exact h3
        _ ≤ ∫⁻ x, ∫⁻ y, (A x * A y) * (‖η x‖ₑ * ‖η y‖ₑ) :=
              lintegral_mono fun x => lintegral_mono fun y => mul_le_mul_left (hcs x y) _
        _ = (∫⁻ x, A x * ‖η x‖ₑ) ^ (2 : ℝ) := h4
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA_am hη.eNorm
    have hAp (x : EuclideanSpace ℝ (Fin d)) :
        A x ^ p = (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
      dsimp only [A]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    simp_rw [Pi.mul_apply, hAp] at hhol
    calc (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ))
        ≤ (∫⁻ x, A x * ‖η x‖ₑ) ^ (2 : ℝ) := hsq_le
      _ ≤ ((∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) *
            (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hhol (by norm_num)
      _ = (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) *
            (∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (2 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_comm]
          congr 2 <;> ring
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let G : Ω × ℝ≥0 → ℝ≥0∞ :=
    fun z => ∫⁻ x, (∑' k : ℕ, ‖D z.2 z.1 k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
  have hG_am : AEMeasurable G (P.prod μT) := by
    have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μT)
      Measure.restrict_le_self
    have hD_swap (k : ℕ) : AEMeasurable
        (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => ‖D z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ))
        ((P.prod μT).prod volume) :=
      ((hD_joint k).eNorm.pow_const 2).comp_quasiMeasurePreserving hqm
    exact ((AEMeasurable.tsum hD_swap).pow_const (p / 2)).lintegral_prod_right'
  have hstep1 : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ∂nnvolume ∂P ≤
      (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * ∫⁻ z, G z ^ (2 / p) ∂(P.prod μT) := by
    calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
            (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ∂nnvolume ∂P
        ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
            (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * G (ω, r) ^ (2 / p) ∂nnvolume ∂P :=
          lintegral_mono fun ω => lintegral_mono fun r => hpt r ω
      _ = ∫⁻ z, (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * G z ^ (2 / p) ∂(P.prod μT) :=
          (lintegral_prod (fun z => (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * G z ^ (2 / p))
            ((hG_am.pow_const (2 / p)).const_mul _)).symm
      _ = (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * ∫⁻ z, G z ^ (2 / p) ∂(P.prod μT) :=
          lintegral_const_mul'' _ (hG_am.pow_const (2 / p))
  have hprod_eq : ∫⁻ z, G z ∂(P.prod μT) =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P :=
    lintegral_prod G hG_am
  have hvol_prod : (P.prod μT) Set.univ = ENNReal.ofReal (T : ℝ) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]
  have hhol_time : ∫⁻ z, G z ^ (2 / p) ∂(P.prod μT) ≤
      ENNReal.ofReal ((T : ℝ) ^ (1 - 2 / p)) * (∫⁻ z, G z ∂(P.prod μT)) ^ (2 / p) := by
    rcases hp.eq_or_lt with rfl | hp2
    · simp
    · set r₁ : ℝ := p / 2
      set r₂ : ℝ := p / (p - 2)
      have hr1 : 1 < r₁ := by dsimp only [r₁]; linarith
      have hconj_r : r₁.HolderConjugate r₂ := by
        refine Real.holderConjugate_iff.mpr ⟨hr1, ?_⟩
        have hp2' : p - 2 ≠ 0 := by linarith
        dsimp only [r₁, r₂]; field_simp; ring
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.prod μT) hconj_r
        (hG_am.pow_const (2 / p)) aemeasurable_const
        (f := fun z => G z ^ (2 / p)) (g := fun _ => (1 : ℝ≥0∞))
      simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
        hvol_prod] at h
      have h1 : ∀ z, (G z ^ (2 / p)) ^ r₁ = G z := fun z => by
        rw [← ENNReal.rpow_mul, show 2 / p * r₁ = 1 by dsimp only [r₁]; field_simp,
          ENNReal.rpow_one]
      have h2 : 1 / r₁ = 2 / p := by dsimp only [r₁]; field_simp
      have h3 : 1 / r₂ = 1 - 2 / p := by
        have hp2' : p - 2 ≠ 0 := by linarith
        dsimp only [r₂]; field_simp
      simp_rw [h1, h2, h3] at h
      rw [ENNReal.ofReal_rpow_of_nonneg hT_pos.le
        (by rw [← h3]; dsimp only [r₂]; positivity)] at h
      simpa only [mul_comm] using h
  calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          (∑' k : ℕ, ‖∫ x, D r ω k x * η x‖ₑ ^ (2 : ℝ)) ∂nnvolume ∂P
      ≤ (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) * ∫⁻ z, G z ^ (2 / p) ∂(P.prod μT) := hstep1
    _ ≤ (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) *
          (ENNReal.ofReal ((T : ℝ) ^ (1 - 2 / p)) * (∫⁻ z, G z ∂(P.prod μT)) ^ (2 / p)) :=
        mul_le_mul_right hhol_time _
    _ = ENNReal.ofReal ((T : ℝ) ^ (1 - 2 / p)) * (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) *
          (∫⁻ z, G z ∂(P.prod μT)) ^ (2 / p) := by ring
    _ = ENNReal.ofReal ((T : ℝ) ^ (1 - 2 / p)) * (∫⁻ x, ‖η x‖ₑ ^ q) ^ (2 / q) *
          (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
            ∫⁻ x, (∑' k : ℕ, ‖D r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
              ∂volume ∂nnvolume ∂P) ^ (2 / p) := by
        rw [hprod_eq]

/-- Single-mode `L¹` space-time-probability pairing bound on `(s, t] ⊆ (0, T]`. -/
theorem lintegral_enorm_mul_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T s t : ℝ≥0} (hT : 0 < T) (htT : t ≤ T) {p : ℝ} (hp1 : 1 < p)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : AEStronglyMeasurable η volume) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc s t, ∫⁻ x, ‖F r ω x * η x‖ₑ ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) *
        (∫⁻ x, ‖η x‖ₑ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  set q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    have hp1' : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp; ring
  have hsub : Set.Ioc s t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc zero_le htT
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let G : Ω × ℝ≥0 → ℝ≥0∞ := fun z => ∫⁻ x, ‖F z.2 z.1 x‖ₑ ^ p
  have hG_am : AEMeasurable G (P.prod μT) :=
    ((hF_joint.eNorm.pow_const p).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_swap_assoc Measure.restrict_le_self)).lintegral_prod_right'
  have hpt (r : ℝ≥0) (ω : Ω) :
      ∫⁻ x, ‖F r ω x * η x‖ₑ ≤ (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) * G (ω, r) ^ (1 / p) := by
    have h1 : (∫⁻ x, ‖F r ω x * η x‖ₑ) = ∫⁻ x, ‖F r ω x‖ₑ * ‖η x‖ₑ :=
      lintegral_congr fun x => eNorm_mul _ _
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (hF_sec r ω).eNorm hη.eNorm
    simp only [Pi.mul_apply] at h2
    dsimp only [G]
    rw [h1]; simpa only [mul_comm] using h2
  have hvol_prod : (P.prod μT) Set.univ = ENNReal.ofReal (T : ℝ) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]
  have hhol_time : ∫⁻ z, G z ^ (1 / p) ∂(P.prod μT) ≤
      ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) * (∫⁻ z, G z ∂(P.prod μT)) ^ (1 / p) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.prod μT) hconj
      (hG_am.pow_const (1 / p)) aemeasurable_const
      (f := fun z => G z ^ (1 / p)) (g := fun _ => (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
      hvol_prod] at h
    have h1 : ∀ z, (G z ^ (1 / p)) ^ p = G z := fun z => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have h2 : 1 / q = 1 - 1 / p := by
      have hp1' : p - 1 ≠ 0 := by linarith
      dsimp only [q]; field_simp
    simp_rw [h1, h2] at h
    rw [ENNReal.ofReal_rpow_of_nonneg hT_pos.le
      (by rw [← h2]; dsimp only [q]; positivity)] at h
    simpa only [mul_comm] using h
  calc ∫⁻ ω, ∫⁻ r in Set.Ioc s t, ∫⁻ x, ‖F r ω x * η x‖ₑ ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) * G (ω, r) ^ (1 / p) ∂nnvolume ∂P :=
        lintegral_mono fun ω => (lintegral_mono_set hsub).trans (lintegral_mono fun r => hpt r ω)
    _ = ∫⁻ z, (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) * G z ^ (1 / p) ∂(P.prod μT) :=
        (lintegral_prod (fun z => (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) * G z ^ (1 / p))
          ((hG_am.pow_const (1 / p)).const_mul _)).symm
    _ = (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) * ∫⁻ z, G z ^ (1 / p) ∂(P.prod μT) :=
        lintegral_const_mul'' _ (hG_am.pow_const (1 / p))
    _ ≤ (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) *
          (ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) * (∫⁻ z, G z ∂(P.prod μT)) ^ (1 / p)) :=
        mul_le_mul_right hhol_time _
    _ = ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) * (∫⁻ x, ‖η x‖ₑ ^ q) ^ (1 / q) *
          (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
            ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ^ (1 / p) := by
        rw [lintegral_prod G hG_am]; ring

/-- Single-mode `L¹(P)` pairing bound on `(s, t] ⊆ (0, T]`. -/
theorem lintegral_enorm_setIntegral_mul_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T s t : ℝ≥0} (hT : 0 < T) (htT : t ≤ T) {p : ℝ} (hp1 : 1 < p)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : AEStronglyMeasurable η volume) :
    ∫⁻ ω, ‖∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume‖ₑ ∂P ≤
      ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) *
        (∫⁻ x, ‖η x‖ₑ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ^ (1 / p) := by
  calc ∫⁻ ω, ‖∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume‖ₑ ∂P
      ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc s t, ∫⁻ x, ‖F r ω x * η x‖ₑ ∂volume ∂nnvolume ∂P :=
        lintegral_mono fun ω => (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun r => eNorm_integral_le_lintegral_eNorm _)
    _ ≤ _ := lintegral_enorm_mul_le hT htT hp1 hF_joint hF_sec hη

/-- Closure of `m`-strongly measurable `P`-a.e. representatives under `L¹(P)` limits. -/
theorem exists_stronglyMeasurable_ae_eq_of_tendsto_lintegral {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : @Measure Ω mΩ} {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hg : ∀ n, StronglyMeasurable[m] (g n))
    (hf : AEStronglyMeasurable f P)
    (htend : Tendsto (fun n => ∫⁻ ω, ‖g n ω - f ω‖ₑ ∂P) atTop (𝓝 0)) :
    ∃ g₀ : Ω → ℝ, StronglyMeasurable[m] g₀ ∧ g₀ =ᵐ[P] f := by
  have htim : TendstoInMeasure P g atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top ?_
    refine htend.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (((hg n).mono hm).aestronglyMeasurable.sub hf)]
    rfl
  obtain ⟨φ, -, hφ⟩ := htim.exists_seq_tendsto_ae
  let g₀ : Ω → ℝ := fun ω => (Filter.limsup (fun n => (g (φ n) ω : EReal)) atTop).toReal
  refine ⟨g₀, ?_, ?_⟩
  · exact (measurable_ereal_toReal.comp (Measurable.limsup fun n =>
      measurable_coe_real_ereal.comp (hg (φ n)).measurable)).stronglyMeasurable
  · filter_upwards [hφ] with ω hω
    have hω' : Tendsto (fun n => (g (φ n) ω : EReal)) atTop (𝓝 (f ω : EReal)) :=
      (continuous_coe_real_ereal.tendsto (f ω)).comp hω
    change (Filter.limsup (fun n => (g (φ n) ω : EReal)) atTop).toReal = f ω
    rw [hω'.limsup_eq, EReal.toReal_coe]

/-- Passing `ℱ t`-strong measurability of stopped space-time pairings from a sequence `ψ n → η`
in `L^q(ℝ^d)` (`q = p / (p - 1)`). -/
theorem exists_stronglyMeasurable_ae_eq_setIntegral_mul_of_tendsto_Lq {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {T s t : ℝ≥0} (hT : 0 < T) (htT : t ≤ T) {p : ℝ} (hp1 : 1 < p)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤)
    {ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_mem : ∀ n, MemLp (ψ n) (ENNReal.ofReal (p / (p - 1))) volume)
    (hη_mem : MemLp η (ENNReal.ofReal (p / (p - 1))) volume)
    (hψ_tend : Tendsto (fun n =>
      eLpNorm (fun x => ψ n x - η x) (ENNReal.ofReal (p / (p - 1))) volume) atTop (𝓝 0))
    (hrep : ∀ n, ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t, ∫ x, F r ω x * ψ n x ∂volume ∂nnvolume) :
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := by dsimp only [q]; exact div_pos hp0 (by linarith)
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  choose g hg_sm hg_ae using hrep
  let μst : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc s t)
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P) (μ := μst)
    Measure.restrict_le_self
  have hF_sw : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => F z.1.2 z.1.1 z.2)
      ((P.prod μst).prod volume) := hF_joint.comp_quasiMeasurePreserving hqm
  have hf_meas : AEStronglyMeasurable
      (fun ω => ∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume) P :=
    (hF_sw.mul hη_mem.aestronglyMeasurable.comp_snd).integral_prod_right'.integral_prod_right'
  have hint_pair : ∀ ξ : EuclideanSpace ℝ (Fin d) → ℝ, MemLp ξ (ENNReal.ofReal q) volume →
      ∀ᵐ ω ∂P, IntegrableOn (fun r => ∫ x, F r ω x * ξ x ∂volume) (Set.Ioc s t) nnvolume ∧
        ∀ᵐ r ∂μst, Integrable (fun x => F r ω x * ξ x) volume := by
    intro ξ hξ
    have hξ_fin : (∫⁻ x, ‖ξ x‖ₑ ^ q) ^ (1 / q) < ⊤ := by
      have h := hξ.eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
        hξ.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
    have hprod_int : Integrable
        (fun z : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => F z.2.1 z.1 z.2.2 * ξ z.2.2)
        (P.prod (μst.prod volume)) := by
      have hmp_a := measurePreserving_prodAssoc (μa := P) (μb := μst)
        (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      have hsm : AEStronglyMeasurable
          (fun z : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => F z.2.1 z.1 z.2.2 * ξ z.2.2)
          (P.prod (μst.prod volume)) :=
        (hF_sw.mul hξ.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
          hmp_a.symm.quasiMeasurePreserving
      refine ⟨hsm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hsm.eNorm]
      have heq : (∫⁻ ω, ∫⁻ y, ‖F y.1 ω y.2 * ξ y.2‖ₑ ∂(μst.prod volume) ∂P) =
          ∫⁻ ω, ∫⁻ r in Set.Ioc s t, ∫⁻ x, ‖F r ω x * ξ x‖ₑ ∂volume ∂nnvolume ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hsm.eNorm.ae_eq_mk] with ω hω
        have hω_am : AEMeasurable (fun y : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
            ‖F y.1 ω y.2 * ξ y.2‖ₑ) (μst.prod volume) :=
          ⟨fun y => hsm.eNorm.mk _ (ω, y),
            hsm.eNorm.measurable_mk.comp (measurable_const.prodMk measurable_id), hω⟩
        exact lintegral_prod _ hω_am
      rw [heq]
      refine (lintegral_enorm_mul_le hT htT hp1 hF_joint hF_sec hξ.aestronglyMeasurable).trans_lt ?_
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ_fin)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hF_fin.ne)
    filter_upwards [hprod_int.prod_right_ae] with ω hω
    exact ⟨hω.integral_prod_left, hω.prod_right_ae⟩
  have hη_int := hint_pair η hη_mem
  have hψ_int : ∀ n, ∀ᵐ ω ∂P,
      IntegrableOn (fun r => ∫ x, F r ω x * ψ n x ∂volume) (Set.Ioc s t) nnvolume ∧
        ∀ᵐ r ∂μst, Integrable (fun x => F r ω x * ψ n x) volume :=
    fun n => hint_pair (ψ n) (hψ_mem n)
  have htend_L1 : Tendsto (fun n => ∫⁻ ω,
      ‖g n ω - ∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume‖ₑ ∂P) atTop (𝓝 0) := by
    let C : ℝ≥0∞ := ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) *
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ^ (1 / p)
    have hC_ne : C ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hF_fin.ne)).ne
    have hC_lim : Tendsto (fun n =>
        C * eLpNorm (fun x => ψ n x - η x) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hψ_tend (Or.inr hC_ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_lim
      (fun _ => bot_le) (fun n => ?_)
    have hdiff_ae : ∀ᵐ ω ∂P,
        g n ω - ∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume =
          ∫ r in Set.Ioc s t, ∫ x, F r ω x * (ψ n x - η x) ∂volume ∂nnvolume := by
      filter_upwards [hg_ae n, hψ_int n, hη_int] with ω hgn ⟨hψr, hψx⟩ ⟨hηr, hηx⟩
      rw [hgn, ← integral_sub hψr hηr]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hψx.and hηx)] with r hr hr_mem
      rw [← integral_sub (hr hr_mem).1 (hr hr_mem).2]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have hsub_sm : AEStronglyMeasurable (fun x => ψ n x - η x) volume :=
      (hψ_mem n).aestronglyMeasurable.sub hη_mem.aestronglyMeasurable
    have hle := lintegral_enorm_setIntegral_mul_le (s := s) hT htT hp1 hF_joint hF_sec hsub_sm
    have heq_n : eLpNorm (fun x => ψ n x - η x) (ENNReal.ofReal q) volume =
        (∫⁻ x, ‖ψ n x - η x‖ₑ ^ q) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hsub_sm,
        ENNReal.toReal_ofReal hq0.le]
    calc ∫⁻ ω, ‖g n ω - ∫ r in Set.Ioc s t, ∫ x, F r ω x * η x ∂volume ∂nnvolume‖ₑ ∂P
        = ∫⁻ ω, ‖∫ r in Set.Ioc s t, ∫ x, F r ω x * (ψ n x - η x) ∂volume ∂nnvolume‖ₑ ∂P :=
          lintegral_congr_ae (hdiff_ae.mono fun _ h => congrArg (‖·‖ₑ) h)
      _ ≤ ENNReal.ofReal ((T : ℝ) ^ (1 - 1 / p)) * (∫⁻ x, ‖ψ n x - η x‖ₑ ^ q) ^ (1 / q) *
            (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
              ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ^ (1 / p) := hle
      _ = C * eLpNorm (fun x => ψ n x - η x) (ENNReal.ofReal q) volume := by
          dsimp only [C]; rw [heq_n]; ring
  exact exists_stronglyMeasurable_ae_eq_of_tendsto_lintegral (ℱ.le t) hg_sm hf_meas htend_L1

end PairingAndAdaptedness

end ProbabilityTheory
