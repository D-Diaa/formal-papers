module

public import PaperLib.Probability.Decision.ShortfallSensitivity
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Importance-Sampling Quantile Estimators and VaR Asymptotic Normality

This module introduces finite-sample importance-sampling (IS) estimators for the cumulative
distribution function, Value-at-Risk ($\mathrm{VaR}$), and Conditional Value-at-Risk
($\mathrm{CVaR}$), establishes Radon–Nikodym expectation transfer and uniform tightness helpers,
and proves Sun and Hong's (2010) Corollary 1 (IS $\mathrm{VaR}$ central limit theorem):

1. **IS estimators and empirical bridge** (`ProbabilityTheory.isCdfEst`,
   `ProbabilityTheory.isVaREst`, `ProbabilityTheory.isCVaREst`): monotonicity, right-continuity,
   finite-sample quantile Galois equivalence on the positive-weight event, almost-everywhere
   measurability, and exact identification with `ProbabilityTheory.empiricalCdf` and
   `ProbabilityTheory.tailVaR` when all likelihood weights equal $1$.
2. **Radon–Nikodym and distributional helpers**
   (`ProbabilityTheory.integral_mul_comp_of_map_withDensity_eq`,
   `ProbabilityTheory.integral_mul_indicator_of_map_withDensity_eq`,
   `ProbabilityTheory.tendstoInMeasure_inv_mul_sum`,
   `ProbabilityTheory.cdf_tailVaR_eq_of_continuousAt`,
   `MeasureTheory.TendstoInDistribution.eventually_measureReal_abs_gt_lt`).
3. **Sun–Hong IS $\mathrm{VaR}$ Central Limit Theorem**
   (`ProbabilityTheory.tendstoInDistribution_isVaR` and negated form
   `ProbabilityTheory.tendstoInDistribution_sub_isVaR`): if i.i.d.\ IS pairs $(Z_i, W_i)$ with
   $W_i \ge 0$ satisfy $(P \cdot W_0) \circ Z_0^{-1} = \nu$, the target CDF $F = \mathrm{cdf}\,\nu$
   is differentiable at $v_\beta = \mathrm{VaR}_\beta^{\mathrm{tail}}(\nu)$ with positive
   derivative $f_v > 0$, and $W_0 \mathbf{1}_{Z_0 > v_\beta - \delta} \in L^2(P)$ for some
   $\delta > 0$, then $\sqrt{n}(\hat{v}_{\beta,n}^{\mathrm{IS}} - v_\beta) \xrightarrow{\mathcal{D}}
   \mathcal{N}(0, \mathrm{Var}(W_0 \mathbf{1}_{Z_0 > v_\beta}) / f_v^2)$.

## Main declarations

- `ProbabilityTheory.isCdfEst`, `ProbabilityTheory.isVaREst`, `ProbabilityTheory.isCVaREst`,
  `ProbabilityTheory.isVaREst_le_iff_of_lt`, `ProbabilityTheory.aemeasurable_isVaREst`,
  `ProbabilityTheory.aemeasurable_isCVaREst`, `ProbabilityTheory.isCdfEst_const_one`,
  `ProbabilityTheory.isVaREst_const_one`: IS CDF, $\mathrm{VaR}$, and $\mathrm{CVaR}$ estimators and
  empirical bridge.
- `ProbabilityTheory.integral_mul_comp_of_map_withDensity_eq`,
  `ProbabilityTheory.integral_mul_indicator_of_map_withDensity_eq`,
  `ProbabilityTheory.tendstoInMeasure_inv_mul_sum`,
  `ProbabilityTheory.cdf_tailVaR_eq_of_continuousAt`,
  `MeasureTheory.TendstoInDistribution.eventually_measureReal_abs_gt_lt`: Radon–Nikodym transfer,
  weak law in measure, CDF evaluation at quantile, and uniform tightness.
- `ProbabilityTheory.tendstoInDistribution_isVaR`,
  `ProbabilityTheory.tendstoInDistribution_sub_isVaR`: Sun–Hong IS $\mathrm{VaR}$ CLT.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Importance-Sampling CDF, VaR, and CVaR Estimators -/

namespace ProbabilityTheory

section EstimatorDefs

variable {Ω : Type*}

/-- Importance-sampling empirical CDF estimator
`1 - n⁻¹ * ∑ i < n, W i ω * 1_{(u, ∞)}(Z i ω)`. -/
noncomputable def isCdfEst (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (u : ℝ) : ℝ :=
  1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω * (Set.Ioi u).indicator 1 (Z i ω)

/-- Definitional unfolding of `ProbabilityTheory.isCdfEst`. -/
lemma isCdfEst_def (Z W : ℕ → Ω → ℝ) (n : ℕ) :
    isCdfEst Z W n = fun ω u ↦
      1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω * (Set.Ioi u).indicator 1 (Z i ω) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.isCdfEst`. -/
@[simp, grind =]
lemma isCdfEst_apply (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (u : ℝ) :
    isCdfEst Z W n ω u =
      1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω * (Set.Ioi u).indicator 1 (Z i ω) := by
  rfl

/-- Importance-sampling Value-at-Risk estimator `inf {u | 1 - β ≤ isCdfEst Z W n ω u}`. -/
noncomputable def isVaREst (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u}

/-- Definitional unfolding of `ProbabilityTheory.isVaREst`. -/
lemma isVaREst_def (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) :
    isVaREst Z W β n = fun ω ↦ sInf {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u} := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.isVaREst`. -/
@[simp, grind =]
lemma isVaREst_apply (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    isVaREst Z W β n ω = sInf {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u} := by
  rfl

/-- Importance-sampling Conditional Value-at-Risk estimator
`v̂ + (n * β)⁻¹ * ∑ i < n, max (Z i ω - v̂) 0 * W i ω`. -/
noncomputable def isCVaREst (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  isVaREst Z W β n ω +
    ((n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n, max (Z i ω - isVaREst Z W β n ω) 0 * W i ω

/-- Definitional unfolding of `ProbabilityTheory.isCVaREst`. -/
lemma isCVaREst_def (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) :
    isCVaREst Z W β n = fun ω ↦ isVaREst Z W β n ω +
      ((n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n, max (Z i ω - isVaREst Z W β n ω) 0 * W i ω := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.isCVaREst`. -/
@[simp, grind =]
lemma isCVaREst_apply (Z W : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    isCVaREst Z W β n ω = isVaREst Z W β n ω +
      ((n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n, max (Z i ω - isVaREst Z W β n ω) 0 * W i ω := by
  rfl

/-- `u ↦ isCdfEst Z W n ω u` is monotone nondecreasing whenever all weights in `range n` are
nonnegative. -/
theorem isCdfEst_monotone {Z W : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hW : ∀ i ∈ Finset.range n, 0 ≤ W i ω) :
    Monotone (isCdfEst Z W n ω) := by
  intro u v huv
  simp only [isCdfEst_apply]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))) 1
  refine mul_le_mul_of_nonneg_left ?_ (hW i hi)
  by_cases hvi : v < Z i ω
  · have hui : u < Z i ω := huv.trans_lt hvi
    simp [hui, hvi]
  · simp only [Set.indicator_apply, Set.mem_Ioi, Pi.one_apply, hvi, ↓reduceIte]
    split_ifs <;> norm_num

/-- `u ↦ isCdfEst Z W n ω u` is right-continuous at every `u : ℝ`. -/
theorem isCdfEst_continuousWithinAt_Ici (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (u : ℝ) :
    ContinuousWithinAt (isCdfEst Z W n ω) (Set.Ici u) u := by
  have hev_term : ∀ i ∈ Finset.range n, ∀ᶠ v in 𝓝[Set.Ici u] u,
      (Set.Ioi v).indicator (1 : ℝ → ℝ) (Z i ω) = (Set.Ioi u).indicator 1 (Z i ω) := by
    intro i _
    by_cases hiu : u < Z i ω
    · have hmem : Set.Ico u (Z i ω) ∈ 𝓝[Set.Ici u] u :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hiu))
      filter_upwards [hmem] with v hv
      simp [hiu, hv.2]
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv_not : ¬ v < Z i ω := fun hlt ↦ hiu (lt_of_le_of_lt hv hlt)
      simp [hiu, hv_not]
  have hev : ∀ᶠ v in 𝓝[Set.Ici u] u, isCdfEst Z W n ω v = isCdfEst Z W n ω u := by
    have hall : ∀ᶠ v in 𝓝[Set.Ici u] u, ∀ i ∈ Finset.range n,
        (Set.Ioi v).indicator (1 : ℝ → ℝ) (Z i ω) = (Set.Ioi u).indicator 1 (Z i ω) :=
      (Finset.eventually_all (Finset.range n)).mpr hev_term
    filter_upwards [hall] with v hv
    simp only [isCdfEst_apply]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hv i hi]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Galois equivalence for `isVaREst` whenever the empirical weight average strictly exceeds `β`. -/
theorem isVaREst_le_iff_of_lt {Z W : ℕ → Ω → ℝ} {β : ℝ} {n : ℕ} {ω : Ω}
    (hβ : 0 ≤ β) (hn : 1 ≤ n) (hW : ∀ i ∈ Finset.range n, 0 ≤ W i ω)
    (hsum : β < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω) (y : ℝ) :
    isVaREst Z W β n ω ≤ y ↔ 1 - β ≤ isCdfEst Z W n ω y := by
  let S := Finset.range n
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  let u₀ : ℝ := S.inf' hSne (fun i ↦ Z i ω) - 1
  let u₁ : ℝ := S.sup' hSne (fun i ↦ Z i ω) + 1
  have hu₀_lt : ∀ u ≤ u₀, isCdfEst Z W n ω u < 1 - β := by
    intro u hu
    have hall : ∀ i ∈ S, (Set.Ioi u).indicator (1 : ℝ → ℝ) (Z i ω) = 1 := fun i hi ↦ by
      have hle : u₀ + 1 ≤ Z i ω := by
        dsimp only [u₀]
        rw [sub_add_cancel]
        exact S.inf'_le (fun j ↦ Z j ω) hi
      simp [show u < Z i ω by linarith]
    simp only [isCdfEst_apply]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hall i hi, mul_one]]
    linarith
  have hu₁_ge : 1 - β ≤ isCdfEst Z W n ω u₁ := by
    have hall : ∀ i ∈ S, (Set.Ioi u₁).indicator (1 : ℝ → ℝ) (Z i ω) = 0 := fun i hi ↦ by
      have hle : Z i ω ≤ u₁ - 1 := by
        dsimp only [u₁]
        rw [add_sub_cancel_right]
        exact S.le_sup' (fun j ↦ Z j ω) hi
      simp [show ¬ u₁ < Z i ω by linarith]
    simp only [isCdfEst_apply]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hall i hi, mul_zero], Finset.sum_const_zero,
      mul_zero, sub_zero]
    linarith
  have hbdd : BddBelow {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u} :=
    ⟨u₀, fun u hu ↦ by by_contra! hlt; exact (hu₀_lt u hlt.le).not_ge hu⟩
  have hne : {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u}.Nonempty := ⟨u₁, hu₁_ge⟩
  refine ⟨fun hy ↦ ?_, fun hy ↦ csInf_le hbdd hy⟩
  have hv_ge : 1 - β ≤ isCdfEst Z W n ω (isVaREst Z W β n ω) := by
    have ht : Tendsto (isCdfEst Z W n ω) (𝓝[>] (isVaREst Z W β n ω))
        (𝓝 (isCdfEst Z W n ω (isVaREst Z W β n ω))) :=
      (isCdfEst_continuousWithinAt_Ici Z W n ω (isVaREst Z W β n ω)).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto ht
      (eventually_nhdsWithin_of_forall fun r (hr : isVaREst Z W β n ω < r) ↦ ?_)
    obtain ⟨u, hu_mem, hur⟩ := exists_lt_of_csInf_lt hne hr
    exact hu_mem.trans (isCdfEst_monotone hW hur.le)
  exact hv_ge.trans (isCdfEst_monotone hW hy)

/-- On the degenerate event where the empirical weight average is at most `β`, `isVaREst` equals
`0`. -/
theorem isVaREst_eq_zero_of_sum_le {Z W : ℕ → Ω → ℝ} {β : ℝ} {n : ℕ} {ω : Ω}
    (hβ : 0 ≤ β) (hW : ∀ i ∈ Finset.range n, 0 ≤ W i ω)
    (hsum : n = 0 ∨ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω ≤ β) :
    isVaREst Z W β n ω = 0 := by
  have huniv : {u : ℝ | 1 - β ≤ isCdfEst Z W n ω u} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isCdfEst_apply]
    rcases hsum with rfl | hle
    · simp [hβ]
    · have h1 : ∑ i ∈ Finset.range n, W i ω * (Set.Ioi u).indicator 1 (Z i ω) ≤
          ∑ i ∈ Finset.range n, W i ω := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        by_cases hu : u < Z i ω
        · simp [hu]
        · simpa [hu] using hW i hi
      have h2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω * (Set.Ioi u).indicator 1 (Z i ω) ≤ β :=
        (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hle
      linarith
  rw [isVaREst_apply, huniv, Real.sInf_univ]

/-- Almost-everywhere measurability of `isVaREst Z W β n`. -/
theorem aemeasurable_isVaREst [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) (hW : ∀ i, AEMeasurable (W i) P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    AEMeasurable (isVaREst Z W β n) P := by
  let Z' : ℕ → Ω → ℝ := fun i ↦ (hZ i).mk (Z i)
  let W' : ℕ → Ω → ℝ := fun i ω ↦ max 0 ((hW i).mk (W i) ω)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hZ i).measurable_mk
  have hW'_meas : ∀ i, Measurable (W' i) := fun i ↦ measurable_const.max (hW i).measurable_mk
  have hW'_nn : ∀ i ω, 0 ≤ W' i ω := fun i ω ↦ le_max_left 0 _
  have h_ae : isVaREst Z' W' β n =ᵐ[P] isVaREst Z W β n := by
    have hall : ∀ᵐ ω ∂P, ∀ i, Z' i ω = Z i ω ∧ W' i ω = W i ω :=
      ae_all_iff.mpr fun i ↦ (hZ i).ae_eq_mk.symm.and
        ((hW i).ae_eq_mk.symm.mono fun ω hω ↦ by
          dsimp only [W']; rw [hω]; exact max_eq_right (hW_nn i ω))
    filter_upwards [hall] with ω hω
    have hcdf : ∀ u, isCdfEst Z' W' n ω u = isCdfEst Z W n ω u := fun u ↦ by
      simp only [isCdfEst_apply]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hω i).1, (hω i).2]
    simp only [isVaREst_apply, hcdf]
  have hmeas : Measurable (isVaREst Z' W' β n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : isVaREst Z' W' β 0 = fun _ ↦ 0 := funext fun ω ↦
        isVaREst_eq_zero_of_sum_le hβ (fun _ hi ↦ by simp at hi) (Or.inl rfl)
      rw [h0]
      exact measurable_const
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      refine measurable_of_Iic fun y ↦ ?_
      let avg : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W' i ω
      have havg : Measurable avg :=
        measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hW'_meas i)
      have hcdf : Measurable (fun ω ↦ isCdfEst Z' W' n ω y) := by
        simp_rw [isCdfEst_apply]
        refine measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_))
        exact (hW'_meas i).mul ((measurable_const.indicator measurableSet_Ioi).comp (hZ'_meas i))
      have hset : isVaREst Z' W' β n ⁻¹' Set.Iic y =
          ({ω | avg ω ≤ β} ∩ {ω | 0 ≤ y}) ∪
            ({ω | β < avg ω} ∩ {ω | 1 - β ≤ isCdfEst Z' W' n ω y}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        rcases le_or_gt (avg ω) β with hle | hgt
        · have hv0 : isVaREst Z' W' β n ω = 0 :=
            isVaREst_eq_zero_of_sum_le hβ (fun i _ ↦ hW'_nn i ω) (Or.inr hle)
          rw [hv0]
          simp [hle, hle.not_gt]
        · rw [isVaREst_le_iff_of_lt hβ hn (fun i _ ↦ hW'_nn i ω) hgt y]
          simp [hgt, hgt.not_ge]
      rw [hset]
      have hy_meas : MeasurableSet {ω : Ω | 0 ≤ y} := by
        by_cases hy : 0 ≤ y <;> simp [hy]
      exact ((havg measurableSet_Iic).inter hy_meas).union
        ((havg measurableSet_Ioi).inter (hcdf measurableSet_Ici))
  exact hmeas.aemeasurable.congr h_ae

/-- Almost-everywhere measurability of `isCVaREst Z W β n`. -/
theorem aemeasurable_isCVaREst [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) (hW : ∀ i, AEMeasurable (W i) P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    AEMeasurable (isCVaREst Z W β n) P := by
  have hv := aemeasurable_isVaREst hZ hW hW_nn hβ n
  simp_rw [isCVaREst_def]
  refine hv.add (AEMeasurable.const_mul (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_) _)
  exact (((hZ i).sub hv).sup aemeasurable_const).mul (hW i)

/-- With unit weights `W ≡ 1`, `isCdfEst Z (fun _ _ ↦ 1) (n + 1)` coincides with
`ProbabilityTheory.empiricalCdf`. -/
theorem isCdfEst_const_one (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (u : ℝ) :
    isCdfEst Z (fun _ _ ↦ 1) (n + 1) ω u = empiricalCdf (fun i ↦ Z i ω) n u := by
  rw [isCdfEst_apply, empiricalCdf_apply]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 : (1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']
  nth_rw 1 [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul]
  by_cases hi : Z i ω ≤ u
  · simp [hi, not_lt.mpr hi]
  · simp [hi, lt_of_not_ge hi]

/-- With unit weights `W ≡ 1`, `isVaREst Z (fun _ _ ↦ 1) β (n + 1)` coincides with
`ProbabilityTheory.tailVaR` of `TauCeti.Probability.empiricalMeasure`. -/
theorem isVaREst_const_one (Z : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    isVaREst Z (fun _ _ ↦ 1) β (n + 1) ω =
      tailVaR (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure ℝ) β := by
  simp only [isVaREst_apply, tailVaR_apply, valueAtRisk_apply, Measure.quantile_def]
  simp_rw [isCdfEst_const_one Z n ω, empiricalCdf_def]

end EstimatorDefs

/-! ### 2. Radon–Nikodym Transfer, Weak Law, and Tightness Helpers -/

section RadonNikodymHelpers

private lemma integrable_of_map_withDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : Ω → ℝ} (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hW_nn : ∀ ω, 0 ≤ W ω) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν) :
    Integrable W P ∧ ∫ ω, W ω ∂P = 1 := by
  let μW := P.withDensity fun ω ↦ ENNReal.ofReal (W ω)
  have hZ_μW : AEMeasurable Z μW := hZ.mono_ac (withDensity_absolutelyContinuous P _)
  have hlint : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P = 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (W ω) ∂P
        = μW Set.univ := by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = (μW.map Z) Set.univ := (Measure.map_apply_of_aemeasurable hZ_μW MeasurableSet.univ).symm
      _ = ν Set.univ := by rw [hν]
      _ = 1 := measure_univ
  have hint : Integrable W P := by
    refine ⟨hW.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ (‖W ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (W ω) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nn ω)]
    rw [hnorm, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hW_nn) hW.aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Radon–Nikodym expectation transfer under an importance-sampling change of measure
`(P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν` for any nonnegative measurable
integrable function `g` on `ℝ`. -/
theorem integral_mul_comp_of_map_withDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : Ω → ℝ} (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hW_nn : ∀ ω, 0 ≤ W ω) {ν : Measure ℝ}
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g ν) :
    Integrable (fun ω ↦ g (Z ω) * W ω) P ∧ ∫ ω, g (Z ω) * W ω ∂P = ∫ x, g x ∂ν := by
  let μW := P.withDensity fun ω ↦ ENNReal.ofReal (W ω)
  have hZ_μW : AEMeasurable Z μW := hZ.mono_ac (withDensity_absolutelyContinuous P _)
  have hlint : ∫⁻ ω, ENNReal.ofReal (g (Z ω) * W ω) ∂P = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    have hmul : (fun ω ↦ ENNReal.ofReal (g (Z ω) * W ω)) =
        (fun ω ↦ ENNReal.ofReal (W ω)) * (fun ω ↦ ENNReal.ofReal (g (Z ω))) := funext fun ω ↦ by
      rw [Pi.mul_apply, mul_comm (g (Z ω)), ENNReal.ofReal_mul (hW_nn ω)]
    calc ∫⁻ ω, ENNReal.ofReal (g (Z ω) * W ω) ∂P
        = ∫⁻ ω, ((fun ω ↦ ENNReal.ofReal (W ω)) * (fun ω ↦ ENNReal.ofReal (g (Z ω)))) ω ∂P := by
          rw [hmul]
      _ = ∫⁻ ω, ENNReal.ofReal (g (Z ω)) ∂μW :=
          (lintegral_withDensity_eq_lintegral_mul₀
            (ENNReal.measurable_ofReal.comp_aemeasurable hW)
            (hg_meas.ennreal_ofReal.comp_aemeasurable hZ)).symm
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂(μW.map Z) :=
          (lintegral_map' hg_meas.ennreal_ofReal.aemeasurable hZ_μW).symm
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by rw [hν]
  have h_aem : AEMeasurable (fun ω ↦ g (Z ω) * W ω) P :=
    (hg_meas.comp_aemeasurable hZ).mul hW
  have h_nn : ∀ ω, 0 ≤ g (Z ω) * W ω := fun ω ↦ mul_nonneg (hg_nn (Z ω)) (hW_nn ω)
  have hg_lint : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤ := by
    have h := hg_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at h
    have hnorm : (fun x ↦ (‖g x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (g x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
    simpa only [hnorm] using h
  have hint : Integrable (fun ω ↦ g (Z ω) * W ω) P := by
    refine ⟨h_aem.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ (‖g (Z ω) * W ω‖ₑ : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal (g (Z ω) * W ω) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_nn ω)]
    rw [hnorm, hlint]
    exact hg_lint
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h_nn) h_aem.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable,
    hlint]

/-- Unbiasedness of weighted event indicators under an importance-sampling change of measure
`(P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν`. -/
theorem integral_mul_indicator_of_map_withDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : Ω → ℝ} (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hW_nn : ∀ ω, 0 ≤ W ω) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun ω ↦ W ω * s.indicator 1 (Z ω)) P ∧
      ∫ ω, W ω * s.indicator 1 (Z ω) ∂P = ν.real s := by
  have hg_meas : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hs
  have hg_nn : ∀ x, 0 ≤ s.indicator (1 : ℝ → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]
  have hg_int : Integrable (s.indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hs
  obtain ⟨hint, heq⟩ :=
    integral_mul_comp_of_map_withDensity_eq hZ hW hW_nn hν hg_meas hg_nn hg_int
  refine ⟨hint.congr (Eventually.of_forall fun ω ↦ mul_comm _ _), ?_⟩
  calc ∫ ω, W ω * s.indicator 1 (Z ω) ∂P
      = ∫ ω, s.indicator 1 (Z ω) * W ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    _ = ∫ x, s.indicator 1 x ∂ν := heq
    _ = ν.real s := integral_indicator_one hs

private lemma ae_mul_eq_zero_of_measure_singleton_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : Ω → ℝ} (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hW_nn : ∀ ω, 0 ≤ W ω) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W ω))).map Z = ν)
    {v : ℝ} (hv : ν {v} = 0) :
    ∀ᵐ ω ∂P, Z ω = v → W ω = 0 := by
  obtain ⟨hint, heq⟩ := integral_mul_indicator_of_map_withDensity_eq hZ hW hW_nn hν
    (measurableSet_singleton v)
  have hzero : ∫ ω, W ω * ({v} : Set ℝ).indicator 1 (Z ω) ∂P = 0 := by
    rw [heq, measureReal_def, hv, ENNReal.toReal_zero]
  have hnn : 0 ≤ᵐ[P] fun ω ↦ W ω * ({v} : Set ℝ).indicator 1 (Z ω) :=
    Eventually.of_forall fun ω ↦ mul_nonneg (hW_nn ω) (by
      by_cases h : Z ω = v <;> simp [h])
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω hZω
  simpa [hZω] using hω

/-- Weak law of large numbers in measure for i.i.d. integrable real random variables. -/
theorem tendstoInMeasure_inv_mul_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
      (fun _ ↦ ∫ ω, X 0 ω ∂P) := by
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
      (𝓝 (∫ ω, X 0 ω ∂P)) := by
    have hs := ProbabilityTheory.strong_law_ae_real X hint (fun _ _ h ↦ hind.indepFun h) hident
    filter_upwards [hs] with ω hω
    simpa only [div_eq_inv_mul, mul_comm] using hω
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) hae
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (hident i).aemeasurable_fst.aestronglyMeasurable).const_mul _

/-- Value of `cdf ν` at `tailVaR ν β` whenever `cdf ν` is continuous at `tailVaR ν β`. -/
theorem cdf_tailVaR_eq_of_continuousAt {ν : Measure ℝ}
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hcont : ContinuousAt (cdf ν) (tailVaR ν β)) :
    cdf ν (tailVaR ν β) = 1 - β := by
  have h1β : 1 - β ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hle : 1 - β ≤ cdf ν (tailVaR ν β) := by
    rw [tailVaR_apply, valueAtRisk_apply]
    exact Measure.le_cdf_quantile ν h1β.2
  have hge : cdf ν (tailVaR ν β) ≤ 1 - β := by
    have htend : Tendsto (cdf ν) (𝓝[<] (tailVaR ν β)) (𝓝 (cdf ν (tailVaR ν β))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y (hy : y < tailVaR ν β) ↦ ?_)
    rw [tailVaR_apply, valueAtRisk_apply] at hy
    exact ((Measure.lt_quantile_iff ν h1β.1 h1β.2).mp hy).le
  exact le_antisymm hge hle

end RadonNikodymHelpers

end ProbabilityTheory

namespace MeasureTheory

/-- Uniform tightness on `ℝ` for sequences converging in distribution: for any `ε > 0`,
there exists `M > 0` such that `P.real {ω | M < |V n ω|} < ε` eventually. -/
theorem TendstoInDistribution.eventually_measureReal_abs_gt_lt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ℕ → Ω → ℝ} {G : Ω' → ℝ} (hVG : TendstoInDistribution V atTop G (fun _ ↦ P) P')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ n in Filter.atTop, P.real {ω | M < |V n ω|} < ε := by
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt (ProbabilityTheory.cdf (P'.map G)) x}
  have hD_count : (D ∪ Neg.neg ⁻¹' D).Countable := by
    have hD : D.Countable := (ProbabilityTheory.cdf (P'.map G)).mono.countable_not_continuousAt
    exact hD.union (hD.preimage neg_injective)
  have hdense : Dense (D ∪ Neg.neg ⁻¹' D)ᶜ := hD_count.dense_compl ℝ
  obtain ⟨M₁, hM₁_bot⟩ := Filter.eventually_atBot.mp <|
    (ProbabilityTheory.tendsto_cdf_atBot (P'.map G)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨M₂, hM₂_top⟩ := Filter.eventually_atTop.mp <|
    (ProbabilityTheory.tendsto_cdf_atTop (P'.map G)).eventually
      (lt_mem_nhds (by linarith : 1 - ε / 4 < 1))
  let M₀ : ℝ := max 1 (max (-M₁) M₂)
  obtain ⟨M, hM_gt, hM_cont⟩ := hdense.inter_open_nonempty (Set.Ioi M₀) isOpen_Ioi ⟨M₀ + 1, by simp⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hM_gt.le
  have hM_cont_pos : ContinuousAt (ProbabilityTheory.cdf (P'.map G)) M := by
    by_contra hnc; exact hM_cont (Or.inl hnc)
  have hM_cont_neg : ContinuousAt (ProbabilityTheory.cdf (P'.map G)) (-M) := by
    by_contra hnc; exact hM_cont (Or.inr hnc)
  have h_bot : ProbabilityTheory.cdf (P'.map G) (-M) < ε / 4 := by
    refine hM₁_bot (-M) ?_
    have h1 : -M₁ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hM₀_lt : M₀ < M := hM_gt
    linarith [hM₀_lt, h1]
  have h_top : 1 - ProbabilityTheory.cdf (P'.map G) M < ε / 4 := by
    have hle : M₂ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM_gt.le
    linarith [hM₂_top M hle]
  have hlim_neg := hVG.tendsto_cdf_of_continuousAt hM_cont_neg
  have hlim_pos := hVG.tendsto_cdf_of_continuousAt hM_cont_pos
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hlim_neg.eventually (gt_mem_nhds h_bot),
    hlim_pos.eventually (Ioi_mem_nhds (by linarith :
      1 - ε / 4 < ProbabilityTheory.cdf (P'.map G) M))]
    with n hn_neg hn_pos
  have hsub : {ω | M < |V n ω|} ⊆ {ω | V n ω ≤ -M} ∪ {ω | M < V n ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases abs_cases (V n ω) with ⟨_, hnn⟩ | ⟨_, hneg⟩
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hA1 : P.real {ω | V n ω ≤ -M} = ProbabilityTheory.cdf (P.map (V n)) (-M) := by
    rw [Measure.cdf_map P (V n) (hVG.forall_aemeasurable n) (-M)]; rfl
  have hA2 : P.real {ω | M < V n ω} = 1 - ProbabilityTheory.cdf (P.map (V n)) M := by
    have h_isProb : IsProbabilityMeasure (P.map (V n)) :=
      (Measure.isProbabilityMeasure_map_iff (hVG.forall_aemeasurable n)).mpr inferInstance
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf (P.map (V n)) M,
      map_measureReal_apply_of_aemeasurable (hVG.forall_aemeasurable n) measurableSet_Ioi]
    rfl
  calc P.real {ω | M < |V n ω|}
      ≤ P.real {ω | V n ω ≤ -M} + P.real {ω | M < V n ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = ProbabilityTheory.cdf (P.map (V n)) (-M) +
          (1 - ProbabilityTheory.cdf (P.map (V n)) M) := by rw [hA1, hA2]
    _ < ε / 4 + ε / 4 := add_lt_add hn_neg (by linarith)
    _ < ε := by linarith

end MeasureTheory

namespace ProbabilityTheory

/-! ### 3. Sun–Hong (2010) Corollary 1: IS Value-at-Risk CLT -/

section SunHongVaR

private lemma tendstoInDistribution_neg_gaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {G : Ω' → ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X atTop G (fun _ ↦ P) P')
    (hG : HasLaw G (gaussianReal 0 v) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ -X n ω) atTop G (fun _ ↦ P) P' := by
  have hneg := hX.continuous_comp (continuous_neg (G := ℝ))
  have hnegG_law : HasLaw (fun ω' ↦ -G ω') (gaussianReal 0 v) P' := by
    have h := gaussianReal_const_mul hG (-1)
    have h1 : (fun ω' ↦ (-1 : ℝ) * G ω') = fun ω' ↦ -G ω' := funext fun ω' ↦ by ring
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * v = v := by ext; simp
    rwa [h1, mul_zero, hv] at h
  refine ⟨hneg.forall_aemeasurable, hG.aemeasurable, ?_⟩
  have hlim_eq : (⟨P'.map (fun ω' ↦ -G ω'), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map G, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hnegG_law.map_eq.trans hG.map_eq.symm)
  exact hlim_eq ▸ hneg.tendsto

private lemma indicator_Ioi_abs_sub_le {z y v δ : ℝ} (hy : |y - v| ≤ δ) :
    |(Set.Ioi y).indicator (1 : ℝ → ℝ) z - (Set.Ioi v).indicator 1 z| ≤
      (Set.Ioi (v - δ)).indicator 1 z := by
  have hy_ge : v - δ ≤ y := by linarith [(abs_le.mp hy).1]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hy
  by_cases hz_v : v < z <;> by_cases hz_y : y < z
  · simp [hz_v, hz_y, show v - δ < z by linarith [hδ0, hz_v]]
  · simp [hz_v, hz_y, show v - δ < z by linarith [hδ0, hz_v]]
  · simp [hz_v, hz_y, show v - δ < z by linarith [hy_ge.trans_lt hz_y]]
  · simp only [hz_v, hz_y, Set.indicator_of_notMem, Set.mem_Ioi, not_false_eq_true, sub_self,
      abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z

private lemma tendsto_integral_sq_indicator_diff_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ_aem : AEMeasurable (Z 0) P) (hW_aem : AEMeasurable (W 0) P) (hW_nn : ∀ ω, 0 ≤ W 0 ω)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    {v : ℝ} (hcont : ContinuousAt (cdf ν) v)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hL2_δ : MemLp (fun ω ↦ W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) 2 P)
    {x : ℝ} :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      (W 0 ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z 0 ω) -
        (Set.Ioi v).indicator 1 (Z 0 ω))) ^ 2 ∂P) atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun n ↦ v + x / √(n : ℝ)
  let Δ0 : ℕ → Ω → ℝ := fun n ω ↦
    W 0 ω * ((Set.Ioi (y n)).indicator 1 (Z 0 ω) - (Set.Ioi v).indicator 1 (Z 0 ω))
  have hy_lim : Tendsto (fun n : ℕ ↦ x / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  have hν_v0 : ν {v} = 0 := (Measure.continuousAt_cdf_iff ν v).mp hcont
  have hW_sing0 : ∀ᵐ ω ∂P, Z 0 ω = v → W 0 ω = 0 :=
    ae_mul_eq_zero_of_measure_singleton_zero hZ_aem hW_aem hW_nn hν hν_v0
  have hbound_int : Integrable (fun ω ↦
      (W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) ^ 2) P :=
    hL2_δ.integrable_sq
  have hΔ_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ (Δ0 n ω) ^ 2) P :=
    (((hW_aem).mul (((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
      hZ_aem).sub ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
      hZ_aem))).pow_const 2).aestronglyMeasurable
  have h_dom : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ‖(Δ0 n ω) ^ 2‖ ≤ (W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) ^ 2 := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩
    have hy_bd : |y n - v| ≤ δ := by
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero] at hd
      simpa only [y, add_sub_cancel_left] using hd.le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h_abs : |Δ0 n ω| ≤ W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω) := by
      dsimp only [Δ0]
      rw [abs_mul, abs_of_nonneg (hW_nn ω)]
      exact mul_le_mul_of_nonneg_left (indicator_Ioi_abs_sub_le hy_bd) (hW_nn ω)
    exact sq_le_sq' (by linarith [(abs_le.mp h_abs).1]) (abs_le.mp h_abs).2
  have h_ae_zero : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (Δ0 n ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hW_sing0] with ω hω
    rcases eq_or_ne (Z 0 ω) v with hz | hne
    · have hw0 : W 0 ω = 0 := hω hz
      exact tendsto_const_nhds.congr fun n ↦ by simp [Δ0, hw0]
    · have hpos : 0 < |Z 0 ω - v| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds 0 hpos))
      refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
      have hlt : |x / √(n : ℝ)| < |Z 0 ω - v| := by
        simpa only [Real.dist_eq, sub_zero] using hM n hn
      have hiff : y n < Z 0 ω ↔ v < Z 0 ω := by
        have hy_eq : y n = v + x / √(n : ℝ) := rfl
        rcases lt_or_gt_of_ne hne with hltv | hgtv
        · have hy_ge : y n ≤ Z 0 ω → False := fun h ↦ by
            have h1 := (abs_lt.mp hlt).1
            have h2 := abs_of_neg (sub_neg.mpr hltv)
            linarith
          exact iff_of_false (fun h ↦ hy_ge h.le) hltv.not_gt
        · have hy_lt : y n < Z 0 ω := by
            have h1 := (abs_lt.mp hlt).2
            have h2 := abs_of_pos (sub_pos.mpr hgtv)
            linarith
          exact iff_of_true hy_lt hgtv
      simp only [Δ0, Set.indicator_apply, Set.mem_Ioi, hiff, sub_self, mul_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ (W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) ^ 2)
    (Eventually.of_forall hΔ_meas) h_dom hbound_int h_ae_zero

private lemma tendstoInMeasure_isVaR_remainder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    {β v δ x : ℝ} (hcont : ContinuousAt (cdf ν) v) (hcdf_v : cdf ν v = 1 - β)
    (hδ_pos : 0 < δ)
    (hL2_δ : MemLp (fun ω ↦ W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) 2 P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
        (Set.Ioi v).indicator 1 (Z i ω)) -
        ((1 - cdf ν (v + x / √(n : ℝ))) - β))) atTop 0 := by
  have hZ_aem : AEMeasurable (Z 0) P :=
    continuous_fst.measurable.comp_aemeasurable (hident 0).aemeasurable_fst
  have hW_aem : AEMeasurable (W 0) P :=
    continuous_snd.measurable.comp_aemeasurable (hident 0).aemeasurable_fst
  let y : ℕ → ℝ := fun n ↦ v + x / √(n : ℝ)
  let Δ : ℕ → ℕ → Ω → ℝ := fun n i ω ↦
    W i ω * ((Set.Ioi (y n)).indicator 1 (Z i ω) - (Set.Ioi v).indicator 1 (Z i ω))
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Δ n i ω - ((1 - cdf ν (y n)) - β))
  have hy_lim : Tendsto (fun n : ℕ ↦ x / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  have hΔ_mean (n : ℕ) : ∫ ω, Δ n 0 ω ∂P = (1 - cdf ν (y n)) - β := by
    have h1 := integral_mul_indicator_of_map_withDensity_eq hZ_aem hW_aem (hW_nn 0)
      hν (measurableSet_Ioi (a := y n))
    have h2 := integral_mul_indicator_of_map_withDensity_eq hZ_aem hW_aem (hW_nn 0)
      hν (measurableSet_Ioi (a := v))
    have heq_fn : Δ n 0 = fun ω ↦
        W 0 ω * (Set.Ioi (y n)).indicator 1 (Z 0 ω) - W 0 ω * (Set.Ioi v).indicator 1 (Z 0 ω) :=
      funext fun ω ↦ by dsimp only [Δ]; ring
    rw [heq_fn, integral_sub h1.1 h2.1, h1.2, h2.2, Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_v]
    ring
  have h_l2_lim : Tendsto (fun n : ℕ ↦ ∫ ω, (Δ n 0 ω) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_sq_indicator_diff_zero hZ_aem hW_aem (hW_nn 0) hν hcont hδ_pos hL2_δ
  have hR_bound : ∀ n ≥ max N 1,
      MemLp (R n) 2 P ∧ ∫ ω, (R n ω) ^ 2 ∂P ≤ ∫ ω, (Δ n 0 ω) ^ 2 ∂P := by
    intro n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hy_bd : |y n - v| ≤ δ := by
      have hd := hN n hnN
      rw [Real.dist_eq, sub_zero] at hd
      simpa only [y, add_sub_cancel_left] using hd.le
    let φ : ℝ × ℝ → ℝ := fun p ↦
      p.2 * ((Set.Ioi (y n)).indicator 1 p.1 - (Set.Ioi v).indicator 1 p.1)
    have hφ_meas : Measurable φ :=
      measurable_snd.mul (((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).sub
        ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst))
    have hΔ0_lp : MemLp (Δ n 0) 2 P := by
      refine hL2_δ.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact (hφ_meas.comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        dsimp only [Δ]
        rw [abs_mul, abs_of_nonneg (hW_nn 0 ω)]
        exact mul_le_mul_of_nonneg_left (indicator_Ioi_abs_sub_le hy_bd) (hW_nn 0 ω)
    have hΔ_lp (i : ℕ) : MemLp (Δ n i) 2 P := ((hident i).comp hφ_meas).memLp_iff.mpr hΔ0_lp
    let ψ : ℝ × ℝ → ℝ := fun p ↦ φ p - ((1 - cdf ν (y n)) - β)
    have hψ_meas : Measurable ψ := hφ_meas.sub measurable_const
    let η : ℕ → Ω → ℝ := fun i ω ↦ ψ (Z i ω, W i ω)
    have hη_ind : iIndepFun η P := hind.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
    have hη_ident (i : ℕ) : IdentDistrib (η i) (η 0) P P := (hident i).comp hψ_meas
    have hη_lp (i : ℕ) : MemLp (η i) 2 P := (hΔ_lp i).sub (memLp_const _)
    have hS_lp : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, η i ω) 2 P :=
      memLp_finsetSum _ fun i _ ↦ hη_lp i
    have hR_lp : MemLp (R n) 2 P := by
      simpa only [R, η, ψ, φ, Δ] using hS_lp.const_mul (√(n : ℝ))⁻¹
    have hη_mean (i : ℕ) : ∫ ω, η i ω ∂P = 0 := by
      rw [(hη_ident i).integral_eq]
      dsimp only [η, ψ, φ]
      rw [integral_sub ((hΔ_lp 0).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      simpa only [Δ, sub_self] using sub_eq_zero.mpr (hΔ_mean n)
    have hR_mean : ∫ ω, R n ω ∂P = 0 := by
      have heq : R n = fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, η i ω := rfl
      rw [heq, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ (hη_lp i).integrable one_le_two]
      simp [hη_mean]
    have hR_sq : ∫ ω, (R n ω) ^ 2 ∂P = Var[R n; P] := by
      rw [variance_eq_integral hR_lp.aemeasurable, hR_mean]
      simp only [sub_zero]
    have hS_var : Var[fun ω ↦ ∑ i ∈ Finset.range n, η i ω; P] =
        ∑ i ∈ Finset.range n, Var[η i; P] := by
      have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range n, η i ω) = ∑ i ∈ Finset.range n, η i := by
        ext ω; simp
      rw [hsum_eq, variance_sum' fun i _ ↦ hη_lp i]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hη_lp i).aemeasurable
      · intro j _ hji
        exact (hη_ind.indepFun hji.symm).covariance_eq_zero (hη_lp i) (hη_lp j)
      · intro hnot; exact absurd hi hnot
    have hη_var (i : ℕ) : Var[η i; P] = Var[Δ n 0; P] := by
      have h1 : Var[η i; P] = ∫ ω, (η i ω) ^ 2 ∂P := by
        rw [variance_eq_integral (hη_lp i).aemeasurable, hη_mean i]
        simp only [sub_zero]
      have h0 : Var[η 0; P] = ∫ ω, (η 0 ω) ^ 2 ∂P := by
        rw [variance_eq_integral (hη_lp 0).aemeasurable, hη_mean 0]
        simp only [sub_zero]
      have hid : ∫ ω, (η i ω) ^ 2 ∂P = ∫ ω, (η 0 ω) ^ 2 ∂P := by
        simpa only [Function.comp_apply] using
          ((hη_ident i).comp (u := fun t : ℝ ↦ t ^ 2) (by fun_prop)).integral_eq
      have hsub : Var[η 0; P] = Var[Δ n 0; P] := by
        simpa only [η, ψ, φ, Δ] using
          variance_sub_const (hΔ_lp 0).aestronglyMeasurable ((1 - cdf ν (y n)) - β)
      linarith
    have hΔ_var : Var[Δ n 0; P] ≤ ∫ ω, (Δ n 0 ω) ^ 2 ∂P := by
      rw [variance_eq_sub hΔ0_lp]
      exact sub_le_self _ (sq_nonneg _)
    refine ⟨hR_lp, ?_⟩
    rw [hR_sq, show R n = fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, η i ω from rfl,
      variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le, hS_var,
      Finset.sum_congr rfl fun i _ ↦ hη_var i, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact hΔ_var
  have hR_l2 : Tendsto (fun n : ℕ ↦ ∫ ω, (R n ω) ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ (hR_bound n hn).2⟩) h_l2_lim
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hreal : Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (R n ω) 0}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (ε ^ 2)⁻¹ * ∫ ω, (R n ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero] using hR_l2.const_mul (ε ^ 2)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩) hlim
    have hR_int : Integrable (fun ω ↦ (R n ω) ^ 2) P := (hR_bound n hn).1.integrable_sq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hR_int (ε ^ 2)
    have hsub : P.real {ω | ε ≤ dist (R n ω) 0} ≤ P.real {ω | ε ^ 2 ≤ (R n ω) ^ 2} :=
      measureReal_mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
        rw [Set.mem_ofPred_eq, ← sq_abs (R n ω)]
        exact pow_le_pow_left₀ hε.le hω 2
    exact hsub.trans ((le_inv_mul_iff₀ hε_sq).mpr (by simpa [mul_comm] using hmarkov))
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist (R n ω) 0}))
        atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]
  rfl

private lemma tendsto_isVaR_bias_shift {ν : Measure ℝ} {β f_v v x : ℝ}
    (hcdf_v : cdf ν v = 1 - β) (hderiv : HasDerivAt (cdf ν) f_v v) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((1 - cdf ν (v + x / √(n : ℝ))) - β))
      atTop (𝓝 (-(f_v * x))) := by
  have hy_lim : Tendsto (fun n : ℕ ↦ x / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv).comp_tendsto hy_lim
  have hbd := ho.bound (by positivity : 0 < ε / (|x| + 1))
  filter_upwards [hbd, eventually_ge_atTop (1 : ℕ)] with n hbn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let cn := √(n : ℝ) * ((1 - cdf ν (v + x / √(n : ℝ))) - β)
  have hdiff_eq : -cn - f_v * x =
      √(n : ℝ) * (cdf ν (v + x / √(n : ℝ)) - cdf ν v - (x / √(n : ℝ)) * f_v) := by
    dsimp only [cn]
    rw [hcdf_v]
    field_simp [hsqrt_pos.ne']
    ring
  rw [Real.dist_eq, show cn - -(f_v * x) = -(-cn - f_v * x) by ring, abs_neg, hdiff_eq,
    abs_mul, abs_of_pos hsqrt_pos]
  simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul] at hbn
  have h1 : √(n : ℝ) * |cdf ν (v + x / √(n : ℝ)) - cdf ν v - x / √(n : ℝ) * f_v| ≤
      √(n : ℝ) * (ε / (|x| + 1) * |x / √(n : ℝ)|) :=
    mul_le_mul_of_nonneg_left hbn hsqrt_pos.le
  have h2 : √(n : ℝ) * (ε / (|x| + 1) * |x / √(n : ℝ)|) = ε * (|x| / (|x| + 1)) := by
    rw [abs_div, abs_of_pos hsqrt_pos]
    field_simp [hsqrt_pos.ne']
  have h3 : ε * (|x| / (|x| + 1)) < ε := by
    have hfrac : |x| / (|x| + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    nlinarith
  exact h1.trans_lt (h2 ▸ h3)

private lemma isVaREst_sub_le_iff_of_lt {Ω : Type*} {Z W : ℕ → Ω → ℝ} {β f_v v x : ℝ}
    {n : ℕ} {ω : Ω} (hβ : 0 ≤ β) (hf_v : 0 < f_v) (hn : 1 ≤ n)
    (hW : ∀ i ∈ Finset.range n, 0 ≤ W i ω)
    (hsum : β < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω) (cdf_yn : ℝ) :
    √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x ↔
      ((√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) -
        (n : ℝ) * β) +
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) - ((1 - cdf_yn) - β)) +
      √(n : ℝ) * ((1 - cdf_yn) - β)) / f_v + x ≤ x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x ↔
      isVaREst Z W β n ω ≤ v + x / √(n : ℝ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀' hsqrt_pos]
  have h2 : isVaREst Z W β n ω ≤ v + x / √(n : ℝ) ↔
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        W i ω * (Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) ≤ β := by
    rw [isVaREst_le_iff_of_lt hβ hn hW hsum (v + x / √(n : ℝ)), isCdfEst_apply]
    constructor <;> intro h <;> linarith
  have halg : √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        W i ω * (Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) - β) =
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) -
        (n : ℝ) * β) +
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) - ((1 - cdf_yn) - β)) +
      √(n : ℝ) * ((1 - cdf_yn) - β) := by
    set yn := v + x / √(n : ℝ)
    have hsum_eq : ∑ i ∈ Finset.range n, W i ω * (Set.Ioi yn).indicator 1 (Z i ω) =
        ∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) +
        ∑ i ∈ Finset.range n, W i ω * ((Set.Ioi yn).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_eq]
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hinv1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [hsq]
        _ = (√(n : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    have hinv2 : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      nth_rw 2 [← hsq]
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    simp only [mul_sub, mul_add, ← mul_assoc, hinv1, hinv2]
    ring
  have h3 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        W i ω * (Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) ≤ β ↔
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) -
        (n : ℝ) * β) +
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) - ((1 - cdf_yn) - β)) +
      √(n : ℝ) * ((1 - cdf_yn) - β) ≤ 0 := by
    rw [← halg, mul_nonpos_iff]
    constructor
    · intro h; exact Or.inl ⟨hsqrt_pos.le, sub_nonpos.mpr h⟩
    · rintro (⟨_, hsub⟩ | ⟨hneg, _⟩)
      · exact sub_nonpos.mp hsub
      · linarith
  have h4 : (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) -
        (n : ℝ) * β) +
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) - ((1 - cdf_yn) - β)) +
      √(n : ℝ) * ((1 - cdf_yn) - β) ≤ 0 ↔
      ((√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, W i ω * (Set.Ioi v).indicator 1 (Z i ω) -
        (n : ℝ) * β) +
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (W i ω * ((Set.Ioi (v + x / √(n : ℝ))).indicator 1 (Z i ω) -
          (Set.Ioi v).indicator 1 (Z i ω)) - ((1 - cdf_yn) - β)) +
      √(n : ℝ) * ((1 - cdf_yn) - β)) / f_v + x ≤ x := by
    rw [add_le_iff_nonpos_left, div_nonpos_iff]
    constructor
    · intro h; exact Or.inr ⟨h, hf_v.le⟩
    · rintro (⟨_, hneg⟩ | ⟨h, _⟩)
      · linarith
      · exact h
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Sun–Hong (2010) Corollary 1 (IS $\mathrm{VaR}$ CLT)**: if i.i.d.\ importance-sampling pairs
$(Z_i, W_i)$ with $W_i \ge 0$ satisfy $(P \cdot W_0) \circ Z_0^{-1} = \nu$, $\mathrm{cdf}\,\nu$
is differentiable at $v_\beta = \mathrm{tailVaR}\,\nu\,\beta$ with derivative $f_v > 0$, and
$W_0 \mathbf{1}_{Z_0 > v_\beta - \delta} \in L^2(P)$ for some $\delta > 0$, then
$\sqrt{n}(\hat{v}_{\beta,n}^{\mathrm{IS}} - v_\beta) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}(W_0 \mathbf{1}_{Z_0 > v_\beta}) / f_v^2)$. -/
theorem tendstoInDistribution_isVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z W : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω)
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hL2 : ∃ δ > 0, MemLp (fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β)).indicator 1 (Z 0 ω); P] /
        f_v ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - tailVaR ν β)) atTop G (fun _ ↦ P) P' := by
  let v := tailVaR ν β
  have hZ_aem : ∀ i, AEMeasurable (Z i) P := fun i ↦
    continuous_fst.measurable.comp_aemeasurable (hident i).aemeasurable_fst
  have hW_aem : ∀ i, AEMeasurable (W i) P := fun i ↦
    continuous_snd.measurable.comp_aemeasurable (hident i).aemeasurable_fst
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦ (hident i).comp measurable_snd
  have hW_ind : iIndepFun W P := hind.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  obtain ⟨hW0_int, hW0_mean⟩ :=
    integrable_of_map_withDensity_eq (hZ_aem 0) (hW_aem 0) (hW_nn 0) hν
  have hcont_v : ContinuousAt (cdf ν) v := hderiv.continuousAt
  have hcdf_v : cdf ν v = 1 - β := cdf_tailVaR_eq_of_continuousAt hβ hcont_v
  have htail_v : ν.real (Set.Ioi v) = β := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_v]; ring
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ W i ω * (Set.Ioi v).indicator 1 (Z i ω)
  have hξ_ind : iIndepFun ξ P :=
    hind.comp (fun _ p ↦ p.2 * (Set.Ioi v).indicator 1 p.1)
      (fun _ ↦ measurable_snd.mul ((measurable_const.indicator measurableSet_Ioi).comp
        measurable_fst))
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i ↦
    (hident i).comp
      (measurable_snd.mul ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst))
  obtain ⟨δ, hδ_pos, hL2_δ⟩ := hL2
  have hξ0_memLp : MemLp (ξ 0) 2 P := by
    refine hL2_δ.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hW_aem 0).mul ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hZ_aem 0))).aestronglyMeasurable
    · dsimp only [ξ]
      have hind0 : 0 ≤ (Set.Ioi v).indicator (1 : ℝ → ℝ) (Z 0 ω) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn 0 ω) hind0)]
      refine mul_le_mul_of_nonneg_left ?_ (hW_nn 0 ω)
      by_cases h : v < Z 0 ω
      · simp only [h, Set.indicator_of_mem, Set.mem_Ioi, Pi.one_apply]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by
          have hv : v = ν.quantile (1 - β) := by
            rw [← valueAtRisk_apply, ← tailVaR_apply]
          linarith))]
        rfl
      · simp only [h, Set.indicator_of_notMem, Set.mem_Ioi, not_false_eq_true]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hξ0_mean : P[ξ 0] = β :=
    (integral_mul_indicator_of_map_withDensity_eq (hZ_aem 0) (hW_aem 0) (hW_nn 0)
      hν measurableSet_Ioi).2.trans htail_v
  let S : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, ξ i ω - (n : ℝ) * β)
  let σsq : ℝ := Var[ξ 0; P]
  have hS_clt : TendstoInDistribution S atTop id (fun _ ↦ P) (gaussianReal 0 σsq.toNNReal) := by
    simpa only [S, hξ0_mean] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hξ0_memLp hξ_ind hξ_ident
  have h_avg_meas : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω) atTop (fun _ ↦ (1 : ℝ)) := by
    simpa only [hW0_mean] using tendstoInMeasure_inv_mul_sum hW0_int hW_ind hW_ident
  have h_good : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω ≤ β})
      atTop (𝓝 0) := by
    have h_lim : Tendsto (fun n : ℕ ↦
        P.real {ω | 1 - β ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω - 1|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp h_avg_meas) (1 - β) (sub_pos.mpr hβ.2))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) h_lim
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hβ.2])]
    linarith [hβ.2]
  have hV_aem : ∀ (n : ℕ), AEMeasurable (fun ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - v)) P :=
    fun n ↦ ((aemeasurable_isVaREst hZ_aem hW_aem hW_nn hβ.1.le n).sub_const v).const_mul _
  refine (tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hV_aem hG.aemeasurable).mpr
    fun x hx_cont ↦ ?_
  let y : ℕ → ℝ := fun n ↦ v + x / √(n : ℝ)
  let R : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
    (W i ω * ((Set.Ioi (y n)).indicator 1 (Z i ω) - (Set.Ioi v).indicator 1 (Z i ω)) -
      ((1 - cdf ν (y n)) - β))
  let c : ℕ → ℝ := fun n ↦ √(n : ℝ) * ((1 - cdf ν (y n)) - β)
  have hR_prob : TendstoInMeasure P R atTop 0 :=
    tendstoInMeasure_isVaR_remainder hind hident hW_nn hν hcont_v hcdf_v hδ_pos hL2_δ
  have hc_lim : Tendsto c atTop (𝓝 (-(f_v * x))) := tendsto_isVaR_bias_shift hcdf_v hderiv
  let U : ℕ → Ω → ℝ := fun n ω ↦ S n ω / f_v
  have hU_clt : TendstoInDistribution U atTop G (fun _ ↦ P) P' := by
    have hcomp := hS_clt.continuous_comp (continuous_id.div_const f_v)
    have hlaw : HasLaw (fun t : ℝ ↦ t / f_v)
        (gaussianReal 0 (σsq / f_v ^ 2).toNNReal) (gaussianReal 0 σsq.toNNReal) := by
      have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 σsq.toNNReal)) f_v⁻¹
      have heq_fn : (fun ω : ℝ ↦ f_v⁻¹ * id ω) = fun t ↦ t / f_v := funext fun t ↦ by
        dsimp only [id]
        ring
      have hv_eq : NNReal.mk (f_v⁻¹ ^ 2) (sq_nonneg _) * σsq.toNNReal =
          (σsq / f_v ^ 2).toNNReal := by
        ext
        rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg (ξ 0) P),
          Real.coe_toNNReal _ (div_nonneg (variance_nonneg (ξ 0) P) (sq_nonneg f_v))]
        ring
      rwa [heq_fn, mul_zero, hv_eq] at h
    refine ⟨hcomp.forall_aemeasurable, hG.aemeasurable, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 σsq.toNNReal).map (fun t : ℝ ↦ t / f_v), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨P'.map G, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans hG.map_eq.symm)
    exact hlim_eq ▸ hcomp.tendsto
  let T : ℕ → Ω → ℝ := fun n ω ↦ (S n ω + R n ω + c n) / f_v + x
  have hS_aem (n : ℕ) : AEMeasurable (S n) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hW_aem i).mul ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hZ_aem i))).sub_const _ |>.const_mul _
  have hR_aem (n : ℕ) : AEMeasurable (R n) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hW_aem i).mul (((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hZ_aem i)).sub ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hZ_aem i)))).sub_const _).const_mul _
  have hT_aem (n : ℕ) : AEMeasurable (T n) P :=
    (((hS_aem n).add (hR_aem n)).add_const (c n)).div_const f_v |>.add_const x
  have hT_clt : TendstoInDistribution T atTop G (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt hT_aem fun ε hε ↦ ?_
    have hlim_c : Tendsto (fun n : ℕ ↦ |c n / f_v + x|) atTop (𝓝 0) := by
      have h := (hc_lim.div_const f_v).add_const x
      rw [show -(f_v * x) / f_v + x = 0 by field_simp [hf_v.ne']; ring] at h
      simpa only [abs_zero] using h.abs
    have hR_lim : Tendsto (fun n : ℕ ↦ P.real {ω | ε * f_v / 2 ≤ |R n ω|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq,
        Pi.zero_apply, sub_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp hR_prob) (ε * f_v / 2) (by positivity))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hR_lim
    filter_upwards [hlim_c.eventually (gt_mem_nhds (half_pos hε))] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    rw [Set.mem_ofPred_eq]
    have hdiff_eq : T n ω - U n ω = R n ω / f_v + (c n / f_v + x) := by dsimp only [T, U]; ring
    have htri : |T n ω - U n ω| ≤ |R n ω| / f_v + |c n / f_v + x| := by
      rw [hdiff_eq]
      exact (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hf_v])
    have hdiv_ge : ε / 2 ≤ |R n ω| / f_v := by linarith
    have hmul : ε / 2 * f_v ≤ |R n ω| := (le_div_iff₀ hf_v).mp hdiv_ge
    linarith
  have hT_cdf : Tendsto (fun n : ℕ ↦ P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (P'.map G) x)) := by
    have ht := hT_clt.tendsto_cdf_of_continuousAt hx_cont
    refine ht.congr fun n ↦ ?_
    rw [Measure.cdf_map P (T n) (hT_aem n) x]; rfl
  have h_cdf_eq : Tendsto (fun n : ℕ ↦ P.real {ω | √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x})
      atTop (𝓝 (cdf (P'.map G) x)) := by
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        |P.real {ω | √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x} - P.real {ω | T n ω ≤ x}|)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) h_good
      let E_bad : Set Ω := {ω | (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω ≤ β}
      have hiff (ω : Ω) (hω_good : β < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W i ω) :
          √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x ↔ T n ω ≤ x :=
        isVaREst_sub_le_iff_of_lt hβ.1.le hf_v hn (fun i _ ↦ hW_nn i ω) hω_good (cdf ν (y n))
      have hAB : {ω | √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x} ⊆ {ω | T n ω ≤ x} ∪ E_bad :=
        fun ω hω ↦ by
          by_cases hbad : ω ∈ E_bad
          · exact Or.inr hbad
          · exact Or.inl ((hiff ω (lt_of_not_ge hbad)).mp hω)
      have hBA : {ω | T n ω ≤ x} ⊆ {ω | √(n : ℝ) * (isVaREst Z W β n ω - v) ≤ x} ∪ E_bad :=
        fun ω hω ↦ by
          by_cases hbad : ω ∈ E_bad
          · exact Or.inr hbad
          · exact Or.inl ((hiff ω (lt_of_not_ge hbad)).mpr hω)
      have h1 := (measureReal_mono hAB (measure_ne_top P _)).trans (measureReal_union_le _ _)
      have h2 := (measureReal_mono hBA (measure_ne_top P _)).trans (measureReal_union_le _ _)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [sub_self, add_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp hT_cdf).add hdiff_lim))
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (P.real {ω | T n ω ≤ x}) _).trans
      (by rw [Real.norm_eq_abs, add_comm])
  refine h_cdf_eq.congr fun n ↦ ?_
  rw [Measure.cdf_map P (fun ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - v)) (hV_aem n) x]
  rfl

/-- Negated form of `ProbabilityTheory.tendstoInDistribution_isVaR`:
$\sqrt{n}(v_\beta - \hat{v}_{\beta,n}^{\mathrm{IS}}) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}(W_0 \mathbf{1}_{Z_0 > v_\beta}) / f_v^2)$. -/
theorem tendstoInDistribution_sub_isVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z W : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω)
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hL2 : ∃ δ > 0, MemLp (fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β)).indicator 1 (Z 0 ω); P] /
        f_v ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (tailVaR ν β - isVaREst Z W β n ω)) atTop G (fun _ ↦ P) P' := by
  have hpos := tendstoInDistribution_isVaR hβ hf_v hind hident hW_nn hν hderiv hL2 hG
  have hneg_eq : (fun (n : ℕ) ω ↦ -(√(n : ℝ) * (isVaREst Z W β n ω - tailVaR ν β))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (tailVaR ν β - isVaREst Z W β n ω) := by
    ext n ω; ring
  simpa only [hneg_eq] using tendstoInDistribution_neg_gaussianReal hpos hG

end SunHongVaR

end ProbabilityTheory
