module

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms

/-!
# $m$-ary Erasure Channels, Dispersion, Resilience Thresholds, and Greedy Water-Filling

This module extends the discrete erasure channel framework with finite $m$-ary noiseless and
erasure channels, channel dispersion via information density variance, integer erasure resilience
thresholds for i.i.d.\ erasures, logarithmic erasure costs for non-uniform channels, and greedy
prefix optimality for protection sets under a total cost budget. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.mAryErasureChannel`: finite $m$-ary erasure channel over alphabet
  `α` with erasure probability `ε ∈ [0, 1]`.
* `PaperLib.InformationTheory.erasureChannelDispersion`: channel dispersion
  `ε * (1 - ε) * (Real.logb 2 m) ^ 2`.
* `PaperLib.InformationTheory.erasureResilienceThreshold`: maximum integer number of i.i.d.\
  erasures tolerable while maintaining survival probability at least `1 - δ`.
* `PaperLib.InformationTheory.nonUniformErasureCost`: logarithmic erasure cost
  `-log (1 - ε) = log (1 / (1 - ε))`.
* `PaperLib.InformationTheory.nonUniformSurvivalProb`: joint non-erasure survival probability
  over a finite set `S`.
* `PaperLib.InformationTheory.greedyExposedCount`: maximum prefix length of `xs` within cost
  budget `C`.

## Main results

* `PaperLib.InformationTheory.infoCapacity_pure`,
  `PaperLib.InformationTheory.infoCapacity_mAryErasureChannel`,
  `PaperLib.InformationTheory.operationalMaxCapacity_mAryErasureChannel`,
  `PaperLib.InformationTheory.operationalAvgCapacity_mAryErasureChannel`: closed-form single-letter
  and operational capacities `(1 - ε) * Real.logb 2 (Fintype.card α)`.
* `PaperLib.InformationTheory.erasureChannelDispersion_eq_twoPointVariance`,
  `PaperLib.InformationTheory.variance_infoDensity_mAryErasureChannel`: exact information-density
  variance under uniform input equals `erasureChannelDispersion (Fintype.card α) ε`.
* `PaperLib.InformationTheory.pow_one_sub_ge_one_sub_iff`,
  `PaperLib.InformationTheory.le_erasureResilienceThreshold_iff_exp`: exact characterization of
  i.i.d.\ erasure resilience thresholds.
* `PaperLib.InformationTheory.prod_one_sub_eq_exp_neg_sum`,
  `PaperLib.InformationTheory.one_sub_le_nonUniformSurvivalProb_iff`: exponential-sum reduction for
  non-uniform survival probabilities.
* `PaperLib.InformationTheory.greedy_protection_optimal_of_sorted`,
  `PaperLib.InformationTheory.card_le_of_sum_le_budget_sorted`,
  `PaperLib.InformationTheory.strict_gain_of_nonconst`: greedy prefix protection optimality and
  strict gain over the uniform worst-case bound for non-constant costs.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. DOI: `10.1002/047174882x`, ISBN: `978-0-471-24195-9`.
* C. E. Shannon, "A Mathematical Theory of Communication," *The Bell System Technical Journal*,
  vol. 27, no. 3, pp. 379–423, 1948. DOI: `10.1002/j.1538-7305.1948.tb01338.x`.
* R. G. Gallager, *Information Theory and Reliable Communication*, John Wiley & Sons, New York,
  1968. ISBN: `978-0-471-29048-3`.
* Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel coding rate in the finite blocklength regime,"
  *IEEE Transactions on Information Theory*, vol. 56, no. 5, pp. 2307–2359, 2010.
  DOI: `10.1109/tit.2010.2043769`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`, ISBN: `978-0-521-83378-3`.
-/

public section

open scoped BigOperators ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### $m$-ary erasure channels, capacities, and dispersion -/

section MAryErasureChannel

/-- The $m$-ary erasure channel over alphabet `α` with erasure probability `ε ∈ [0, 1]`,
concatenating `PMF.pure` with an independent erasure mechanism. -/
noncomputable def mAryErasureChannel {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel α (Option α) :=
  erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel α α)

/-- Definitional unfolding of `mAryErasureChannel`. -/
theorem mAryErasureChannel_def {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    mAryErasureChannel (α := α) ε hε0 hε1 =
      erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel α α) := by rfl

/-- Evaluating `mAryErasureChannel ε hε0 hε1 x` at a non-erased symbol `some y`. -/
@[simp, grind =]
theorem mAryErasureChannel_apply_some {α : Type*} [DecidableEq α] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x y : α) :
    mAryErasureChannel ε hε0 hε1 x (some y) = if y = x then ENNReal.ofReal (1 - ε) else 0 := by
  rw [mAryErasureChannel_def, erasureChannel_apply_some, PMF.pure_apply]
  by_cases hyx : y = x <;> simp [hyx]

/-- Evaluating `mAryErasureChannel ε hε0 hε1 x` at the erasure symbol `none`. -/
@[simp, grind =]
theorem mAryErasureChannel_apply_none {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    mAryErasureChannel ε hε0 hε1 x none = ENNReal.ofReal ε := by
  rw [mAryErasureChannel_def, erasureChannel_apply_none]

/-- Real-valued transition probability of `mAryErasureChannel` at `some y`. -/
theorem toReal_mAryErasureChannel_apply_some {α : Type*} [DecidableEq α] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x y : α) :
    (mAryErasureChannel ε hε0 hε1 x (some y)).toReal = if y = x then 1 - ε else 0 := by
  rw [mAryErasureChannel_apply_some]
  by_cases hyx : y = x <;> simp [hyx, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

/-- Real-valued transition probability of `mAryErasureChannel` at `none`. -/
theorem toReal_mAryErasureChannel_apply_none {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : α) : (mAryErasureChannel ε hε0 hε1 x none).toReal = ε := by
  rw [mAryErasureChannel_apply_none, ENNReal.toReal_ofReal hε0]

/-- Mutual information of `PMF.pure` under input `p` equals `pmfEntropyBase 2 p`. -/
theorem channelMutualInfo_pmfPure {α : Type*} [Fintype α] (p : PMF α) :
    channelMutualInfo p (PMF.pure : DiscreteChannel α α) = pmfEntropyBase 2 p := by
  have hout : channelOutputPMF p (PMF.pure : DiscreteChannel α α) = p := by
    rw [channelOutputPMF_def, PMF.bind_pure]
  rw [channelMutualInfo_def, hout, pmfEntropyBase_def, Nat.cast_ofNat, pmfShannonEntropyReal_def]
  simp only [pmfShannonEntropyReal_pure, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Mutual information of `PMF.pure` under uniform input equals $\log_2 |\alpha|$. -/
theorem channelMutualInfo_uniformFintype_pure {α : Type*} [Fintype α] [Nonempty α] :
    channelMutualInfo (PMF.uniformFintype α) (PMF.pure : DiscreteChannel α α) =
      Real.logb 2 (Fintype.card α) := by
  rw [channelMutualInfo_pmfPure, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl, Real.logb]

/-- Single-letter information capacity of `PMF.pure` on `α` equals $\log_2 |\alpha|$. -/
theorem infoCapacity_pure {α : Type*} [Fintype α] [Nonempty α] :
    infoCapacity (PMF.pure : DiscreteChannel α α) = Real.logb 2 (Fintype.card α) := by
  refine le_antisymm (infoCapacity_le_logb_card_left _) ?_
  rw [← channelMutualInfo_uniformFintype_pure (α := α)]
  exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype α) _

/-- `PMF.uniformFintype α` is capacity-achieving for `PMF.pure`. -/
theorem uniformFintype_mem_optimalInputSet_pure {α : Type*} [Fintype α] [Nonempty α] :
    PMF.uniformFintype α ∈ optimalInputSet (PMF.pure : DiscreteChannel α α) := by
  rw [mem_optimalInputSet_iff, channelMutualInfo_uniformFintype_pure, infoCapacity_pure]

/-- Uniform-input mutual information of `mAryErasureChannel`. -/
theorem channelMutualInfo_uniformFintype_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelMutualInfo (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1) =
      (1 - ε) * Real.logb 2 (Fintype.card α) := by
  rw [mAryErasureChannel_def, channelMutualInfo_erasureChannel,
    channelMutualInfo_uniformFintype_pure]

/-- Single-letter information capacity of `mAryErasureChannel` on `α`. -/
theorem infoCapacity_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacity (mAryErasureChannel (α := α) ε hε0 hε1) =
      (1 - ε) * Real.logb 2 (Fintype.card α) := by
  rw [mAryErasureChannel_def, infoCapacity_erasureChannel, infoCapacity_pure]

/-- `PMF.uniformFintype α` is capacity-achieving for `mAryErasureChannel`. -/
theorem uniformFintype_mem_optimalInputSet_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF.uniformFintype α ∈ optimalInputSet (mAryErasureChannel (α := α) ε hε0 hε1) := by
  rw [mem_optimalInputSet_iff, channelMutualInfo_uniformFintype_mAryErasureChannel,
    infoCapacity_mAryErasureChannel]

/-- Operational maximum-error capacity of `mAryErasureChannel` on `α`. -/
theorem operationalMaxCapacity_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : operationalMaxCapacity
    (mAryErasureChannel (α := α) ε hε0 hε1) = (1 - ε) * Real.logb 2 (Fintype.card α) := by
  rw [operationalMaxCapacity_eq_infoCapacity, infoCapacity_mAryErasureChannel]

/-- Operational average-error capacity of `mAryErasureChannel` on `α`. -/
theorem operationalAvgCapacity_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : operationalAvgCapacity
    (mAryErasureChannel (α := α) ε hε0 hε1) = (1 - ε) * Real.logb 2 (Fintype.card α) := by
  rw [operationalAvgCapacity_eq_infoCapacity, infoCapacity_mAryErasureChannel]

/-- Channel dispersion $V(m, \varepsilon) = \varepsilon (1 - \varepsilon) (\log_2 m)^2$. -/
noncomputable def erasureChannelDispersion (m : ℕ) (ε : ℝ) : ℝ :=
  ε * (1 - ε) * (Real.logb 2 m) ^ 2

/-- Definitional unfolding of `erasureChannelDispersion`. -/
theorem erasureChannelDispersion_def (m : ℕ) (ε : ℝ) :
    erasureChannelDispersion m ε = ε * (1 - ε) * (Real.logb 2 m) ^ 2 := by rfl

/-- Nonnegativity of `erasureChannelDispersion m ε` for `ε ∈ [0, 1]`. -/
theorem erasureChannelDispersion_nonneg (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ erasureChannelDispersion m ε :=
  mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) (sq_nonneg _)

/-- Two-point variance identity for `erasureChannelDispersion m ε`. -/
theorem erasureChannelDispersion_eq_twoPointVariance (m : ℕ) (ε : ℝ) :
    (1 - ε) * (Real.logb 2 m - (1 - ε) * Real.logb 2 m) ^ 2 +
        ε * (0 - (1 - ε) * Real.logb 2 m) ^ 2 = erasureChannelDispersion m ε := by
  rw [erasureChannelDispersion_def]; ring

private lemma toReal_channelOutputPMF_uniform_some {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : α) :
    (channelOutputPMF (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1)
      (some y)).toReal = (1 - ε) / (Fintype.card α : ℝ) := by
  classical
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_mAryErasureChannel_apply_some, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_ite, mul_zero]
  simp [div_eq_inv_mul]

private lemma toReal_channelOutputPMF_uniform_none {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1)
      none).toReal = ε := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_mAryErasureChannel_apply_none, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

/-- Information density under uniform input at `(x, some x)` for `ε < 1`. -/
theorem channelInfoDensity_uniformFintype_mAryErasureChannel_some {α : Type*} [Fintype α]
    [Nonempty α] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : α) :
    channelInfoDensity (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1.le)
      (x, some x) = Real.logb 2 (Fintype.card α) := by
  classical
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1m : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
  rw [channelInfoDensity_def]; dsimp only
  rw [toReal_mAryErasureChannel_apply_some, toReal_channelOutputPMF_uniform_some]
  simp only [↓reduceIte]; congr 1; field_simp

/-- Information density under uniform input at `(x, none)` equals `0`. -/
theorem channelInfoDensity_uniformFintype_mAryErasureChannel_none {α : Type*} [Fintype α]
    [Nonempty α] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    channelInfoDensity (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1)
      (x, none) = 0 := by
  rw [channelInfoDensity_def]; dsimp only
  rw [toReal_mAryErasureChannel_apply_none, toReal_channelOutputPMF_uniform_none]
  by_cases hε : ε = 0 <;> [simp [hε]; rw [div_self hε, Real.logb_one]]

/-- Exact variance of information density of `mAryErasureChannel` under uniform input. -/
theorem variance_infoDensity_mAryErasureChannel {α : Type*} [Fintype α] [Nonempty α]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelInfoVariance (PMF.uniformFintype α) (mAryErasureChannel (α := α) ε hε0 hε1) =
      erasureChannelDispersion (Fintype.card α) ε := by
  classical
  let u := PMF.uniformFintype α; let W := mAryErasureChannel (α := α) ε hε0 hε1
  let L := Real.logb 2 (Fintype.card α)
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [channelInfoVariance_def, Fintype.sum_prod_type]
  have hrow : ∀ x : α, (∑ o : Option α, (channelJointPMF u W (x, o)).toReal *
      (channelInfoDensity u W (x, o) - channelMutualInfo u W) ^ 2) =
      (Fintype.card α : ℝ)⁻¹ * erasureChannelDispersion (Fintype.card α) ε := fun x ↦ by
    rw [Fintype.sum_option, channelMutualInfo_uniformFintype_mAryErasureChannel]
    have hnone : (channelJointPMF u W (x, none)).toReal *
        (channelInfoDensity u W (x, none) - (1 - ε) * L) ^ 2 =
        (Fintype.card α : ℝ)⁻¹ * (ε * (0 - (1 - ε) * L) ^ 2) := by
      rw [channelJointPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, toReal_mAryErasureChannel_apply_none,
        channelInfoDensity_uniformFintype_mAryErasureChannel_none]; ring
    have hsome : (∑ y : α, (channelJointPMF u W (x, some y)).toReal *
        (channelInfoDensity u W (x, some y) - (1 - ε) * L) ^ 2) =
        (Fintype.card α : ℝ)⁻¹ * ((1 - ε) * (L - (1 - ε) * L) ^ 2) := by
      rw [Finset.sum_eq_single x]
      · rcases eq_or_lt_of_le hε1 with rfl | hlt1
        · simp [W, channelJointPMF_apply]
        · rw [channelJointPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, toReal_mAryErasureChannel_apply_some,
            channelInfoDensity_uniformFintype_mAryErasureChannel_some hε0 hlt1 x]
          simp only [↓reduceIte]; ring
      · intro y _ hyx; simp [W, channelJointPMF_apply, hyx]
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    rw [hnone, hsome, add_comm, ← mul_add, erasureChannelDispersion_eq_twoPointVariance]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

end MAryErasureChannel

/-! ### Erasure resilience thresholds and i.i.d. survival -/

section ResilienceThreshold

/-- Maximum integer number of i.i.d.\ erasures of probability `ε` tolerable while maintaining
overall survival probability at least `1 - δ`. -/
noncomputable def erasureResilienceThreshold (ε δ : ℝ) : ℕ :=
  Nat.floor (Real.log (1 / (1 - δ)) / Real.log (1 / (1 - ε)))

/-- Definitional unfolding of `erasureResilienceThreshold`. -/
theorem erasureResilienceThreshold_def (ε δ : ℝ) : erasureResilienceThreshold ε δ =
    Nat.floor (Real.log (1 / (1 - δ)) / Real.log (1 / (1 - ε))) := by rfl

/-- Ratio of natural logarithms equals the ratio of base-$b$ logarithms for `0 < b`, `b ≠ 1`. -/
theorem log_div_log_eq_logb_div_logb {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (x y : ℝ) :
    Real.log x / Real.log y = Real.logb b x / Real.logb b y := by
  rw [Real.logb, Real.logb, div_div_div_cancel_right₀ (Real.log_ne_zero_of_pos_of_ne_one hb0 hb1)]

/-- Logarithmic base-invariance of `erasureResilienceThreshold` for `0 < b`, `b ≠ 1`. -/
theorem erasureResilienceThreshold_eq_floor_logb {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (ε δ : ℝ) :
    erasureResilienceThreshold ε δ =
      Nat.floor (Real.logb b (1 / (1 - δ)) / Real.logb b (1 / (1 - ε))) := by
  rw [erasureResilienceThreshold_def, log_div_log_eq_logb_div_logb hb0 hb1]

/-- Exact characterization of the i.i.d.\ erasure resilience threshold for `ε ∈ (0, 1)` and
`δ ∈ [0, 1)`. -/
theorem pow_one_sub_ge_one_sub_iff {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (κ : ℕ) :
    1 - δ ≤ (1 - ε) ^ κ ↔ κ ≤ erasureResilienceThreshold ε δ := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlogε : 0 < Real.log (1 / (1 - ε)) := Real.log_pos (one_lt_one_div h1mε (sub_lt_self 1 hε0))
  have hlogδ : 0 ≤ Real.log (1 / (1 - δ)) :=
    Real.log_nonneg ((one_le_div h1mδ).mpr (sub_le_self 1 hδ0))
  rw [erasureResilienceThreshold_def, Nat.le_floor_iff (div_nonneg hlogδ hlogε.le),
    le_div_iff₀ hlogε, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos (one_div_pos.mpr h1mε) κ) (one_div_pos.mpr h1mδ),
    one_div_pow, one_div_le_one_div (pow_pos h1mε κ) h1mδ]

/-- Exponential equivalence for the i.i.d.\ erasure resilience threshold. -/
theorem le_erasureResilienceThreshold_iff_exp {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (κ : ℕ) :
    κ ≤ erasureResilienceThreshold ε δ ↔
      1 - δ ≤ Real.exp (-(κ : ℝ) * Real.log (1 / (1 - ε))) := by
  have hexp : Real.exp (-(κ : ℝ) * Real.log (1 / (1 - ε))) = (1 - ε) ^ κ := by
    rw [neg_mul, Real.exp_neg, ← Real.log_pow,
      Real.exp_log (pow_pos (one_div_pos.mpr (sub_pos.mpr hε1)) κ), one_div_pow, one_div, inv_inv]
  rw [hexp, pow_one_sub_ge_one_sub_iff hε0 hε1 hδ0 hδ1]

/-- Monotonicity of `erasureResilienceThreshold ε δ` in the failure tolerance `δ ∈ [0, 1)`. -/
theorem erasureResilienceThreshold_mono_right {ε δ₁ δ₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ1 : 0 ≤ δ₁) (hδ12 : δ₁ ≤ δ₂) (hδ2 : δ₂ < 1) :
    erasureResilienceThreshold ε δ₁ ≤ erasureResilienceThreshold ε δ₂ := by
  rw [← pow_one_sub_ge_one_sub_iff hε0 hε1 (hδ1.trans hδ12) hδ2]
  linarith [(pow_one_sub_ge_one_sub_iff hε0 hε1 hδ1 (hδ12.trans_lt hδ2) _).mpr le_rfl]

/-- Antitonicity of `erasureResilienceThreshold ε δ` in the erasure probability `ε ∈ (0, 1)`. -/
theorem erasureResilienceThreshold_anti_left {ε₁ ε₂ δ : ℝ} (hε1 : 0 < ε₁) (hε12 : ε₁ ≤ ε₂)
    (hε2 : ε₂ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    erasureResilienceThreshold ε₂ δ ≤ erasureResilienceThreshold ε₁ δ := by
  rw [← pow_one_sub_ge_one_sub_iff hε1 (hε12.trans_lt hε2) hδ0 hδ1]
  exact ((pow_one_sub_ge_one_sub_iff (hε1.trans_le hε12) hε2 hδ0 hδ1 _).mpr le_rfl).trans
    (pow_le_pow_left₀ (sub_nonneg.mpr hε2.le) (sub_le_sub_left hε12 1) _)

end ResilienceThreshold

/-! ### Non-uniform erasure costs and greedy water-filling optimality -/

section NonUniformCostsAndGreedy

/-- Logarithmic erasure cost $-\log(1 - \varepsilon) = \log(1 / (1 - \varepsilon))$ for `ε < 1`.
-/
noncomputable def nonUniformErasureCost (ε : ℝ) : ℝ := Real.log (1 / (1 - ε))

/-- Definitional unfolding of `nonUniformErasureCost`. -/
theorem nonUniformErasureCost_def (ε : ℝ) :
    nonUniformErasureCost ε = Real.log (1 / (1 - ε)) := by rfl

/-- Nonnegativity of `nonUniformErasureCost ε` for `ε ∈ [0, 1)`. -/
theorem nonUniformErasureCost_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ nonUniformErasureCost ε :=
  Real.log_nonneg ((one_le_div (sub_pos.mpr hε1)).mpr (sub_le_self 1 hε0))

/-- Strict positivity of `nonUniformErasureCost ε` for `ε ∈ (0, 1)`. -/
theorem nonUniformErasureCost_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < nonUniformErasureCost ε :=
  Real.log_pos (one_lt_one_div (sub_pos.mpr hε1) (sub_lt_self 1 hε0))

/-- Monotonicity of `nonUniformErasureCost` on `(-∞, 1)`. -/
theorem nonUniformErasureCost_mono {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂) (h2 : ε₂ < 1) :
    nonUniformErasureCost ε₁ ≤ nonUniformErasureCost ε₂ :=
  Real.log_le_log (one_div_pos.mpr (sub_pos.mpr (h12.trans_lt h2)))
    (one_div_le_one_div_of_le (sub_pos.mpr h2) (sub_le_sub_left h12 1))

/-- Exponential inversion identity `Real.exp (-nonUniformErasureCost ε) = 1 - ε` for `ε < 1`. -/
theorem exp_neg_nonUniformErasureCost_eq {ε : ℝ} (hε1 : ε < 1) :
    Real.exp (-nonUniformErasureCost ε) = 1 - ε := by
  rw [nonUniformErasureCost_def, Real.exp_neg, Real.exp_log (one_div_pos.mpr (sub_pos.mpr hε1)),
    one_div, inv_inv]

/-- Reformulation of `erasureResilienceThreshold` as a ratio of `nonUniformErasureCost`. -/
theorem erasureResilienceThreshold_eq_floor_nonUniformErasureCost (ε δ : ℝ) :
    erasureResilienceThreshold ε δ =
      Nat.floor (nonUniformErasureCost δ / nonUniformErasureCost ε) := by rfl

/-- Joint non-erasure survival probability $\prod_{i \in S} (1 - \varepsilon_i)$ over `S`. -/
noncomputable def nonUniformSurvivalProb {ι : Type*} (ε : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i ∈ S, (1 - ε i)

/-- Definitional unfolding of `nonUniformSurvivalProb`. -/
theorem nonUniformSurvivalProb_def {ι : Type*} (ε : ι → ℝ) (S : Finset ι) :
    nonUniformSurvivalProb ε S = ∏ i ∈ S, (1 - ε i) := by rfl

/-- Survival probability over an empty index set equals `1`. -/
@[simp] theorem nonUniformSurvivalProb_empty {ι : Type*} (ε : ι → ℝ) :
    nonUniformSurvivalProb ε ∅ = 1 := by simp [nonUniformSurvivalProb_def]

/-- Nonnegativity of `nonUniformSurvivalProb ε S` when `ε i ≤ 1` on `S`. -/
theorem nonUniformSurvivalProb_nonneg {ι : Type*} (ε : ι → ℝ) (S : Finset ι)
    (hε : ∀ i ∈ S, ε i ≤ 1) : 0 ≤ nonUniformSurvivalProb ε S :=
  Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hε i hi)

/-- Exponential-sum representation of `∏ i ∈ S, (1 - ε i)` via `nonUniformErasureCost`. -/
theorem prod_one_sub_eq_exp_neg_sum {ι : Type*} (ε : ι → ℝ) (S : Finset ι)
    (hε : ∀ i ∈ S, ε i < 1) :
    ∏ i ∈ S, (1 - ε i) = Real.exp (- ∑ i ∈ S, nonUniformErasureCost (ε i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi ↦ (exp_neg_nonUniformErasureCost_eq (hε i hi)).symm

/-- Exponential-sum representation of `nonUniformSurvivalProb ε S`. -/
theorem nonUniformSurvivalProb_eq_exp_neg_sum {ι : Type*} (ε : ι → ℝ) (S : Finset ι)
    (hε : ∀ i ∈ S, ε i < 1) :
    nonUniformSurvivalProb ε S = Real.exp (- ∑ i ∈ S, nonUniformErasureCost (ε i)) :=
  prod_one_sub_eq_exp_neg_sum ε S hε

/-- Target survival `1 - δ ≤ nonUniformSurvivalProb ε S` iff total cost on `S` is at most
`nonUniformErasureCost δ`. -/
theorem one_sub_le_nonUniformSurvivalProb_iff {ι : Type*} (ε : ι → ℝ) (S : Finset ι)
    (hε : ∀ i ∈ S, ε i < 1) {δ : ℝ} (hδ1 : δ < 1) :
    1 - δ ≤ nonUniformSurvivalProb ε S ↔
      ∑ i ∈ S, nonUniformErasureCost (ε i) ≤ nonUniformErasureCost δ := by
  rw [nonUniformSurvivalProb_eq_exp_neg_sum ε S hε, ← exp_neg_nonUniformErasureCost_eq hδ1,
    Real.exp_le_exp, neg_le_neg_iff]

/-- Maximum prefix length `k ≤ xs.length` with `((xs.take k).map c).sum ≤ C`. -/
noncomputable def greedyExposedCount {ι : Type*} (xs : List ι) (c : ι → ℝ) (C : ℝ) : ℕ :=
  @Nat.findGreatest (fun k ↦ ((xs.take k).map c).sum ≤ C) (Classical.decPred _) xs.length

/-- Definitional unfolding of `greedyExposedCount`. -/
theorem greedyExposedCount_def {ι : Type*} (xs : List ι) (c : ι → ℝ) (C : ℝ) :
    greedyExposedCount xs c C = @Nat.findGreatest (fun k ↦ ((xs.take k).map c).sum ≤ C)
      (Classical.decPred _) xs.length := by rfl

/-- `greedyExposedCount xs c C` never exceeds `xs.length`. -/
theorem greedyExposedCount_le_length {ι : Type*} (xs : List ι) (c : ι → ℝ) (C : ℝ) :
    greedyExposedCount xs c C ≤ xs.length := Nat.findGreatest_le xs.length

/-- When `0 ≤ C`, the greedy prefix of length `greedyExposedCount xs c C` meets budget `C`. -/
theorem sum_take_greedyExposedCount_le {ι : Type*} (xs : List ι) (c : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) : ((xs.take (greedyExposedCount xs c C)).map c).sum ≤ C :=
  @Nat.findGreatest_spec 0 (fun k ↦ ((xs.take k).map c).sum ≤ C) (Classical.decPred _)
    xs.length (Nat.zero_le _) (by simpa using hC)

private lemma sum_map_const {ι : Type*} (l : List ι) (r : ℝ) :
    (l.map (fun _ ↦ r)).sum = (l.length : ℝ) * r := by simp [nsmul_eq_mul]

/-- Along a duplicate-free list `xs` sorted non-decreasingly by `c`, the prefix of length
`A.card` minimizes cost among all subsets `A ⊆ xs.toFinset`. -/
theorem sum_take_le_sum_of_subset_sorted {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (xs : List ι)
    (hnodup : xs.Nodup) (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {A : Finset ι}
    (hA : A ⊆ xs.toFinset) : ((xs.take A.card).map c).sum ≤ ∑ i ∈ A, c i := by
  let k := A.card; let T := (xs.take k).toFinset
  have hk_le : k ≤ xs.length :=
    (Finset.card_le_card hA).trans_eq (List.toFinset_card_of_nodup hnodup)
  have hT_card : T.card = A.card := by
    dsimp [T]; rw [List.toFinset_card_of_nodup hnodup.take, List.length_take_of_le hk_le]
  have hcard_diff : (T \ A).card = (A \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T A
    have h2 := Finset.card_sdiff_add_card_inter A T
    rw [Finset.inter_comm T A, hT_card] at h1; omega
  have hpair_le : ∀ x ∈ T \ A, ∀ y ∈ A \ T, c x ≤ c y := fun x hx y hy ↦ by
    have hx_take : x ∈ xs.take k := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
    have hy_not : y ∉ xs.take k := fun hm ↦ (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm)
    have hy_xs : y ∈ xs := List.mem_toFinset.mp (hA (Finset.mem_sdiff.mp hy).1)
    have hy_drop : y ∈ xs.drop k :=
      (List.mem_append.mp (by rwa [List.take_append_drop])).resolve_left hy_not
    exact (List.pairwise_append.mp (by rwa [List.take_append_drop])).2.2 x hx_take y hy_drop
  have hdiff_le : ∑ x ∈ T \ A, c x ≤ ∑ y ∈ A \ T, c y := by
    by_cases hne : (T \ A).Nonempty
    · obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image (T \ A) c hne
      calc ∑ x ∈ T \ A, c x ≤ ∑ _ ∈ T \ A, c x₀ := Finset.sum_le_sum fun x hx ↦ hx₀_max x hx
        _ = (A \ T).card • c x₀ := by simp only [Finset.sum_const, hcard_diff]
        _ ≤ ∑ y ∈ A \ T, c y := by
          rw [← Finset.sum_const (c x₀)]; exact Finset.sum_le_sum fun y hy ↦ hpair_le x₀ hx₀ y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (A \ T).card = 0 := by rw [← hcard_diff, hne, Finset.card_empty]
      rw [hne, Finset.card_eq_zero.mp h0]
  have hT : ∑ i ∈ T, c i = ∑ i ∈ T \ A, c i + ∑ i ∈ T ∩ A, c i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T A), Finset.sdiff_union_inter]
  have hA' : ∑ i ∈ A, c i = ∑ i ∈ A \ T, c i + ∑ i ∈ A ∩ T, c i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A T), Finset.sdiff_union_inter]
  rw [(List.sum_toFinset c hnodup.take).symm]
  change ∑ i ∈ T, c i ≤ ∑ i ∈ A, c i
  rw [hT, hA', Finset.inter_comm A T]
  exact add_le_add hdiff_le le_rfl

/-- Given a sorted enumeration `xs` of `S` and `P ⊆ S` with `∑ i ∈ S \ P, c i ≤ C`, the prefix
of length `S.card - P.card` also has cost at most `C`. -/
theorem sum_take_sdiff_le_budget_sorted {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (S : Finset ι)
    (xs : List ι) (hnodup : xs.Nodup) (hmem : xs.toFinset = S)
    (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {P : Finset ι} (hPS : P ⊆ S)
    {C : ℝ} (hbudget : ∑ i ∈ S \ P, c i ≤ C) : ((xs.take (S.card - P.card)).map c).sum ≤ C := by
  rw [← Finset.card_sdiff_of_subset hPS]
  exact (sum_take_le_sum_of_subset_sorted c xs hnodup hsorted (hmem ▸ Finset.sdiff_subset)).trans
    hbudget

/-- Protecting the `P.card` highest-cost elements of `S` preserves the cost budget `C`. -/
theorem greedy_protection_optimal_of_sorted {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (S : Finset ι)
    (xs : List ι) (hnodup : xs.Nodup) (hmem : xs.toFinset = S)
    (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {P : Finset ι} (hPS : P ⊆ S)
    {C : ℝ} (hbudget : ∑ i ∈ S \ P, c i ≤ C) :
    let Q := (xs.drop (S.card - P.card)).toFinset
    Q ⊆ S ∧ Q.card = P.card ∧ ∑ i ∈ S \ Q, c i ≤ C := by
  dsimp only; set k := S.card - P.card
  have hlen : xs.length = S.card := by rw [← List.toFinset_card_of_nodup hnodup, hmem]
  have hP_le : P.card ≤ S.card := Finset.card_le_card hPS
  have hQ_sub : (xs.drop k).toFinset ⊆ S := fun x hx ↦
    hmem ▸ List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hQ_card : (xs.drop k).toFinset.card = P.card := by
    rw [List.toFinset_card_of_nodup hnodup.drop, List.length_drop, hlen]; omega
  have hsdiff_eq : S \ (xs.drop k).toFinset = (xs.take k).toFinset := by
    have hdisj : Disjoint (xs.take k).toFinset (xs.drop k).toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (List.nodup_append.mp (by rwa [List.take_append_drop])).2.2
          x (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
    have hunion : (xs.take k).toFinset ∪ (xs.drop k).toFinset = S := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset, ← hmem, ← List.mem_append,
        List.take_append_drop]
    rw [← hunion, Finset.union_sdiff_cancel_right hdisj]
  have hsum := sum_take_sdiff_le_budget_sorted c S xs hnodup hmem hsorted hPS hbudget
  rw [← List.sum_toFinset c hnodup.take, ← hsdiff_eq] at hsum
  exact ⟨hQ_sub, hQ_card, hsum⟩

/-- **Greedy protection-set optimality**: if `xs` enumerates `S` without duplicates in
non-decreasing cost order, and `P ⊆ S` leaves exposed cost `∑ i ∈ S \ P, c i ≤ C`, then
`S.card - P.card ≤ greedyExposedCount xs c C` and `S.card - greedyExposedCount xs c C ≤ P.card`.
-/
theorem card_le_of_sum_le_budget_sorted {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (S : Finset ι)
    (xs : List ι) (hnodup : xs.Nodup) (hmem : xs.toFinset = S)
    (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {P : Finset ι} (hPS : P ⊆ S)
    {C : ℝ} (hbudget : ∑ i ∈ S \ P, c i ≤ C) :
    S.card - P.card ≤ greedyExposedCount xs c C ∧
      S.card - greedyExposedCount xs c C ≤ P.card := by
  have hk_le : S.card - P.card ≤ xs.length := by
    rw [← List.toFinset_card_of_nodup hnodup, hmem]; exact Nat.sub_le S.card P.card
  have hle : S.card - P.card ≤ greedyExposedCount xs c C :=
    @Nat.le_findGreatest (S.card - P.card) (fun k ↦ ((xs.take k).map c).sum ≤ C)
      (Classical.decPred _) xs.length hk_le
      (sum_take_sdiff_le_budget_sorted c S xs hnodup hmem hsorted hPS hbudget)
  exact ⟨hle, by have := Finset.card_le_card hPS; omega⟩

/-- Every finite set `S : Finset ι` admits a duplicate-free sorted enumeration by `c : ι → ℝ`. -/
theorem exists_sorted_nodup_of_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) :
    ∃ xs : List ι, xs.Nodup ∧ xs.toFinset = S ∧ xs.Pairwise (fun a b ↦ c a ≤ c b) := by
  let r : ι → ι → Bool := fun a b ↦ decide (c a ≤ c b)
  let xs := S.toList.mergeSort (fun a b ↦ r a b)
  have hperm : xs.Perm S.toList := List.mergeSort_perm S.toList _
  refine ⟨xs, hperm.nodup_iff.mpr S.nodup_toList, by ext x; simp [hperm.mem_iff], ?_⟩
  exact (List.pairwise_mergeSort (le := fun a b ↦ r a b)
    (fun _ _ _ hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rw [Bool.or_eq_true]; exact (le_total (c a) (c b)).imp decide_eq_true decide_eq_true)
    S.toList).imp fun h ↦ of_decide_eq_true h

/-- Worst-case lower bound: if `∀ i ∈ S, c i ≤ c_max` with `0 < c_max` and `0 ≤ C`, then
`min S.card (Nat.floor (C / c_max)) ≤ greedyExposedCount xs c C`. -/
theorem min_card_floor_le_greedyExposedCount {ι : Type*} [DecidableEq ι] (c : ι → ℝ)
    (S : Finset ι) (xs : List ι) (hnodup : xs.Nodup) (hmem : xs.toFinset = S)
    {c_max C : ℝ} (hcmax_pos : 0 < c_max) (hC : 0 ≤ C) (hc_le : ∀ i ∈ S, c i ≤ c_max) :
    min S.card (Nat.floor (C / c_max)) ≤ greedyExposedCount xs c C := by
  set k₀ := min S.card (Nat.floor (C / c_max))
  have hk₀_le : k₀ ≤ xs.length := by
    rw [← List.toFinset_card_of_nodup hnodup, hmem]; exact min_le_left _ _
  have hsum_le : ((xs.take k₀).map c).sum ≤ C := by
    have h1 : ((xs.take k₀).map c).sum ≤ ((xs.take k₀).map (fun _ ↦ c_max)).sum :=
      List.sum_le_sum fun a ha ↦ hc_le a (hmem ▸ List.mem_toFinset.mpr (List.mem_of_mem_take ha))
    rw [sum_map_const, List.length_take_of_le hk₀_le] at h1
    have h3 : (k₀ : ℝ) * c_max ≤ (Nat.floor (C / c_max) : ℝ) * c_max :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hcmax_pos.le
    have h4 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hC hcmax_pos.le)) hcmax_pos.le
    rw [div_mul_cancel₀ C hcmax_pos.ne'] at h4; linarith
  exact @Nat.le_findGreatest k₀ (fun k ↦ ((xs.take k).map c).sum ≤ C)
    (Classical.decPred _) xs.length hk₀_le hsum_le

/-- Strict cost slack on any nonempty prefix of a non-constant sorted list:
`((xs.take k).map c).sum < k * c_max` when `c ≤ c_max` is non-constant on `xs` and
`0 < k ≤ xs.length`. -/
theorem sum_take_lt_mul_max_of_nonconst {ι : Type*} (c : ι → ℝ) (xs : List ι)
    (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {c_max : ℝ}
    (hc_le : ∀ a ∈ xs, c a ≤ c_max) (hnonconst : ∃ a ∈ xs, ∃ b ∈ xs, c a ≠ c b)
    {k : ℕ} (hk0 : 0 < k) (hk_le : k ≤ xs.length) :
    ((xs.take k).map c).sum < (k : ℝ) * c_max := by
  rcases xs with _ | ⟨x₀, xs'⟩
  · simp at hk_le; omega
  · have hx₀_lt : c x₀ < c_max := by
      by_contra hge
      have hx₀_eq : c x₀ = c_max := le_antisymm (hc_le x₀ (by simp)) (not_lt.mp hge)
      obtain ⟨a, ha, b, hb, hab⟩ := hnonconst
      have hmem_eq : ∀ u ∈ x₀ :: xs', c u = c_max := fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hx₀_eq
        · exact le_antisymm (hc_le u hu) (hx₀_eq ▸ (List.pairwise_cons.mp hsorted).1 u hu')
      exact hab ((hmem_eq a ha).trans (hmem_eq b hb).symm)
    rcases k with _ | k'
    · exact False.elim (Nat.lt_irrefl 0 hk0)
    · rw [List.take_succ_cons, List.map_cons, List.sum_cons]
      have h1 : ((xs'.take k').map c).sum ≤ ((xs'.take k').map (fun _ ↦ c_max)).sum :=
        List.sum_le_sum fun a ha ↦ hc_le a (List.mem_cons_of_mem x₀ (List.mem_of_mem_take ha))
      rw [sum_map_const, List.length_take_of_le (Nat.succ_le_succ_iff.mp hk_le)] at h1
      push_cast; linarith

/-- Strict gain over `0 = Nat.floor (C / c_max)` when `C < c_max` and `∃ i ∈ S, c i ≤ C`. -/
theorem strict_gain_of_small_budget_nonconst {ι : Type*} [DecidableEq ι] (c : ι → ℝ)
    (S : Finset ι) (xs : List ι) (hmem : xs.toFinset = S)
    (hsorted : xs.Pairwise (fun a b ↦ c a ≤ c b)) {c_max C : ℝ}
    (hcmax_pos : 0 < c_max) (hC_lt : C < c_max) (hfit : ∃ i ∈ S, c i ≤ C) :
    Nat.floor (C / c_max) < greedyExposedCount xs c C := by
  rw [Nat.floor_eq_zero.mpr ((div_lt_one hcmax_pos).mpr hC_lt)]
  obtain ⟨i₀, hi₀S, hi₀_le⟩ := hfit
  have hi₀_xs : i₀ ∈ xs := by rw [← List.mem_toFinset, hmem]; exact hi₀S
  rcases xs with _ | ⟨x₀, xs'⟩
  · simp at hi₀_xs
  · have hx₀_le : c x₀ ≤ C := by
      rcases List.mem_cons.mp hi₀_xs with rfl | hi₀'
      · exact hi₀_le
      · exact ((List.pairwise_cons.mp hsorted).1 i₀ hi₀').trans hi₀_le
    exact Nat.succ_le_iff.mp (@Nat.le_findGreatest 1
      (fun k ↦ (((x₀ :: xs').take k).map c).sum ≤ C) (Classical.decPred _)
      (x₀ :: xs').length (by simp) (by simpa using hx₀_le))

/-- **Strict gain over worst-case uniform bound when costs are non-constant**: whenever
`k₀ = Nat.floor (C / c_max)` satisfies `k₀ + 1 ≤ S.card` and cumulative prefix savings
`∑ i ∈ (xs.take k₀).toFinset, (c_max - c i)` are at least `c_max`, the greedy exposed count
strictly exceeds `Nat.floor (C / c_max)`. -/
theorem strict_gain_of_nonconst {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (S : Finset ι)
    (xs : List ι) (hnodup : xs.Nodup) (hmem : xs.toFinset = S)
    {c_max C : ℝ} (hcmax_pos : 0 < c_max) (hC0 : 0 ≤ C) (hc_le : ∀ i ∈ S, c i ≤ c_max)
    (hroom : Nat.floor (C / c_max) + 1 ≤ S.card)
    (hslack : c_max ≤ ∑ i ∈ (xs.take (Nat.floor (C / c_max))).toFinset, (c_max - c i)) :
    Nat.floor (C / c_max) < greedyExposedCount xs c C := by
  set k₀ := Nat.floor (C / c_max)
  have hk₀_succ_le : k₀ + 1 ≤ xs.length := by
    rw [← List.toFinset_card_of_nodup hnodup, hmem]; exact hroom
  have hsum_k₀ : ∑ i ∈ (xs.take k₀).toFinset, (c_max - c i) =
      (k₀ : ℝ) * c_max - ((xs.take k₀).map c).sum := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, List.toFinset_card_of_nodup hnodup.take,
      List.length_take_of_le (Nat.le_of_succ_le hk₀_succ_le), nsmul_eq_mul,
      ← List.sum_toFinset c hnodup.take]
  have hlast_le : c xs[k₀] ≤ c_max :=
    hc_le _ (hmem ▸ List.mem_toFinset.mpr (List.getElem_mem hk₀_succ_le))
  have hfloor_mul : (k₀ : ℝ) * c_max ≤ C :=
    (le_div_iff₀ hcmax_pos).mp (Nat.floor_le (div_nonneg hC0 hcmax_pos.le))
  have hsum_succ : ((xs.take (k₀ + 1)).map c).sum ≤ C := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk₀_succ_le, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; linarith
  exact Nat.lt_of_succ_le (@Nat.le_findGreatest (k₀ + 1) (fun k ↦ ((xs.take k).map c).sum ≤ C)
    (Classical.decPred _) xs.length hk₀_succ_le hsum_succ)

end NonUniformCostsAndGreedy

end PaperLib.InformationTheory
