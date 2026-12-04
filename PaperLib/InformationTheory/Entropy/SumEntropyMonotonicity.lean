module

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Renyi.Convolution
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.Probability.Density.Convolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Leave-One-Out Entropy and Fisher Information Monotonicity

This module establishes unconditional convolution monotonicity of discrete Shannon entropy on
arbitrary groups, exact preservation of discrete Shannon entropy on `ℤ` under independent uniform
`(0, 1]` smoothing, the Efron–Stein / leave-one-out `L²` inequality for functions of independent
random variables, the Shlyakhtenko / Artstein–Ball–Barthe–Naor leave-one-out monotonicity of
location Fisher information for sums of i.i.d. real random variables, right-continuity of
Gaussian-smoothed differential entropy at zero variance without assuming a score, and the
Artstein–Ball–Barthe–Naor (2004) monotonicity of normalized-sum differential entropy
`h((X₁ + ⋯ + Xₙ) / √n) ≤ h((X₁ + ⋯ + X_{n+1}) / √(n + 1))` (see Artstein–Ball–Barthe–Naor
2004, Madiman–Barron 2007, and Barron 1986).

## Main declarations

- `InformationTheory.pmfShannonEntropy_le_addConv_left`,
  `InformationTheory.pmfShannonEntropy_le_addConv_right`,
  `InformationTheory.pmfShannonEntropy_le_subConv_left`,
  `InformationTheory.pmfShannonEntropy_le_subConv_right`,
  `InformationTheory.pmfEntropy_le_addConv_left`,
  `InformationTheory.pmfEntropy_le_addConv_right`,
  `InformationTheory.pmfEntropy_le_subConv_left`,
  `InformationTheory.pmfEntropy_le_subConv_right`: unconditional discrete Shannon entropy
  monotonicity under group addition and difference convolution without finite-support hypotheses.
- `InformationTheory.diffEntropy_add_uniformMeasure_zero_one_eq_pmfShannonEntropy`,
  `InformationTheory.diffEntropy_conv_uniformMeasure_zero_one_eq_pmfEntropy`: exact identification
  of Lebesgue differential entropy of a `ℤ`-valued `PMF` convolved with `uniformMeasure 0 1` and
  its discrete Shannon entropy.
- `InformationTheory.integral_sum_sq_le_leaveOneOut`: Efron–Stein / leave-one-out `L²` inequality
  on finite product probability spaces.
- `InformationTheory.mul_locationFisherInfo_piMeasureConv_succ_le`,
  `InformationTheory.locationFisherInfo_piMeasureConv_div_sqrt_succ_le`,
  `InformationTheory.locationFisherInfo_piMeasureConv_div_sqrt_le_of_le`: leave-one-out Fisher
  information monotonicity for i.i.d. convolutions and normalized sums.
- `InformationTheory.tendsto_toReal_diffEntropy_conv_gaussianReal_of_ne_bot`,
  `InformationTheory.diffEntropy_div_sqrt_le_succ`,
  `InformationTheory.diffEntropy_div_sqrt_le_of_le`: right-continuity of Gaussian-smoothed
  differential entropy at `0⁺` and the Artstein–Ball–Barthe–Naor differential entropy monotonicity
  theorem.
-/

public section

noncomputable section

namespace InformationTheory

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

section DiscreteGroupConvolution

private lemma pmf_addConv_ge_mul {G : Type*} [Add G] (p q : PMF G) (x y : G) :
    p x * q y ≤ p.addConv q (x + y) := by
  classical
  rw [PMF.addConv_def, PMF.map_apply]
  have hterm : p x * q y =
      if x + y = (x, y).1 + (x, y).2 then p (x, y).1 * q (x, y).2 else 0 := by simp
  rw [hterm]
  exact le_tsum (f := fun xy : G × G ↦ if x + y = xy.1 + xy.2 then p xy.1 * q xy.2 else 0) (x, y)

private lemma pmf_shannon_conv_pointwise {a b r : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (hr : r ≤ 1)
    (h : a * b ≤ r) :
    b * ENNReal.ofReal (-a.toReal * Real.log a.toReal) + a * b ≤
      a * b * ENNReal.ofReal (-Real.log r.toReal) + b * r := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have ha_ne : a ≠ ∞ := (ha.trans_lt ENNReal.one_lt_top).ne
  have hb_ne : b ≠ ∞ := (hb.trans_lt ENNReal.one_lt_top).ne
  have hr_ne : r ≠ ∞ := (hr.trans_lt ENNReal.one_lt_top).ne
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_ne
  have hr_pos : 0 < r.toReal := by
    have hmul_pos : 0 < a * b := ENNReal.mul_pos ha0 hb0
    exact ENNReal.toReal_pos (hmul_pos.trans_le h).ne' hr_ne
  have ha_le1 : a.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ha
  have hr_le1 : r.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hr
  have hlog_ineq : Real.log (r.toReal / a.toReal) ≤ r.toReal / a.toReal - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr_pos ha_pos)
  rw [Real.log_div hr_pos.ne' ha_pos.ne'] at hlog_ineq
  have hmul_ineq : a.toReal * (Real.log r.toReal - Real.log a.toReal) ≤ r.toReal - a.toReal := by
    calc a.toReal * (Real.log r.toReal - Real.log a.toReal)
        ≤ a.toReal * (r.toReal / a.toReal - 1) := mul_le_mul_of_nonneg_left hlog_ineq ha_pos.le
      _ = r.toReal - a.toReal := by field_simp [ha_pos.ne']
  have hscaled : b.toReal * (-a.toReal * Real.log a.toReal) + a.toReal * b.toReal ≤
      a.toReal * b.toReal * (-Real.log r.toReal) + b.toReal * r.toReal := by
    nlinarith
  have ha_log_nn : 0 ≤ -a.toReal * Real.log a.toReal := by
    nlinarith [Real.log_nonpos ha_pos.le ha_le1]
  have hr_log_nn : 0 ≤ -Real.log r.toReal := neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le1)
  have hof := ENNReal.ofReal_le_ofReal hscaled
  rw [ENNReal.ofReal_add (mul_nonneg hb_pos.le ha_log_nn) (mul_nonneg ha_pos.le hb_pos.le),
    ENNReal.ofReal_add (mul_nonneg (mul_nonneg ha_pos.le hb_pos.le) hr_log_nn)
      (mul_nonneg hb_pos.le hr_pos.le),
    ENNReal.ofReal_mul hb_pos.le, ENNReal.ofReal_mul ha_pos.le,
    ENNReal.ofReal_mul (mul_nonneg ha_pos.le hb_pos.le),
    ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_mul hb_pos.le,
    ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_toReal hb_ne,
    ENNReal.ofReal_toReal hr_ne] at hof
  exact hof

private lemma addConv_apply_eq_tsum_group {G : Type*} [AddGroup G] (p q : PMF G) (z : G) :
    p.addConv q z = ∑' x : G, p x * q (-x + z) := by
  classical
  rw [PMF.addConv_def, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (-x + z)]
  · simp
  · intro y hy
    simp [show z ≠ x + y from fun h ↦ hy (by rw [h, neg_add_cancel_left])]

private lemma tsum_addConv_mul_negLog {G : Type*} [AddGroup G] (p q : PMF G) :
    ∑' xy : G × G,
        p xy.1 * q xy.2 * ENNReal.ofReal (-Real.log (p.addConv q (xy.1 + xy.2)).toReal) =
      pmfShannonEntropy (p.addConv q) := by
  let e : G × G ≃ G × G :=
    { toFun := fun xy ↦ (xy.1, xy.1 + xy.2)
      invFun := fun xz ↦ (xz.1, -xz.1 + xz.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, z⟩ ↦ by simp }
  have h1 :
      ∑' xy : G × G,
          p xy.1 * q xy.2 * ENNReal.ofReal (-Real.log (p.addConv q (xy.1 + xy.2)).toReal) =
        ∑' xz : G × G,
          p xz.1 * q (-xz.1 + xz.2) * ENNReal.ofReal (-Real.log (p.addConv q xz.2).toReal) := by
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun ⟨x, z⟩ ↦ ?_
    simp [e]
  rw [h1, _root_.tsum_prod', tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, ← addConv_apply_eq_tsum_group]
  rw [pmfShannonEntropy_def]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : p.addConv q z = 0
  · simp [hz]
  · have hz_ne : p.addConv q z ≠ ∞ := (p.addConv q).apply_ne_top z
    calc p.addConv q z * ENNReal.ofReal (-Real.log (p.addConv q z).toReal)
        = ENNReal.ofReal (p.addConv q z).toReal *
            ENNReal.ofReal (-Real.log (p.addConv q z).toReal) := by
          rw [ENNReal.ofReal_toReal hz_ne]
      _ = ENNReal.ofReal (-(p.addConv q z).toReal * Real.log (p.addConv q z).toReal) := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; ring_nf

private lemma tsum_prod_addConv_left {G : Type*} [AddGroup G] (p q : PMF G) :
    ∑' xy : G × G, q xy.2 * p.addConv q (xy.1 + xy.2) = 1 := by
  rw [_root_.tsum_prod', tsum_comm]
  have hinner (y : G) : ∑' x : G, q y * p.addConv q (x + y) = q y := by
    have heq := (Equiv.addRight y).tsum_eq (fun z ↦ p.addConv q z)
    simp only [Equiv.coe_addRight] at heq
    rw [ENNReal.tsum_mul_left, heq, (p.addConv q).tsum_coe, mul_one]
  simp_rw [hinner, q.tsum_coe]

private lemma tsum_prod_addConv_right {G : Type*} [AddGroup G] (p q : PMF G) :
    ∑' xy : G × G, p xy.1 * p.addConv q (xy.1 + xy.2) = 1 := by
  rw [_root_.tsum_prod']
  have hinner (x : G) : ∑' y : G, p x * p.addConv q (x + y) = p x := by
    have heq := (Equiv.addLeft x).tsum_eq (fun z ↦ p.addConv q z)
    simp only [Equiv.coe_addLeft] at heq
    rw [ENNReal.tsum_mul_left, heq, (p.addConv q).tsum_coe, mul_one]
  simp_rw [hinner, p.tsum_coe]

private lemma tsum_prod_mul_pmf {α β : Type*} (p : PMF α) (q : PMF β) :
    ∑' xy : α × β, p xy.1 * q xy.2 = 1 := by
  rw [_root_.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one, p.tsum_coe]

/-- Unconditional monotonicity of discrete Shannon entropy under left additive group convolution:
`H(p) ≤ H(p ∗ q)` for arbitrary `p, q : PMF G` on any additive group `G`. -/
theorem pmfShannonEntropy_le_addConv_left {G : Type*} [AddGroup G] (p q : PMF G) :
    pmfShannonEntropy p ≤ pmfShannonEntropy (p.addConv q) := by
  have hpt : ∀ xy : G × G,
      q xy.2 * ENNReal.ofReal (-(p xy.1).toReal * Real.log (p xy.1).toReal) +
          p xy.1 * q xy.2 ≤
        p xy.1 * q xy.2 * ENNReal.ofReal (-Real.log (p.addConv q (xy.1 + xy.2)).toReal) +
          q xy.2 * p.addConv q (xy.1 + xy.2) := fun xy ↦
    pmf_shannon_conv_pointwise (p.coe_le_one xy.1) (q.coe_le_one xy.2)
      ((p.addConv q).coe_le_one _) (pmf_addConv_ge_mul p q xy.1 xy.2)
  have hsum := tsum_le_tsum hpt
  rw [tsum_add, tsum_add, tsum_addConv_mul_negLog, tsum_prod_addConv_left,
    tsum_prod_mul_pmf] at hsum
  have hlhs :
      ∑' xy : G × G, q xy.2 * ENNReal.ofReal (-(p xy.1).toReal * Real.log (p xy.1).toReal) =
        pmfShannonEntropy p := by
    rw [_root_.tsum_prod', tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ← pmfShannonEntropy_def, ENNReal.tsum_mul_right,
      q.tsum_coe, one_mul]
  rw [hlhs] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum

/-- Unconditional monotonicity of discrete Shannon entropy under right additive group convolution:
`H(q) ≤ H(p ∗ q)` for arbitrary `p, q : PMF G` on any additive group `G`. -/
theorem pmfShannonEntropy_le_addConv_right {G : Type*} [AddGroup G] (p q : PMF G) :
    pmfShannonEntropy q ≤ pmfShannonEntropy (p.addConv q) := by
  have hpt : ∀ xy : G × G,
      p xy.1 * ENNReal.ofReal (-(q xy.2).toReal * Real.log (q xy.2).toReal) +
          p xy.1 * q xy.2 ≤
        p xy.1 * q xy.2 * ENNReal.ofReal (-Real.log (p.addConv q (xy.1 + xy.2)).toReal) +
          p xy.1 * p.addConv q (xy.1 + xy.2) := fun xy ↦ by
    have hmul : q xy.2 * p xy.1 ≤ p.addConv q (xy.1 + xy.2) := by
      rw [mul_comm]
      exact pmf_addConv_ge_mul p q xy.1 xy.2
    have h0 := pmf_shannon_conv_pointwise (q.coe_le_one xy.2) (p.coe_le_one xy.1)
      ((p.addConv q).coe_le_one _) hmul
    rwa [mul_comm (q xy.2) (p xy.1)] at h0
  have hsum := tsum_le_tsum hpt
  rw [tsum_add, tsum_add, tsum_addConv_mul_negLog, tsum_prod_addConv_right,
    tsum_prod_mul_pmf] at hsum
  have hlhs :
      ∑' xy : G × G, p xy.1 * ENNReal.ofReal (-(q xy.2).toReal * Real.log (q xy.2).toReal) =
        pmfShannonEntropy q := by
    rw [_root_.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ← pmfShannonEntropy_def, ENNReal.tsum_mul_right,
      p.tsum_coe, one_mul]
  rw [hlhs] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum

/-- Unconditional monotonicity of discrete Shannon entropy under left difference convolution:
`H(p) ≤ H(p.subConv q)` for arbitrary `p, q : PMF G` on any additive group `G`. -/
theorem pmfShannonEntropy_le_subConv_left {G : Type*} [AddGroup G] (p q : PMF G) :
    pmfShannonEntropy p ≤ pmfShannonEntropy (p.subConv q) := by
  rw [PMF.subConv_eq_addConv_neg]
  exact pmfShannonEntropy_le_addConv_left p (q.map Neg.neg)

/-- Unconditional monotonicity of discrete Shannon entropy under right difference convolution:
`H(q) ≤ H(p.subConv q)` for arbitrary `p, q : PMF G` on any additive group `G`. -/
theorem pmfShannonEntropy_le_subConv_right {G : Type*} [AddGroup G] (p q : PMF G) :
    pmfShannonEntropy q ≤ pmfShannonEntropy (p.subConv q) := by
  rw [PMF.subConv_eq_addConv_neg]
  have hneg : pmfShannonEntropy q = pmfShannonEntropy (q.map Neg.neg) := by
    rw [← pmfRenyiEntropy_one, ← pmfRenyiEntropy_one]
    exact (pmfRenyiEntropy_map_equiv (Equiv.neg G) 1 q).symm
  rw [hneg]
  exact pmfShannonEntropy_le_addConv_right p (q.map Neg.neg)

/-- Real-valued left additive convolution monotonicity of discrete Shannon entropy when the
convolved distribution has finite Shannon entropy. -/
theorem pmfEntropy_le_addConv_left {G : Type*} [AddGroup G] {p q : PMF G}
    (h : pmfShannonEntropy (p.addConv q) ≠ ∞) :
    pmfEntropy p ≤ pmfEntropy (p.addConv q) :=
  ENNReal.toReal_mono h (pmfShannonEntropy_le_addConv_left p q)

/-- Real-valued right additive convolution monotonicity of discrete Shannon entropy when the
convolved distribution has finite Shannon entropy. -/
theorem pmfEntropy_le_addConv_right {G : Type*} [AddGroup G] {p q : PMF G}
    (h : pmfShannonEntropy (p.addConv q) ≠ ∞) :
    pmfEntropy q ≤ pmfEntropy (p.addConv q) :=
  ENNReal.toReal_mono h (pmfShannonEntropy_le_addConv_right p q)

/-- Real-valued left difference convolution monotonicity of discrete Shannon entropy when the
convolved distribution has finite Shannon entropy. -/
theorem pmfEntropy_le_subConv_left {G : Type*} [AddGroup G] {p q : PMF G}
    (h : pmfShannonEntropy (p.subConv q) ≠ ∞) :
    pmfEntropy p ≤ pmfEntropy (p.subConv q) :=
  ENNReal.toReal_mono h (pmfShannonEntropy_le_subConv_left p q)

/-- Real-valued right difference convolution monotonicity of discrete Shannon entropy when the
convolved distribution has finite Shannon entropy. -/
theorem pmfEntropy_le_subConv_right {G : Type*} [AddGroup G] {p q : PMF G}
    (h : pmfShannonEntropy (p.subConv q) ≠ ∞) :
    pmfEntropy q ≤ pmfEntropy (p.subConv q) :=
  ENNReal.toReal_mono h (pmfShannonEntropy_le_subConv_right p q)

end DiscreteGroupConvolution

section UniformSmoothing

private lemma sub_intCast_mem_Ioc_zero_one_iff (x : ℝ) (k : ℤ) :
    x - (k : ℝ) ∈ Set.Ioc 0 1 ↔ k = ⌈x⌉ - 1 := by
  simp only [Set.mem_Ioc, sub_pos, tsub_le_iff_right]
  constructor
  · rintro ⟨hk1, hk2⟩
    have hlt : k < ⌈x⌉ := Int.lt_ceil.mpr hk1
    have hle : ⌈x⌉ ≤ k + 1 := Int.ceil_le.mpr (by push_cast; linarith)
    omega
  · rintro rfl
    refine ⟨?_, ?_⟩
    · exact Int.lt_ceil.mp (by omega)
    · have hceil : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
      push_cast
      linarith

private lemma lintegral_pmf_toMeasure_int (p : PMF ℤ) (g : ℤ → ℝ≥0∞) :
    ∫⁻ k : ℤ, g k ∂p.toMeasure = ∑' k : ℤ, g k * p k := by
  have huniv : (Set.univ : Set ℤ) = ⋃ k : ℤ, ({k} : Set ℤ) := by ext k; simp
  have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint ({k₁} : Set ℤ) {k₂}) := by
    intro k₁ k₂ hne
    simp [hne]
  calc ∫⁻ k : ℤ, g k ∂p.toMeasure
      = ∫⁻ k in (⋃ m : ℤ, ({m} : Set ℤ)), g k ∂p.toMeasure := by rw [← huniv, setLIntegral_univ]
    _ = ∑' m : ℤ, ∫⁻ k in ({m} : Set ℤ), g k ∂p.toMeasure :=
        lintegral_iUnion (fun m ↦ measurableSet_singleton m) hdisj g
    _ = ∑' m : ℤ, g m * p m := by
        refine tsum_congr fun m ↦ ?_
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
          p.toMeasure_apply_singleton m (measurableSet_singleton m), smul_eq_mul, mul_comm]

private lemma conv_map_intCast_uniformMeasure_zero_one_eq_withDensity (p : PMF ℤ) :
    (p.toMeasure.map (Int.cast : ℤ → ℝ)) ∗ TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun x : ℝ ↦ ((p (⌈x⌉ - 1)).toNNReal : ℝ≥0∞) := by
  let μp : Measure ℝ := p.toMeasure.map (Int.cast : ℤ → ℝ)
  have hμp : IsProbabilityMeasure μp := ⟨by
    have hmeas_int : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
    rw [Measure.map_apply hmeas_int MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let f : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ioc
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.withDensity f := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
      simp [f, hx]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
      simp [f, hx]
  rw [Measure.conv_comm μp (TauCeti.Probability.uniformMeasure 0 1), hunif,
    conv_withDensity_measure_eq hf_meas.aemeasurable μp]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hmeas_int : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  have hmeas_y : Measurable fun y : ℝ ↦ f (z - y) :=
    hf_meas.comp (measurable_const.sub measurable_id)
  rw [lintegral_map hmeas_y hmeas_int, lintegral_pmf_toMeasure_int p]
  have htsum : ∑' k : ℤ, f (z - (k : ℝ)) * p k = p (⌈z⌉ - 1) := by
    rw [tsum_eq_single (⌈z⌉ - 1)]
    · have hmem : z - ((⌈z⌉ - 1 : ℤ) : ℝ) ∈ Set.Ioc 0 1 :=
        (sub_intCast_mem_Ioc_zero_one_iff z (⌈z⌉ - 1)).mpr rfl
      dsimp only [f]
      rw [Set.indicator_of_mem hmem, one_mul]
    · intro k hk
      have hnmem : z - (k : ℝ) ∉ Set.Ioc 0 1 :=
        mt (sub_intCast_mem_Ioc_zero_one_iff z k).mp hk
      simp [f, hnmem]
  rw [htsum, ENNReal.coe_toNNReal (p.apply_ne_top _)]

/-- **Continuous uniform `(0, 1]` smoothing of an integer-valued `PMF` preserves entropy**:
the Lebesgue differential entropy of `(p.toMeasure.map Int.cast) ∗ uniformMeasure 0 1` equals
`(pmfShannonEntropy p : EReal)`. -/
theorem diffEntropy_add_uniformMeasure_zero_one_eq_pmfShannonEntropy (p : PMF ℤ) :
    diffEntropy ((p.toMeasure.map (Int.cast : ℤ → ℝ)) ∗
        TauCeti.Probability.uniformMeasure 0 1) =
      (pmfShannonEntropy p : EReal) := by
  let g : ℝ → ℝ≥0 := fun x ↦ (p (⌈x⌉ - 1)).toNNReal
  have hg_meas : Measurable g :=
    (measurable_of_countable (fun k : ℤ ↦ (p k).toNNReal)).comp (Int.measurable_ceil.sub_const 1)
  rw [diffEntropy_def, relDiffEntropy_def,
    conv_map_intCast_uniformMeasure_zero_one_eq_withDensity p,
    TauCeti.boltzmannEntropy_withDensity (f := g) hg_meas.aemeasurable]
  let V : ℝ → ℝ := fun x ↦ (g x : ℝ) * Real.log (g x)
  have hV_nonpos : ∀ x : ℝ, V x ≤ 0 := fun x ↦ by
    have hg_le1 : (g x : ℝ) ≤ 1 := by
      dsimp only [g]
      rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one _)
    exact mul_nonpos_of_nonneg_of_nonpos (g x).coe_nonneg
      (Real.log_nonpos (g x).coe_nonneg hg_le1)
  have hpos_zero : ∫⁻ x : ℝ, ENNReal.ofReal (V x) ∂volume = 0 :=
    (lintegral_congr fun x ↦ ENNReal.ofReal_eq_zero.mpr (hV_nonpos x)).trans lintegral_zero
  rw [TauCeti.potentialEnergy_of_lintegral_ne_top (by rw [hpos_zero]; exact ENNReal.zero_ne_top),
    hpos_zero, EReal.coe_ennreal_zero, zero_sub, neg_neg]
  have huniv : (Set.univ : Set ℝ) = ⋃ k : ℤ, Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioc, true_iff]
    refine ⟨⌈x⌉ - 1, ?_, ?_⟩
    · exact Int.lt_ceil.mp (by omega)
    · have hceil : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
      push_cast
      linarith
  have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦
      Disjoint (Set.Ioc (k₁ : ℝ) ((k₁ : ℝ) + 1)) (Set.Ioc (k₂ : ℝ) ((k₂ : ℝ) + 1))) := by
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
        linarith [hx1.2, hx2.1]
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₂ + 1 ≤ k₁)
        linarith [hx1.1, hx2.2]
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (-V x) ∂volume = pmfShannonEntropy p := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal (-V x) ∂volume
        = ∫⁻ x in (⋃ k : ℤ, Set.Ioc (k : ℝ) ((k : ℝ) + 1)), ENNReal.ofReal (-V x) ∂volume := by
          rw [← huniv, setLIntegral_univ]
      _ = ∑' k : ℤ, ∫⁻ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal (-V x) ∂volume :=
          lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj _
      _ = ∑' k : ℤ, ENNReal.ofReal (-(p k).toReal * Real.log (p k).toReal) := by
          refine tsum_congr fun k ↦ ?_
          have hcongr : ∀ x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1),
              ENNReal.ofReal (-V x) = ENNReal.ofReal (-(p k).toReal * Real.log (p k).toReal) := by
            intro x hx
            have hceil_eq : ⌈x⌉ - 1 = k := by
              have hk1 : (k : ℝ) < x := hx.1
              have hk2 : x ≤ (k : ℝ) + 1 := hx.2
              have hlt : k < ⌈x⌉ := Int.lt_ceil.mpr hk1
              have hle : ⌈x⌉ ≤ k + 1 := Int.ceil_le.mpr (by push_cast; exact hk2)
              omega
            dsimp only [V, g]
            rw [hceil_eq, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top k), neg_mul]
          rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
            Real.volume_Ioc, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, ENNReal.ofReal_one, mul_one]
      _ = pmfShannonEntropy p := (pmfShannonEntropy_def p).symm
  rw [hlint]

/-- Real-valued equality between `diffEntropy` after uniform `(0, 1]` smoothing and `pmfEntropy`
for any `ℤ`-valued `PMF` with finite Shannon entropy. -/
theorem diffEntropy_conv_uniformMeasure_zero_one_eq_pmfEntropy {p : PMF ℤ}
    (hp : pmfShannonEntropy p ≠ ∞) :
    (diffEntropy ((p.toMeasure.map (Int.cast : ℤ → ℝ)) ∗
        TauCeti.Probability.uniformMeasure 0 1)).toReal =
      pmfEntropy p := by
  rw [diffEntropy_add_uniformMeasure_zero_one_eq_pmfShannonEntropy p,
    ← ENNReal.ofReal_toReal hp, ← pmfEntropy_def, EReal.coe_ennreal_ofReal,
    max_eq_left (pmfEntropy_nonneg p), EReal.toReal_coe]

end UniformSmoothing

section LeaveOneOutFisher

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hvar := variance_eq_sub hf
  have hnn : 0 ≤ Var[f; μ] := variance_nonneg f μ
  simp only [Pi.pow_apply] at hvar
  linarith

private lemma efron_stein_algebraic_step {k : ℕ} {S U V A W : ℝ}
    (hV0 : 0 ≤ V) (hS2 : S ^ 2 ≤ (k : ℝ) * V) (hU2 : U ^ 2 = A) :
    (S + U) ^ 2 + ((k : ℝ) + 1) * W ≤ ((k : ℝ) + 1) * (A + V + W) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_mul] at hS2
    have hS0' : S = 0 := by nlinarith [sq_nonneg S]
    simp only [hS0', zero_add, hU2, Nat.cast_zero, one_mul]
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hid : (k : ℝ) * (S + U) ^ 2 ≤ ((k : ℝ) + 1) * S ^ 2 + (k : ℝ) * ((k : ℝ) + 1) * U ^ 2 :=
      by nlinarith [sq_nonneg (S - (k : ℝ) * U)]
    have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) + 1) * S ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) * V) :=
      mul_le_mul_of_nonneg_left hS2 hk1
    have hmul : (k : ℝ) * (S + U) ^ 2 ≤ (k : ℝ) * (((k : ℝ) + 1) * (A + V)) := by
      rw [← hU2]
      linarith
    have hSU : (S + U) ^ 2 ≤ ((k : ℝ) + 1) * (A + V) := le_of_mul_le_mul_left hmul hk_pos
    linarith

private lemma mp_snoc_pi {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : α × (Fin (k + 1) → α) ↦ Fin.snoc p.2 p.1)
      (μ.prod (Measure.pi fun _ : Fin (k + 1) ↦ μ))
      (Measure.pi fun _ : Fin (k + 2) ↦ μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ α) (Fin.last (k + 1))
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ μ) (Fin.last (k + 1))
  have he_symm : (e.symm : α × (Fin (k + 1) → α) → Fin (k + 2) → α) =
      fun p ↦ Fin.snoc p.2 p.1 := by
    ext p i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact he_symm ▸ h1.symm

private lemma memLp_snoc_of_memLp_pi {k : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : (Fin (k + 2) → α) → ℝ}
    (hg : MemLp g 2 (Measure.pi fun _ : Fin (k + 2) ↦ μ)) :
    MemLp (fun p : α × (Fin (k + 1) → α) ↦ g (Fin.snoc p.2 p.1)) 2
      (μ.prod (Measure.pi fun _ : Fin (k + 1) ↦ μ)) :=
  hg.comp_measurePreserving (mp_snoc_pi μ)

private lemma integral_snoc_eq_integral_pi {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : (Fin (k + 2) → α) → ℝ}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin (k + 2) ↦ μ)) :
    ∫ p : α × (Fin (k + 1) → α), g (Fin.snoc p.2 p.1)
        ∂(μ.prod (Measure.pi fun _ : Fin (k + 1) ↦ μ)) =
      ∫ y : Fin (k + 2) → α, g y ∂(Measure.pi fun _ : Fin (k + 2) ↦ μ) := by
  have hmp := mp_snoc_pi (k := k) μ
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg)]

private lemma update_last_snoc {k : ℕ} {α : Type*} (y' : Fin (k + 1) → α) (x₀ z : α) :
    Function.update (Fin.snoc y' x₀ : Fin (k + 2) → α) (Fin.last (k + 1)) z =
      (Fin.snoc y' z : Fin (k + 2) → α) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.castSucc_ne_last j]

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra hemp
  have huniv : (Set.univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
  have h0 : μ Set.univ = 0 := by rw [huniv, measure_empty]
  exact one_ne_zero (measure_univ.symm.trans h0)

private lemma leaveOneOut_base {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u : Fin 1 → (Fin 1 → α) → ℝ)
    (hmean : ∀ j, ∫ y, u j y ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 0)
    (hindep : ∀ j y x, u j (Function.update y j x) = u j y) :
    ∫ y, (∑ j : Fin 1, u j y) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ μ) ≤
      ((1 : ℕ) - 1 : ℝ) * ∑ j : Fin 1, ∫ y, (u j y) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ μ) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let y₀ : Fin 1 → α := fun _ ↦ x₀
  have hconst : ∀ y : Fin 1 → α, u 0 y = u 0 y₀ := fun y ↦ by
    have hupd : Function.update y 0 x₀ = y₀ := by ext i; fin_cases i; simp [y₀]
    rw [← hindep 0 y x₀, hupd]
  have hu0 : u 0 y₀ = 0 := by
    have hm := hmean 0
    simp_rw [hconst] at hm
    simpa [integral_const, probReal_univ] using hm
  have hzero : ∀ y : Fin 1 → α, u 0 y = 0 := fun y ↦ (hconst y).trans hu0
  simp [hzero]

private lemma leaveOneOut_succ_step {k : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ]
    (ih : ∀ u : Fin (k + 1) → (Fin (k + 1) → α) → ℝ,
      (∀ j, MemLp (u j) 2 (Measure.pi fun _ : Fin (k + 1) ↦ μ)) →
      (∀ j, ∫ y, u j y ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) = 0) →
      (∀ j y x, u j (Function.update y j x) = u j y) →
      ∫ y, (∑ j : Fin (k + 1), u j y) ^ 2 ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) ≤
        ((k + 1 : ℕ) - 1 : ℝ) *
          ∑ j : Fin (k + 1), ∫ y, (u j y) ^ 2 ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ))
    (u : Fin (k + 2) → (Fin (k + 2) → α) → ℝ)
    (hmem : ∀ j, MemLp (u j) 2 (Measure.pi fun _ : Fin (k + 2) ↦ μ))
    (hmean : ∀ j, ∫ y, u j y ∂(Measure.pi fun _ : Fin (k + 2) ↦ μ) = 0)
    (hindep : ∀ j y x, u j (Function.update y j x) = u j y) :
    ∫ y, (∑ j : Fin (k + 2), u j y) ^ 2 ∂(Measure.pi fun _ : Fin (k + 2) ↦ μ) ≤
      ((k + 2 : ℕ) - 1 : ℝ) *
        ∑ j : Fin (k + 2), ∫ y, (u j y) ^ 2 ∂(Measure.pi fun _ : Fin (k + 2) ↦ μ) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let P1 : Measure (Fin (k + 1) → α) := Measure.pi fun _ : Fin (k + 1) ↦ μ
  let P2 : Measure (Fin (k + 2) → α) := Measure.pi fun _ : Fin (k + 2) ↦ μ
  let Pprod : Measure (α × (Fin (k + 1) → α)) := μ.prod P1
  let uLast : (Fin (k + 1) → α) → ℝ := fun y' ↦ u (Fin.last (k + 1)) (Fin.snoc y' x₀)
  let f : Fin (k + 1) → α × (Fin (k + 1) → α) → ℝ := fun j p ↦ u j.castSucc (Fin.snoc p.2 p.1)
  let v : Fin (k + 1) → (Fin (k + 1) → α) → ℝ := fun j y' ↦ ∫ z, f j (z, y') ∂μ
  let w : Fin (k + 1) → α × (Fin (k + 1) → α) → ℝ := fun j p ↦ f j p - v j p.2
  have huLast_snoc : ∀ p : α × (Fin (k + 1) → α),
      u (Fin.last (k + 1)) (Fin.snoc p.2 p.1) = uLast p.2 := fun p ↦ by
    dsimp only [uLast]
    rw [← update_last_snoc p.2 x₀ p.1, hindep (Fin.last (k + 1)) (Fin.snoc p.2 x₀) p.1]
  have huLast_mem_prod : MemLp (fun p : α × (Fin (k + 1) → α) ↦ uLast p.2) 2 Pprod := by
    have h1 := memLp_snoc_of_memLp_pi (hmem (Fin.last (k + 1)))
    exact MemLp.ae_eq (ae_of_all _ huLast_snoc) h1
  have huLast_mem : MemLp uLast 2 P1 := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact huLast_mem_prod.aestronglyMeasurable.of_comp_snd (IsProbabilityMeasure.ne_zero μ)
    · exact huLast_mem_prod.integrable_sq.of_comp_snd (IsProbabilityMeasure.ne_zero μ)
  have hf_mem (j : Fin (k + 1)) : MemLp (f j) 2 Pprod := memLp_snoc_of_memLp_pi (hmem j.castSucc)
  have hf_int (j : Fin (k + 1)) : Integrable (f j) Pprod := (hf_mem j).integrable one_le_two
  have hv_mem (j : Fin (k + 1)) : MemLp (v j) 2 P1 := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (hf_mem j).aestronglyMeasurable.prod_swap.integral_prod_right'
    · refine ((hf_mem j).integrable_sq.integral_prod_right).mono'
        ((hf_mem j).aestronglyMeasurable.prod_swap.integral_prod_right'.pow 2) ?_
      filter_upwards [(hf_int j).prod_left_ae, (hf_mem j).integrable_sq.prod_left_ae,
        (hf_mem j).aestronglyMeasurable.prodMk_right] with y' _ h2 hae
      have hmem_z : MemLp (fun z ↦ f j (z, y')) 2 μ :=
        (memLp_two_iff_integrable_sq hae).mpr h2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_integral_le_integral_sq_prob hmem_z
  have hv_mean (j : Fin (k + 1)) : ∫ y', v j y' ∂P1 = 0 := by
    dsimp only [v]
    rw [← integral_prod_symm (f j) (hf_int j),
      integral_snoc_eq_integral_pi μ (hmem j.castSucc).aestronglyMeasurable, hmean j.castSucc]
  have hv_indep (j : Fin (k + 1)) (y' : Fin (k + 1) → α) (x : α) :
      v j (Function.update y' j x) = v j y' := by
    dsimp only [v, f]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hupd : (Fin.snoc (α := fun _ : Fin (k + 2) ↦ α) (Function.update y' j x) z) =
        Function.update (Fin.snoc (α := fun _ : Fin (k + 2) ↦ α) y' z) j.castSucc x := by
      ext i
      cases i using Fin.lastCases with
      | last => simp [(Fin.castSucc_ne_last j).symm]
      | cast l =>
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj, Fin.castSucc_inj]
    dsimp only
    rw [hupd, hindep j.castSucc (Fin.snoc y' z) x]
  have hw_mem (j : Fin (k + 1)) : MemLp (w j) 2 Pprod :=
    (hf_mem j).sub ((hv_mem j).comp_measurePreserving measurePreserving_snd)
  have hw_orth (h : (Fin (k + 1) → α) → ℝ) (hh : MemLp h 2 P1) (j : Fin (k + 1)) :
      ∫ p : α × (Fin (k + 1) → α), h p.2 * w j p ∂Pprod = 0 := by
    have hprod_int : Integrable (fun p : α × (Fin (k + 1) → α) ↦ h p.2 * w j p) Pprod :=
      (hh.comp_measurePreserving measurePreserving_snd).integrable_mul (hw_mem j)
    rw [integral_prod_symm _ hprod_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hf_int j).prod_left_ae] with y' hy'
    dsimp only [w]
    simp_rw [mul_sub]
    rw [integral_sub (hy'.const_mul _) ((integrable_const (v j y')).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change h y' * v j y' - h y' * v j y' = 0
    ring
  have hu_last_sq : ∫ y', uLast y' ^ 2 ∂P1 = ∫ y, u (Fin.last (k + 1)) y ^ 2 ∂P2 := by
    have h1 : ∫ p : α × (Fin (k + 1) → α), uLast p.2 ^ 2 ∂Pprod = ∫ y', uLast y' ^ 2 ∂P1 := by
      rw [integral_fun_snd (fun y' ↦ uLast y' ^ 2)]
      simp [probReal_univ]
    rw [← h1, ← integral_snoc_eq_integral_pi μ
      ((hmem (Fin.last (k + 1))).integrable_sq.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [huLast_snoc p]
  have hu_cast_sq (j : Fin (k + 1)) :
      ∫ y, u j.castSucc y ^ 2 ∂P2 = ∫ y', v j y' ^ 2 ∂P1 + ∫ p, w j p ^ 2 ∂Pprod := by
    rw [← integral_snoc_eq_integral_pi μ ((hmem j.castSucc).integrable_sq.aestronglyMeasurable)]
    have hcongr : ∫ p : α × (Fin (k + 1) → α), u j.castSucc (Fin.snoc p.2 p.1) ^ 2 ∂Pprod =
        ∫ p : α × (Fin (k + 1) → α), (v j p.2 ^ 2 + 2 * (v j p.2 * w j p) + w j p ^ 2) ∂Pprod :=
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [w, f]; ring)
    have h1 : Integrable (fun p : α × (Fin (k + 1) → α) ↦ v j p.2 ^ 2) Pprod :=
      ((hv_mem j).comp_measurePreserving measurePreserving_snd).integrable_sq
    have h2 : Integrable (fun p : α × (Fin (k + 1) → α) ↦ 2 * (v j p.2 * w j p)) Pprod :=
      (((hv_mem j).comp_measurePreserving measurePreserving_snd).integrable_mul
        (hw_mem j)).const_mul 2
    have h12 : Integrable (fun p : α × (Fin (k + 1) → α) ↦
        v j p.2 ^ 2 + 2 * (v j p.2 * w j p)) Pprod := h1.add h2
    have h3 : Integrable (fun p : α × (Fin (k + 1) → α) ↦ w j p ^ 2) Pprod :=
      (hw_mem j).integrable_sq
    rw [hcongr, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      hw_orth (v j) (hv_mem j) j, mul_zero, add_zero, integral_fun_snd (fun y' ↦ v j y' ^ 2)]
    simp [probReal_univ]
  have hsum_mem : MemLp (fun y : Fin (k + 2) → α ↦ ∑ j : Fin (k + 2), u j y) 2 P2 :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmem j
  have hv_sum_mem : MemLp (fun y' : Fin (k + 1) → α ↦ ∑ j : Fin (k + 1), v j y') 2 P1 :=
    memLp_finsetSum Finset.univ fun j _ ↦ hv_mem j
  have hw_sum_mem : MemLp (fun p : α × (Fin (k + 1) → α) ↦ ∑ j : Fin (k + 1), w j p) 2 Pprod :=
    memLp_finsetSum Finset.univ fun j _ ↦ hw_mem j
  let g0 : (Fin (k + 1) → α) → ℝ := fun y' ↦ uLast y' + ∑ j : Fin (k + 1), v j y'
  have hg0_mem : MemLp g0 2 P1 := huLast_mem.add hv_sum_mem
  have hsum_split :
      ∫ y, (∑ j : Fin (k + 2), u j y) ^ 2 ∂P2 =
        ∫ y', g0 y' ^ 2 ∂P1 + ∫ p, (∑ j : Fin (k + 1), w j p) ^ 2 ∂Pprod := by
    rw [← integral_snoc_eq_integral_pi μ (hsum_mem.integrable_sq.aestronglyMeasurable)]
    have hpt : ∀ p : α × (Fin (k + 1) → α),
        (∑ j : Fin (k + 2), u j (Fin.snoc p.2 p.1)) ^ 2 =
          g0 p.2 ^ 2 + 2 * (g0 p.2 * ∑ j : Fin (k + 1), w j p) +
            (∑ j : Fin (k + 1), w j p) ^ 2 := fun p ↦ by
      have hdecomp : ∑ j : Fin (k + 2), u j (Fin.snoc p.2 p.1) =
          g0 p.2 + ∑ j : Fin (k + 1), w j p := by
        rw [Fin.sum_univ_castSucc, huLast_snoc p]
        dsimp only [g0, w, f]
        simp only [Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      ring
    have h1 : Integrable (fun p : α × (Fin (k + 1) → α) ↦ g0 p.2 ^ 2) Pprod :=
      (hg0_mem.comp_measurePreserving measurePreserving_snd).integrable_sq
    have h2 : Integrable (fun p : α × (Fin (k + 1) → α) ↦
        2 * (g0 p.2 * ∑ j : Fin (k + 1), w j p)) Pprod :=
      (((hg0_mem.comp_measurePreserving measurePreserving_snd).integrable_mul
        hw_sum_mem)).const_mul 2
    have h12 : Integrable (fun p : α × (Fin (k + 1) → α) ↦
        g0 p.2 ^ 2 + 2 * (g0 p.2 * ∑ j : Fin (k + 1), w j p)) Pprod := h1.add h2
    have h3 : Integrable (fun p : α × (Fin (k + 1) → α) ↦ (∑ j : Fin (k + 1), w j p) ^ 2)
        Pprod := hw_sum_mem.integrable_sq
    have hcross : ∫ p : α × (Fin (k + 1) → α), g0 p.2 * ∑ j : Fin (k + 1), w j p ∂Pprod = 0 := by
      simp_rw [Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum Finset.univ (f := fun j p ↦ g0 p.2 * w j p)
        fun j _ ↦ (hg0_mem.comp_measurePreserving measurePreserving_snd).integrable_mul
          (hw_mem j)]
      exact Finset.sum_eq_zero fun j _ ↦ hw_orth g0 hg0_mem j
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, hcross, mul_zero, add_zero, integral_fun_snd (fun y' ↦ g0 y' ^ 2)]
    simp [probReal_univ]
  set S : ℝ := ‖hv_sum_mem.toLp (fun y' ↦ ∑ j : Fin (k + 1), v j y')‖
  set U : ℝ := ‖huLast_mem.toLp uLast‖
  have hS2_eq : S ^ 2 = ∫ y', (∑ j : Fin (k + 1), v j y') ^ 2 ∂P1 := by
    rw [MemLp.norm_toLp_sq]
    simp [Real.norm_eq_abs]
  have hU2_eq : U ^ 2 = ∫ y', uLast y' ^ 2 ∂P1 := by
    rw [MemLp.norm_toLp_sq]
    simp [Real.norm_eq_abs]
  have hg0_le : ∫ y', g0 y' ^ 2 ∂P1 ≤ (S + U) ^ 2 := by
    have hnorm : ‖hg0_mem.toLp g0‖ ≤ U + S := by
      have heq_lp : hg0_mem.toLp g0 =
          huLast_mem.toLp uLast + hv_sum_mem.toLp (fun y' ↦ ∑ j : Fin (k + 1), v j y') := by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [hg0_mem.coeFn_toLp, huLast_mem.coeFn_toLp, hv_sum_mem.coeFn_toLp,
          Lp.coeFn_add (huLast_mem.toLp uLast)
            (hv_sum_mem.toLp (fun y' ↦ ∑ j : Fin (k + 1), v j y'))] with y' h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
      rw [heq_lp]
      exact norm_add_le _ _
    have hsq : ‖hg0_mem.toLp g0‖ ^ 2 ≤ (S + U) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [show (U + S) ^ 2 = (S + U) ^ 2 by ring]
    rw [MemLp.norm_toLp_sq] at hsq
    simpa [Real.norm_eq_abs] using hsq
  have hw_cs : ∫ p, (∑ j : Fin (k + 1), w j p) ^ 2 ∂Pprod ≤
      ((k : ℝ) + 1) * ∑ j : Fin (k + 1), ∫ p, w j p ^ 2 ∂Pprod := by
    have hpt : ∀ p, (∑ j : Fin (k + 1), w j p) ^ 2 ≤
        ((k : ℝ) + 1) * ∑ j : Fin (k + 1), w j p ^ 2 := fun p ↦ by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k + 1))))
        (f := fun j ↦ w j p)
      simpa using h
    have hint_rhs : Integrable (fun p ↦ ((k : ℝ) + 1) * ∑ j : Fin (k + 1), w j p ^ 2) Pprod :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        (hw_mem j).integrable_sq).const_mul _
    calc ∫ p, (∑ j : Fin (k + 1), w j p) ^ 2 ∂Pprod
        ≤ ∫ p, ((k : ℝ) + 1) * ∑ j : Fin (k + 1), w j p ^ 2 ∂Pprod :=
          integral_mono hw_sum_mem.integrable_sq hint_rhs hpt
      _ = ((k : ℝ) + 1) * ∑ j : Fin (k + 1), ∫ p, w j p ^ 2 ∂Pprod := by
          rw [integral_const_mul,
            MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hw_mem j).integrable_sq]
  have hih := ih v hv_mem hv_mean hv_indep
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hih
  set V : ℝ := ∑ j : Fin (k + 1), ∫ y', v j y' ^ 2 ∂P1
  set W : ℝ := ∑ j : Fin (k + 1), ∫ p, w j p ^ 2 ∂Pprod
  set A : ℝ := ∫ y', uLast y' ^ 2 ∂P1
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have halg := efron_stein_algebraic_step (W := W) hV0 (hS2_eq ▸ hih) hU2_eq
  have hsum_rhs : ∑ j : Fin (k + 2), ∫ y, u j y ^ 2 ∂P2 = A + V + W := by
    rw [Fin.sum_univ_castSucc, ← hu_last_sq]
    simp_rw [hu_cast_sq, Finset.sum_add_distrib]
    dsimp only [A, V, W]
    ring
  rw [hsum_split, hsum_rhs]
  have hcast : ((k + 2 : ℕ) - 1 : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- **Efron–Stein / leave-one-out `L²` inequality** on a finite product probability space: if
`u₀, …, u_{m-1} ∈ L²(μ^⊗m)` have mean zero and `uⱼ` is independent of the `j`-th coordinate,
then `∫ (∑ j, uⱼ)² d(μ^⊗m) ≤ (m - 1) ∑ j, ∫ uⱼ² d(μ^⊗m)`. -/
theorem integral_sum_sq_le_leaveOneOut {m : ℕ} (hm : 1 ≤ m) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : Fin m → (Fin m → α) → ℝ)
    (hmem : ∀ j, MemLp (u j) 2 (Measure.pi fun _ : Fin m ↦ μ))
    (hmean : ∀ j, ∫ y, u j y ∂(Measure.pi fun _ : Fin m ↦ μ) = 0)
    (hindep : ∀ j y x, u j (Function.update y j x) = u j y) :
    ∫ y, (∑ j : Fin m, u j y) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      (m - 1 : ℝ) * ∑ j : Fin m, ∫ y, (u j y) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ μ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => exact leaveOneOut_base μ u hmean hindep
  | succ k ih => exact leaveOneOut_succ_step μ ih u hmem hmean hindep

private lemma piMeasureConv_const_succ {n : ℕ} (hn : 1 ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    piMeasureConv (fun _ : Fin (n + 1) ↦ P) =
      (piMeasureConv fun _ : Fin n ↦ P) ∗ P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [piMeasureConv_fin_succ_succ (fun _ : Fin (k + 2) ↦ P)]
  rfl

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.aemeasurable (hf.map_eq.symm ▸ hg)]

/-- **Leave-one-out monotonicity of location Fisher information**: for any probability measure `P`
on `ℝ` and `n ≥ 1`, `(n + 1) J(P^{*(n+1)}) ≤ n J(P^{*n})` in `ℝ≥0∞`. -/
theorem mul_locationFisherInfo_piMeasureConv_succ_le {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    ((n + 1 : ℝ≥0∞)) * locationFisherInfo (piMeasureConv fun _ : Fin (n + 1) ↦ P) ≤
      (n : ℝ≥0∞) * locationFisherInfo (piMeasureConv fun _ : Fin n ↦ P) := by
  let Qn : Measure ℝ := piMeasureConv fun _ : Fin n ↦ P
  by_cases htop : locationFisherInfo Qn = ∞
  · have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Qn] at htop
    rw [htop, ENNReal.mul_top hn0]
    exact le_top
  rw [piMeasureConv_const_succ hn P]
  obtain ⟨ρn, hρn⟩ := locationFisherInfo_ne_top_iff.mp htop
  let ρn1 : Lp ℝ 2 (Qn ∗ P) := convLocationScore hρn P
  have hρn1 : HasLocationScore (Qn ∗ P) ρn1 := hρn.conv P
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  let μn1 : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ P
  let Sn : (Fin n → ℝ) → ℝ := fun y' ↦ ∑ k : Fin n, y' k
  let Sn1 : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ ∑ i : Fin (n + 1), y i
  have hSn_meas : Measurable Sn := Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hSn1_meas : Measurable Sn1 := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmp_Sn : MeasurePreserving Sn μn Qn := ⟨hSn_meas, rfl⟩
  have hmp_Sn1 : MeasurePreserving Sn1 μn1 (Qn ∗ P) :=
    ⟨hSn1_meas, (piMeasureConv_def (fun _ : Fin (n + 1) ↦ P)).symm.trans
      (piMeasureConv_const_succ hn P)⟩
  let Φ (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ × ℝ :=
    fun y ↦ (Sn (fun k ↦ y (j.succAbove k)), y j)
  have hmp_Φ (j : Fin (n + 1)) : MeasurePreserving (Φ j) μn1 (Qn.prod P) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) j
    have h2 := Measure.measurePreserving_swap (μ := P) (ν := μn)
    have h3 : MeasurePreserving (Prod.map Sn id) (μn.prod P) (Qn.prod P) :=
      hmp_Sn.prod (MeasurePreserving.id P)
    have hcomp : Prod.map Sn id ∘ Prod.swap ∘ e = Φ j := by
      ext y <;> simp [Φ, e, Sn, Fin.removeNth_apply]
    exact hcomp ▸ h3.comp (h2.comp h1)
  have hmp_leave (j : Fin (n + 1)) :
      MeasurePreserving (fun y : Fin (n + 1) → ℝ ↦ Sn (fun k ↦ y (j.succAbove k))) μn1 Qn :=
    measurePreserving_fst.comp (hmp_Φ j)
  let u : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun j y ↦ ρn (Sn (fun k ↦ y (j.succAbove k)))
  have hmem_u (j : Fin (n + 1)) : MemLp (u j) 2 μn1 :=
    (Lp.memLp ρn).comp_measurePreserving (hmp_leave j)
  have hmean_u (j : Fin (n + 1)) : ∫ y, u j y ∂μn1 = 0 := by
    rw [integral_comp_mp (hmp_leave j) (Lp.aestronglyMeasurable ρn), hρn.integral_eq_zero]
  have hindep_u (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (x : ℝ) :
      u j (Function.update y j x) = u j y := by
    dsimp only [u, Sn]
    congr 2
    ext k
    exact Function.update_of_ne (Fin.succAbove_ne j k) x y
  have hJn1_eq : (locationFisherInfo (Qn ∗ P)).toReal = ∫ y, ρn1 (Sn1 y) ^ 2 ∂μn1 := by
    rw [hρn1.toReal_locationFisherInfo_eq_integral_sq,
      ← integral_comp_mp hmp_Sn1 ((Lp.memLp ρn1).integrable_sq.aestronglyMeasurable)]
  have hJn_eq (j : Fin (n + 1)) : ∫ y, u j y ^ 2 ∂μn1 = (locationFisherInfo Qn).toReal := by
    rw [integral_comp_mp (hmp_leave j) ((Lp.memLp ρn).integrable_sq.aestronglyMeasurable),
      ← hρn.toReal_locationFisherInfo_eq_integral_sq]
  have hid_j (j : Fin (n + 1)) :
      (locationFisherInfo (Qn ∗ P)).toReal = ∫ y, ρn1 (Sn1 y) * u j y ∂μn1 := by
    have hadj := hρn.integral_mul_conv_left (ν := P) hρn1 ρn1
    have hlhs : ∫ z, ρn1 z * ρn1 z ∂(Qn ∗ P) = (locationFisherInfo (Qn ∗ P)).toReal := by
      simp_rw [← sq]
      exact hρn1.toReal_locationFisherInfo_eq_integral_sq.symm
    have hrhs : ∫ p : ℝ × ℝ, ρn1 (p.1 + p.2) * ρn p.1 ∂(Qn.prod P) =
        ∫ y, ρn1 (Sn1 y) * u j y ∂μn1 := by
      have hae_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ρn1 (p.1 + p.2) * ρn p.1) (Qn.prod P) := by
        have h1 : MemLp (fun p : ℝ × ℝ ↦ ρn1 (p.1 + p.2)) 2 (Qn.prod P) :=
          (Lp.memLp ρn1).comp_measurePreserving ⟨measurable_add, rfl⟩
        have h2 : MemLp (fun p : ℝ × ℝ ↦ ρn p.1) 2 (Qn.prod P) :=
          (Lp.memLp ρn).comp_measurePreserving measurePreserving_fst
        exact (h1.integrable_mul h2).aestronglyMeasurable
      rw [← integral_comp_mp (hmp_Φ j) hae_meas]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hsum_y : (Φ j y).1 + (Φ j y).2 = Sn1 y := by
        dsimp only [Φ, Sn, Sn1]
        rw [Fin.sum_univ_succAbove y j, add_comm]
      dsimp only [Function.comp_apply, u]
      rw [hsum_y]
    rw [← hlhs, hadj, hrhs]
  have hsum_eq :
      ((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal =
        ∫ y, ρn1 (Sn1 y) * (∑ j : Fin (n + 1), u j y) ∂μn1 := by
    have h1 : ((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal =
        ∑ j : Fin (n + 1), (locationFisherInfo (Qn ∗ P)).toReal := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.sum_congr rfl fun j _ ↦ hid_j j]
    simp_rw [Finset.mul_sum]
    have hρ_mem : MemLp (fun y ↦ ρn1 (Sn1 y)) 2 μn1 :=
      (Lp.memLp ρn1).comp_measurePreserving hmp_Sn1
    exact (MeasureTheory.integral_finsetSum Finset.univ (f := fun j y ↦ ρn1 (Sn1 y) * u j y)
      fun j _ ↦ hρ_mem.integrable_mul (hmem_u j)).symm
  have hρ_mem : MemLp (fun y ↦ ρn1 (Sn1 y)) 2 μn1 :=
    (Lp.memLp ρn1).comp_measurePreserving hmp_Sn1
  have hu_sum_mem : MemLp (fun y ↦ ∑ j : Fin (n + 1), u j y) 2 μn1 :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmem_u j
  have hcs : (((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal) ^ 2 ≤
      (locationFisherInfo (Qn ∗ P)).toReal * ∫ y, (∑ j : Fin (n + 1), u j y) ^ 2 ∂μn1 := by
    have hinn : ∫ y, ρn1 (Sn1 y) * (∑ j : Fin (n + 1), u j y) ∂μn1 =
        inner ℝ (hρ_mem.toLp (fun y ↦ ρn1 (Sn1 y)))
          (hu_sum_mem.toLp (fun y ↦ ∑ j : Fin (n + 1), u j y)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hρ_mem.coeFn_toLp, hu_sum_mem.coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hle := abs_real_inner_le_norm (hρ_mem.toLp (fun y ↦ ρn1 (Sn1 y)))
      (hu_sum_mem.toLp (fun y ↦ ∑ j : Fin (n + 1), u j y))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, mul_pow, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq] at hsq
    simp_rw [Real.norm_eq_abs, sq_abs] at hsq
    rw [hsum_eq, hinn, hJn1_eq]
    exact hsq
  have hes := integral_sum_sq_le_leaveOneOut (Nat.succ_pos n) P u hmem_u hmean_u hindep_u
  change ∫ y, (∑ j : Fin (n + 1), u j y) ^ 2 ∂μn1 ≤
      ((n + 1 : ℕ) - 1 : ℝ) * ∑ j : Fin (n + 1), ∫ y, u j y ^ 2 ∂μn1 at hes
  simp_rw [hJn_eq] at hes
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hes
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hJn1_pos : 0 < (locationFisherInfo (Qn ∗ P)).toReal := hρn1.toReal_locationFisherInfo_pos
  have hprod_le : (((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal) ^ 2 ≤
      (locationFisherInfo (Qn ∗ P)).toReal *
        (((n + 1 : ℕ) - 1 : ℝ) * (((n + 1 : ℕ) : ℝ) * (locationFisherInfo Qn).toReal)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hes hJn1_pos.le)
  have hcast : ((n + 1 : ℕ) - 1 : ℝ) = (n : ℝ) := by push_cast; ring
  have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, hcast2] at hprod_le
  have hreal_le : ((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal ≤
      (n : ℝ) * (locationFisherInfo Qn).toReal := by
    have hpos_fac : 0 < ((n : ℝ) + 1) * (locationFisherInfo (Qn ∗ P)).toReal :=
      mul_pos hn1_pos hJn1_pos
    nlinarith
  have hof := ENNReal.ofReal_le_ofReal hreal_le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_toReal hρn1.locationFisherInfo_ne_top,
    ENNReal.ofReal_toReal htop] at hof
  simpa [ENNReal.ofReal_add, ENNReal.ofReal_natCast] using hof

/-- **Normalized-sum Fisher information monotonicity**: for any probability measure `P` on `ℝ` and
`n ≥ 1`, `J((X₁ + ⋯ + X_{n+1}) / √(n + 1)) ≤ J((X₁ + ⋯ + Xₙ) / √n)`. -/
theorem locationFisherInfo_piMeasureConv_div_sqrt_succ_le {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    locationFisherInfo ((piMeasureConv fun _ : Fin (n + 1) ↦ P).map (· / Real.sqrt (n + 1))) ≤
      locationFisherInfo ((piMeasureConv fun _ : Fin n ↦ P).map (· / Real.sqrt n)) := by
  have hscale (k : ℕ) (hk : 1 ≤ k) :
      locationFisherInfo ((piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k)) =
        (k : ℝ≥0∞) * locationFisherInfo (piMeasureConv fun _ : Fin k ↦ P) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hne : (Real.sqrt k)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hk_pos).ne'
    have hmap : (fun x : ℝ ↦ x / Real.sqrt k) = fun x : ℝ ↦ (Real.sqrt k)⁻¹ * x + 0 :=
      funext fun x ↦ by simp [div_eq_inv_mul]
    rw [hmap, locationFisherInfo_map_affine _ hne 0, inv_inv, Real.sq_sqrt hk_pos.le,
      ENNReal.ofReal_natCast]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) from (Nat.cast_add_one n).symm,
    hscale (n + 1) (by omega), hscale n hn, Nat.cast_add, Nat.cast_one]
  exact mul_locationFisherInfo_piMeasureConv_succ_le hn P

/-- Multi-step normalized-sum Fisher information monotonicity: for `1 ≤ m ≤ n`,
`J((X₁ + ⋯ + Xₙ) / √n) ≤ J((X₁ + ⋯ + Xₘ) / √m)`. -/
theorem locationFisherInfo_piMeasureConv_div_sqrt_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    locationFisherInfo ((piMeasureConv fun _ : Fin n ↦ P).map (· / Real.sqrt n)) ≤
      locationFisherInfo ((piMeasureConv fun _ : Fin m ↦ P).map (· / Real.sqrt m)) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    rw [Nat.cast_succ]
    exact (locationFisherInfo_piMeasureConv_div_sqrt_succ_le (hm.trans hmk) P).trans ih

end LeaveOneOutFisher

section ABBNEntropyMonotonicity

private lemma piMeasureConv_conv {k : ℕ} (hk : 1 ≤ k) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    piMeasureConv (fun _ : Fin k ↦ μ ∗ ν) =
      (piMeasureConv fun _ : Fin k ↦ μ) ∗ (piMeasureConv fun _ : Fin k ↦ ν) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp [piMeasureConv_unique]
  | succ m ih =>
    have h1 : piMeasureConv (fun _ : Fin (m + 2) ↦ μ ∗ ν) =
        piMeasureConv (fun _ : Fin (m + 1) ↦ μ ∗ ν) ∗ (μ ∗ ν) :=
      piMeasureConv_fin_succ_succ _
    have hμ : piMeasureConv (fun _ : Fin (m + 2) ↦ μ) =
        piMeasureConv (fun _ : Fin (m + 1) ↦ μ) ∗ μ :=
      piMeasureConv_fin_succ_succ _
    have hν : piMeasureConv (fun _ : Fin (m + 2) ↦ ν) =
        piMeasureConv (fun _ : Fin (m + 1) ↦ ν) ∗ ν :=
      piMeasureConv_fin_succ_succ _
    rw [h1, ih (by omega), hμ, hν, Measure.conv_assoc, Measure.conv_assoc]
    congr 1
    rw [← Measure.conv_assoc, Measure.conv_comm (piMeasureConv fun _ : Fin (m + 1) ↦ ν) μ,
      Measure.conv_assoc]

private lemma piMeasureConv_gaussianReal {k : ℕ} (hk : 1 ≤ k) (m : ℝ) (v : ℝ≥0) :
    piMeasureConv (fun _ : Fin k ↦ gaussianReal m v) = gaussianReal (k * m) (k • v) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero => simp [piMeasureConv_unique]
  | succ r ih =>
    have hinit : Fin.init (fun _ : Fin (r + 2) ↦ gaussianReal m v) =
        fun _ : Fin (r + 1) ↦ gaussianReal m v := rfl
    rw [piMeasureConv_fin_succ_succ, hinit, ih (by omega), gaussianReal_conv_gaussianReal]
    refine congrArg₂ gaussianReal ?_ ?_
    · push_cast; ring
    · simp [add_smul]

private lemma map_div_conv (μ ν : Measure ℝ) [SFinite ν] (c : ℝ) :
    (μ ∗ ν).map (· / c) = (μ.map (· / c)) ∗ (ν.map (· / c)) := by
  have hm : Measurable (· / c : ℝ → ℝ) := measurable_id.div_const c
  unfold Measure.conv
  rw [Measure.map_map hm measurable_add, Measure.map_prod_map μ ν hm hm,
    Measure.map_map measurable_add (hm.prodMap hm)]
  congr 1
  ext p
  simp [add_div]

private lemma piMeasureConv_conv_gaussianReal_map_div_sqrt {k : ℕ} (hk : 1 ≤ k)
    (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ≥0) :
    (piMeasureConv fun _ : Fin k ↦ P ∗ gaussianReal 0 t).map (· / Real.sqrt k) =
      ((piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k)) ∗ gaussianReal 0 t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [piMeasureConv_conv hk P (gaussianReal 0 t), map_div_conv, piMeasureConv_gaussianReal hk,
    mul_zero, gaussianReal_map_div_const, zero_div]
  refine congrArg (((piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k)) ∗ ·) ?_
  refine congrArg (gaussianReal 0) ?_
  ext
  simp only [NNReal.coe_div, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk,
    Real.sq_sqrt hk_pos.le]
  field_simp [hk_pos.ne']

private lemma memLp_id_two_piMeasureConv {k : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) :
    MemLp id 2 (piMeasureConv fun _ : Fin k ↦ P) := by
  rw [piMeasureConv_def, memLp_map_measure_iff aestronglyMeasurable_id
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ P) i)

private lemma memLp_id_two_piMeasureConv_div_sqrt {k : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) :
    MemLp id 2 ((piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k)) := by
  have hmeas : Measurable (fun x : ℝ ↦ x / Real.sqrt k) := measurable_id.div_const (Real.sqrt k)
  rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]
  simpa [Function.comp_def, div_eq_inv_mul] using
    (memLp_id_two_piMeasureConv h2).const_mul (Real.sqrt k)⁻¹

private lemma variance_id_piMeasureConv_div_sqrt {k : ℕ} (hk : 1 ≤ k) {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    Var[id; (piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k)] = Var[id; P] := by
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ P
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_meas : Measurable (fun y : Fin k → ℝ ↦ ∑ i : Fin k, y i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmap_sum : (piMeasureConv fun _ : Fin k ↦ P).map (· / Real.sqrt k) =
      μk.map (fun y : Fin k → ℝ ↦ (∑ i : Fin k, y i) / Real.sqrt k) := by
    have hdiv : Measurable (fun x : ℝ ↦ x / Real.sqrt k) := measurable_id.div_const (Real.sqrt k)
    rw [piMeasureConv_def, Measure.map_map hdiv hsum_meas]
    rfl
  have hsum_fun : (fun y : Fin k → ℝ ↦ ∑ i : Fin k, y i) = ∑ i : Fin k, fun y ↦ id (y i) := by
    ext y
    simp
  rw [hmap_sum, variance_id_map (hsum_meas.div_const _).aemeasurable,
    show (fun y : Fin k → ℝ ↦ (∑ i : Fin k, y i) / Real.sqrt k) =
      fun y ↦ (Real.sqrt k)⁻¹ * (∑ i : Fin k, y i) from funext fun _ ↦ div_eq_inv_mul _ _,
    variance_const_mul, hsum_fun, variance_sum_pi (fun _ : Fin k ↦ h2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hk_pos.le, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

private lemma tendsto_klDiv_conv_gaussianReal_of_ne_top {P : Measure ℝ} [IsProbabilityMeasure P]
    (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun ε : ℝ ↦ klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v + ε).toNNReal))
      (𝓝[>] 0) (𝓝 (klDiv P (gaussianReal m v.toNNReal))) := by
  have hpair := (tendsto_conv_gaussianReal_nhdsWithin_zero P).prodMk_nhds
    (tendsto_gaussianReal_add_nhdsWithin_zero m hv)
  have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ℝ)
  have hdp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v + ε).toNNReal) ≤
        klDiv P (gaussianReal m v.toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show gaussianReal m (v + ε).toNNReal =
        gaussianReal m v.toNNReal ∗ gaussianReal 0 ε.toNNReal by
      rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le]]
    exact (klDiv_map_le _ _ measurable_add).trans_eq
      (by rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left])
  exact tendsto_order.mpr ⟨fun a ha ↦ hpair.eventually (hlsc.lowerSemicontinuousAt _ a ha),
    fun b hb ↦ hdp.mono fun _ hε ↦ hε.trans_lt hb⟩

/-- **Right-continuity of Gaussian-smoothed differential entropy at `0⁺`** without a Stein score
assumption: if `P` is a square-integrable probability measure on `ℝ` with `diffEntropy P ≠ ⊥`,
then `(diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal → (diffEntropy P).toReal`
as `ε → 0⁺`. -/
theorem tendsto_toReal_diffEntropy_conv_gaussianReal_of_ne_bot {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) (hbot : diffEntropy P ≠ ⊥) :
    Tendsto (fun ε : ℝ ↦ (diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal)
      (𝓝[>] 0) (𝓝 (diffEntropy P).toReal) := by
  have hvar_pos : 0 < Var[id; P] := by
    refine lt_of_le_of_ne (variance_nonneg id P) fun h0 ↦ ?_
    exact hbot (diffEntropy_of_variance_id_eq_zero h2 h0.symm)
  set m := ∫ x, x ∂P
  set σ2 := Var[id; P]
  have hid := diffEntropy_eq_gaussian_sub_klDiv h2 hvar_pos
  have hkl_ne : klDiv P (gaussianReal m σ2.toNNReal) ≠ ∞ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hid
    exact hbot hid
  have htend_kl := (ENNReal.continuousAt_toReal hkl_ne).tendsto.comp
    (tendsto_klDiv_conv_gaussianReal_of_ne_top (P := P) m hvar_pos.le)
  have htend_log : Tendsto (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + ε)))
      (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2))) := by
    have hsum : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * Real.exp 1 * (σ2 + ε)) (𝓝[>] 0)
        (𝓝 (2 * Real.pi * Real.exp 1 * (σ2 + 0))) :=
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul _
    rw [add_zero] at hsum
    exact ((Real.continuousAt_log (by positivity)).tendsto.comp hsum).const_mul _
  rw [← EReal.coe_ennreal_toReal hkl_ne, ← EReal.coe_sub] at hid
  rw [hid, EReal.toReal_coe]
  refine (htend_log.sub htend_kl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
    (toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hε).symm

private lemma smoothed_diffEntropy_le_of_fisher_le {R₀ R₁ : Measure ℝ}
    [IsProbabilityMeasure R₀] [IsProbabilityMeasure R₁]
    (h2₀ : MemLp id 2 R₀) (h2₁ : MemLp id 2 R₁) (hvar : Var[id; R₁] = Var[id; R₀])
    (hJ : ∀ t : ℝ, 0 < t →
      locationFisherInfo (R₁ ∗ gaussianReal 0 t.toNNReal) ≤
        locationFisherInfo (R₀ ∗ gaussianReal 0 t.toNNReal))
    {ε : ℝ} (hε : 0 < ε) :
    (diffEntropy (R₀ ∗ gaussianReal 0 ε.toNNReal)).toReal ≤
      (diffEntropy (R₁ ∗ gaussianReal 0 ε.toNNReal)).toReal := by
  let g : ℝ → ℝ := fun t ↦
    (diffEntropy (R₁ ∗ gaussianReal 0 t.toNNReal)).toReal -
      (diffEntropy (R₀ ∗ gaussianReal 0 t.toNNReal)).toReal
  have hg_deriv {t : ℝ} (ht : 0 < t) :
      HasDerivAt g (2⁻¹ * ((locationFisherInfo (R₁ ∗ gaussianReal 0 t.toNNReal)).toReal -
        (locationFisherInfo (R₀ ∗ gaussianReal 0 t.toNNReal)).toReal)) t := by
    have h1 := hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2₁ ht
    have h0 := hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2₀ ht
    exact (h1.sub h0).congr_deriv (by ring)
  have hg_nonpos {t : ℝ} (ht : 0 < t) : deriv g t ≤ 0 := by
    rw [(hg_deriv ht).deriv]
    have hfin : locationFisherInfo (R₀ ∗ gaussianReal 0 t.toNNReal) ≠ ∞ :=
      (locationFisherInfo_conv_gaussianReal_lt_top R₀ (Real.toNNReal_pos.mpr ht).ne').ne
    have hreal : (locationFisherInfo (R₁ ∗ gaussianReal 0 t.toNNReal)).toReal ≤
        (locationFisherInfo (R₀ ∗ gaussianReal 0 t.toNNReal)).toReal :=
      ENNReal.toReal_mono hfin (hJ t ht)
    linarith
  have hg_anti : AntitoneOn g (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t (ht : 0 < t) ↦ (hg_deriv ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hg_deriv (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ hg_nonpos (by rwa [interior_Ioi] at ht)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hbound : ∀ᶠ t : ℝ in atTop, |g t| ≤ Var[id; R₀] / (2 * t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have he1 := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2₁ ht
      have he0 := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2₀ ht
      have hkl1 := ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg id R₁) (by positivity))
        (klDiv_conv_gaussianReal_add_le h2₁ ht)
      have hkl0 := ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg id R₀) (by positivity))
        (klDiv_conv_gaussianReal_add_le h2₀ ht)
      rw [hvar] at he1 hkl1
      set a := (klDiv (R₀ ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂R₀) (Var[id; R₀] + t).toNNReal)).toReal
      set b := (klDiv (R₁ ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂R₁) (Var[id; R₀] + t).toNNReal)).toReal
      have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
      have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
      have hdiff_eq : g t = a - b := by
        dsimp only [g]
        rw [he1, he0]
        ring
      rw [hdiff_eq, abs_le]
      constructor <;> linarith
    have htail : Tendsto (fun t : ℝ ↦ Var[id; R₀] / (2 * t)) atTop (𝓝 0) := by
      rw [show (fun t : ℝ ↦ Var[id; R₀] / (2 * t)) = fun t ↦ (Var[id; R₀] / 2) * t⁻¹ from
        funext fun _ ↦ by ring]
      simpa using tendsto_inv_atTop_zero.const_mul (Var[id; R₀] / 2)
    refine squeeze_zero_norm' (hbound.mono fun t ht ↦ ?_) htail
    simpa [Real.norm_eq_abs] using ht
  have hnonneg : 0 ≤ g ε := by
    refine le_of_tendsto hg_lim ?_
    filter_upwards [eventually_ge_atTop ε] with T hT
    exact hg_anti hε (hε.trans_le hT) hT
  dsimp only [g] at hnonneg
  linarith

private lemma diffEntropy_ne_bot_of_smoothed_le {R₀ R₁ : Measure ℝ}
    [IsProbabilityMeasure R₀] [IsProbabilityMeasure R₁]
    (h2₀ : MemLp id 2 R₀) (h2₁ : MemLp id 2 R₁)
    (hvar : Var[id; R₁] = Var[id; R₀]) (hvar_pos : 0 < Var[id; R₀])
    (hbot₀ : diffEntropy R₀ ≠ ⊥)
    (hsmooth : ∀ ε : ℝ, 0 < ε →
      (diffEntropy (R₀ ∗ gaussianReal 0 ε.toNNReal)).toReal ≤
        (diffEntropy (R₁ ∗ gaussianReal 0 ε.toNNReal)).toReal) :
    diffEntropy R₁ ≠ ⊥ := by
  set m1 := ∫ x, x ∂R₁
  set σ2 := Var[id; R₀]
  have htend0 := tendsto_toReal_diffEntropy_conv_gaussianReal_of_ne_bot h2₀ hbot₀
  have hgev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (diffEntropy R₀).toReal - 1 ≤ (diffEntropy (R₀ ∗ gaussianReal 0 ε.toNNReal)).toReal :=
    htend0.eventually (Ici_mem_nhds (by linarith))
  let C : ℝ := max (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + 1)) -
    ((diffEntropy R₀).toReal - 1)) 0
  have hub : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      klDiv (R₁ ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m1 (σ2 + ε).toNNReal) ≤
        ENNReal.ofReal C := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, hgev] with ε ⟨hε_pos, hε_lt⟩ hlow
    have hkl_fin : klDiv (R₁ ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal m1 (σ2 + ε).toNNReal) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvar ▸ klDiv_conv_gaussianReal_add_le h2₁ hε_pos)
    rw [← ENNReal.ofReal_toReal hkl_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    have he1 := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2₁ hε_pos
    have hs := hsmooth ε hε_pos
    have hlog_ub : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + ε)) ≤
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + 1)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    rw [hvar, show (∫ x, x ∂R₁) = m1 from rfl] at he1
    have hC : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + 1)) -
        ((diffEntropy R₀).toReal - 1) ≤ C := le_max_left _ 0
    have hle_C : (klDiv (R₁ ∗ gaussianReal 0 ε.toNNReal)
        (gaussianReal m1 (σ2 + ε).toNNReal)).toReal ≤ C := by
      linarith
    exact hle_C
  have hkl_le : klDiv R₁ (gaussianReal m1 σ2.toNNReal) ≤ ENNReal.ofReal C :=
    le_of_tendsto (tendsto_klDiv_conv_gaussianReal_of_ne_top m1 hvar_pos.le) hub
  have hkl_ne : klDiv R₁ (gaussianReal m1 σ2.toNNReal) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hid1 := diffEntropy_eq_gaussian_sub_klDiv h2₁ (hvar ▸ hvar_pos)
  rw [hvar, show (∫ x, x ∂R₁) = m1 from rfl, ← EReal.coe_ennreal_toReal hkl_ne,
    ← EReal.coe_sub] at hid1
  rw [hid1]
  exact EReal.coe_ne_bot _

private lemma diffEntropy_le_of_fisher_le {R₀ R₁ : Measure ℝ}
    [IsProbabilityMeasure R₀] [IsProbabilityMeasure R₁]
    (h2₀ : MemLp id 2 R₀) (h2₁ : MemLp id 2 R₁) (hvar : Var[id; R₁] = Var[id; R₀])
    (hJ : ∀ t : ℝ, 0 < t →
      locationFisherInfo (R₁ ∗ gaussianReal 0 t.toNNReal) ≤
        locationFisherInfo (R₀ ∗ gaussianReal 0 t.toNNReal)) :
    diffEntropy R₀ ≤ diffEntropy R₁ := by
  by_cases hbot : diffEntropy R₀ = ⊥
  · rw [hbot]
    exact bot_le
  have hvar_pos : 0 < Var[id; R₀] := by
    refine lt_of_le_of_ne (variance_nonneg id R₀) fun h0 ↦ ?_
    exact hbot (diffEntropy_of_variance_id_eq_zero h2₀ h0.symm)
  have hsmooth : ∀ ε : ℝ, 0 < ε →
      (diffEntropy (R₀ ∗ gaussianReal 0 ε.toNNReal)).toReal ≤
        (diffEntropy (R₁ ∗ gaussianReal 0 ε.toNNReal)).toReal := fun ε hε ↦
    smoothed_diffEntropy_le_of_fisher_le h2₀ h2₁ hvar hJ hε
  have hbot1 : diffEntropy R₁ ≠ ⊥ :=
    diffEntropy_ne_bot_of_smoothed_le h2₀ h2₁ hvar hvar_pos hbot hsmooth
  have hreal_le : (diffEntropy R₀).toReal ≤ (diffEntropy R₁).toReal := by
    refine le_of_tendsto_of_tendsto
      (tendsto_toReal_diffEntropy_conv_gaussianReal_of_ne_bot h2₀ hbot)
      (tendsto_toReal_diffEntropy_conv_gaussianReal_of_ne_bot h2₁ hbot1) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using hsmooth ε hε
  have htop0 : diffEntropy R₀ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two h2₀
  have htop1 : diffEntropy R₁ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two h2₁
  rw [← EReal.coe_toReal htop0 hbot, ← EReal.coe_toReal htop1 hbot1, EReal.coe_le_coe_iff]
  exact hreal_le

/-- **Artstein–Ball–Barthe–Naor (2004) differential entropy monotonicity**: for any
square-integrable probability measure `P` on `ℝ` and `n ≥ 1`,
`h((X₁ + ⋯ + Xₙ) / √n) ≤ h((X₁ + ⋯ + X_{n+1}) / √(n + 1))`. -/
theorem diffEntropy_div_sqrt_le_succ {n : ℕ} (hn : 1 ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    diffEntropy ((piMeasureConv fun _ : Fin n ↦ P).map (· / Real.sqrt n)) ≤
      diffEntropy ((piMeasureConv fun _ : Fin (n + 1) ↦ P).map (· / Real.sqrt (n + 1))) := by
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) from (Nat.cast_add_one n).symm]
  refine diffEntropy_le_of_fisher_le (memLp_id_two_piMeasureConv_div_sqrt h2)
    (memLp_id_two_piMeasureConv_div_sqrt h2)
    ((variance_id_piMeasureConv_div_sqrt (by omega) h2).trans
      (variance_id_piMeasureConv_div_sqrt hn h2).symm) fun t _ ↦ ?_
  rw [← piMeasureConv_conv_gaussianReal_map_div_sqrt (by omega) P t.toNNReal,
    ← piMeasureConv_conv_gaussianReal_map_div_sqrt hn P t.toNNReal,
    Nat.cast_add, Nat.cast_one]
  exact locationFisherInfo_piMeasureConv_div_sqrt_succ_le hn (P ∗ gaussianReal 0 t.toNNReal)

/-- **Multi-step Artstein–Ball–Barthe–Naor differential entropy monotonicity**: for any
square-integrable probability measure `P` on `ℝ` and `1 ≤ m ≤ n`,
`h((X₁ + ⋯ + Xₘ) / √m) ≤ h((X₁ + ⋯ + Xₙ) / √n)`. -/
theorem diffEntropy_div_sqrt_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    diffEntropy ((piMeasureConv fun _ : Fin m ↦ P).map (· / Real.sqrt m)) ≤
      diffEntropy ((piMeasureConv fun _ : Fin n ↦ P).map (· / Real.sqrt n)) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    rw [Nat.cast_succ]
    exact ih.trans (diffEntropy_div_sqrt_le_succ (hm.trans hmk) P h2)

end ABBNEntropyMonotonicity

end InformationTheory

end
