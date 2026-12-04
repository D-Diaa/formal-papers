module

public import PaperLib.Probability.Distributions.GeneralizedBeta.Defs

import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.BetaPrime.Support

/-!
# Basic Properties, Uniqueness, and Transformations of Generalized Beta Laws

This module develops foundational properties of the generalized Beta distributions of the first and
second kinds (`ProbabilityTheory.generalizedBetaIMeasure`,
`ProbabilityTheory.generalizedBetaIIMeasure`, and `ProbabilityTheory.generalizedBetaIIZeroMeasure`)
defined in `PaperLib.Probability.Distributions.GeneralizedBeta.Defs`:

1. **Topological support**: exact support characterizations `Icc 0 1` for
   `generalizedBetaIMeasure` and `Ici 0` for `generalizedBetaIIMeasure` and
   `generalizedBetaIIZeroMeasure`, together with positivity characterizations of their densities.
2. **Parameter uniqueness and density identification**: injectivity of
   `TauCeti.Probability.betaPrimeMeasure` and `ProbabilityTheory.betaMeasure` on positive shape
   parameters (`ProbabilityTheory.betaPrimeMeasure_eq_iff`, `ProbabilityTheory.betaMeasure_eq_iff`),
   and unnormalized-kernel / proportional-density identification theorems for
   `generalizedBetaIIMeasure` and `generalizedBetaIMeasure`.
3. **Symmetries and pushforwards (`map`)**: inversion symmetry of
   `TauCeti.Probability.betaPrimeMeasure`, odds-map pushforwards between `betaPrimeMeasure` and
   `betaMeasure`, reflection symmetry of `generalizedBetaIMeasure`, scaling and inversion symmetries
   of `generalizedBetaIIMeasure`, and the mutually inverse odds-map pushforwards between
   `generalizedBetaIMeasure` and `generalizedBetaIIMeasure`.
4. **Concrete witnesses**: separation and specialization witnesses, plus a boundary counterexample
   showing that the range constraint `-(p + q) / 2 < ν ∧ ν < (p + q) / 2` in
   `ProbabilityTheory.map_mul_generalizedBetaIIMeasure` is sharp under the totalized convention.

## Main declarations

* `ProbabilityTheory.generalizedBetaIPDFReal_pos_iff`,
  `ProbabilityTheory.generalizedBetaIPDF_pos_iff`,
  `ProbabilityTheory.support_generalizedBetaIPDF`,
  `ProbabilityTheory.support_generalizedBetaIMeasure`,
  `ProbabilityTheory.support_generalizedBetaIMeasure_of_not_pos`.
* `ProbabilityTheory.generalizedBetaIIPDFReal_pos_iff`,
  `ProbabilityTheory.generalizedBetaIIPDF_pos_iff`,
  `ProbabilityTheory.support_generalizedBetaIIPDF`,
  `ProbabilityTheory.support_generalizedBetaIIMeasure`,
  `ProbabilityTheory.support_generalizedBetaIIMeasure_of_not_pos`,
  `ProbabilityTheory.support_generalizedBetaIIZeroMeasure`.
* `ProbabilityTheory.betaPrimeMeasure_eq_iff`,
  `ProbabilityTheory.betaMeasure_eq_iff`,
  `ProbabilityTheory.generalizedBetaII_eq_of_withDensity_proportional`,
  `ProbabilityTheory.generalizedBetaII_eq_of_ae_density_proportional`,
  `ProbabilityTheory.generalizedBetaII_eq_of_ae_pdf_proportional`,
  `ProbabilityTheory.hasLaw_generalizedBetaII_of_hasPDF_proportional`,
  `ProbabilityTheory.generalizedBetaI_eq_of_withDensity_proportional`,
  `ProbabilityTheory.generalizedBetaI_eq_of_ae_density_proportional`.
* `ProbabilityTheory.map_inv_betaPrimeMeasure`,
  `ProbabilityTheory.map_div_one_add_betaPrimeMeasure`,
  `ProbabilityTheory.map_inv_one_add_betaPrimeMeasure`,
  `ProbabilityTheory.map_inv_div_one_sub_betaMeasure`,
  `ProbabilityTheory.map_one_sub_generalizedBetaIMeasure`,
  `ProbabilityTheory.map_mul_generalizedBetaIIMeasure_withDensity`,
  `ProbabilityTheory.map_mul_generalizedBetaIIMeasure`,
  `ProbabilityTheory.map_inv_mul_generalizedBetaIIMeasure`,
  `ProbabilityTheory.map_inv_generalizedBetaIIMeasure`,
  `ProbabilityTheory.map_mul_div_one_sub_generalizedBetaIMeasure`,
  `ProbabilityTheory.map_div_add_generalizedBetaIIMeasure`.
* `ProbabilityTheory.betaPrimeMeasure_one_two_ne_two_one`,
  `ProbabilityTheory.generalizedBetaIMeasure_one_one_zero_two`,
  `ProbabilityTheory.generalizedBetaIIMeasure_zero_one_one_one`,
  `ProbabilityTheory.map_mul_generalizedBetaIIMeasure_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Topological Support -/

section Support

/-- Positivity characterization for `generalizedBetaIPDFReal`. -/
@[simp]
theorem generalizedBetaIPDFReal_pos_iff {p q r δ x : ℝ} :
    0 < generalizedBetaIPDFReal p q r δ x ↔ 0 < p ∧ 0 < q ∧ 0 < δ ∧ 0 < x ∧ x < 1 := by
  by_cases h : 0 < p ∧ 0 < q ∧ 0 < δ
  · by_cases hx : 0 < x ∧ x < 1
    · exact iff_of_true (generalizedBetaIPDFReal_pos r h.1 h.2.1 h.2.2 hx.1 hx.2)
        ⟨h.1, h.2.1, h.2.2, hx.1, hx.2⟩
    · rcases not_and_or.mp hx with hx0 | hx1
      · rw [generalizedBetaIPDFReal_of_nonpos p q r δ (not_lt.mp hx0)]
        simp [hx0]
      · rw [generalizedBetaIPDFReal_of_one_le p q r δ (not_lt.mp hx1)]
        simp [hx1]
  · rw [generalizedBetaIPDFReal_of_not_pos r h]
    constructor
    · intro hpos; exact (lt_irrefl 0 hpos).elim
    · intro hp; exact (h ⟨hp.1, hp.2.1, hp.2.2.1⟩).elim

/-- Positivity characterization for `generalizedBetaIPDF`. -/
@[simp]
theorem generalizedBetaIPDF_pos_iff {p q r δ x : ℝ} :
    0 < generalizedBetaIPDF p q r δ x ↔ 0 < p ∧ 0 < q ∧ 0 < δ ∧ 0 < x ∧ x < 1 := by
  rw [generalizedBetaIPDF_def, ENNReal.ofReal_pos, generalizedBetaIPDFReal_pos_iff]

/-- Function support of `generalizedBetaIPDF p q r δ`. -/
@[simp]
theorem support_generalizedBetaIPDF (p q r δ : ℝ) :
    Function.support (generalizedBetaIPDF p q r δ) =
      if 0 < p ∧ 0 < q ∧ 0 < δ then Ioo 0 1 else ∅ := by
  ext x
  by_cases h : 0 < p ∧ 0 < q ∧ 0 < δ
  · rw [ite_eq_left h, Function.mem_support, mem_Ioo]
    simpa [h] using pos_iff_ne_zero.symm.trans (generalizedBetaIPDF_pos_iff (p := p) (q := q)
      (r := r) (δ := δ) (x := x))
  · rw [ite_eq_right h]; simp [Function.mem_support, generalizedBetaIPDF_of_not_pos r h]

/-- For positive parameters `0 < p`, `0 < q`, and `0 < δ`, the topological support of
`generalizedBetaIMeasure p q r δ` is the closed unit interval `[0, 1]`. -/
@[simp]
theorem support_generalizedBetaIMeasure {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    (generalizedBetaIMeasure p q r δ).support = Set.Icc 0 1 := by
  have hsupp : Function.support (generalizedBetaIPDF p q r δ) = Ioo 0 1 := by
    rw [support_generalizedBetaIPDF, ite_eq_left ⟨hp, hq, hδ⟩]
  rw [generalizedBetaIMeasure_of_pos r hp hq hδ,
    Measure.support_withDensity_eq_closure (measurable_generalizedBetaIPDF p q r δ)
      isOpen_Ioo hsupp, closure_Ioo zero_ne_one]

/-- Outside the positive parameter cone, `generalizedBetaIMeasure` has empty support. -/
theorem support_generalizedBetaIMeasure_of_not_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ 0 < δ)) : (generalizedBetaIMeasure p q r δ).support = ∅ := by
  rw [generalizedBetaIMeasure_of_not_pos r h, Measure.support_zero]

/-- Positivity characterization for `generalizedBetaIIPDFReal`. -/
@[simp]
theorem generalizedBetaIIPDFReal_pos_iff {ν p q γ x : ℝ} :
    0 < generalizedBetaIIPDFReal ν p q γ x ↔
      0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ ∧ 0 < x := by
  by_cases h : 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ
  · by_cases hx : 0 < x
    · exact iff_of_true (generalizedBetaIIPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hx)
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hx⟩
    · rw [generalizedBetaIIPDFReal_of_nonpos ν p q γ (not_lt.mp hx)]; simp [hx]
  · rw [generalizedBetaIIPDFReal_of_not_pos h]
    exact ⟨fun hpos ↦ (lt_irrefl 0 hpos).elim,
      fun hp ↦ (h ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩).elim⟩

/-- Positivity characterization for `generalizedBetaIIPDF`. -/
@[simp]
theorem generalizedBetaIIPDF_pos_iff {ν p q γ x : ℝ} :
    0 < generalizedBetaIIPDF ν p q γ x ↔
      0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ ∧ 0 < x := by
  rw [generalizedBetaIIPDF_def, ENNReal.ofReal_pos, generalizedBetaIIPDFReal_pos_iff]

/-- Function support of `generalizedBetaIIPDF ν p q γ`. -/
@[simp]
theorem support_generalizedBetaIIPDF (ν p q γ : ℝ) :
    Function.support (generalizedBetaIIPDF ν p q γ) =
      if 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ then Ioi 0 else ∅ := by
  ext x
  by_cases h : 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ
  · rw [ite_eq_left h, Function.mem_support, mem_Ioi]
    simpa [h] using pos_iff_ne_zero.symm.trans (generalizedBetaIIPDF_pos_iff (ν := ν) (p := p)
      (q := q) (γ := γ) (x := x))
  · rw [ite_eq_right h]; simp [Function.mem_support, generalizedBetaIIPDF_of_not_pos h]

/-- For valid parameters `0 < p`, `0 < q`, `-q < ν`, `ν < p`, and `0 < γ`, the topological
support of `generalizedBetaIIMeasure ν p q γ` is the closed nonnegative half-line `[0, ∞)`. -/
@[simp]
theorem support_generalizedBetaIIMeasure {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    (generalizedBetaIIMeasure ν p q γ).support = Set.Ici 0 := by
  have hsupp : Function.support (generalizedBetaIIPDF ν p q γ) = Ioi 0 := by
    rw [support_generalizedBetaIIPDF, ite_eq_left ⟨hp, hq, hqν, hνp, hγ⟩]
  rw [generalizedBetaIIMeasure_of_pos hp hq hqν hνp hγ,
    Measure.support_withDensity_eq_closure (measurable_generalizedBetaIIPDF ν p q γ)
      isOpen_Ioi hsupp, closure_Ioi]

/-- Outside the valid parameter cone, `generalizedBetaIIMeasure` has empty support. -/
theorem support_generalizedBetaIIMeasure_of_not_pos {ν p q γ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ)) :
    (generalizedBetaIIMeasure ν p q γ).support = ∅ := by
  rw [generalizedBetaIIMeasure_of_not_pos h, Measure.support_zero]

/-- For `-q < ν < 0` and `0 < p`, the topological support of `generalizedBetaIIZeroMeasure ν p q`
is `[0, ∞)`. -/
theorem support_generalizedBetaIIZeroMeasure {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) :
    (generalizedBetaIIZeroMeasure ν p q).support = Set.Ici 0 := by
  rw [generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure hqν hν hp,
    TauCeti.Probability.support_betaPrimeMeasure,
    ite_eq_left ⟨by linarith, by linarith⟩]

end Support

/-! ### 2. Parameter Uniqueness and Density Identification -/

section UniquenessAndDensity

private lemma eqOn_open_of_ae_eq_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hae : f =ᵐ[volume] g) :
    EqOn f g U := by
  intro x hx
  by_contra hne
  have hfc : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hx)
  have hgc : ContinuousAt g x := hg.continuousAt (hU.mem_nhds hx)
  have hne_nhds : {y | f y - g y ≠ 0} ∈ 𝓝 x :=
    (hfc.sub hgc).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem hne_nhds (hU.mem_nhds hx))
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x, hxV⟩
  have hVnull : volume V = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
    have hy1 := (hVU hy).1
    simp only [mem_ofPred_eq] at hy1 ⊢
    exact sub_ne_zero.mp hy1
  exact hVpos.ne' hVnull

private lemma continuousOn_betaPrimePDFReal_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (TauCeti.Probability.betaPrimePDFReal a b) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (a - 1) * (1 + x) ^ (-a - b) / beta a b)
      (Ioi 0) := by
    refine (ContinuousOn.mul ?_ ?_).div_const _
    · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [mem_Ioi.mp hx])
  refine hcont.congr fun x hx ↦ ?_
  exact TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx

private lemma log_betaPrimePDFReal_of_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (TauCeti.Probability.betaPrimePDFReal a b x) =
      (a - 1) * Real.log x + (-a - b) * Real.log (1 + x) - Real.log (beta a b) := by
  have h1x : 0 < 1 + x := by linarith
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos h1x _)).ne'
      (beta_pos ha hb).ne',
    Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos h1x _).ne',
    Real.log_rpow hx, Real.log_rpow h1x]

/-- **Parameter uniqueness for beta-prime distributions**: on positive shape parameters,
`TauCeti.Probability.betaPrimeMeasure a₁ b₁ = TauCeti.Probability.betaPrimeMeasure a₂ b₂` holds
if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem betaPrimeMeasure_eq_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    TauCeti.Probability.betaPrimeMeasure a₁ b₁ =
        TauCeti.Probability.betaPrimeMeasure a₂ b₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
    TauCeti.Probability.betaPrimeMeasure_eq_withDensity] at h
  have haeENN :
      TauCeti.Probability.betaPrimePDF a₁ b₁ =ᵐ[volume]
        TauCeti.Probability.betaPrimePDF a₂ b₂ :=
    (withDensity_eq_iff_of_sigmaFinite
      (TauCeti.Probability.measurable_betaPrimePDF a₁ b₁).aemeasurable
      (TauCeti.Probability.measurable_betaPrimePDF a₂ b₂).aemeasurable).1 h
  have hae :
      TauCeti.Probability.betaPrimePDFReal a₁ b₁ =ᵐ[volume]
        TauCeti.Probability.betaPrimePDFReal a₂ b₂ := by
    filter_upwards [haeENN] with x hx
    have := congrArg ENNReal.toReal hx
    simpa [TauCeti.Probability.toReal_betaPrimePDF] using this
  have hEqOn :
      EqOn (TauCeti.Probability.betaPrimePDFReal a₁ b₁)
        (TauCeti.Probability.betaPrimePDFReal a₂ b₂) (Ioi 0) :=
    eqOn_open_of_ae_eq_of_continuousOn isOpen_Ioi
      (continuousOn_betaPrimePDFReal_Ioi ha₁ hb₁)
      (continuousOn_betaPrimePDFReal_Ioi ha₂ hb₂) hae
  set Δa : ℝ := a₁ - a₂
  set Δc : ℝ := (a₂ + b₂) - (a₁ + b₁)
  set Δk : ℝ := Real.log (beta a₁ b₁) - Real.log (beta a₂ b₂)
  have hlog : ∀ x : ℝ, 0 < x → Δa * Real.log x + Δc * Real.log (1 + x) = Δk := by
    intro x hx
    have hlog_eq := congrArg Real.log (hEqOn hx)
    rw [log_betaPrimePDFReal_of_pos ha₁ hb₁ hx, log_betaPrimePDFReal_of_pos ha₂ hb₂ hx] at hlog_eq
    dsimp only [Δa, Δc, Δk]
    linarith
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hΔpos : 0 < |Δa| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((|Δk| + |Δc|) / |Δa|)
    let x : ℝ := Real.exp (-(n : ℝ))
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_le_one : x ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    have hlog_1x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hlog_abs : |Real.log (1 + x)| ≤ 1 := by
      rw [abs_of_nonneg hlog_1x_nn]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    have hlin := hlog x hx_pos
    rw [show Real.log x = -(n : ℝ) from Real.log_exp _] at hlin
    have hnn : |-(n : ℝ)| = (n : ℝ) := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    have hbound : |Δa| * (n : ℝ) ≤ |Δk| + |Δc| := by
      calc
        |Δa| * (n : ℝ) = |Δa| * |-(n : ℝ)| := by rw [hnn]
        _ = |Δa * (-(n : ℝ))| := (abs_mul _ _).symm
        _ = |Δk - Δc * Real.log (1 + x)| := by
            rw [show Δa * (-(n : ℝ)) = Δk - Δc * Real.log (1 + x) by linarith]
        _ ≤ |Δk| + |Δc| * |Real.log (1 + x)| := (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ |Δk| + |Δc| := by nlinarith [abs_nonneg Δc]
    exact absurd ((div_lt_iff₀' hΔpos).mp hn) (not_lt.mpr hbound)
  have h1 := hlog 1 zero_lt_one
  have h2 := hlog 2 zero_lt_two
  have hsub : Δc * (Real.log 3 - Real.log 2) = 0 := by
    norm_num [sub_eq_zero.mpr ha_eq, Δa] at h1 h2; linarith
  have hc0 : Δc = 0 := (mul_eq_zero.mp hsub).resolve_right
    (sub_ne_zero.mpr (Real.log_lt_log zero_lt_two (by norm_num)).ne')
  exact ⟨ha_eq, by dsimp only [Δc] at hc0; linarith⟩

/-- **Parameter uniqueness for Beta distributions**: on positive shape parameters,
`betaMeasure a₁ b₁ = betaMeasure a₂ b₂` holds if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem betaMeasure_eq_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    betaMeasure a₁ b₁ = betaMeasure a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hmap := congrArg (Measure.map (TauCeti.Probability.fisherSnedecorMap 2 2)) h
  rw [← TauCeti.Probability.betaPrimeMeasure_eq_map ha₁ hb₁,
    ← TauCeti.Probability.betaPrimeMeasure_eq_map ha₂ hb₂] at hmap
  exact (betaPrimeMeasure_eq_iff ha₁ hb₁ ha₂ hb₂).mp hmap

private lemma withDensity_const_mul_eq_of_isProbabilityMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {ρ : ℝ → ℝ≥0∞} (hρ_int : ∫⁻ x, ρ x = 1) {C : ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal C * ρ x)) :
    μ = volume.withDensity ρ := by
  have huniv : μ Set.univ = 1 := measure_univ
  rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hρ_int, mul_one] at huniv
  rw [hμ, huniv]
  congr 1; ext x; rw [one_mul]

private lemma gbIINorm_pos {ν p q γ : ℝ} (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    0 < beta (q + ν) (p - ν) *
      (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
        ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re :=
  mul_pos (beta_pos (by linarith) (sub_pos.mpr hνp))
    (Complex.re_ordinaryHypergeometricCut_pos (p + ν) (by linarith) (by linarith)
      (sub_lt_self 1 hγ))

private lemma gbINorm_pos {p q : ℝ} (r : ℝ) {δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    0 < beta p q *
      (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
        ((1 - δ : ℝ) : ℂ)).re :=
  mul_pos (beta_pos hp hq)
    (Complex.re_ordinaryHypergeometricCut_pos (-r) hp (lt_add_of_pos_right p hq)
      (sub_lt_self 1 hδ))

/-- Density identification for `generalizedBetaIIMeasure` from an explicit `withDensity`
representation with an unnormalized kernel on `(0, ∞)`. -/
theorem generalizedBetaII_eq_of_withDensity_proportional {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {ν p q γ C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) (hC : 0 < C)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal
      (if 0 < x then
        C * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))
      else 0))) :
    μ = generalizedBetaIIMeasure ν p q γ := by
  let N : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  have hN : 0 < N := gbIINorm_pos hqν hνp hγ
  have hfac :
      (fun x ↦ ENNReal.ofReal
        (if 0 < x then
          C * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))
        else 0)) =
        fun x ↦ ENNReal.ofReal (C * N) * generalizedBetaIIPDF ν p q γ x := by
    ext x
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, generalizedBetaIIPDF_of_pos hp hq hqν hνp hγ hx,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le hN.le)]
      congr 1
      change C * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) =
        (C * N) * (x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) / N)
      field_simp [hN.ne']
    · rw [ite_eq_right hx, generalizedBetaIIPDF_of_nonpos ν p q γ (not_lt.mp hx),
        ENNReal.ofReal_zero, mul_zero]
  rw [hfac] at hμ
  rw [withDensity_const_mul_eq_of_isProbabilityMeasure
      (lintegral_generalizedBetaIIPDF_eq_one hp hq hqν hνp hγ) hμ,
    ← generalizedBetaIIMeasure_of_pos hp hq hqν hνp hγ]

private lemma restrict_withDensity_eq_of_eq_zero {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ℝ≥0∞} (hg : ∀ x, x ∉ s → g x = 0) :
    (volume.restrict s).withDensity g = volume.withDensity g := by
  rw [← withDensity_indicator hs]
  congr 1
  ext x
  by_cases hx : x ∈ s
  · exact indicator_of_mem hx g
  · rw [indicator_of_notMem hx, hg x hx]

private lemma restrict_rnDeriv_eq_withDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_ac : μ ≪ volume) {s : Set ℝ} (hs : MeasurableSet s) (hμ_mem : ∀ᵐ x ∂μ, x ∈ s)
    {f : ℝ → ℝ≥0∞} (hdens : ∀ᵐ x ∂volume.restrict s, μ.rnDeriv volume x = f x)
    (hf0 : ∀ x, x ∉ s → f x = 0) :
    μ = volume.withDensity f := by
  calc
    μ = μ.restrict s := (Measure.restrict_eq_self_of_ae_mem hμ_mem).symm
    _ = (volume.withDensity (μ.rnDeriv volume)).restrict s := by
        rw [Measure.withDensity_rnDeriv_eq μ volume hμ_ac]
    _ = (volume.restrict s).withDensity (μ.rnDeriv volume) := restrict_withDensity hs _
    _ = (volume.restrict s).withDensity f := withDensity_congr_ae hdens
    _ = volume.withDensity f := restrict_withDensity_eq_of_eq_zero hs hf0

/-- Density identification for `generalizedBetaIIMeasure`: a probability measure supported almost
everywhere on `(0, ∞)` that is absolutely continuous with respect to `volume` and whose
Radon–Nikodym derivative is proportional `volume`-a.e. on `Ioi 0` to the $\mathrm{GB}_{II}$
kernel equals `generalizedBetaIIMeasure ν p q γ`. -/
theorem generalizedBetaII_eq_of_ae_density_proportional {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume) (hμ_pos : ∀ᵐ x ∂μ, 0 < x)
    {ν p q γ C : ℝ} (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ)
    (hC : 0 < C)
    (hdens : ∀ᵐ x ∂volume.restrict (Ioi 0),
      μ.rnDeriv volume x = ENNReal.ofReal
        (C * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)))) :
    μ = generalizedBetaIIMeasure ν p q γ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (if 0 < x then
      C * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))
    else 0)
  have hdens' : ∀ᵐ x ∂volume.restrict (Ioi 0), μ.rnDeriv volume x = f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hdens] with x hx hdx
    dsimp only [f]
    rwa [ite_eq_left (mem_Ioi.mp hx)]
  have hf0 : ∀ x, x ∉ Ioi (0 : ℝ) → f x = 0 := fun x hx ↦ by
    dsimp only [f]
    rw [ite_eq_right (by simpa using hx), ENNReal.ofReal_zero]
  exact generalizedBetaII_eq_of_withDensity_proportional hp hq hqν hνp hγ hC
    (restrict_rnDeriv_eq_withDensity hμ_ac measurableSet_Ioi hμ_pos hdens' hf0)

/-- Density identification for `generalizedBetaIIMeasure` when the Radon–Nikodym derivative is
proportional `volume`-a.e. on `Ioi 0` to `generalizedBetaIIPDFReal ν p q γ`. -/
theorem generalizedBetaII_eq_of_ae_pdf_proportional {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume) (hμ_pos : ∀ᵐ x ∂μ, 0 < x)
    {ν p q γ C : ℝ} (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ)
    (hC : 0 < C)
    (hdens : ∀ᵐ x ∂volume.restrict (Ioi 0),
      μ.rnDeriv volume x = ENNReal.ofReal (C * generalizedBetaIIPDFReal ν p q γ x)) :
    μ = generalizedBetaIIMeasure ν p q γ := by
  let N : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  have hN : 0 < N := gbIINorm_pos hqν hνp hγ
  have hdens' : ∀ᵐ x ∂volume.restrict (Ioi 0),
      μ.rnDeriv volume x = ENNReal.ofReal
        ((C / N) * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hdens] with x hx hdx
    rw [hdx, generalizedBetaIIPDFReal_of_pos hp hq hqν hνp hγ hx]
    congr 1
    change C * (x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) / N) =
      (C / N) * x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))
    ring
  exact generalizedBetaII_eq_of_ae_density_proportional hμ_ac hμ_pos hp hq hqν hνp hγ
    (div_pos hC hN) hdens'

/-- Law identification for a positive random variable whose `HasPDF` density is proportional
`volume`-a.e. on `Ioi 0` to `generalizedBetaIIPDFReal ν p q γ`. -/
theorem hasLaw_generalizedBetaII_of_hasPDF_proportional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasPDF X P volume)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) {ν p q γ C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) (hC : 0 < C)
    (hpdf : ∀ᵐ x ∂volume.restrict (Ioi 0),
      pdf X P volume x = ENNReal.ofReal (C * generalizedBetaIIPDFReal ν p q γ x)) :
    HasLaw X (generalizedBetaIIMeasure ν p q γ) P := by
  refine ⟨hX.aemeasurable, ?_⟩
  have hpos : ∀ᵐ x ∂P.map X, 0 < x :=
    (ae_map_iff hX.aemeasurable measurableSet_Ioi).2 hX_pos
  exact generalizedBetaII_eq_of_ae_pdf_proportional hX.absolutelyContinuous hpos
    hp hq hqν hνp hγ hC hpdf

/-- Density identification for `generalizedBetaIMeasure` from an explicit `withDensity`
representation with an unnormalized kernel on `(0, 1)`. -/
theorem generalizedBetaI_eq_of_withDensity_proportional {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p q r δ C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hC : 0 < C)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal
      (if 0 < x ∧ x < 1 then
        C * x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r
      else 0))) :
    μ = generalizedBetaIMeasure p q r δ := by
  let N : ℝ := beta p q *
    (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
      ((1 - δ : ℝ) : ℂ)).re
  have hN : 0 < N := gbINorm_pos r hp hq hδ
  have hfac :
      (fun x ↦ ENNReal.ofReal
        (if 0 < x ∧ x < 1 then
          C * x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r
        else 0)) =
        fun x ↦ ENNReal.ofReal (C * N) * generalizedBetaIPDF p q r δ x := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · rw [ite_eq_left hx, generalizedBetaIPDF_of_pos r hp hq hδ hx.1 hx.2,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le hN.le)]
      congr 1
      change C * x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r =
        (C * N) * (x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r / N)
      field_simp [hN.ne']
    · rw [ite_eq_right hx]
      rcases not_and_or.mp hx with hx0 | hx1
      · rw [generalizedBetaIPDF_of_nonpos p q r δ (not_lt.mp hx0), ENNReal.ofReal_zero, mul_zero]
      · rw [generalizedBetaIPDF_of_one_le p q r δ (not_lt.mp hx1), ENNReal.ofReal_zero, mul_zero]
  rw [hfac] at hμ
  rw [withDensity_const_mul_eq_of_isProbabilityMeasure
      (lintegral_generalizedBetaIPDF_eq_one r hp hq hδ) hμ,
    ← generalizedBetaIMeasure_of_pos r hp hq hδ]

/-- Density identification for `generalizedBetaIMeasure`: a probability measure supported almost
everywhere on `(0, 1)` that is absolutely continuous with respect to `volume` and whose
Radon–Nikodym derivative is proportional `volume`-a.e. on `Ioo 0 1` to the $\mathrm{GB}_I$ kernel
equals `generalizedBetaIMeasure p q r δ`. -/
theorem generalizedBetaI_eq_of_ae_density_proportional {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume) (hμ_mem : ∀ᵐ x ∂μ, x ∈ Ioo 0 1)
    {p q r δ C : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hC : 0 < C)
    (hdens : ∀ᵐ x ∂volume.restrict (Ioo 0 1),
      μ.rnDeriv volume x = ENNReal.ofReal
        (C * x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r)) :
    μ = generalizedBetaIMeasure p q r δ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (if 0 < x ∧ x < 1 then
      C * x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r
    else 0)
  have hdens' : ∀ᵐ x ∂volume.restrict (Ioo 0 1), μ.rnDeriv volume x = f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdens] with x hx hdx
    dsimp only [f]
    rwa [ite_eq_left (mem_Ioo.mp hx)]
  have hf0 : ∀ x, x ∉ Ioo (0 : ℝ) 1 → f x = 0 := fun x hx ↦ by
    dsimp only [f]
    rw [ite_eq_right (by simpa using hx), ENNReal.ofReal_zero]
  exact generalizedBetaI_eq_of_withDensity_proportional hp hq hδ hC
    (restrict_rnDeriv_eq_withDensity hμ_ac measurableSet_Ioo hμ_mem hdens' hf0)

end UniquenessAndDensity

/-! ### 3. Symmetries and Pushforwards (`map`) -/

section Pushforwards

private lemma image_inv_Ioi_zero : (Inv.inv : ℝ → ℝ) '' Ioi 0 = Ioi 0 := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩

private lemma image_mul_left_Ioi_zero {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * x) '' Ioi 0 = Ioi 0 := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hc hx, fun hy ↦ ?_⟩
  exact ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, mul_inv_cancel_left₀ hc.ne' y⟩

private lemma map_withDensity_eq_of_eq_zero {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) {f g : ℝ → ℝ≥0∞} {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hinj : InjOn φ s) (himg : φ '' s = t)
    (hweight : f =ᵐ[volume.restrict s] fun x ↦ ENNReal.ofReal |φ' x| * g (φ x))
    (hg0 : ∀ y, y ∉ t → g y = 0) :
    ((volume.restrict s).withDensity f).map φ = volume.withDensity g := by
  rw [withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hs hderiv hinj,
    himg, restrict_withDensity_eq_of_eq_zero ht hg0]

private lemma betaPrimeMeasure_eq_withDensity_restrict_Ioi (a b : ℝ) :
    TauCeti.Probability.betaPrimeMeasure a b =
      (volume.restrict (Ioi 0)).withDensity (TauCeti.Probability.betaPrimePDF a b) := by
  rw [← restrict_withDensity measurableSet_Ioi,
    ← TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b)]

private lemma generalizedBetaIMeasure_eq_withDensity_restrict_Ioo (p q r δ : ℝ) :
    generalizedBetaIMeasure p q r δ =
      (volume.restrict (Ioo 0 1)).withDensity (generalizedBetaIPDF p q r δ) := by
  rw [← restrict_withDensity measurableSet_Ioo, ← generalizedBetaIMeasure_eq_withDensity,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_generalizedBetaIMeasure p q r δ)]

private lemma generalizedBetaIIMeasure_eq_withDensity_restrict_Ioi (ν p q γ : ℝ) :
    generalizedBetaIIMeasure ν p q γ =
      (volume.restrict (Ioi 0)).withDensity (generalizedBetaIIPDF ν p q γ) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← generalizedBetaIIMeasure_eq_withDensity,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioi_generalizedBetaIIMeasure ν p q γ)]

private lemma inv_sq_eq_rpow_neg_two {x : ℝ} (hx : 0 < x) :
    (x ^ (2 : ℕ))⁻¹ = x ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Inversion symmetry of the beta-prime distribution: if `Y ~ betaPrimeMeasure a b` with
`0 < a` and `0 < b`, then `Y⁻¹ ~ betaPrimeMeasure b a`. -/
theorem map_inv_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaPrimeMeasure a b).map Inv.inv =
      TauCeti.Probability.betaPrimeMeasure b a := by
  have hweight :
      TauCeti.Probability.betaPrimePDF a b =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ ENNReal.ofReal |-(x ^ 2)⁻¹| * TauCeti.Probability.betaPrimePDF b a x⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1x : 0 < 1 + x := by linarith
    have hfac : 1 + x⁻¹ = (1 + x) * x⁻¹ := by field_simp [hx0.ne']; ring
    rw [TauCeti.Probability.betaPrimePDF_eq_ofReal, TauCeti.Probability.betaPrimePDF_eq_ofReal,
      ← ENNReal.ofReal_mul (abs_nonneg _), TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx0,
      TauCeti.Probability.betaPrimePDFReal_of_pos hb ha (inv_pos.mpr hx0)]
    congr 1
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx0)), hfac,
      Real.mul_rpow h1x.le (inv_pos.mpr hx0).le, Real.inv_rpow hx0.le, Real.inv_rpow hx0.le,
      ← Real.rpow_neg hx0.le, ← Real.rpow_neg hx0.le, inv_sq_eq_rpow_neg_two hx0, beta_comm b a]
    have hpow : x ^ (-2 : ℝ) * x ^ (-(b - 1)) * x ^ (-(-b - a)) = x ^ (a - 1) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    rw [← hpow, show -b - a = -a - b by ring]; ring
  rw [betaPrimeMeasure_eq_withDensity_restrict_Ioi, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
      (fun x hx ↦ (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt) inv_injective.injOn,
    image_inv_Ioi_zero, ← betaPrimeMeasure_eq_withDensity_restrict_Ioi]

/-- Pushing `TauCeti.Probability.betaPrimeMeasure a b` forward along `y ↦ y / (1 + y)` gives
`betaMeasure a b` for `0 < a` and `0 < b`. -/
theorem map_div_one_add_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaPrimeMeasure a b).map (fun y ↦ y / (1 + y)) =
      betaMeasure a b := by
  rw [TauCeti.Probability.betaPrimeMeasure_eq_map ha hb,
    Measure.map_map (by fun_prop) (TauCeti.Probability.measurable_fisherSnedecorMap 2 2)]
  have hcomp :
      ((fun y : ℝ ↦ y / (1 + y)) ∘ TauCeti.Probability.fisherSnedecorMap 2 2) =ᵐ[betaMeasure a b]
        id := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with u hu
    simp only [Function.comp_apply, id_eq, TauCeti.Probability.fisherSnedecorMap_def]
    field_simp [(sub_pos.mpr hu.2).ne']; ring
  rw [Measure.map_congr hcomp, Measure.map_id]

/-- Pushing `TauCeti.Probability.betaPrimeMeasure a b` forward along `y ↦ (1 / y) / (1 + 1 / y)`
gives `betaMeasure b a` for `0 < a` and `0 < b`. -/
theorem map_inv_one_add_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaPrimeMeasure a b).map (fun y ↦ (1 / y) / (1 + 1 / y)) =
      betaMeasure b a := by
  have heq : (fun y : ℝ ↦ (1 / y) / (1 + 1 / y)) = (fun z : ℝ ↦ z / (1 + z)) ∘ Inv.inv := by
    ext y; simp [one_div]
  rw [heq, ← Measure.map_map (by fun_prop) measurable_inv,
    map_inv_betaPrimeMeasure ha hb, map_div_one_add_betaPrimeMeasure hb ha]

/-- Pushing `betaMeasure b a` forward along `u ↦ (u / (1 - u))⁻¹` gives
`TauCeti.Probability.betaPrimeMeasure a b` for `0 < a` and `0 < b`. -/
theorem map_inv_div_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure b a).map (fun u ↦ (u / (1 - u))⁻¹) =
      TauCeti.Probability.betaPrimeMeasure a b := by
  have heq : (fun u : ℝ ↦ (u / (1 - u))⁻¹) =
      Inv.inv ∘ TauCeti.Probability.fisherSnedecorMap 2 2 := by
    ext u; simp [TauCeti.Probability.fisherSnedecorMap_def]
  rw [heq, ← Measure.map_map measurable_inv (TauCeti.Probability.measurable_fisherSnedecorMap 2 2),
    ← TauCeti.Probability.betaPrimeMeasure_eq_map hb ha, map_inv_betaPrimeMeasure hb ha]

/-- Reflection symmetry of $\mathrm{GB}_I$: pushing `generalizedBetaIMeasure p q r δ` forward
along `x ↦ 1 - x` yields `generalizedBetaIMeasure q p r δ⁻¹` for `0 < p`, `0 < q`, and
`0 < δ`. -/
theorem map_one_sub_generalizedBetaIMeasure {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    (generalizedBetaIMeasure p q r δ).map (fun x ↦ 1 - x) =
      generalizedBetaIMeasure q p r δ⁻¹ := by
  let _ : IsProbabilityMeasure (generalizedBetaIMeasure p q r δ) :=
    isProbabilityMeasure_generalizedBetaIMeasure r hp hq hδ
  have himg : (fun x : ℝ ↦ 1 - x) '' Ioo 0 1 = Ioo 0 1 := by
    rw [image_const_sub_Ioo, sub_zero, sub_self]
  have hinj : InjOn (fun x : ℝ ↦ 1 - x) (Ioo 0 1) := fun x _ y _ h ↦ by linarith
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Ioo 0 1) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).hasDerivWithinAt
  let N : ℝ := beta p q *
    (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
      ((1 - δ : ℝ) : ℂ)).re
  have hN : 0 < N := gbINorm_pos r hp hq hδ
  let C : ℝ := δ ^ r / N
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal
    (if 0 < u ∧ u < 1 then C * u ^ (q - 1) * (1 - u) ^ (p - 1) * (1 + (δ⁻¹ - 1) * u) ^ r else 0)
  have hweight :
      generalizedBetaIPDF p q r δ =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ ENNReal.ofReal |(-1 : ℝ)| * g (1 - x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hbase : 1 + (δ - 1) * x = δ * (1 + (δ⁻¹ - 1) * (1 - x)) := by field_simp [hδ.ne']; ring
    have hfac : 0 < 1 + (δ⁻¹ - 1) * (1 - x) := by
      have : 0 < 1 + (δ - 1) * x := by nlinarith [hx.1, hx.2]
      nlinarith [inv_pos.mpr hδ, show (1 : ℝ) + (δ⁻¹ - 1) * (1 - x) =
        δ⁻¹ * (1 + (δ - 1) * x) by field_simp [hδ.ne']; ring]
    dsimp only [g]
    rw [generalizedBetaIPDF_of_pos r hp hq hδ hx.1 hx.2, abs_neg, abs_one, ENNReal.ofReal_one,
      one_mul, ite_eq_left ⟨h1x, sub_lt_self 1 hx.1⟩]
    congr 1
    rw [sub_sub_cancel, hbase, Real.mul_rpow hδ.le hfac.le]
    dsimp only [C, N]; field_simp [hN.ne']
  have hmap : (generalizedBetaIMeasure p q r δ).map (fun x ↦ 1 - x) = volume.withDensity g := by
    rw [generalizedBetaIMeasure_eq_withDensity_restrict_Ioo]
    exact map_withDensity_eq_of_eq_zero measurableSet_Ioo measurableSet_Ioo hderiv hinj himg
      hweight fun u hu ↦ by
        dsimp only [g]; rw [ite_eq_right (by simpa using hu), ENNReal.ofReal_zero]
  exact generalizedBetaI_eq_of_withDensity_proportional hq hp (inv_pos.mpr hδ)
    (div_pos (Real.rpow_pos_of_pos hδ r) hN) hmap

private lemma mul_rpow_cancel_one {c : ℝ} (hc : 0 < c) (a : ℝ) :
    c * c ^ (-a) * c ^ (a - 1) = 1 := by
  calc
    c * c ^ (-a) * c ^ (a - 1) = c ^ (1 : ℝ) * c ^ (-a) * c ^ (a - 1) := by rw [Real.rpow_one]
    _ = c ^ (1 + -a + (a - 1)) := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]
    _ = 1 := by rw [show (1 : ℝ) + -a + (a - 1) = 0 by ring, Real.rpow_zero]

/-- Scaling `generalizedBetaIIMeasure ν p q γ` by `γ > 0` yields the explicit weighted Lebesgue
measure of $\mathrm{GB}_{II}((q - p) / 2, (p + q) / 2 - \nu, (p + q) / 2 + \nu; \gamma⁻¹)$,
without requiring `|ν| < (p + q) / 2`. -/
theorem map_mul_generalizedBetaIIMeasure_withDensity {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    (generalizedBetaIIMeasure ν p q γ).map (fun x ↦ γ * x) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (if 0 < y then
          (γ ^ (-(q + ν)) /
            (beta (q + ν) (p - ν) *
              (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
                ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re)) *
            y ^ (q + ν - 1) * (1 + γ⁻¹ * y) ^ (-(q - ν)) * (1 + y) ^ (-(p + ν))
        else 0)) := by
  let N : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  let C : ℝ := γ ^ (-(q + ν)) / N
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (if 0 < y then
      C * y ^ (q + ν - 1) * (1 + γ⁻¹ * y) ^ (-(q - ν)) * (1 + y) ^ (-(p + ν))
    else 0)
  have hweight :
      generalizedBetaIIPDF ν p q γ =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ ENNReal.ofReal |γ| * g (γ * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    dsimp only [g]
    rw [generalizedBetaIIPDF_of_pos hp hq hqν hνp hγ hx0, ← ENNReal.ofReal_mul (abs_nonneg γ),
      ite_eq_left (mul_pos hγ hx0)]
    congr 1
    rw [abs_of_pos hγ, show γ⁻¹ * (γ * x) = x by field_simp [hγ.ne'], Real.mul_rpow hγ.le hx0.le]
    have hγpow := mul_rpow_cancel_one hγ (q + ν)
    dsimp only [C, N]
    conv_lhs => rw [← one_mul (_ / N)]; lhs; rw [← hγpow]
    ring
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ γ * t) γ (Ioi 0) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul γ).hasDerivWithinAt
  rw [generalizedBetaIIMeasure_eq_withDensity_restrict_Ioi]
  exact map_withDensity_eq_of_eq_zero measurableSet_Ioi measurableSet_Ioi hderiv
    ((mul_right_injective₀ hγ.ne').injOn) (image_mul_left_Ioi_zero hγ) hweight
    fun y hy ↦ by rw [ite_eq_right (by simpa using hy), ENNReal.ofReal_zero]

/-- Scaling symmetry of $\mathrm{GB}_{II}$: for `0 < p`, `0 < q`, `-q < ν < p`,
`-(p + q) / 2 < ν < (p + q) / 2`, and `0 < γ`, pushing `generalizedBetaIIMeasure ν p q γ`
forward along `x ↦ γ * x` yields
`generalizedBetaIIMeasure ((q - p) / 2) ((p + q) / 2 - ν) ((p + q) / 2 + ν) γ⁻¹`.

The hypothesis `-(p + q) / 2 < ν ∧ ν < (p + q) / 2` ensures positivity of the target shape
parameters `(p + q) / 2 - ν` and `(p + q) / 2 + ν` (see
`ProbabilityTheory.map_mul_generalizedBetaIIMeasure_counterexample` for sharpness). -/
theorem map_mul_generalizedBetaIIMeasure {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p)
    (hν_low : -(p + q) / 2 < ν) (hν_high : ν < (p + q) / 2) (hγ : 0 < γ) :
    (generalizedBetaIIMeasure ν p q γ).map (fun x ↦ γ * x) =
      generalizedBetaIIMeasure ((q - p) / 2) ((p + q) / 2 - ν) ((p + q) / 2 + ν) γ⁻¹ := by
  let _ : IsProbabilityMeasure (generalizedBetaIIMeasure ν p q γ) :=
    isProbabilityMeasure_generalizedBetaIIMeasure hp hq hqν hνp hγ
  let N : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  have hN : 0 < N := gbIINorm_pos hqν hνp hγ
  let C : ℝ := γ ^ (-(q + ν)) / N
  have hμ := map_mul_generalizedBetaIIMeasure_withDensity hp hq hqν hνp hγ
  refine generalizedBetaII_eq_of_withDensity_proportional (C := C)
    (by linarith) (by linarith) (by linarith) (by linarith) (inv_pos.mpr hγ)
    (div_pos (Real.rpow_pos_of_pos hγ _) hN) ?_
  rw [hμ]
  congr 1; ext y
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, ite_eq_left hy]
    congr 1
    rw [show (p + q) / 2 + ν + (q - p) / 2 - 1 = q + ν - 1 by ring,
      show -((p + q) / 2 - ν + (q - p) / 2) = -(q - ν) by ring,
      show -((p + q) / 2 + ν - (q - p) / 2) = -(p + ν) by ring]
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- Scaled inversion symmetry of $\mathrm{GB}_{II}$: pushing `generalizedBetaIIMeasure ν p q γ`
forward along the involution `x ↦ (γ * x)⁻¹` gives `generalizedBetaIIMeasure (-ν) q p γ` for all
valid parameters `0 < p`, `0 < q`, `-q < ν < p`, and `0 < γ`. -/
theorem map_inv_mul_generalizedBetaIIMeasure {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    (generalizedBetaIIMeasure ν p q γ).map (fun x ↦ (γ * x)⁻¹) =
      generalizedBetaIIMeasure (-ν) q p γ := by
  let _ : IsProbabilityMeasure (generalizedBetaIIMeasure ν p q γ) :=
    isProbabilityMeasure_generalizedBetaIIMeasure hp hq hqν hνp hγ
  let N : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re
  have hN : 0 < N := gbIINorm_pos hqν hνp hγ
  let C : ℝ := γ ^ (-(2 * ν)) / N
  let φ : ℝ → ℝ := fun x ↦ (γ * x)⁻¹
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ inv_pos.mpr (mul_pos hγ hx), fun hy ↦ ?_⟩
    refine ⟨(γ * y)⁻¹, inv_pos.mpr (mul_pos hγ hy), ?_⟩
    dsimp only [φ]; rw [mul_inv_rev, inv_inv, mul_comm γ y, mul_inv_cancel_right₀ hγ.ne']
  have hinj : InjOn φ (Ioi 0) := fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hγ.ne' (inv_inj.mp h)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-(γ * x ^ 2)⁻¹) (Ioi 0) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ γ * t) γ x := by
      simpa using (hasDerivAt_id x).const_mul γ
    refine (hlin.inv (mul_pos hγ hx).ne').hasDerivWithinAt.congr_deriv ?_
    field_simp [hγ.ne', (ne_of_gt hx)]
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (if 0 < y then
      C * y ^ (p + (-ν) - 1) * (1 + γ * y) ^ (-(q + (-ν))) * (1 + y) ^ (-(p - (-ν)))
    else 0)
  have hweight :
      generalizedBetaIIPDF ν p q γ =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ ENNReal.ofReal |-(γ * x ^ 2)⁻¹| * g (φ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hγx : 0 < γ * x := mul_pos hγ hx0
    have h1x : 0 < 1 + x := by linarith
    have h1γx : 0 < 1 + γ * x := by positivity
    have hfac1 : 1 + γ * φ x = (1 + x) * x⁻¹ := by
      dsimp only [φ]; field_simp [hγ.ne', hx0.ne']; ring
    have hfac2 : 1 + φ x = (1 + γ * x) * (γ * x)⁻¹ := by
      dsimp only [φ]; field_simp [hγ.ne', hx0.ne']; ring
    dsimp only [g]
    rw [generalizedBetaIIPDF_of_pos hp hq hqν hνp hγ hx0,
      ← ENNReal.ofReal_mul (abs_nonneg _), ite_eq_left (inv_pos.mpr hγx)]
    congr 1
    rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hγ (sq_pos_of_pos hx0))), hfac1, hfac2]
    dsimp only [φ]
    rw [Real.inv_rpow hγx.le, Real.mul_rpow h1x.le (inv_pos.mpr hx0).le,
      Real.mul_rpow h1γx.le (inv_pos.mpr hγx).le, Real.inv_rpow hx0.le, Real.inv_rpow hγx.le,
      ← Real.rpow_neg hγx.le, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hγx.le,
      Real.mul_rpow hγ.le hx0.le, Real.mul_rpow hγ.le hx0.le,
      show (γ * x ^ (2 : ℕ))⁻¹ = γ ^ (-1 : ℝ) * x ^ (-2 : ℝ) by
        rw [mul_inv, Real.rpow_neg_one, inv_sq_eq_rpow_neg_two hx0]]
    have hγpow :
        γ ^ (-1 : ℝ) * γ ^ (-(2 * ν)) * γ ^ (-(p + (-ν) - 1)) * γ ^ (-(-(p - (-ν)))) = 1 := by
      rw [← Real.rpow_add hγ, ← Real.rpow_add hγ, ← Real.rpow_add hγ,
        show (-1 : ℝ) + -(2 * ν) + -(p + -ν - 1) + -(-(p - -ν)) = 0 by ring, Real.rpow_zero]
    have hxpow : x ^ (-2 : ℝ) * x ^ (-(p + (-ν) - 1)) * x ^ (-(-(q + (-ν)))) *
        x ^ (-(-(p - (-ν)))) = x ^ (q + ν - 1) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    dsimp only [C, N]
    rw [show -(p + ν) = -(p - -ν) by ring, show -(q - ν) = -(q + -ν) by ring, ← hxpow]
    conv_lhs => rw [← one_mul (_ / N)]; lhs; rw [← hγpow]
    ring
  have hmap : (generalizedBetaIIMeasure ν p q γ).map φ = volume.withDensity g := by
    rw [generalizedBetaIIMeasure_eq_withDensity_restrict_Ioi]
    exact map_withDensity_eq_of_eq_zero measurableSet_Ioi measurableSet_Ioi hderiv hinj himg
      hweight fun y hy ↦ by
        dsimp only [g]; rw [ite_eq_right (by simpa using hy), ENNReal.ofReal_zero]
  exact generalizedBetaII_eq_of_withDensity_proportional hq hp (by linarith) (by linarith) hγ
    (div_pos (Real.rpow_pos_of_pos hγ _) hN) hmap

/-- Inversion symmetry of $\mathrm{GB}_{II}$: pushing `generalizedBetaIIMeasure ν p q γ` forward
along `Inv.inv` yields
`generalizedBetaIIMeasure ((p - q) / 2) ((p + q) / 2 + ν) ((p + q) / 2 - ν) γ⁻¹` when
`0 < p`, `0 < q`, `-q < ν < p`, `-(p + q) / 2 < ν < (p + q) / 2`, and `0 < γ`. -/
theorem map_inv_generalizedBetaIIMeasure {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p)
    (hν_low : -(p + q) / 2 < ν) (hν_high : ν < (p + q) / 2) (hγ : 0 < γ) :
    (generalizedBetaIIMeasure ν p q γ).map Inv.inv =
      generalizedBetaIIMeasure ((p - q) / 2) ((p + q) / 2 + ν) ((p + q) / 2 - ν) γ⁻¹ := by
  have hcomp : Inv.inv = (fun y : ℝ ↦ γ * y) ∘ fun x : ℝ ↦ (γ * x)⁻¹ := by
    ext x; simp only [Function.comp_apply, mul_inv_rev]
    rw [mul_comm x⁻¹ γ⁻¹, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
  conv_lhs => rw [hcomp]
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    map_inv_mul_generalizedBetaIIMeasure hp hq hqν hνp hγ,
    map_mul_generalizedBetaIIMeasure hq hp (by linarith) (by linarith)
      (by linarith) (by linarith) hγ,
    show (p - q) / 2 = (p - q) / 2 from rfl,
    show (q + p) / 2 - -ν = (p + q) / 2 + ν by ring,
    show (q + p) / 2 + -ν = (p + q) / 2 - ν by ring]

/-- Odds-map pushforward from $\mathrm{GB}_I$ to $\mathrm{GB}_{II}$: for `0 < p`, `0 < q`,
`-q < ν < p`, and `0 < δ`, pushing `generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ` forward
along `u ↦ δ * (u / (1 - u))` yields `generalizedBetaIIMeasure ν p q δ⁻¹`. -/
theorem map_mul_div_one_sub_generalizedBetaIMeasure {ν p q δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hδ : 0 < δ) :
    (generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ).map (fun u ↦ δ * (u / (1 - u))) =
      generalizedBetaIIMeasure ν p q δ⁻¹ := by
  have hp₁ : 0 < q + ν := by linarith
  have hq₁ : 0 < p - ν := by linarith
  let _ : IsProbabilityMeasure (generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ) :=
    isProbabilityMeasure_generalizedBetaIMeasure (ν - q) hp₁ hq₁ hδ
  let N₁ : ℝ := beta (q + ν) (p - ν) *
    (PaperLib.Complex.ordinaryHypergeometricCut ((-(ν - q) : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
      (((q + ν) + (p - ν) : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ)).re
  have hN₁ : 0 < N₁ := gbINorm_pos (ν - q) hp₁ hq₁ hδ
  let C : ℝ := δ ^ (-(q + ν)) / N₁
  let φ : ℝ → ℝ := fun u ↦ δ * (u / (1 - u))
  have himg : φ '' Ioo 0 1 = Ioi 0 := by
    have h0 : (fun u : ℝ ↦ u / (1 - u)) '' Ioo 0 1 = Ioi 0 := by
      rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
    rw [show φ = (fun y : ℝ ↦ δ * y) ∘ (fun u : ℝ ↦ u / (1 - u)) from rfl,
      image_comp, h0, image_mul_left_Ioi_zero hδ]
  have hinj : InjOn φ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ h ↦
    (TauCeti.strictMonoOn_div_one_sub.mono Ioo_subset_Iio_self).injOn hu₁ hu₂
      (mul_left_cancel₀ hδ.ne' h)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (δ * ((1 - u) ^ 2)⁻¹) (Ioo 0 1) u := fun u hu ↦
    ((TauCeti.hasDerivAt_div_one_sub hu.2.ne).const_mul δ).hasDerivWithinAt
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (if 0 < x then
      C * x ^ (q + ν - 1) * (1 + δ⁻¹ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν))
    else 0)
  have hweight :
      generalizedBetaIPDF (q + ν) (p - ν) (ν - q) δ =ᵐ[volume.restrict (Ioo 0 1)]
        fun u ↦ ENNReal.ofReal |δ * ((1 - u) ^ 2)⁻¹| * g (φ u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1δu : 0 < 1 + (δ - 1) * u := by nlinarith [hu.1, hu.2]
    have hfac1 : 1 + δ⁻¹ * φ u = (1 - u)⁻¹ := by
      dsimp only [φ]; field_simp [hδ.ne', h1u.ne']; ring
    have hfac2 : 1 + φ u = (1 + (δ - 1) * u) / (1 - u) := by
      dsimp only [φ]; field_simp [h1u.ne']; ring
    dsimp only [g]
    rw [generalizedBetaIPDF_of_pos (ν - q) hp₁ hq₁ hδ hu0 hu.2,
      ← ENNReal.ofReal_mul (abs_nonneg _), ite_eq_left (mul_pos hδ (div_pos hu0 h1u))]
    congr 1
    rw [abs_of_pos (mul_pos hδ (inv_pos.mpr (sq_pos_of_pos h1u))), hfac1, hfac2]
    dsimp only [φ]
    rw [Real.mul_rpow hδ.le (div_pos hu0 h1u).le, Real.div_rpow hu0.le h1u.le,
      Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le, neg_neg, Real.div_rpow h1δu.le h1u.le,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg h1u.le,
      ← Real.rpow_neg h1u.le, neg_neg, inv_sq_eq_rpow_neg_two h1u]
    have hδpow := mul_rpow_cancel_one hδ (q + ν)
    have h1upow : (1 - u) ^ (-2 : ℝ) * (1 - u) ^ (-(q + ν - 1)) * (1 - u) ^ (p + ν) *
        (1 - u) ^ (q - ν) = (1 - u) ^ (p - ν - 1) := by
      rw [← Real.rpow_add h1u, ← Real.rpow_add h1u, ← Real.rpow_add h1u]; congr 1; ring
    dsimp only [C, N₁]
    rw [← div_eq_mul_inv _ N₁, show -(q - ν) = ν - q by ring, ← h1upow]
    conv_lhs => rw [← one_mul (_ / N₁)]; lhs; rw [← hδpow]
    ring
  have hmap : (generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ).map φ = volume.withDensity g := by
    rw [generalizedBetaIMeasure_eq_withDensity_restrict_Ioo]
    exact map_withDensity_eq_of_eq_zero measurableSet_Ioo measurableSet_Ioi hderiv hinj himg
      hweight fun x hx ↦ by
        dsimp only [g]; rw [ite_eq_right (by simpa using hx), ENNReal.ofReal_zero]
  exact generalizedBetaII_eq_of_withDensity_proportional hp hq hqν hνp (inv_pos.mpr hδ)
    (div_pos (Real.rpow_pos_of_pos hδ _) hN₁) hmap

/-- Odds-map pushforward from $\mathrm{GB}_{II}$ to $\mathrm{GB}_I$: for `0 < p`, `0 < q`,
`-q < ν < p`, and `0 < δ`, pushing `generalizedBetaIIMeasure ν p q δ⁻¹` forward along
`x ↦ (x / δ) / (1 + x / δ)` yields `generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ`. -/
theorem map_div_add_generalizedBetaIIMeasure {ν p q δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hδ : 0 < δ) :
    (generalizedBetaIIMeasure ν p q δ⁻¹).map (fun x ↦ (x / δ) / (1 + x / δ)) =
      generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ := by
  rw [← map_mul_div_one_sub_generalizedBetaIMeasure hp hq hqν hνp hδ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      ((fun x : ℝ ↦ (x / δ) / (1 + x / δ)) ∘ fun u : ℝ ↦ δ * (u / (1 - u))) =ᵐ[
          generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ]
        id := by
    filter_upwards [ae_mem_Ioo_generalizedBetaIMeasure (q + ν) (p - ν) (ν - q) δ] with u hu
    simp only [Function.comp_apply, id_eq]
    field_simp [hδ.ne', (sub_pos.mpr hu.2).ne']; ring
  rw [Measure.map_congr hcomp, Measure.map_id]

end Pushforwards

/-! ### 4. Concrete Separation and Specialization Witnesses -/

section Witnesses

/-- Separation witness showing that `ProbabilityTheory.betaPrimeMeasure_eq_iff` distinguishes
asymmetric shape parameters `(1, 2)` and `(2, 1)`. -/
theorem betaPrimeMeasure_one_two_ne_two_one :
    TauCeti.Probability.betaPrimeMeasure 1 2 ≠ TauCeti.Probability.betaPrimeMeasure 2 1 := by
  intro h
  have h' := (betaPrimeMeasure_eq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp h
  norm_num at h'

/-- Concrete specialization witness: $\mathrm{GB}_I(1, 1, 0; 2) = \mathrm{Beta}(1, 1)$. -/
theorem generalizedBetaIMeasure_one_one_zero_two :
    generalizedBetaIMeasure 1 1 0 2 = betaMeasure 1 1 :=
  generalizedBetaIMeasure_zero_exp_eq_betaMeasure (p := 1) (q := 1) (δ := 2)
    zero_lt_one zero_lt_one zero_lt_two

/-- Concrete specialization witness:
$\mathrm{GB}_{II}(0, 1, 1; 1) = \mathrm{Beta}'(1, 1)$. -/
theorem generalizedBetaIIMeasure_zero_one_one_one :
    generalizedBetaIIMeasure 0 1 1 1 = TauCeti.Probability.betaPrimeMeasure 1 1 := by
  simp

/-- Sharpness witness for `ProbabilityTheory.map_mul_generalizedBetaIIMeasure`: when
`ν = 90`, `p = 100`, `q = 1`, and `γ = 2`, the standing conditions `0 < p`, `0 < q`, `-q < ν < p`,
and `0 < γ` hold, yet `(p + q) / 2 - ν < 0`, so the totalized target measure vanishes whereas the
scaled pushforward is a probability measure. -/
theorem map_mul_generalizedBetaIIMeasure_counterexample :
    (generalizedBetaIIMeasure 90 100 1 2).map (fun x ↦ 2 * x) ≠
      generalizedBetaIIMeasure ((1 - 100) / 2) ((100 + 1) / 2 - 90) ((100 + 1) / 2 + 90) 2⁻¹ := by
  intro h
  have hprob : IsProbabilityMeasure (generalizedBetaIIMeasure 90 100 1 2) :=
    isProbabilityMeasure_generalizedBetaIIMeasure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hrhs : generalizedBetaIIMeasure ((1 - 100) / 2) ((100 + 1) / 2 - 90)
      ((100 + 1) / 2 + 90) 2⁻¹ = 0 :=
    generalizedBetaIIMeasure_of_not_pos (by norm_num)
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h
  rw [hrhs, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    hprob.measure_univ, FunLike.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

end Witnesses

end ProbabilityTheory

end
