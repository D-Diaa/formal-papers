/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.MarkovKrein.CompactContinuity
public import PaperLib.Probability.Moments.MarkovKrein.GeneralizedStieltjes

import Mathlib.MeasureTheory.Measure.Portmanteau
import PaperLib.Probability.Moments.MarkovKrein.Identity

/-!
# Weak Closure of the Markov--Krein Transform

This module establishes the weak closure theorem for the Markov--Krein transform on
`HasFiniteLogMoment`: if a sequence `(ρ n)` of probability measures on `ℝ` with finite logarithmic
moment has Markov--Krein transforms `markovKreinTransform c (ρ n)` converging weakly to a
probability measure `η`, then there exists a unique `ρ₀` with finite logarithmic moment such that
`markovKreinTransform c ρ₀ = η` and `ρ n` converges weakly to `ρ₀`, formalized under standard Lean
axioms.

As corollaries, we derive weak closure on half-lines `[a, ∞)` (in particular `ℝ_+ = [0, ∞)`), an
if-and-only-if characterization of `HasFiniteLogMoment` via weak convergence of symmetrically
clipped Markov--Krein transforms, and concrete `[Nontrivial]` sharpness witnesses.

## Main results

* `PaperLib.ProbabilityTheory.genStieltjesTransform_ne_zero_of_tendsto_markovKreinProbMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_resolventTransform_of_tendsto_markovKreinProbMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_mul_I_mul_logDeriv_genStieltjesTransform`:
  Hurwitz non-vanishing, resolvent convergence, and imaginary-axis logarithmic-derivative
  asymptotic on `{z : ℂ | 0 < z.im}`.
* `PaperLib.ProbabilityTheory.existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure`,
  `PaperLib.ProbabilityTheory.existsUnique_tendsto_of_tendsto_markovKreinProbMeasure`,
  `PaperLib.ProbabilityTheory.existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinTransform`,
  `PaperLib.ProbabilityTheory`'s
  `existsUnique_hasFiniteLogMoment_Ici_of_tendsto_markovKreinProbMeasure`:
  weak closure of the Markov--Krein transform on `HasFiniteLogMoment` and on half-lines `[a, ∞)`.
* `PaperLib.ProbabilityTheory.tendsto_map_clipSymm_probabilityMeasure` and
  `PaperLib.ProbabilityTheory`'s
  `hasFiniteLogMoment_and_eq_of_tendsto_markovKreinProbMeasure_map_clipSymm` and
  `hasFiniteLogMoment_iff_exists_tendsto_markovKreinProbMeasure_map_clipSymm`:
  weak convergence of symmetric clippings and exact weak-closure characterization of
  `HasFiniteLogMoment`.
* `PaperLib.ProbabilityTheory.not_exists_tendsto_markovKreinProbMeasure_dirac_nat` and
  `PaperLib.ProbabilityTheory`'s
  `not_exists_tendsto_markovKreinProbMeasure_expTwoPowMeasure_clipSymm`:
  concrete `[Nontrivial]` escaping-mass and heavy-tailed sharpness witnesses.

## Implementation notes

tex` for a companion exposition
with Two-Anchor `\lean{...}` cross-references. All results in this module use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, Transl. Math.
  Monogr. **50**, Amer. Math. Soc., 1977, doi:10.1090/mmono/050.
* N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*, Soc.
  Indust. Appl. Math., 2020, doi:10.1137/1.9781611976397.
* D. M. Cifarelli and E. Regazzini, *Distribution Functions of Means of a Dirichlet Process*,
  Ann. Statist. **18** (1990), 429--442, doi:10.1214/aos/1176347509.
* J. S. Geronimo and T. P. Hill, *Necessary and sufficient condition that the limit of Stieltjes
  transforms is a Stieltjes transform*, J. Approx. Theory **121** (2003), 54--60,
  doi:10.1016/s0021-9045(02)00042-4.
* A. Lijoi and E. Regazzini, *Means of a Dirichlet process and multiple hypergeometric functions*,
  Ann. Probab. **32** (2004), 1469--1495, doi:10.1214/009117904000000270.
-/

public section

noncomputable section

open Complex Filter _root_.MeasureTheory _root_.ProbabilityTheory Set PaperLib.MeasureTheory
open scoped BoundedContinuousFunction ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Hurwitz non-vanishing, resolvent convergence, and imaginary-axis asymptotics -/

section AnalyticLimit

/-- If `markovKreinProbMeasure hc (hρ i)` converges weakly to `η` along a nontrivial filter `l`,
then `genStieltjesTransform c η` never vanishes on `{z : ℂ | 0 < z.im}`. -/
theorem genStieltjesTransform_ne_zero_of_tendsto_markovKreinProbMeasure {ι : Type*} {l : Filter ι}
    [l.NeBot] {c : ℝ} (hc : 0 < c) {ρ : ι → Measure ℝ} (hρ : ∀ i, HasFiniteLogMoment (ρ i))
    {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun i ↦ markovKreinProbMeasure hc (hρ i)) l (𝓝 η)) :
    ∀ z : ℂ, 0 < z.im → genStieltjesTransform c (η : Measure ℝ) z ≠ 0 := by
  refine genStieltjesTransform_ne_zero_of_tendstoLocallyUniformlyOn hc.le
    (F := fun i z ↦ genStieltjesTransform c (markovKreinProbMeasure hc (hρ i) : Measure ℝ) z)
    (Eventually.of_forall fun _ ↦ differentiableOn_genStieltjesTransform hc.le)
    (PaperLib.MeasureTheory.ProbabilityMeasure.tendstoLocallyUniformlyOn_genStieltjesTransform
      hlim hc.le) ?_
  exact Filter.Frequently.of_forall fun i z hz ↦ by
    rw [coe_markovKreinProbMeasure]
    exact genStieltjesTransform_markovKreinTransform_ne_zero hc (hρ i) hz

/-- If `markovKreinProbMeasure hc (hρ i)` converges weakly to `η` along a nontrivial filter `l`,
then `resolventTransform (ρ i) z` converges pointwise on `{z : ℂ | 0 < z.im}` to
`c⁻¹ * (deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z)`. -/
theorem tendsto_resolventTransform_of_tendsto_markovKreinProbMeasure {ι : Type*} {l : Filter ι}
    [l.NeBot] {c : ℝ} (hc : 0 < c) {ρ : ι → Measure ℝ} (hρ : ∀ i, HasFiniteLogMoment (ρ i))
    {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun i ↦ markovKreinProbMeasure hc (hρ i)) l (𝓝 η))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i ↦ resolventTransform (ρ i) z) l
      (𝓝 ((c : ℂ)⁻¹ * (deriv (genStieltjesTransform c (η : Measure ℝ)) z /
        genStieltjesTransform c (η : Measure ℝ) z))) := by
  have hG_ne := genStieltjesTransform_ne_zero_of_tendsto_markovKreinProbMeasure hc hρ hlim z hz
  have hG_lim : Tendsto
      (fun i ↦ genStieltjesTransform c (markovKreinProbMeasure hc (hρ i) : Measure ℝ) z) l
      (𝓝 (genStieltjesTransform c (η : Measure ℝ) z)) :=
    (PaperLib.MeasureTheory.ProbabilityMeasure.tendstoLocallyUniformlyOn_genStieltjesTransform
      hlim hc.le).tendsto_at hz
  have hG'_lim : Tendsto
      (fun i ↦ deriv (genStieltjesTransform c (markovKreinProbMeasure hc (hρ i) : Measure ℝ)) z) l
      (𝓝 (deriv (genStieltjesTransform c (η : Measure ℝ)) z)) :=
    (PaperLib.MeasureTheory.ProbabilityMeasure.tendstoLocallyUniformlyOn_deriv_genStieltjesTransform
      hlim hc.le).tendsto_at hz
  have hquot := (hG'_lim.div hG_lim hG_ne).const_mul ((c : ℂ)⁻¹)
  refine hquot.congr fun i ↦ ?_
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  dsimp only [Pi.div_def]
  rw [coe_markovKreinProbMeasure,
    logDeriv_genStieltjesTransform_markovKreinTransform hc (hρ i) hz, inv_mul_cancel_left₀ hc_ne]

/-- Imaginary-axis asymptotic for the normalized logarithmic derivative of
`genStieltjesTransform c η`: for `0 < c` and any probability measure `η` on `ℝ`,
`(i y) * (c⁻¹ * G'(i y) / G(i y)) → -1` as `y → +∞`. -/
theorem tendsto_mul_I_mul_logDeriv_genStieltjesTransform {c : ℝ} (hc : 0 < c) {η : Measure ℝ}
    [IsProbabilityMeasure η] :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * I * ((c : ℂ)⁻¹ *
        (deriv (genStieltjesTransform c η) ((y : ℂ) * I) /
          genStieltjesTransform c η ((y : ℂ) * I))))
      atTop (𝓝 (-1)) := by
  have hnum := tendsto_cpow_mul_deriv_genStieltjesTransform (τ := η) hc.le
  have hden := tendsto_cpow_mul_genStieltjesTransform (τ := η) hc.le
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hlim : Tendsto
      (fun y : ℝ ↦ (c : ℂ)⁻¹ *
        ((((y : ℂ) * I) ^ ((c + 1 : ℝ) : ℂ) * deriv (genStieltjesTransform c η) ((y : ℂ) * I)) /
          (((y : ℂ) * I) ^ (c : ℂ) * genStieltjesTransform c η ((y : ℂ) * I))))
      atTop (𝓝 (-1)) := by
    have hq := (hnum.div hden one_ne_zero).const_mul ((c : ℂ)⁻¹)
    rwa [div_one, mul_neg, inv_mul_cancel₀ hc_ne] at hq
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  set a : ℂ := (y : ℂ) * I
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hpow_ne : a ^ (c : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha]; exact Complex.exp_ne_zero _
  have hpow_add : a ^ ((c + 1 : ℝ) : ℂ) = a ^ (c : ℂ) * a := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ ha, Complex.cpow_one]
  rw [hpow_add, mul_assoc, mul_div_mul_left _ _ hpow_ne]
  ring

end AnalyticLimit

/-! ### Weak closure of the Markov--Krein transform -/

section WeakClosure

/-- **Weak closure of the Markov--Krein transform on `HasFiniteLogMoment`.**
If `0 < c`, `ρ : ℕ → Measure ℝ` satisfies `HasFiniteLogMoment (ρ n)` for every `n`, and
`markovKreinProbMeasure hc (hρ n)` converges weakly to a probability measure `η`, then there exists
a unique measure `ρ₀ : Measure ℝ` with `HasFiniteLogMoment ρ₀` such that
`markovKreinTransform c ρ₀ = η` and `ρ n` converges weakly to `ρ₀`. -/
theorem existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure
    {c : ℝ} (hc : 0 < c) {ρ : ℕ → Measure ℝ} (hρ : ∀ n, HasFiniteLogMoment (ρ n))
    {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η)) :
    ∃! ρ₀ : Measure ℝ, ∃ hρ₀ : HasFiniteLogMoment ρ₀,
      markovKreinTransform c ρ₀ = (η : Measure ℝ) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦ (⟨ρ n, (hρ n).isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) atTop
        (𝓝 (⟨ρ₀, hρ₀.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c (η : Measure ℝ) z ≠ 0 :=
    genStieltjesTransform_ne_zero_of_tendsto_markovKreinProbMeasure hc hρ hlim
  let m : ℂ → ℂ := fun z ↦ (c : ℂ)⁻¹ *
    (deriv (genStieltjesTransform c (η : Measure ℝ)) z /
      genStieltjesTransform c (η : Measure ℝ) z)
  let ρs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨ρ n, (hρ n).isProbabilityMeasure⟩
  have hm_conv : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop (𝓝 (m z)) :=
    fun z hz ↦ tendsto_resolventTransform_of_tendsto_markovKreinProbMeasure hc hρ hlim hz
  have hm_asymp : Tendsto (fun y : ℝ ↦ (y : ℂ) * I * m ((y : ℂ) * I)) atTop (𝓝 (-1)) :=
    tendsto_mul_I_mul_logDeriv_genStieltjesTransform hc
  obtain ⟨ρ_pm, ⟨hρ_tendsto, hm_eq⟩, _⟩ :=
    PaperLib.MeasureTheory.ProbabilityMeasure.existsUnique_tendsto_of_tendsto_resolventTransform
      hm_conv hm_asymp
  have hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c (η : Measure ℝ)) z /
          genStieltjesTransform c (η : Measure ℝ) z =
        (c : ℂ) * resolventTransform (ρ_pm : Measure ℝ) z := fun z hz ↦ by
    have hm_z := congrArg ((c : ℂ) * ·) (hm_eq z hz)
    dsimp only [m] at hm_z
    rwa [mul_inv_cancel_left₀ hc_ne] at hm_z
  have hρ_log : HasFiniteLogMoment (ρ_pm : Measure ℝ) :=
    hasFiniteLogMoment_iff.mpr
      ⟨ρ_pm.prop, integrable_log_one_add_abs_of_genStieltjesTransform hc hne hlogderiv⟩
  have hη_eq : markovKreinTransform c (ρ_pm : Measure ℝ) = (η : Measure ℝ) :=
    (eq_markovKreinTransform_of_logDeriv_genStieltjesTransform hc hρ_log hne hlogderiv).symm
  refine ⟨(ρ_pm : Measure ℝ), ⟨hρ_log, hη_eq, hρ_tendsto⟩, ?_⟩
  rintro ν ⟨hν_log, hν_eq, -⟩
  exact markovKreinTransform_injective hc hν_log hρ_log (hν_eq.trans hη_eq.symm)

/-- **Bundled `ProbabilityMeasure ℝ` weak closure of the Markov--Krein transform.**
If `0 < c`, `ρs : ℕ → ProbabilityMeasure ℝ` satisfies `HasFiniteLogMoment (ρs n)` for every `n`,
and `markovKreinProbMeasure hc (hρ n)` converges weakly to `η`, then there exists a unique
`ρ₀ : ProbabilityMeasure ℝ` with `HasFiniteLogMoment ρ₀`, `markovKreinProbMeasure hc hρ₀ = η`,
and `Tendsto ρs atTop (𝓝 ρ₀)`. -/
theorem existsUnique_tendsto_of_tendsto_markovKreinProbMeasure
    {c : ℝ} (hc : 0 < c) {ρs : ℕ → ProbabilityMeasure ℝ}
    (hρ : ∀ n, HasFiniteLogMoment (ρs n : Measure ℝ)) {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η)) :
    ∃! ρ₀ : ProbabilityMeasure ℝ, ∃ hρ₀ : HasFiniteLogMoment (ρ₀ : Measure ℝ),
      markovKreinProbMeasure hc hρ₀ = η ∧ Tendsto ρs atTop (𝓝 ρ₀) := by
  obtain ⟨ρ₀, ⟨hρ₀, hmk, htend⟩, huniq⟩ :=
    existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc hρ hlim
  refine ⟨⟨ρ₀, hρ₀.isProbabilityMeasure⟩, ⟨hρ₀, Subtype.ext hmk, htend⟩, ?_⟩
  rintro ν ⟨hν_log, hν_mk, hν_tend⟩
  have hν_val : markovKreinTransform c (ν : Measure ℝ) = (η : Measure ℝ) := by
    rw [← coe_markovKreinProbMeasure hc hν_log, hν_mk]
  exact Subtype.ext (huniq (ν : Measure ℝ) ⟨hν_log, hν_val, hν_tend⟩)

/-- **Unbundled weak closure of `markovKreinTransform`.**
Convenience formulation for any sequence `ηs : ℕ → ProbabilityMeasure ℝ` whose underlying measures
equal `markovKreinTransform c (ρ n)` and which converges weakly to `η`. -/
theorem existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinTransform
    {c : ℝ} (hc : 0 < c) {ρ : ℕ → Measure ℝ} (hρ : ∀ n, HasFiniteLogMoment (ρ n))
    {ηs : ℕ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    (hηs : ∀ n, (ηs n : Measure ℝ) = markovKreinTransform c (ρ n))
    (hlim : Tendsto ηs atTop (𝓝 η)) :
    ∃! ρ₀ : Measure ℝ, ∃ hρ₀ : HasFiniteLogMoment ρ₀,
      markovKreinTransform c ρ₀ = (η : Measure ℝ) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦ (⟨ρ n, (hρ n).isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) atTop
        (𝓝 (⟨ρ₀, hρ₀.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
  have hlim' : Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η) :=
    hlim.congr fun n ↦ Subtype.ext (hηs n)
  exact existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc hρ hlim'

/-- **Weak closure on half-lines `[a, ∞)` (in particular `ℝ_+ = [0, ∞)`).**
If `0 < c`, `ρ : ℕ → Measure ℝ` satisfies `HasFiniteLogMoment (ρ n)` and `ρ n (Ici a)ᶜ = 0` for
every `n`, and `markovKreinProbMeasure hc (hρ n)` converges weakly to `η`, then the unique weak
limit `ρ₀` also satisfies `ρ₀ (Ici a)ᶜ = 0`. -/
theorem existsUnique_hasFiniteLogMoment_Ici_of_tendsto_markovKreinProbMeasure
    {c : ℝ} (hc : 0 < c) {a : ℝ} {ρ : ℕ → Measure ℝ} (hρ : ∀ n, HasFiniteLogMoment (ρ n))
    (hsupp : ∀ n, ρ n (Ici a)ᶜ = 0) {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η)) :
    ∃! ρ₀ : Measure ℝ, ∃ hρ₀ : HasFiniteLogMoment ρ₀,
      ρ₀ (Ici a)ᶜ = 0 ∧
      markovKreinTransform c ρ₀ = (η : Measure ℝ) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦ (⟨ρ n, (hρ n).isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) atTop
        (𝓝 (⟨ρ₀, hρ₀.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨ρ₀, ⟨hρ₀, hmk, htend⟩, huniq⟩ :=
    existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc hρ hlim
  have hρ₀_supp : ρ₀ (Ici a)ᶜ = 0 := by
    have hle := _root_.MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend
      (G := (Ici a)ᶜ) isClosed_Ici.isOpen_compl
    simp only [_root_.MeasureTheory.ProbabilityMeasure.coe_mk, hsupp, liminf_const] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨ρ₀, ⟨hρ₀, hρ₀_supp, hmk, htend⟩, ?_⟩
  rintro ν ⟨hν_log, -, hν_mk, hν_tend⟩
  exact huniq ν ⟨hν_log, hν_mk, hν_tend⟩

end WeakClosure

/-! ### Symmetric clipping weak-closure criterion for `HasFiniteLogMoment` -/

section ClipSymmClosure

/-- For every probability measure `μ` on `ℝ`, the symmetrically clipped pushforwards
`μ.map (clipSymm R)` converge weakly to `μ` as `R → +∞`. -/
theorem tendsto_map_clipSymm_probabilityMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun R : ℝ ↦
        (⟨μ.map (clipSymm R),
          (HasFiniteLogMoment.map_clipSymm (μ := μ) R).isProbabilityMeasure⟩ :
          ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine _root_.MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x, f (clipSymm R x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun R ↦
        (f.continuous.comp (continuous_clipSymm R)).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ f.norm_coe_le_norm (clipSymm R x))
      (integrable_const ‖f‖)
      (ae_of_all _ fun x ↦ (f.continuous.tendsto x).comp (tendsto_clipSymm_atTop x))
  refine hlim.congr fun R ↦ ?_
  exact (integral_map (measurable_clipSymm R).aemeasurable f.continuous.aestronglyMeasurable).symm

/-- If the Markov--Krein transforms of the integer symmetric clippings `μ.map (clipSymm n)` of an
arbitrary probability measure `μ` converge weakly to `η`, then `μ` has finite logarithmic moment
and `markovKreinTransform c μ = η`. -/
theorem hasFiniteLogMoment_and_eq_of_tendsto_markovKreinProbMeasure_map_clipSymm
    {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} [IsProbabilityMeasure μ] {η : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n : ℕ ↦
        markovKreinProbMeasure hc (HasFiniteLogMoment.map_clipSymm (μ := μ) (n : ℝ)))
      atTop (𝓝 η)) :
    HasFiniteLogMoment μ ∧ markovKreinTransform c μ = (η : Measure ℝ) := by
  obtain ⟨ρ₀, ⟨hρ₀, hmk, htend⟩, -⟩ :=
    existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc
      (fun n : ℕ ↦ HasFiniteLogMoment.map_clipSymm (μ := μ) (n : ℝ)) hlim
  let ρs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨μ.map (clipSymm (n : ℝ)),
      (HasFiniteLogMoment.map_clipSymm (μ := μ) (n : ℝ)).isProbabilityMeasure⟩
  let ρ_pm : ProbabilityMeasure ℝ := ⟨ρ₀, hρ₀.isProbabilityMeasure⟩
  let μ_pm : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have htend' : Tendsto ρs atTop (𝓝 ρ_pm) := htend
  have hclip_lim : Tendsto ρs atTop (𝓝 μ_pm) :=
    (tendsto_map_clipSymm_probabilityMeasure (μ := μ)).comp tendsto_natCast_atTop_atTop
  have hpm_eq : ρ_pm = μ_pm := tendsto_nhds_unique htend' hclip_lim
  have hρ₀_eq : ρ₀ = μ := congrArg Subtype.val hpm_eq
  exact ⟨hρ₀_eq ▸ hρ₀, hρ₀_eq ▸ hmk⟩

/-- **Exact weak-closure characterization of `HasFiniteLogMoment`.**
For `0 < c` and any probability measure `μ` on `ℝ`, `μ` has finite logarithmic moment if and only if
the Markov--Krein transforms of its integer symmetric clippings `μ.map (clipSymm n)` admit a weak
limit in `ProbabilityMeasure ℝ`. -/
theorem hasFiniteLogMoment_iff_exists_tendsto_markovKreinProbMeasure_map_clipSymm
    {c : ℝ} (hc : 0 < c) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    HasFiniteLogMoment μ ↔
      ∃ η : ProbabilityMeasure ℝ,
        Tendsto (fun n : ℕ ↦
            markovKreinProbMeasure hc (HasFiniteLogMoment.map_clipSymm (μ := μ) (n : ℝ)))
          atTop (𝓝 η) := by
  refine ⟨fun hμ ↦ ⟨markovKreinProbMeasure hc hμ, ?_⟩, fun ⟨_, hlim⟩ ↦
    (hasFiniteLogMoment_and_eq_of_tendsto_markovKreinProbMeasure_map_clipSymm hc hlim).1⟩
  have hclip := (tendsto_markovKreinTransform_map_clipSymm hc hμ).comp tendsto_natCast_atTop_atTop
  refine hclip.congr fun n ↦ Subtype.ext rfl

end ClipSymmClosure

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/- Concrete `[Nontrivial]` positive weak-closure witness:
for `0 < c`, the non-constant Dirac sequence `ρ n = δ_{1 / (n + 1)}` has finite logarithmic
moment for every `n`, its Markov--Krein transforms converge weakly to `δ_0`, and the unique
weak-closure limit is `δ_0`. -/
example {c : ℝ} (hc : 0 < c) :
    let ρ : ℕ → Measure ℝ := fun n ↦ Measure.dirac (1 / ((n : ℝ) + 1))
    let hρ : ∀ n, HasFiniteLogMoment (ρ n) := fun n ↦
      hasFiniteLogMoment_dirac (1 / ((n : ℝ) + 1))
    let η : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    ρ 0 ≠ Measure.dirac 0 ∧
      Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η) ∧
      ∃! ρ₀ : Measure ℝ, ∃ hρ₀ : HasFiniteLogMoment ρ₀,
        markovKreinTransform c ρ₀ = (η : Measure ℝ) ∧
        Tendsto (β := ProbabilityMeasure ℝ)
          (fun n ↦ (⟨ρ n, (hρ n).isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) atTop
          (𝓝 (⟨ρ₀, hρ₀.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
  intro ρ hρ η
  have hne : ρ 0 ≠ Measure.dirac 0 := fun h ↦ by
    have heval := congrArg (fun ν : Measure ℝ ↦ ν ({0} : Set ℝ)) h
    simp [ρ] at heval
  have hmk_lim : Tendsto (fun n ↦ markovKreinProbMeasure hc (hρ n)) atTop (𝓝 η) := by
    have hdir := (tendsto_markovKreinTransform_dirac_inv_succ hc).2.2
    have hη_eq : markovKreinProbMeasure hc (hasFiniteLogMoment_dirac 0) = η :=
      Subtype.ext (markovKreinTransform_dirac hc 0)
    rwa [hη_eq] at hdir
  exact ⟨hne, hmk_lim,
    existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc hρ hmk_lim⟩

/-- **Escaping-mass sharpness witness.**
For `0 < c`, the sequence `ρ n = δ_n` satisfies `HasFiniteLogMoment (ρ n)` for every `n`, yet
`markovKreinProbMeasure hc (hasFiniteLogMoment_dirac (n : ℝ))` has no weak limit in
`ProbabilityMeasure ℝ`. -/
theorem not_exists_tendsto_markovKreinProbMeasure_dirac_nat {c : ℝ} (hc : 0 < c) :
    ¬ ∃ η : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ ↦ markovKreinProbMeasure hc (hasFiniteLogMoment_dirac (n : ℝ)))
        atTop (𝓝 η) := by
  rintro ⟨η, hlim⟩
  obtain ⟨ρ₀, ⟨hρ₀, -, htend⟩, -⟩ :=
    existsUnique_hasFiniteLogMoment_of_tendsto_markovKreinProbMeasure hc
      (fun n : ℕ ↦ hasFiniteLogMoment_dirac (n : ℝ)) hlim
  let _ := hρ₀.isProbabilityMeasure
  have hpos_den : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x ↦ by positivity
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      ((continuous_const.add (continuous_pow 2)).inv₀ fun x ↦ (hpos_den x).ne') 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos_den x).le)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  have hf_lim :=
    (_root_.MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) f
  have hzero : Tendsto (fun n : ℕ ↦ ∫ x, f x ∂Measure.dirac (n : ℝ)) atTop (𝓝 0) := by
    simp only [integral_dirac, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hden : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop <|
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hden
  have hint_zero : ∫ x, f x ∂ρ₀ = 0 := tendsto_nhds_unique hf_lim hzero
  have hae_zero : (f : ℝ → ℝ) =ᵐ[ρ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ inv_nonneg.mpr (hpos_den x).le)
      (f.integrable ρ₀)).mp hint_zero
  have hpos_ae : ∀ᵐ x ∂ρ₀, (f x : ℝ) ≠ 0 := ae_of_all _ fun x ↦ inv_ne_zero (hpos_den x).ne'
  obtain ⟨x, hx0, hxpos⟩ := (hae_zero.and hpos_ae).exists
  exact hxpos hx0

/-- **Heavy-tailed sharpness witness for the finite-log-moment boundary.**
For `0 < c`, the clipped probability measures `expTwoPowMeasure.map (clipSymm n)` belong to
`HasFiniteLogMoment` for every `n` and converge weakly to `expTwoPowMeasure`, yet their
Markov--Krein transforms have no weak limit in `ProbabilityMeasure ℝ` because `expTwoPowMeasure`
fails `HasFiniteLogMoment`. -/
theorem not_exists_tendsto_markovKreinProbMeasure_expTwoPowMeasure_clipSymm {c : ℝ} (hc : 0 < c) :
    ¬ ∃ η : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ ↦
          markovKreinProbMeasure hc
            (HasFiniteLogMoment.map_clipSymm (μ := expTwoPowMeasure) (n : ℝ)))
        atTop (𝓝 η) :=
  fun h ↦ not_hasFiniteLogMoment_expTwoPowMeasure <|
    (hasFiniteLogMoment_iff_exists_tendsto_markovKreinProbMeasure_map_clipSymm hc).mpr h

end Witnesses

end PaperLib.ProbabilityTheory
