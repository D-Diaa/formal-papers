/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Right-Continuous Bounded-Variation Functions and Hahn–Jordan Decompositions

This module develops the real-analytic and signed-measure interface for right-continuous functions
$G : \mathbb{R} \to \mathbb{R}$ of globally bounded variation on $\mathbb{R}$ vanishing at
$-\infty$, proved unconditionally under standard Lean axioms:

1. **Class `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot` and limits at $+\infty$**: right-hand
   limits `limAtTop`, vector-space closure (`zero`, `add`, `neg`, `sub`, `const_mul`), embedding of
   `ProbabilityTheory.IsCdf` (`isRightContBVZeroAtBot_of_isCdf`), Borel measurability
   (`IsRightContBVZeroAtBot.measurable`), and uniqueness from agreement on dense or co-countable
   subsets (`eq_of_eqOn_dense`, `eq_of_countable_compl`).
2. **Degenerate step distribution functions**: `PaperLib.ProbabilityTheory.stepCdf` coinciding with
   `ProbabilityTheory.cdf (Measure.dirac a)`, indicator evaluation (`stepCdf_apply_eq_ite`,
   `stepCdf_of_le`, `stepCdf_of_lt`), measurability, and CDF/BV membership.
3. **Signed Lebesgue–Stieltjes measures and variation functionals**: `signedStieltjesMeasure`,
   `totalVariationReal`, `prefixVariationReal`, interval evaluations on $(a, b]$, $(-\infty, x]$,
   and $\mathbb{R}$, linearity, variation bridges to `MeasureTheory.SignedMeasure.variation`,
   uniform pointwise bounds, monotonicity and $+\infty$-limit of `prefixVariationReal`, and
   positive `StieltjesFunction` compatibility for monotone functions.
4. **Monotone decompositions and Hahn–Jordan cumulative components**: `IsMonotoneBVDecomp`,
   total-variation upper bound (`IsMonotoneBVDecomp.totalVariationReal_le`), `hahnJordanPos`,
   `hahnJordanNeg`, decomposition identities, signed-measure identification, and non-monotone and
   constant-function separation results.

## Main definitions

* `PaperLib.ProbabilityTheory.limAtTop`: limit at $+\infty$ of $G : \mathbb{R} \to \mathbb{R}$ via
  `Filter.limUnder Filter.atTop`.
* `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot`: class of right-continuous functions of
  bounded variation on $\mathbb{R}$ vanishing at $-\infty$.
* `PaperLib.ProbabilityTheory.stepCdf`: degenerate Heaviside step distribution function at
  $a \in \mathbb{R}$.
* `PaperLib.ProbabilityTheory.signedStieltjesMeasure`: signed Lebesgue–Stieltjes Borel measure
  associated with a bounded-variation function on $\mathbb{R}$.
* `PaperLib.ProbabilityTheory.totalVariationReal`,
  `PaperLib.ProbabilityTheory.prefixVariationReal`: real-valued total variation on $\mathbb{R}$
  and prefix variation on $(-\infty, x]$.
* `PaperLib.ProbabilityTheory.IsMonotoneBVDecomp`, `PaperLib.ProbabilityTheory.hahnJordanPos`,
  `PaperLib.ProbabilityTheory.hahnJordanNeg`: monotone decompositions in `IsRightContBVZeroAtBot`
  and canonical Hahn–Jordan cumulative components.

## Main results

* `PaperLib.ProbabilityTheory.isRightContBVZeroAtBot_iff`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.tendsto_limAtTop`,
  `PaperLib.ProbabilityTheory.isRightContBVZeroAtBot_of_isCdf`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.eq_of_eqOn_dense`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.eq_of_countable_compl`: structural API,
  vector-space closure, CDF embedding, and dense/co-countable uniqueness.
* `PaperLib.ProbabilityTheory.stepCdf_apply_eq_ite`, `PaperLib.ProbabilityTheory.isCdf_stepCdf`,
  `PaperLib.ProbabilityTheory.isRightContBVZeroAtBot_stepCdf`: indicator formula and regularity of
  degenerate Dirac step CDFs.
* `PaperLib.ProbabilityTheory.signedStieltjesMeasure_Ioc`,
  `PaperLib.ProbabilityTheory.signedStieltjesMeasure_Iic`,
  `PaperLib.ProbabilityTheory.signedStieltjesMeasure_univ`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.eq_of_signedStieltjesMeasure_eq`,
  `PaperLib.ProbabilityTheory.variation_signedStieltjesMeasure_Iic`,
  `PaperLib.ProbabilityTheory.variation_signedStieltjesMeasure_univ`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.bv_prefixVariationReal`,
  `PaperLib.ProbabilityTheory.signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone`:
  Lebesgue–Stieltjes evaluations, uniqueness, variation-measure bridges, and Stieltjes
  compatibility.
* `PaperLib.ProbabilityTheory.IsMonotoneBVDecomp.totalVariationReal_le`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.eq_hahnJordanPos_sub_hahnJordanNeg`,
  `PaperLib.ProbabilityTheory
    .IsRightContBVZeroAtBot.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.isMonotoneBVDecomp_hahnJordan`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanPos`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanNeg`,
  `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.measurable`: Hahn–Jordan decomposition in
  `IsRightContBVZeroAtBot`, Borel measurability, and separation theorems.

## References

* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. L. Cohn, *Measure Theory: Second Edition*][cohn2013measure] (2013), Springer New York,
  doi:10.1007/978-1-4614-6956-8, ISBN 978-1-4614-6955-1.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed., John
  Wiley & Sons, Inc., New York, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer
  Nature Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

bounded variation, Stieltjes measure, cumulative distribution function, Hahn–Jordan decomposition
-/

public section

open Filter Function MeasureTheory _root_.ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Limit at `+∞` and class of right-continuous BV functions vanishing at `-∞` -/

/-- The limit at `+∞` of `G : ℝ → ℝ`, defined as `limUnder Filter.atTop G`. -/
noncomputable def limAtTop (G : ℝ → ℝ) : ℝ := limUnder Filter.atTop G

/-- Defining equation for `PaperLib.ProbabilityTheory.limAtTop`. -/
theorem limAtTop_def (G : ℝ → ℝ) : limAtTop G = limUnder Filter.atTop G := (rfl)

/-- Every bounded-variation function `G : ℝ → ℝ` on `ℝ` converges at `+∞` to `limAtTop G`. -/
theorem tendsto_limAtTop_of_boundedVariationOn {G : ℝ → ℝ} (hG : BoundedVariationOn G Set.univ) :
    Filter.Tendsto G Filter.atTop (nhds (limAtTop G)) :=
  hG.tendsto_atTop_limUnder

section BVClass

variable {G G₁ G₂ F : ℝ → ℝ}

/-- Membership in the class of right-continuous functions of bounded variation on `ℝ` vanishing at
`-∞`. -/
structure IsRightContBVZeroAtBot (G : ℝ → ℝ) : Prop where
  /-- Global bounded variation of `G` on `ℝ`. -/
  boundedVariationOn : BoundedVariationOn G Set.univ
  /-- Right-continuity of `G` at every real point. -/
  right_continuous : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x
  /-- Vanishing limit `lim_{x → -∞} G x = 0`. -/
  tendsto_atBot : Filter.Tendsto G Filter.atBot (nhds 0)

/-- Characterization of `PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_iff :
    IsRightContBVZeroAtBot G ↔ BoundedVariationOn G Set.univ ∧
      (∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) ∧ Filter.Tendsto G Filter.atBot (nhds 0) :=
  ⟨fun h ↦ ⟨h.boundedVariationOn, h.right_continuous, h.tendsto_atBot⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every function in `IsRightContBVZeroAtBot` converges to `limAtTop G` at `+∞`. -/
theorem IsRightContBVZeroAtBot.tendsto_limAtTop (hG : IsRightContBVZeroAtBot G) :
    Filter.Tendsto G Filter.atTop (nhds (limAtTop G)) :=
  tendsto_limAtTop_of_boundedVariationOn hG.boundedVariationOn

/-- The zero function belongs to `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.zero : IsRightContBVZeroAtBot (0 : ℝ → ℝ) :=
  ⟨by
    simp [BoundedVariationOn, eVariationOn.constant_on (s := Set.univ) (f := (0 : ℝ → ℝ))
      (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)],
    fun _ ↦ continuousWithinAt_const, tendsto_const_nhds⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise addition. -/
theorem IsRightContBVZeroAtBot.add (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) : IsRightContBVZeroAtBot (G₁ + G₂) :=
  ⟨h₁.boundedVariationOn.add h₂.boundedVariationOn,
    fun x ↦ (h₁.right_continuous x).add (h₂.right_continuous x),
    by
      change Tendsto (fun x ↦ G₁ x + G₂ x) atBot (nhds 0)
      simpa using h₁.tendsto_atBot.add h₂.tendsto_atBot⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise negation. -/
theorem IsRightContBVZeroAtBot.neg (hG : IsRightContBVZeroAtBot G) : IsRightContBVZeroAtBot (-G) :=
  ⟨by simpa [BoundedVariationOn] using hG.boundedVariationOn,
    fun x ↦ (hG.right_continuous x).neg,
    by
      change Tendsto (fun x ↦ -G x) atBot (nhds 0)
      simpa using hG.tendsto_atBot.neg⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise subtraction. -/
theorem IsRightContBVZeroAtBot.sub (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) : IsRightContBVZeroAtBot (G₁ - G₂) :=
  ⟨h₁.boundedVariationOn.sub h₂.boundedVariationOn,
    fun x ↦ (h₁.right_continuous x).sub (h₂.right_continuous x),
    by
      change Tendsto (fun x ↦ G₁ x - G₂ x) atBot (nhds 0)
      simpa using h₁.tendsto_atBot.sub h₂.tendsto_atBot⟩

/-- Closure of `IsRightContBVZeroAtBot` under scalar multiplication by `c : ℝ`. -/
theorem IsRightContBVZeroAtBot.const_mul (hG : IsRightContBVZeroAtBot G) (c : ℝ) :
    IsRightContBVZeroAtBot (fun x ↦ c * G x) :=
  ⟨(ContinuousLinearMap.lsmul ℝ ℝ c).lipschitzWith.comp_boundedVariationOn hG.boundedVariationOn,
    fun x ↦ (hG.right_continuous x).const_smul c,
    by simpa using hG.tendsto_atBot.const_mul c⟩

/-- Every cumulative distribution function belongs to `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_of_isCdf (hF : IsCdf F) : IsRightContBVZeroAtBot F :=
  ⟨(hF.monotone.monotoneOn Set.univ).boundedVariationOn fun x _ ↦ by
      rw [abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x,
    hF.continuousWithinAt_Ici, hF.tendsto_atBot⟩

/-- Right-continuity identifies `Function.rightLim G x` with `G x` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.rightLim_eq (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    Function.rightLim G x = G x := (hG.right_continuous x).rightLim_eq

/-- Vanishing at `-∞` gives `limUnder Filter.atBot G = 0` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.limUnder_atBot_eq_zero (hG : IsRightContBVZeroAtBot G) :
    limUnder Filter.atBot G = 0 := hG.tendsto_atBot.limUnder_eq

/-- Two functions in `IsRightContBVZeroAtBot` agreeing on a dense subset of `ℝ` are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_eqOn_dense (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) {S : Set ℝ} (hS : Dense S) (heq : Set.EqOn G₁ G₂ S) :
    G₁ = G₂ := by
  funext x
  have hne : (nhdsWithin x (S ∩ Set.Ioi x)).NeBot := nhdsWithin_neBot.mpr fun U hU ↦ by
    obtain ⟨a, b, ⟨hax, hxb⟩, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨y, hyI, hyS⟩ :=
      hS.inter_open_nonempty (Set.Ioo x b) isOpen_Ioo ⟨(x + b) / 2, by linarith, by linarith⟩
    exact ⟨y, habU ⟨hax.trans hyI.1, hyI.2⟩, hyS, hyI.1⟩
  have hsub : S ∩ Set.Ioi x ⊆ Set.Ici x := Set.inter_subset_right.trans Set.Ioi_subset_Ici_self
  exact tendsto_nhds_unique (((hG₁.right_continuous x).mono hsub).congr'
    (eventually_nhdsWithin_of_forall (s := S ∩ Set.Ioi x) fun _ hy ↦ heq hy.1))
    ((hG₂.right_continuous x).mono hsub)

/-- Two functions in `IsRightContBVZeroAtBot` agreeing outside a countable set are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_countable_compl (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) {D : Set ℝ} (hD : D.Countable) (heq : ∀ x ∉ D, G₁ x = G₂ x) :
    G₁ = G₂ :=
  hG₁.eq_of_eqOn_dense hG₂ (Set.Countable.dense_compl ℝ hD) fun x hx ↦ heq x hx

end BVClass

/-! ### Degenerate step distribution function $\mathbf{1}_{[a, \infty)}$ -/

/-- The degenerate step distribution function at `a : ℝ`, equal to `1` for `a ≤ x` and `0`
for `x < a`, coinciding with `(cdf (Measure.dirac a) : ℝ → ℝ)`. -/
noncomputable def stepCdf (a x : ℝ) : ℝ := cdf (Measure.dirac a) x

/-- Defining equation for `PaperLib.ProbabilityTheory.stepCdf`. -/
theorem stepCdf_def (a : ℝ) : stepCdf a = fun x ↦ cdf (Measure.dirac a) x := (rfl)

/-- Indicator formula `stepCdf a x = if a ≤ x then 1 else 0`. -/
theorem stepCdf_apply_eq_ite (a x : ℝ) : stepCdf a x = if a ≤ x then 1 else 0 := by
  rw [stepCdf, cdf_eq_real, Measure.real, Measure.dirac_apply' a measurableSet_Iic]
  by_cases h : a ≤ x <;> simp [h]

@[simp, grind =]
theorem stepCdf_of_le {a x : ℝ} (h : a ≤ x) : stepCdf a x = 1 := by
  simp [stepCdf_apply_eq_ite, h]

@[simp, grind =]
theorem stepCdf_of_lt {a x : ℝ} (h : x < a) : stepCdf a x = 0 := by
  simp [stepCdf_apply_eq_ite, not_le.mpr h]

/-- For every `a : ℝ`, `stepCdf a` is a cumulative distribution function. -/
theorem isCdf_stepCdf (a : ℝ) : IsCdf (stepCdf a) := isCdf_cdf (Measure.dirac a)

/-- Measurability of `stepCdf a` for every `a : ℝ`. -/
@[fun_prop]
theorem measurable_stepCdf (a : ℝ) : Measurable (stepCdf a) :=
  (isCdf_stepCdf a).monotone.measurable

/-- For every `a : ℝ`, `stepCdf a` belongs to `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_stepCdf (a : ℝ) : IsRightContBVZeroAtBot (stepCdf a) :=
  isRightContBVZeroAtBot_of_isCdf (isCdf_stepCdf a)

/-! ### Signed Lebesgue–Stieltjes measure, `+∞` limit, and variation functionals -/

section SignedMeasureAndVariation

variable {G G₁ G₂ F : ℝ → ℝ}

/-- Every cumulative distribution function has `limAtTop F = 1`. -/
theorem limAtTop_of_isCdf (hF : IsCdf F) : limAtTop F = 1 := hF.tendsto_atTop.limUnder_eq

@[simp, grind =]
theorem limAtTop_zero : limAtTop (0 : ℝ → ℝ) = 0 :=
  (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

@[simp, grind =]
theorem limAtTop_stepCdf (a : ℝ) : limAtTop (stepCdf a) = 1 :=
  limAtTop_of_isCdf (isCdf_stepCdf a)

/-- Additivity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_add (h₁ : BoundedVariationOn G₁ Set.univ) (h₂ : BoundedVariationOn G₂ Set.univ) :
    limAtTop (G₁ + G₂) = limAtTop G₁ + limAtTop G₂ :=
  ((tendsto_limAtTop_of_boundedVariationOn h₁).add
    (tendsto_limAtTop_of_boundedVariationOn h₂)).limUnder_eq

/-- Negation equivariance of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_neg (hG : BoundedVariationOn G Set.univ) : limAtTop (-G) = -limAtTop G :=
  (tendsto_limAtTop_of_boundedVariationOn hG).neg.limUnder_eq

/-- Subtractivity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_sub (h₁ : BoundedVariationOn G₁ Set.univ) (h₂ : BoundedVariationOn G₂ Set.univ) :
    limAtTop (G₁ - G₂) = limAtTop G₁ - limAtTop G₂ :=
  ((tendsto_limAtTop_of_boundedVariationOn h₁).sub
    (tendsto_limAtTop_of_boundedVariationOn h₂)).limUnder_eq

/-- Scalar homogeneity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_const_mul (hG : BoundedVariationOn G Set.univ) (c : ℝ) :
    limAtTop (fun x ↦ c * G x) = c * limAtTop G :=
  ((tendsto_limAtTop_of_boundedVariationOn hG).const_mul c).limUnder_eq

/-- Signed Lebesgue–Stieltjes Borel measure generated by `G : ℝ → ℝ`. -/
noncomputable def signedStieltjesMeasure (G : ℝ → ℝ) : MeasureTheory.SignedMeasure ℝ := by
  classical exact if h : BoundedVariationOn G Set.univ then h.vectorMeasure else 0

@[simp, grind =]
theorem signedStieltjesMeasure_of_boundedVariationOn (h : BoundedVariationOn G Set.univ) :
    signedStieltjesMeasure G = h.vectorMeasure := by
  classical exact dite_eq_left h

/-- Outside bounded variation on `ℝ`, `signedStieltjesMeasure G` vanishes. -/
@[simp, grind =]
theorem signedStieltjesMeasure_of_not_boundedVariationOn (h : ¬ BoundedVariationOn G Set.univ) :
    signedStieltjesMeasure G = 0 := by
  classical exact dite_eq_right h

/-- Real total variation `(eVariationOn G Set.univ).toReal` on `ℝ`. -/
noncomputable def totalVariationReal (G : ℝ → ℝ) : ℝ := (eVariationOn G Set.univ).toReal

/-- Defining equation for `PaperLib.ProbabilityTheory.totalVariationReal`. -/
theorem totalVariationReal_def (G : ℝ → ℝ) :
    totalVariationReal G = (eVariationOn G Set.univ).toReal := (rfl)

/-- Real prefix variation `(eVariationOn G (Set.Iic x)).toReal` on `(-∞, x]`. -/
noncomputable def prefixVariationReal (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (eVariationOn G (Set.Iic x)).toReal

/-- Pointwise defining equation for `PaperLib.ProbabilityTheory.prefixVariationReal`. -/
theorem prefixVariationReal_apply (G : ℝ → ℝ) (x : ℝ) :
    prefixVariationReal G x = (eVariationOn G (Set.Iic x)).toReal := (rfl)

/-- Evaluation of `signedStieltjesMeasure G` on `(a, b]` (`a ≤ b`) on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_Ioc (hG : IsRightContBVZeroAtBot G) {a b : ℝ} (hab : a ≤ b) :
    signedStieltjesMeasure G (Set.Ioc a b) = G b - G a := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn,
    hG.boundedVariationOn.vectorMeasure_Ioc hab, hG.rightLim_eq, hG.rightLim_eq]

/-- Evaluation of `signedStieltjesMeasure G` on `(-∞, x]` for `G` in `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    signedStieltjesMeasure G (Set.Iic x) = G x := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn,
    hG.boundedVariationOn.vectorMeasure_Iic, hG.rightLim_eq, hG.limUnder_atBot_eq_zero, sub_zero]

/-- Evaluation of `signedStieltjesMeasure G` on `Set.univ` for `G` in `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure G Set.univ = limAtTop G := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn,
    hG.boundedVariationOn.vectorMeasure_univ, hG.limUnder_atBot_eq_zero, sub_zero, limAtTop_def]

private lemma signedMeasure_ext_of_Iic {μ ν : SignedMeasure ℝ}
    (h : ∀ x : ℝ, μ (Set.Iic x) = ν (Set.Iic x)) : μ = ν := by
  have hadd (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (s : Set ℝ) :
      ((μ₁ + μ₂) s).toReal = μ₁.real s + μ₂.real s := by
    simp [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def]
  have heq : μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart =
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    Measure.ext_of_Iic _ _ fun x ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp <| by
        have hx := h x
        rw [μ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
          ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic] at hx
        rw [hadd, hadd]
        linarith
  ext s hs
  rw [μ.apply_eq_posPart_real_sub_negPart_real hs, ν.apply_eq_posPart_real_sub_negPart_real hs]
  have hs' := congr_arg (fun ρ : Measure ℝ ↦ (ρ s).toReal) heq
  simp only [hadd] at hs'
  linarith

/-- Two functions in `IsRightContBVZeroAtBot` with the same `signedStieltjesMeasure` are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_signedStieltjesMeasure_eq (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) (h : signedStieltjesMeasure G₁ = signedStieltjesMeasure G₂) :
    G₁ = G₂ := by
  funext x
  rw [← signedStieltjesMeasure_Iic hG₁ x, ← signedStieltjesMeasure_Iic hG₂ x, h]

/-- Finiteness of `hF.toStieltjesFunction.measure` for `hF : IsCdf F`. -/
theorem isFiniteMeasure_toStieltjesFunction_of_isCdf (hF : IsCdf F) :
    IsFiniteMeasure hF.toStieltjesFunction.measure := by
  have := hF.isProbabilityMeasure_measure
  infer_instance

/-- For `hF : IsCdf F`, `signedStieltjesMeasure F` equals `hF.toStieltjesFunction.measure`. -/
theorem signedStieltjesMeasure_of_isCdf (hF : IsCdf F) :
    signedStieltjesMeasure F =
      @Measure.toSignedMeasure ℝ _ hF.toStieltjesFunction.measure
        (isFiniteMeasure_toStieltjesFunction_of_isCdf hF) :=
  signedMeasure_ext_of_Iic fun x ↦ by
    have := hF.isProbabilityMeasure_measure
    rw [signedStieltjesMeasure_Iic (isRightContBVZeroAtBot_of_isCdf hF) x,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← cdf_eq_real, hF.cdf_measure]

@[simp, grind =]
theorem signedStieltjesMeasure_stepCdf (a : ℝ) :
    signedStieltjesMeasure (stepCdf a) = (Measure.dirac a).toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic (isRightContBVZeroAtBot_stepCdf a) x,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← cdf_eq_real, stepCdf]

@[simp, grind =]
theorem signedStieltjesMeasure_zero : signedStieltjesMeasure (0 : ℝ → ℝ) = 0 :=
  signedMeasure_ext_of_Iic fun x ↦ by rw [signedStieltjesMeasure_Iic .zero x]; simp

/-- Additivity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_add (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) :
    signedStieltjesMeasure (G₁ + G₂) = signedStieltjesMeasure G₁ + signedStieltjesMeasure G₂ :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic (h₁.add h₂), signedStieltjesMeasure_Iic h₁,
      signedStieltjesMeasure_Iic h₂]

/-- Subtractivity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_sub (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) :
    signedStieltjesMeasure (G₁ - G₂) = signedStieltjesMeasure G₁ - signedStieltjesMeasure G₂ :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic (h₁.sub h₂), signedStieltjesMeasure_Iic h₁,
      signedStieltjesMeasure_Iic h₂]

/-- Negation equivariance of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_neg (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (-G) = -signedStieltjesMeasure G :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic hG.neg, signedStieltjesMeasure_Iic hG]

/-- Scalar homogeneity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_const_mul (hG : IsRightContBVZeroAtBot G) (c : ℝ) :
    signedStieltjesMeasure (fun x ↦ c * G x) = c • signedStieltjesMeasure G :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic (hG.const_mul c), signedStieltjesMeasure_Iic hG]

/-- Variation of `signedStieltjesMeasure G` on `(-∞, x]` equals `eVariationOn G (Set.Iic x)`. -/
theorem variation_signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    (signedStieltjesMeasure G).variation (Set.Iic x) = eVariationOn G (Set.Iic x) := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn]
  refine le_antisymm ?_ (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
  · refine hG.boundedVariationOn.variation_vectorMeasure_Iic_le.trans_eq ?_
    rw [hG.rightLim_eq x, ← eDist_eq_eNorm_sub,
      hG.boundedVariationOn.eVariationOn_Iic_eq_Iio_add_edist]
  · refine (eVariationOn.sum_le (s := Set.Ioc (u 0 - 1) x) hu fun i ↦
      ⟨by linarith [hu (Nat.zero_le i)], hus i⟩).trans ?_
    conv_lhs => rw [← funext hG.rightLim_eq, ← hG.boundedVariationOn.variation_vectorMeasure_Ioc]
    exact measure_mono Set.Ioc_subset_Iic_self

/-- Variation of `signedStieltjesMeasure G` on `Set.univ` equals `eVariationOn G Set.univ`. -/
theorem variation_signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    (signedStieltjesMeasure G).variation Set.univ = eVariationOn G Set.univ := by
  refine le_antisymm ?_ (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
  · rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn]
    exact hG.boundedVariationOn.variation_vectorMeasure_univ_le
  · exact (eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun _ hi ↦ hu hi).trans
      ((variation_signedStieltjesMeasure_Iic hG (u n)).symm.le.trans
        (measure_mono (Set.subset_univ _)))

/-- Real prefix variation bridge for `(signedStieltjesMeasure G).variation`. -/
theorem variationReal_signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    (signedStieltjesMeasure G).variation.real (Set.Iic x) = prefixVariationReal G x := by
  rw [measureReal_def, variation_signedStieltjesMeasure_Iic hG x, prefixVariationReal_apply]

/-- Real total variation bridge for `(signedStieltjesMeasure G).variation`. -/
theorem variationReal_signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    (signedStieltjesMeasure G).variation.real Set.univ = totalVariationReal G := by
  rw [measureReal_def, variation_signedStieltjesMeasure_univ hG, totalVariationReal_def]

/-- Total variation `totalVariationReal G` is nonnegative. -/
theorem totalVariationReal_nonneg (G : ℝ → ℝ) : 0 ≤ totalVariationReal G := ENNReal.toReal_nonneg

@[simp, grind =]
theorem totalVariationReal_zero : totalVariationReal (0 : ℝ → ℝ) = 0 := by
  rw [← variationReal_signedStieltjesMeasure_univ .zero, signedStieltjesMeasure_zero]; simp

/-- Negation invariance of `totalVariationReal`. -/
@[simp, grind =]
theorem totalVariationReal_neg (G : ℝ → ℝ) : totalVariationReal (-G) = totalVariationReal G := by
  rw [totalVariationReal_def, totalVariationReal_def, eVariationOn.neg]

/-- Prefix variation `prefixVariationReal G x` is nonnegative. -/
theorem prefixVariationReal_nonneg (G : ℝ → ℝ) (x : ℝ) : 0 ≤ prefixVariationReal G x :=
  ENNReal.toReal_nonneg

/-- Negation invariance of `prefixVariationReal`. -/
@[simp, grind =]
theorem prefixVariationReal_neg (G : ℝ → ℝ) (x : ℝ) :
    prefixVariationReal (-G) x = prefixVariationReal G x := by
  rw [prefixVariationReal_apply, prefixVariationReal_apply, eVariationOn.neg]

/-- Subadditivity of `totalVariationReal` for sums of bounded-variation functions. -/
theorem totalVariationReal_add_le (h₁ : BoundedVariationOn G₁ Set.univ)
    (h₂ : BoundedVariationOn G₂ Set.univ) :
    totalVariationReal (G₁ + G₂) ≤ totalVariationReal G₁ + totalVariationReal G₂ := by
  rw [totalVariationReal_def, totalVariationReal_def, totalVariationReal_def,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) eVariationOn.add_le

/-- Subadditivity of `totalVariationReal` for differences of bounded-variation functions. -/
theorem totalVariationReal_sub_le (h₁ : BoundedVariationOn G₁ Set.univ)
    (h₂ : BoundedVariationOn G₂ Set.univ) :
    totalVariationReal (G₁ - G₂) ≤ totalVariationReal G₁ + totalVariationReal G₂ := by
  rw [totalVariationReal_def, totalVariationReal_def, totalVariationReal_def,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) eVariationOn.sub_le

/-- Monotonicity of `prefixVariationReal G` for bounded-variation functions on `ℝ`. -/
theorem prefixVariationReal_mono_of_boundedVariationOn (hG : BoundedVariationOn G Set.univ) :
    Monotone (prefixVariationReal G) := fun _ _ hxy ↦
  ENNReal.toReal_mono (hG.mono (Set.subset_univ _))
    (eVariationOn.mono G (Set.Iic_subset_Iic.mpr hxy))

/-- Monotonicity of `prefixVariationReal G` for `G` in `IsRightContBVZeroAtBot`. -/
theorem prefixVariationReal_mono (hG : IsRightContBVZeroAtBot G) :
    Monotone (prefixVariationReal G) :=
  prefixVariationReal_mono_of_boundedVariationOn hG.boundedVariationOn

/-- Congruence inequality for `prefixVariationReal G` when `x ≤ y`. -/
@[gcongr]
theorem IsRightContBVZeroAtBot.prefixVariationReal_le_prefixVariationReal
    (hG : IsRightContBVZeroAtBot G) {x y : ℝ} (hxy : x ≤ y) :
    prefixVariationReal G x ≤ prefixVariationReal G y :=
  prefixVariationReal_mono hG hxy

/-- Measurability of `prefixVariationReal G` for `G` in `IsRightContBVZeroAtBot`. -/
@[fun_prop]
theorem IsRightContBVZeroAtBot.measurable_prefixVariationReal (hG : IsRightContBVZeroAtBot G) :
    Measurable (prefixVariationReal G) :=
  (prefixVariationReal_mono hG).measurable

/-- Pointwise bound `|G x| ≤ prefixVariationReal G x` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.abs_apply_le_prefixVariationReal (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : |G x| ≤ prefixVariationReal G x := by
  rw [← signedStieltjesMeasure_Iic hG x, ← Real.norm_eq_abs,
    ← variationReal_signedStieltjesMeasure_Iic hG x, ← SignedMeasure.totalVariation_eq_variation]
  exact SignedMeasure.norm_le_totalVariation (signedStieltjesMeasure G) (Set.Iic x)

/-- Bound `prefixVariationReal G x ≤ totalVariationReal G` for bounded-variation functions on
`ℝ`. -/
theorem prefixVariationReal_le_totalVariationReal_of_boundedVariationOn
    (hG : BoundedVariationOn G Set.univ) (x : ℝ) :
    prefixVariationReal G x ≤ totalVariationReal G :=
  ENNReal.toReal_mono hG (eVariationOn.mono G (Set.subset_univ _))

/-- Bound `prefixVariationReal G x ≤ totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.prefixVariationReal_le_totalVariationReal
    (hG : IsRightContBVZeroAtBot G) (x : ℝ) : prefixVariationReal G x ≤ totalVariationReal G :=
  prefixVariationReal_le_totalVariationReal_of_boundedVariationOn hG.boundedVariationOn x

/-- Uniform bound `|G x| ≤ totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.abs_apply_le_totalVariationReal (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : |G x| ≤ totalVariationReal G :=
  (hG.abs_apply_le_prefixVariationReal x).trans (hG.prefixVariationReal_le_totalVariationReal x)

/-- Limit `lim_{x → +∞} prefixVariationReal G x = totalVariationReal G` for `G` in
`IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.tendsto_prefixVariationReal_atTop (hG : IsRightContBVZeroAtBot G) :
    Filter.Tendsto (prefixVariationReal G) Filter.atTop (nhds (totalVariationReal G)) := by
  have : IsFiniteMeasure (signedStieltjesMeasure G).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  rw [show prefixVariationReal G = fun x ↦ (signedStieltjesMeasure G).variation.real (Set.Iic x)
    from funext fun x ↦ (variationReal_signedStieltjesMeasure_Iic hG x).symm,
    ← variationReal_signedStieltjesMeasure_univ hG]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_Iic_atTop (signedStieltjesMeasure G).variation)

/-- Membership of `prefixVariationReal G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_prefixVariationReal (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (prefixVariationReal G) := by
  let μ := (signedStieltjesMeasure G).variation
  have : IsFiniteMeasure μ := by
    dsimp only [μ]; rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  rw [show prefixVariationReal G = fun x ↦ μ.real (Set.Iic x)
    from funext fun x ↦ (variationReal_signedStieltjesMeasure_Iic hG x).symm]
  -- Step 1: Handle the zero-variation degenerate case separately from positive total variation.
  by_cases hμ : μ Set.univ = 0
  · have h₀ : (fun x ↦ μ.real (Set.Iic x)) = 0 :=
      funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ]
    exact h₀ ▸ .zero
  · -- Step 2: Normalize `μ` to a probability measure `ρ` and scale `cdf ρ` by `μ.real univ`.
    let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
    have hne : (μ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
    have heq : (fun x ↦ μ.real (Set.Iic x)) = fun x ↦ μ.real Set.univ * cdf ρ x := funext fun x ↦ by
      simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hne]
    exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real Set.univ)

/-- Every monotone function in `IsRightContBVZeroAtBot` is nonnegative everywhere. -/
theorem IsRightContBVZeroAtBot.nonneg_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) (x : ℝ) : 0 ≤ G x :=
  le_of_tendsto hG.tendsto_atBot (eventually_atBot.mpr ⟨x, fun _ hy ↦ hmono hy⟩)

/-- Every monotone function in `IsRightContBVZeroAtBot` has nonnegative `limAtTop`. -/
theorem limAtTop_nonneg_of_monotone (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    0 ≤ limAtTop G :=
  ge_of_tendsto' hG.tendsto_limAtTop fun x ↦ hG.nonneg_of_monotone hmono x

/-- Bundled `StieltjesFunction ℝ` of a monotone function `G` in `IsRightContBVZeroAtBot`. -/
def IsRightContBVZeroAtBot.toStieltjesFunction (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) : StieltjesFunction ℝ := ⟨G, hmono, hG.right_continuous⟩

/-- Defining equation for
`PaperLib.ProbabilityTheory.IsRightContBVZeroAtBot.toStieltjesFunction`. -/
theorem IsRightContBVZeroAtBot.toStieltjesFunction_def (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) : hG.toStieltjesFunction hmono = ⟨G, hmono, hG.right_continuous⟩ := (rfl)

@[simp, grind =]
theorem IsRightContBVZeroAtBot.coe_toStieltjesFunction
    (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    ((hG.toStieltjesFunction hmono : StieltjesFunction ℝ) : ℝ → ℝ) = G := (rfl)

/-- Finiteness of `(hG.toStieltjesFunction hmono).measure`. -/
theorem IsRightContBVZeroAtBot.isFiniteMeasure_toStieltjesFunction
    (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
  (hG.toStieltjesFunction hmono).isFiniteMeasure hG.tendsto_atBot hG.tendsto_limAtTop

/-- Monotone functions in `IsRightContBVZeroAtBot` generate positive Stieltjes measures. -/
theorem signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) :
    signedStieltjesMeasure G =
      @Measure.toSignedMeasure ℝ _ (hG.toStieltjesFunction hmono).measure
        (hG.isFiniteMeasure_toStieltjesFunction hmono) := by
  have := hG.isFiniteMeasure_toStieltjesFunction hmono
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.boundedVariationOn]
  exact (hG.toStieltjesFunction hmono).vectorMeasure_eq_toSignedMeasure hG.boundedVariationOn

/-- For monotone `G` in `IsRightContBVZeroAtBot`, `prefixVariationReal G x = G x`. -/
theorem prefixVariationReal_eq_of_monotone (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G)
    (x : ℝ) : prefixVariationReal G x = G x := by
  have := hG.isFiniteMeasure_toStieltjesFunction hmono
  have h := signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono
  rw [← variationReal_signedStieltjesMeasure_Iic hG x, h, Measure.variation_toSignedMeasure,
    ← Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← h,
    signedStieltjesMeasure_Iic hG x]

/-- For monotone `G` in `IsRightContBVZeroAtBot`, `totalVariationReal G = limAtTop G`. -/
theorem totalVariationReal_eq_limAtTop_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) : totalVariationReal G = limAtTop G := by
  have := hG.isFiniteMeasure_toStieltjesFunction hmono
  have h := signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono
  rw [← variationReal_signedStieltjesMeasure_univ hG, h, Measure.variation_toSignedMeasure,
    ← Measure.toSignedMeasure_apply_measurable .univ, ← h, signedStieltjesMeasure_univ hG]

@[simp, grind =]
theorem totalVariationReal_stepCdf (a : ℝ) : totalVariationReal (stepCdf a) = 1 := by
  rw [totalVariationReal_eq_limAtTop_of_monotone (isRightContBVZeroAtBot_stepCdf a)
    (isCdf_stepCdf a).monotone, limAtTop_stepCdf]

end SignedMeasureAndVariation

/-! ### Monotone decompositions and Hahn–Jordan decomposition -/

section HahnJordan

variable {G G_pos G_neg : ℝ → ℝ}

/-- A decomposition `G = G_pos - G_neg` with `G_pos, G_neg` both monotone and in
`IsRightContBVZeroAtBot`. -/
structure IsMonotoneBVDecomp (G G_pos G_neg : ℝ → ℝ) : Prop where
  /-- Membership of the positive part in `IsRightContBVZeroAtBot`. -/
  bv_pos : IsRightContBVZeroAtBot G_pos
  /-- Monotonicity of the positive part. -/
  monotone_pos : Monotone G_pos
  /-- Membership of the negative part in `IsRightContBVZeroAtBot`. -/
  bv_neg : IsRightContBVZeroAtBot G_neg
  /-- Monotonicity of the negative part. -/
  monotone_neg : Monotone G_neg
  /-- Pointwise identity `G x = G_pos x - G_neg x`. -/
  eq_sub : ∀ x : ℝ, G x = G_pos x - G_neg x

/-- Characterization of `PaperLib.ProbabilityTheory.IsMonotoneBVDecomp`. -/
theorem isMonotoneBVDecomp_iff :
    IsMonotoneBVDecomp G G_pos G_neg ↔
      IsRightContBVZeroAtBot G_pos ∧ Monotone G_pos ∧ IsRightContBVZeroAtBot G_neg ∧
        Monotone G_neg ∧ ∀ x : ℝ, G x = G_pos x - G_neg x :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Any `G` admitting a monotone `IsRightContBVZeroAtBot`-decomposition satisfies
`totalVariationReal G ≤ limAtTop G + 2 * limAtTop G_neg`. -/
theorem IsMonotoneBVDecomp.totalVariationReal_le (h : IsMonotoneBVDecomp G G_pos G_neg) :
    totalVariationReal G ≤ limAtTop G + 2 * limAtTop G_neg := by
  have hG_eq : G = G_pos - G_neg := funext h.eq_sub
  have hlim : limAtTop G = limAtTop G_pos - limAtTop G_neg := by
    rw [hG_eq, limAtTop_sub h.bv_pos.boundedVariationOn h.bv_neg.boundedVariationOn]
  have htv : totalVariationReal G ≤ totalVariationReal G_pos + totalVariationReal G_neg := by
    rw [hG_eq]
    exact totalVariationReal_sub_le h.bv_pos.boundedVariationOn h.bv_neg.boundedVariationOn
  rw [totalVariationReal_eq_limAtTop_of_monotone h.bv_pos h.monotone_pos,
    totalVariationReal_eq_limAtTop_of_monotone h.bv_neg h.monotone_neg] at htv
  linarith

/-- Positive Hahn–Jordan cumulative component `x ↦ μ_G⁺((-∞, x])`. -/
noncomputable def hahnJordanPos (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (signedStieltjesMeasure G).toJordanDecomposition.posPart.real (Set.Iic x)

/-- Pointwise defining equation for `PaperLib.ProbabilityTheory.hahnJordanPos`. -/
theorem hahnJordanPos_apply (G : ℝ → ℝ) (x : ℝ) : hahnJordanPos G x =
    (signedStieltjesMeasure G).toJordanDecomposition.posPart.real (Set.Iic x) := (rfl)

/-- Negative Hahn–Jordan cumulative component `x ↦ μ_G⁻((-∞, x])`. -/
noncomputable def hahnJordanNeg (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (signedStieltjesMeasure G).toJordanDecomposition.negPart.real (Set.Iic x)

/-- Pointwise defining equation for `PaperLib.ProbabilityTheory.hahnJordanNeg`. -/
theorem hahnJordanNeg_apply (G : ℝ → ℝ) (x : ℝ) : hahnJordanNeg G x =
    (signedStieltjesMeasure G).toJordanDecomposition.negPart.real (Set.Iic x) := (rfl)

/-- Monotonicity of `hahnJordanPos G`. -/
theorem monotone_hahnJordanPos (G : ℝ → ℝ) : Monotone (hahnJordanPos G) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top _ _)

/-- Monotonicity of `hahnJordanNeg G`. -/
theorem monotone_hahnJordanNeg (G : ℝ → ℝ) : Monotone (hahnJordanNeg G) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top _ _)

/-- Measurability of `hahnJordanPos G`. -/
@[fun_prop]
theorem measurable_hahnJordanPos (G : ℝ → ℝ) : Measurable (hahnJordanPos G) :=
  (monotone_hahnJordanPos G).measurable

/-- Measurability of `hahnJordanNeg G`. -/
@[fun_prop]
theorem measurable_hahnJordanNeg (G : ℝ → ℝ) : Measurable (hahnJordanNeg G) :=
  (monotone_hahnJordanNeg G).measurable

/-- Hahn–Jordan decomposition `G x = hahnJordanPos G x - hahnJordanNeg G x`. -/
theorem IsRightContBVZeroAtBot.eq_hahnJordanPos_sub_hahnJordanNeg (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : G x = hahnJordanPos G x - hahnJordanNeg G x := by
  rw [← signedStieltjesMeasure_Iic hG x,
    (signedStieltjesMeasure G).apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
    hahnJordanPos_apply, hahnJordanNeg_apply]

/-- Borel measurability of every function in `IsRightContBVZeroAtBot`. -/
@[fun_prop]
theorem IsRightContBVZeroAtBot.measurable (hG : IsRightContBVZeroAtBot G) : Measurable G := by
  have heq : G = fun x ↦ hahnJordanPos G x - hahnJordanNeg G x :=
    funext hG.eq_hahnJordanPos_sub_hahnJordanNeg
  rw [heq]
  exact (measurable_hahnJordanPos G).sub (measurable_hahnJordanNeg G)

/-- Hahn–Jordan prefix variation
`prefixVariationReal G x = hahnJordanPos G x + hahnJordanNeg G x`. -/
theorem IsRightContBVZeroAtBot.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg
    (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    prefixVariationReal G x = hahnJordanPos G x + hahnJordanNeg G x := by
  rw [← variationReal_signedStieltjesMeasure_Iic hG x, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation, measureReal_add_apply, hahnJordanPos_apply, hahnJordanNeg_apply]

/-- Membership of `hahnJordanPos G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_hahnJordanPos (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (hahnJordanPos G) := by
  have heq : hahnJordanPos G = fun x ↦ (1 / 2 : ℝ) * ((prefixVariationReal G + G) x) :=
    funext fun x ↦ by
      simp only [Pi.add_apply]
      linarith [hG.eq_hahnJordanPos_sub_hahnJordanNeg x,
        hG.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg x]
  exact heq ▸ (hG.bv_prefixVariationReal.add hG).const_mul (1 / 2)

/-- Membership of `hahnJordanNeg G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_hahnJordanNeg (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (hahnJordanNeg G) := by
  have heq : hahnJordanNeg G = fun x ↦ (1 / 2 : ℝ) * ((prefixVariationReal G - G) x) :=
    funext fun x ↦ by
      simp only [Pi.sub_apply]
      linarith [hG.eq_hahnJordanPos_sub_hahnJordanNeg x,
        hG.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg x]
  exact heq ▸ (hG.bv_prefixVariationReal.sub hG).const_mul (1 / 2)

/-- The Hahn–Jordan cumulative components `(hahnJordanPos G, hahnJordanNeg G)` form a monotone
`IsRightContBVZeroAtBot`-decomposition of every `G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.isMonotoneBVDecomp_hahnJordan (hG : IsRightContBVZeroAtBot G) :
    IsMonotoneBVDecomp G (hahnJordanPos G) (hahnJordanNeg G) :=
  ⟨hG.bv_hahnJordanPos, monotone_hahnJordanPos G, hG.bv_hahnJordanNeg, monotone_hahnJordanNeg G,
    hG.eq_hahnJordanPos_sub_hahnJordanNeg⟩

/-- Identification of `signedStieltjesMeasure (hahnJordanPos G)` with `posPart.toSignedMeasure`. -/
theorem IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanPos
    (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (hahnJordanPos G) =
      (signedStieltjesMeasure G).toJordanDecomposition.posPart.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic hG.bv_hahnJordanPos x, hahnJordanPos_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]

/-- Identification of `signedStieltjesMeasure (hahnJordanNeg G)` with `negPart.toSignedMeasure`. -/
theorem IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanNeg
    (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (hahnJordanNeg G) =
      (signedStieltjesMeasure G).toJordanDecomposition.negPart.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic hG.bv_hahnJordanNeg x, hahnJordanNeg_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]

/-- Total variation of `hahnJordanNeg G` equals `limAtTop (hahnJordanNeg G)`. -/
theorem IsRightContBVZeroAtBot.totalVariationReal_hahnJordanNeg (hG : IsRightContBVZeroAtBot G) :
    totalVariationReal (hahnJordanNeg G) = limAtTop (hahnJordanNeg G) :=
  totalVariationReal_eq_limAtTop_of_monotone hG.bv_hahnJordanNeg (monotone_hahnJordanNeg G)

end HahnJordan

/-! ### Separation and non-monotone results -/

section Separation

/-- If `a < b`, then `stepCdf a - stepCdf b` is not monotone on `ℝ`. -/
theorem not_monotone_stepCdf_sub {a b : ℝ} (hab : a < b) :
    ¬ Monotone (stepCdf a - stepCdf b) := by
  intro hmono
  have h := hmono hab.le
  simp only [Pi.sub_apply, stepCdf_of_le le_rfl, stepCdf_of_lt hab,
    stepCdf_of_le hab.le, sub_zero, sub_self] at h
  exact zero_lt_one.not_ge h

/-- Non-monotone element of `IsRightContBVZeroAtBot`: `stepCdf 0 - stepCdf 1` belongs to
`IsRightContBVZeroAtBot` and is not monotone. -/
theorem exists_isRightContBVZeroAtBot_not_monotone :
    ∃ G : ℝ → ℝ, IsRightContBVZeroAtBot G ∧ ¬ Monotone G :=
  ⟨stepCdf 0 - stepCdf 1,
    (isRightContBVZeroAtBot_stepCdf 0).sub (isRightContBVZeroAtBot_stepCdf 1),
    not_monotone_stepCdf_sub zero_lt_one⟩

/-- Nonzero constant functions do not belong to `IsRightContBVZeroAtBot`. -/
theorem not_isRightContBVZeroAtBot_const {c : ℝ} (hc : c ≠ 0) :
    ¬ IsRightContBVZeroAtBot (fun _ : ℝ ↦ c) := fun h ↦
  hc (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atBot)

/-- Non-monotone element admitting an `IsMonotoneBVDecomp`: `stepCdf 0 - stepCdf 1` admits the
monotone decomposition `(stepCdf 0, stepCdf 1)` while failing to be monotone. -/
theorem exists_isMonotoneBVDecomp_not_monotone :
    ∃ G G_pos G_neg : ℝ → ℝ, IsMonotoneBVDecomp G G_pos G_neg ∧ ¬ Monotone G :=
  ⟨stepCdf 0 - stepCdf 1, stepCdf 0, stepCdf 1,
    ⟨isRightContBVZeroAtBot_stepCdf 0, (isCdf_stepCdf 0).monotone,
      isRightContBVZeroAtBot_stepCdf 1, (isCdf_stepCdf 1).monotone, fun _ ↦ rfl⟩,
    not_monotone_stepCdf_sub zero_lt_one⟩

end Separation

end PaperLib.ProbabilityTheory
