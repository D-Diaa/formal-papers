/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.Dyson.Defs
public import PaperLib.Probability.Diffusion.Dyson.Labeling
public import PaperLib.Probability.Diffusion.Dyson.LyonsZheng
public import PaperLib.Probability.SDE.KilledParabolicDiffusion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PaperLib.Probability.Diffusion.Dyson.PathLabeling
import PaperLib.Probability.Diffusion.Dyson.PathTransport
import PaperLib.Probability.Diffusion.Dyson.Uniqueness

/-!
# Equilibrium Dyson Diffusion (β = 2) and Path-Space Pillars

This module defines the canonical infinite-dimensional Dyson stochastic differential equation
(`β = 2`), conditional inner-particle drift, path tail $\sigma$-algebra, sequence/path shifts,
and splicing/recombination primitives under standard Lean axioms; constructs regular conditional
disintegration kernels (`dysonCondKernel` and `dysonQuenchedKernel`) via
`ProbabilityTheory.condDistrib`; proves cross-universe equilibrium law uniqueness
(`eq_of_isEquilibriumDysonLaw`) and consistency of `m`-labeled, unlabeled, and quenched
equilibrium path laws (`osada_sine2_dyson_labeled_consistency`) under standard Lean axioms;
states the three atomic published equilibrium-diffusion megatheorems (reversible existence/ISDE
uniqueness, path tail triviality, and conditional finite-dimensional SDE equivalence); derives
`osada_tanemura_exists_sine2_dyson_isde`, `isEquilibriumDysonLaw_reversible`, and
`kawamoto_osada_tanemura_sine2_dyson_lyonsZheng` (via `exists_lyonsZheng_of_reversible_isde`),
together with `IsSine2DysonDiffusion` and standard-Lean-axioms inhabitation/sharpness witnesses.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonInnerDriftCoord`, `PaperLib.ProbabilityTheory.dysonInnerDrift`,
  `PaperLib.ProbabilityTheory.dysonFullDriftAt`, `PaperLib.ProbabilityTheory.HasDysonFullDrift`,
  `PaperLib.ProbabilityTheory.IsDysonISDESolution`.
* `PaperLib.ProbabilityTheory.pathMultiTailSigma`,
  `PaperLib.ProbabilityTheory.pathTailSigmaField`,
  `PaperLib.ProbabilityTheory.spliceOrderedSeq`, `PaperLib.ProbabilityTheory.recombinePoint`,
  `PaperLib.ProbabilityTheory.innerOrderedPathToEuclid`,
  `PaperLib.ProbabilityTheory.shiftOrderedZSeq`, `PaperLib.ProbabilityTheory.shiftOrderedZPath`.
* `PaperLib.ProbabilityTheory.dysonCondKernel`, `PaperLib.ProbabilityTheory.dysonQuenchedKernel`.
* `PaperLib.ProbabilityTheory.IsEquilibriumDysonLaw`,
  `PaperLib.ProbabilityTheory.IsSine2DysonDiffusion`.

## Main results

* `PaperLib.ProbabilityTheory.measurable_dysonCondKernel`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_dysonCondKernel`,
  `PaperLib.ProbabilityTheory.dysonCondKernel_disintegration`,
  `PaperLib.ProbabilityTheory.dysonCondKernel_innerChamber_ae`,
  `PaperLib.ProbabilityTheory.dysonCondKernel_support_ae`.
* `PaperLib.ProbabilityTheory.measurable_dysonQuenchedKernel`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_dysonQuenchedKernel`,
  `PaperLib.ProbabilityTheory.dysonQuenchedKernel_disintegration`,
  `PaperLib.ProbabilityTheory.dysonQuenchedKernel_eval_zero_ae`.
* `PaperLib.ProbabilityTheory.eq_of_isEquilibriumDysonLaw`,
  `PaperLib.ProbabilityTheory.osada_tanemura_exists_reversible_sine2_dyson_isde`,
  `PaperLib.ProbabilityTheory.osada_tanemura_exists_sine2_dyson_isde`,
  `PaperLib.ProbabilityTheory.isEquilibriumDysonLaw_reversible`,
  `PaperLib.ProbabilityTheory.osada_tanemura_sine2_dyson_pathTail_zero_one`,
  `PaperLib.ProbabilityTheory.osada_sine2_dyson_labeled_consistency`,
  `PaperLib.ProbabilityTheory.kawamoto_osada_tanemura_sine2_dyson_lyonsZheng`,
  `PaperLib.ProbabilityTheory.kawamoto_osada_tanemura_sine2_dyson_cond_sde_equiv`.
* `PaperLib.ProbabilityTheory.dysonFullDriftAt_shiftOrderedZSeq`,
  `PaperLib.ProbabilityTheory.hasDysonFullDrift_shiftOrderedZSeq_iff`,
  `PaperLib.ProbabilityTheory.exists_sine2_dyson_diffusion`,
  `PaperLib.ProbabilityTheory.exists_sine2_point_field`,
  `PaperLib.ProbabilityTheory.exists_isLocallyFiniteOrderedSeq_int`,
  `PaperLib.ProbabilityTheory.not_isSine2PointField_nonpos`,
  `PaperLib.ProbabilityTheory.not_isEquilibriumDysonLaw_nonpos`,
  `PaperLib.ProbabilityTheory.not_isSine2DysonDiffusion_nonpos`,
  `PaperLib.ProbabilityTheory.not_exists_orderedZSeq_unlabel_nat`,
  `PaperLib.ProbabilityTheory.not_isLocallyFiniteSet_atanSeq`.

## References

* H. Osada, *Dirichlet form approach to infinite-dimensional Wiener processes with singular
  interactions*, Comm. Math. Phys. **176** (1996), 117–131.
* H. Osada, *Tagged particle processes and their non-explosion criteria*, J. Math. Soc. Japan
  **62**(3) (2010), 867–894.
* H. Osada, *Infinite-dimensional stochastic differential equations related to random matrices*,
  Probab. Theory Relat. Fields **153** (2012), 471–509.
* H. Osada, *Interacting Brownian motions in infinite dimensions with logarithmic interaction
  potentials*, Ann. Probab. **41**(1) (2013), 1–49.
* H. Osada and H. Tanemura, *Infinite-dimensional stochastic differential equations and tail
  $\sigma$-fields*, Probab. Theory Relat. Fields **178** (2020), 1137–1157,
  DOI: `10.1007/s00440-020-00981-y`.
* Y. Kawamoto, H. Osada, and H. Tanemura, *Uniqueness of Dirichlet forms related to infinite
  systems of interacting Brownian motions*, Potential Anal. **55** (2021), 639–676,
  DOI: `10.1007/s11118-020-09872-2`.
* Y. Kawamoto, H. Osada, and H. Tanemura, *Infinite-dimensional stochastic differential equations
  and tail $\sigma$-fields II: the IFC condition*, J. Math. Soc. Japan **74**(1) (2022), 199–256.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd
  ed., De Gruyter Studies in Mathematics **19**, Walter de Gruyter, Berlin (2011),
  DOI: `10.1515/9783110218091`, Lemma 4.1.2 & Sec. 5.7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Drift, ISDE, Tail-Sigma, Splicing, Recombination, and Shift Primitives -/

section DysonPrimitives

/-- Coordinate `i : InnerIdx m` of the time-dependent conditional `m`-particle Dyson drift
`b_w^{m, i}(x, t) = \sum_{j ≠ i, |j| < m} (x^i - x^j)⁻¹ + \lim_{n → ∞} \sum_{m ≤ |j| ≤ n}
(x^i - w_{t ∧ T}^j)⁻¹`. -/
@[expose] def dysonInnerDriftCoord (m : ℕ) (w : OrderedZPath) (T t : ℝ)
    (x : EuclideanSpace ℝ (InnerIdx m)) (i : InnerIdx m) : ℝ :=
  (∑ j : InnerIdx m, if j = i then (0 : ℝ) else (x i - x j)⁻¹) +
    limUnder atTop fun n : ℕ ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (m : ℤ) ≤ |j| then (x i - (w (clampNNReal T t)).1 j)⁻¹ else 0

/-- Definitional unfolding of `dysonInnerDriftCoord`. -/
theorem dysonInnerDriftCoord_def (m : ℕ) (w : OrderedZPath) (T t : ℝ)
    (x : EuclideanSpace ℝ (InnerIdx m)) (i : InnerIdx m) :
    dysonInnerDriftCoord m w T t x i =
      (∑ j : InnerIdx m, if j = i then (0 : ℝ) else (x i - x j)⁻¹) +
        limUnder atTop fun n : ℕ ↦
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if (m : ℤ) ≤ |j| then (x i - (w (clampNNReal T t)).1 j)⁻¹ else 0 := rfl

/-- Time-dependent `EuclideanSpace ℝ (InnerIdx m)`-valued Dyson conditional drift
`b_w^m(t, x)`. -/
@[expose] def dysonInnerDrift (m : ℕ) (w : OrderedZPath) (T t : ℝ)
    (x : EuclideanSpace ℝ (InnerIdx m)) : EuclideanSpace ℝ (InnerIdx m) :=
  WithLp.toLp 2 (dysonInnerDriftCoord m w T t x)

/-- Definitional unfolding of `dysonInnerDrift`. -/
theorem dysonInnerDrift_def (m : ℕ) (w : OrderedZPath) (T t : ℝ)
    (x : EuclideanSpace ℝ (InnerIdx m)) :
    dysonInnerDrift m w T t x = WithLp.toLp 2 (dysonInnerDriftCoord m w T t x) := rfl

/-- Coordinate evaluation of `dysonInnerDrift m w T t x`. -/
@[simp, grind =]
theorem dysonInnerDrift_apply (m : ℕ) (w : OrderedZPath) (T t : ℝ)
    (x : EuclideanSpace ℝ (InnerIdx m)) (i : InnerIdx m) :
    dysonInnerDrift m w T t x i = dysonInnerDriftCoord m w T t x i := rfl

/-- Principal-value full-system logarithmic drift `\lim_{r → ∞} \sum_{|s^i - s^j| < r, j ≠ i}
(s^i - s^j)⁻¹` at coordinate `i : ℤ`. -/
@[expose] def dysonFullDriftAt (s : OrderedZSeq) (i : ℤ) : ℝ :=
  limUnder atTop fun r : ℝ ↦
    ∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < r then (s.1 i - s.1 j)⁻¹ else 0

/-- Definitional unfolding of `dysonFullDriftAt`. -/
theorem dysonFullDriftAt_def (s : OrderedZSeq) (i : ℤ) :
    dysonFullDriftAt s i = limUnder atTop fun r : ℝ ↦
      ∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < r then (s.1 i - s.1 j)⁻¹ else 0 := rfl

/-- Convergence predicate for the principal-value full-system Dyson drift at `(s, i)`. -/
@[expose] def HasDysonFullDrift (s : OrderedZSeq) (i : ℤ) : Prop :=
  ∃ L : ℝ, Tendsto
    (fun r : ℝ ↦ ∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < r then (s.1 i - s.1 j)⁻¹ else 0)
    atTop (𝓝 L)

/-- Characterization of `HasDysonFullDrift`. -/
@[grind =]
theorem hasDysonFullDrift_iff {s : OrderedZSeq} {i : ℤ} :
    HasDysonFullDrift s i ↔ ∃ L : ℝ, Tendsto
      (fun r : ℝ ↦ ∑' j : ℤ, if j ≠ i ∧ |s.1 i - s.1 j| < r then (s.1 i - s.1 j)⁻¹ else 0)
      atTop (𝓝 L) := Iff.rfl

/-- Filtered equilibrium solution `(X, B, P, ℱ)` to the infinite-dimensional Dyson SDE with
`β = 2`, initial law `μ ∘ canonicalLabel⁻¹`, `μ`-stationarity, pathwise density regularity, and
driving `ℱ`-adapted independent Brownian motions `(B^i)_{i ∈ ℤ}`. -/
@[expose] def IsDysonISDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (θ : ℝ) (μ : Measure (PointConfig ℝ)) (ℱ : Filtration ℝ≥0 mΩ)
    (X : Ω → OrderedZPath) (B : ℤ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsSine2PointField θ μ ∧
  IsProbabilityMeasure P ∧
  Measurable X ∧
  (∀ i : ℤ, Adapted ℱ (fun t ω ↦ (X ω t).1 i)) ∧
  P.map (fun ω ↦ X ω 0) = μ.map canonicalLabel ∧
  (∀ t : ℝ≥0, P.map (fun ω ↦ unlabelConfig (X ω t)) = μ) ∧
  (∀ T : ℕ, ∀ᵐ ω ∂P, ∃ n : ℕ, 1 ≤ n ∧
    ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
      unlabelConfig (X ω t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (X ω t)) ∧
  IsIndepBrownian B P ∧
  IsFilteredIndepPreBrownian ℱ B P ∧
  (∀ (i : ℤ) (t : ℝ≥0), ∀ᵐ ω ∂P,
    (∀ᵐ u ∂(volume.restrict (uIcc (0 : ℝ) (t : ℝ))), HasDysonFullDrift (X ω u.toNNReal) i) ∧
    IntervalIntegrable (fun u : ℝ ↦ dysonFullDriftAt (X ω u.toNNReal) i) volume 0 (t : ℝ) ∧
    (X ω t).1 i - (X ω 0).1 i =
      B i t ω + ∫ u in (0 : ℝ)..(t : ℝ), dysonFullDriftAt (X ω u.toNNReal) i)

/-- Definitional unfolding of `IsDysonISDESolution`. -/
theorem isDysonISDESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (θ : ℝ) (μ : Measure (PointConfig ℝ)) (ℱ : Filtration ℝ≥0 mΩ)
    (X : Ω → OrderedZPath) (B : ℤ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsDysonISDESolution θ μ ℱ X B P ↔
      IsSine2PointField θ μ ∧
      IsProbabilityMeasure P ∧
      Measurable X ∧
      (∀ i : ℤ, Adapted ℱ (fun t ω ↦ (X ω t).1 i)) ∧
      P.map (fun ω ↦ X ω 0) = μ.map canonicalLabel ∧
      (∀ t : ℝ≥0, P.map (fun ω ↦ unlabelConfig (X ω t)) = μ) ∧
      (∀ T : ℕ, ∀ᵐ ω ∂P, ∃ n : ℕ, 1 ≤ n ∧
        ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
          unlabelConfig (X ω t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (X ω t)) ∧
      IsIndepBrownian B P ∧
      IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ (i : ℤ) (t : ℝ≥0), ∀ᵐ ω ∂P,
        (∀ᵐ u ∂(volume.restrict (uIcc (0 : ℝ) (t : ℝ))), HasDysonFullDrift (X ω u.toNNReal) i) ∧
        IntervalIntegrable (fun u : ℝ ↦ dysonFullDriftAt (X ω u.toNNReal) i) volume 0 (t : ℝ) ∧
        (X ω t).1 i - (X ω 0).1 i =
          B i t ω + ∫ u in (0 : ℝ)..(t : ℝ), dysonFullDriftAt (X ω u.toNNReal) i) :=
  Iff.rfl

/-- Initial-law projection from `IsDysonISDESolution`. -/
theorem IsDysonISDESolution.map_eval_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {θ : ℝ} {μ : Measure (PointConfig ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → OrderedZPath} {B : ℤ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsDysonISDESolution θ μ ℱ X B P) :
    P.map (fun ω ↦ X ω 0) = μ.map canonicalLabel := h.2.2.2.2.1

/-- Measurability projection from `IsDysonISDESolution`. -/
theorem IsDysonISDESolution.measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {θ : ℝ} {μ : Measure (PointConfig ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → OrderedZPath} {B : ℤ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsDysonISDESolution θ μ ℱ X B P) : Measurable X := h.2.2.1

/-- Multi-time outer tail `σ`-algebra `⋂_{m = 1}^∞ σ[ϖ_{\mathbf{t}}^{m *}]` on
`OrderedZPath`. -/
@[expose, instance_reducible]
def pathMultiTailSigma (l : ℕ) (t : Fin l → ℝ≥0) : MeasurableSpace OrderedZPath :=
  ⨅ m : ℕ, MeasurableSpace.comap (pathOuterFinEval m t) inferInstance

/-- Definitional unfolding of `pathMultiTailSigma`. -/
theorem pathMultiTailSigma_def (l : ℕ) (t : Fin l → ℝ≥0) :
    pathMultiTailSigma l t =
      ⨅ m : ℕ, MeasurableSpace.comap (pathOuterFinEval m t) inferInstance := rfl

/-- Path tail `σ`-algebra `\mathscr{C}_{\mathrm{path}}^{\infty *} = \bigvee_{\mathbf{t}}
\bigcap_{m = 1}^\infty \sigma[\varpi_{\mathbf{t}}^{m *}]` over strictly increasing finite tuples
`t : Fin l → ℝ≥0`. -/
@[expose, instance_reducible]
def pathTailSigmaField : MeasurableSpace OrderedZPath :=
  ⨆ (p : Σ l : ℕ, { t : Fin l → ℝ≥0 // StrictMono t }), pathMultiTailSigma p.1 p.2.1

/-- Definitional unfolding of `pathTailSigmaField`. -/
theorem pathTailSigmaField_def :
    pathTailSigmaField =
      ⨆ (p : Σ l : ℕ, { t : Fin l → ℝ≥0 // StrictMono t }), pathMultiTailSigma p.1 p.2.1 := rfl

/-- Each multi-time tail `σ`-algebra `pathMultiTailSigma l t` (`StrictMono t`) is contained in
`pathTailSigmaField`. -/
theorem pathMultiTailSigma_le_pathTailSigmaField {l : ℕ} {t : Fin l → ℝ≥0} (ht : StrictMono t) :
    pathMultiTailSigma l t ≤ pathTailSigmaField :=
  le_iSup (fun p : Σ l : ℕ, { t : Fin l → ℝ≥0 // StrictMono t } ↦ pathMultiTailSigma p.1 p.2.1)
    ⟨l, ⟨t, ht⟩⟩

/-- `pathTailSigmaField` is a sub-`σ`-algebra of the Borel `σ`-algebra on `OrderedZPath`. -/
theorem pathTailSigmaField_le_borel :
    pathTailSigmaField ≤ (inferInstance : MeasurableSpace OrderedZPath) := by
  rw [pathTailSigmaField_def]
  refine iSup_le fun ⟨l, t, _⟩ ↦ ?_
  rw [pathMultiTailSigma_def]
  exact iInf_le_of_le 0 (measurable_pathOuterFinEval 0 t).comap_le

/-- Splice inner coordinates `x : EuclideanSpace ℝ (InnerIdx m)` (`|i| < m`) with outer
coordinates `y : OuterIdx m → ℝ` (`m ≤ |i|`) into a full sequence `ℤ → ℝ`. -/
@[expose] def spliceOrderedSeq (m : ℕ) (x : EuclideanSpace ℝ (InnerIdx m)) (y : OuterIdx m → ℝ)
    (i : ℤ) : ℝ :=
  if h : |i| < (m : ℤ) then x ⟨i, h⟩ else y ⟨i, le_of_not_gt h⟩

/-- Definitional unfolding of `spliceOrderedSeq`. -/
theorem spliceOrderedSeq_def (m : ℕ) (x : EuclideanSpace ℝ (InnerIdx m)) (y : OuterIdx m → ℝ)
    (i : ℤ) :
    spliceOrderedSeq m x y i =
      if h : |i| < (m : ℤ) then x ⟨i, h⟩ else y ⟨i, le_of_not_gt h⟩ := rfl

/-- Evaluation of `spliceOrderedSeq` at an inner index `|i| < m`. -/
@[simp, grind =]
theorem spliceOrderedSeq_inner {m : ℕ} (x : EuclideanSpace ℝ (InnerIdx m)) (y : OuterIdx m → ℝ)
    {i : ℤ} (hi : |i| < (m : ℤ)) :
    spliceOrderedSeq m x y i = x ⟨i, hi⟩ := by
  rw [spliceOrderedSeq_def]
  simp only [hi, dite_true]

/-- Evaluation of `spliceOrderedSeq` at an outer index `m ≤ |i|`. -/
@[simp, grind =]
theorem spliceOrderedSeq_outer {m : ℕ} (x : EuclideanSpace ℝ (InnerIdx m)) (y : OuterIdx m → ℝ)
    {i : ℤ} (hi : (m : ℤ) ≤ |i|) :
    spliceOrderedSeq m x y i = y ⟨i, hi⟩ := by
  rw [spliceOrderedSeq_def]
  have hnot : ¬ |i| < (m : ℤ) := not_lt_of_ge hi
  simp only [hnot, dite_false]

/-- Splicing `x ∈ innerChamber m y` with `y ∈ OuterOrdered m` preserves strict monotonicity on
`ℤ`. -/
theorem strictMono_spliceOrderedSeq {m : ℕ} {x : EuclideanSpace ℝ (InnerIdx m)} {y : OuterIdx m → ℝ}
    (hy : y ∈ OuterOrdered m) (hx : x ∈ innerChamber m y) :
    StrictMono (spliceOrderedSeq m x y) := by
  have hsucc : ∀ i : ℤ, spliceOrderedSeq m x y i < spliceOrderedSeq m x y (i + 1) := fun i ↦ by
    by_cases hm : 1 ≤ m
    · rcases (mem_innerChamber_iff hm).mp hx with ⟨hx_ord, hx_lo, hx_hi⟩
      rw [mem_outerOrdered_iff] at hy
      have hsucc_i : i < i + 1 := Int.lt_add_one_iff.mpr le_rfl
      by_cases hi : |i| < (m : ℤ) <;> by_cases hi1 : |i + 1| < (m : ℤ)
      · rw [spliceOrderedSeq_inner x y hi, spliceOrderedSeq_inner x y hi1]
        exact hx_ord ⟨i, hi⟩ ⟨i + 1, hi1⟩ hsucc_i
      · have hi_lt := abs_lt.mp hi; have hi1_ge : (m : ℤ) ≤ |i + 1| := le_of_not_gt hi1
        have heq : i = (m : ℤ) - 1 := by rcases le_abs.mp hi1_ge with hle | hle <;> omega
        rw [spliceOrderedSeq_inner x y hi, spliceOrderedSeq_outer x y hi1_ge]
        have h1 : (⟨i, hi⟩ : InnerIdx m) = ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩ := Subtype.ext heq
        have h2 : (⟨i + 1, hi1_ge⟩ : OuterIdx m) = ⟨(m : ℤ), by simp⟩ :=
          Subtype.ext (show i + 1 = (m : ℤ) by rw [heq]; ring)
        rwa [h1, h2]
      · have hi_ge : (m : ℤ) ≤ |i| := le_of_not_gt hi; have hi1_lt := abs_lt.mp hi1
        have heq : i = -(m : ℤ) := by rcases le_abs.mp hi_ge with hle | hle <;> omega
        rw [spliceOrderedSeq_outer x y hi_ge, spliceOrderedSeq_inner x y hi1]
        have h1 : (⟨i, hi_ge⟩ : OuterIdx m) = ⟨-(m : ℤ), by simp⟩ := Subtype.ext heq
        have h2 : (⟨i + 1, hi1⟩ : InnerIdx m) = ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩ :=
          Subtype.ext (show i + 1 = -(m : ℤ) + 1 by rw [heq])
        rwa [h1, h2]
      · have hi' : (m : ℤ) ≤ |i| := le_of_not_gt hi
        have hi1' : (m : ℤ) ≤ |i + 1| := le_of_not_gt hi1
        rw [spliceOrderedSeq_outer x y hi', spliceOrderedSeq_outer x y hi1']
        exact hy ⟨i, hi'⟩ ⟨i + 1, hi1'⟩ hsucc_i
    · obtain rfl : m = 0 := by omega
      rw [spliceOrderedSeq_outer x y (abs_nonneg i), spliceOrderedSeq_outer x y (abs_nonneg _)]
      exact (mem_outerOrdered_iff.mp hy) ⟨i, abs_nonneg i⟩ ⟨i + 1, abs_nonneg _⟩
        (Int.lt_add_one_iff.mpr le_rfl)
  intro a b hab
  obtain ⟨k, hk⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hab)
  have hb : b = a + 1 + (k : ℤ) := by omega
  rw [hb]; clear hab hk hb
  induction k with
  | zero => simpa using hsucc a
  | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.trans (hsucc (a + 1 + n))

/-- Joint continuity of `(x, y) ↦ spliceOrderedSeq m x y` into `ℤ → ℝ`. -/
@[fun_prop]
theorem continuous_spliceOrderedSeq (m : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (InnerIdx m) × (OuterIdx m → ℝ) ↦
      spliceOrderedSeq m q.1 q.2) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : |i| < (m : ℤ)
  · simp_rw [spliceOrderedSeq_inner _ _ hi]
    exact (EuclideanSpace.proj (⟨i, hi⟩ : InnerIdx m)).continuous.comp continuous_fst
  · have hi' : (m : ℤ) ≤ |i| := le_of_not_gt hi
    simp_rw [spliceOrderedSeq_outer _ _ hi']
    exact (continuous_apply (⟨i, hi'⟩ : OuterIdx m)).comp continuous_snd

/-- Recombine inner coordinates `x : EuclideanSpace ℝ (InnerIdx m)` and an outer point
configuration `s : PointConfig ℝ` into a full point configuration `∑_{|i| < m} δ_{x^i} + s`. -/
@[expose] def recombinePoint {m : ℕ} (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) :
    PointConfig ℝ :=
  ⟨Set.range p.1 ∪ p.2.pts,
    (IsLocallyFiniteSet.of_finite (Set.finite_range p.1)).union p.2.isLocallyFinite⟩

/-- Definitional unfolding of `recombinePoint`. -/
theorem recombinePoint_def {m : ℕ} (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) :
    recombinePoint p =
      ⟨Set.range p.1 ∪ p.2.pts,
        (IsLocallyFiniteSet.of_finite (Set.finite_range p.1)).union p.2.isLocallyFinite⟩ := rfl

/-- Point set of `recombinePoint p`. -/
@[simp, grind =]
theorem pts_recombinePoint {m : ℕ} (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) :
    (recombinePoint p).pts = Set.range p.1 ∪ p.2.pts := rfl

/-- Euclidean time-`t` evaluation of an inner ordered path `u : InnerOrderedPath m`. -/
@[expose] def innerOrderedPathToEuclid (m : ℕ) (u : InnerOrderedPath m) (t : ℝ≥0) :
    EuclideanSpace ℝ (InnerIdx m) :=
  (u t).1

/-- Time-`t` evaluation of `innerOrderedPathToEuclid`. -/
theorem innerOrderedPathToEuclid_apply (m : ℕ) (u : InnerOrderedPath m) (t : ℝ≥0) :
    innerOrderedPathToEuclid m u t = (u t).1 := rfl

/-- `InnerOrderedPath m` is constructively inhabited by the constant integer path
`t ↦ (i ↦ (i : ℝ))`. -/
theorem nonempty_innerOrderedPath (m : ℕ) : Nonempty (InnerOrderedPath m) := by
  let x₀ : EuclideanSpace ℝ (InnerIdx m) := WithLp.toLp 2 fun i : InnerIdx m ↦ (i.1 : ℝ)
  have hx₀ : x₀ ∈ InnerOrdered m := fun i j hij ↦ by
    change (i.1 : ℝ) < (j.1 : ℝ)
    exact Int.cast_lt.mpr hij
  exact ⟨⟨fun _ ↦ ⟨x₀, hx₀⟩, continuous_const⟩⟩

/-- Index-shift action `i ↦ s^{i + k}` on `OrderedZSeq`. -/
@[expose] def shiftOrderedZSeq (k : ℤ) (s : OrderedZSeq) : OrderedZSeq :=
  ⟨fun i ↦ s.1 (i + k), fun _ _ hij ↦ s.2 (by omega)⟩

/-- Definitional unfolding of `shiftOrderedZSeq`. -/
theorem shiftOrderedZSeq_def (k : ℤ) (s : OrderedZSeq) :
    shiftOrderedZSeq k s = ⟨fun i ↦ s.1 (i + k), fun _ _ hij ↦ s.2 (by omega)⟩ := rfl

/-- Coordinate evaluation of `shiftOrderedZSeq`. -/
@[simp, grind =]
theorem shiftOrderedZSeq_apply (k : ℤ) (s : OrderedZSeq) (i : ℤ) :
    (shiftOrderedZSeq k s).1 i = s.1 (i + k) := rfl

/-- Shifting by `0` is the identity on `OrderedZSeq`. -/
@[simp]
theorem shiftOrderedZSeq_zero (s : OrderedZSeq) : shiftOrderedZSeq 0 s = s := by
  ext i; simp

/-- Index-shift group action on `OrderedZSeq`. -/
theorem shiftOrderedZSeq_add (k l : ℤ) (s : OrderedZSeq) :
    shiftOrderedZSeq k (shiftOrderedZSeq l s) = shiftOrderedZSeq (k + l) s := by
  ext i; simp [add_assoc]

/-- Index shifting preserves local finiteness (`IsLocallyFiniteOrderedSeq`). -/
theorem isLocallyFiniteOrderedSeq_shiftOrderedZSeq (k : ℤ) {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    IsLocallyFiniteOrderedSeq (shiftOrderedZSeq k s) := by
  rw [isLocallyFiniteOrderedSeq_iff] at hs ⊢
  refine ⟨Filter.tendsto_atTop.mpr fun b ↦ ?_, Filter.tendsto_atBot.mpr fun b ↦ ?_⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 b)
    exact Filter.eventually_atTop.mpr ⟨M - k, fun i hi ↦ hM (i + k) (by omega)⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 b)
    exact Filter.eventually_atBot.mpr ⟨M - k, fun i hi ↦ hM (i + k) (by omega)⟩

/-- Unlabeling is invariant under integer index shifts `shiftOrderedZSeq k`. -/
@[simp]
theorem unlabelConfig_shiftOrderedZSeq (k : ℤ) (s : OrderedZSeq) :
    unlabelConfig (shiftOrderedZSeq k s) = unlabelConfig s := by
  have hiff : IsLocallyFiniteOrderedSeq (shiftOrderedZSeq k s) ↔ IsLocallyFiniteOrderedSeq s :=
    ⟨fun h ↦ by
      simpa [shiftOrderedZSeq_add] using isLocallyFiniteOrderedSeq_shiftOrderedZSeq (-k) h,
      isLocallyFiniteOrderedSeq_shiftOrderedZSeq k⟩
  by_cases hs : IsLocallyFiniteOrderedSeq s
  · ext x
    rw [pts_unlabelConfig_of_isLocallyFinite (hiff.mpr hs),
      pts_unlabelConfig_of_isLocallyFinite hs]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simp [hi]⟩⟩
  · rw [unlabelConfig_of_not_isLocallyFinite (mt hiff.mp hs),
      unlabelConfig_of_not_isLocallyFinite hs]

private lemma tsum_dysonFullDrift_shiftOrderedZSeq (k : ℤ) (s : OrderedZSeq) (i : ℤ) (r : ℝ) :
    (∑' j : ℤ, if j ≠ i ∧ |(shiftOrderedZSeq k s).1 i - (shiftOrderedZSeq k s).1 j| < r then
        ((shiftOrderedZSeq k s).1 i - (shiftOrderedZSeq k s).1 j)⁻¹ else 0) =
      ∑' j : ℤ, if j ≠ i + k ∧ |s.1 (i + k) - s.1 j| < r then
        (s.1 (i + k) - s.1 j)⁻¹ else 0 := by
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq fun j : ℤ ↦
    if j ≠ i + k ∧ |s.1 (i + k) - s.1 j| < r then (s.1 (i + k) - s.1 j)⁻¹ else 0)
  congr 1; ext j
  exact if_congr (by simp [shiftOrderedZSeq_apply]) rfl rfl

/-- Index-shift equivariance of the principal-value full-system Dyson drift `dysonFullDriftAt`. -/
theorem dysonFullDriftAt_shiftOrderedZSeq (k : ℤ) (s : OrderedZSeq) (i : ℤ) :
    dysonFullDriftAt (shiftOrderedZSeq k s) i = dysonFullDriftAt s (i + k) := by
  simp only [dysonFullDriftAt_def, tsum_dysonFullDrift_shiftOrderedZSeq]

/-- Index-shift equivariance of principal-value full-system drift convergence
`HasDysonFullDrift`. -/
theorem hasDysonFullDrift_shiftOrderedZSeq_iff (k : ℤ) (s : OrderedZSeq) (i : ℤ) :
    HasDysonFullDrift (shiftOrderedZSeq k s) i ↔ HasDysonFullDrift s (i + k) := by
  simp only [hasDysonFullDrift_iff, tsum_dysonFullDrift_shiftOrderedZSeq]

/-- Index-shift action `(w, t) ↦ shiftOrderedZSeq k (w t)` on `OrderedZPath`. -/
@[expose] def shiftOrderedZPath (k : ℤ) (w : OrderedZPath) : OrderedZPath :=
  ⟨fun t ↦ shiftOrderedZSeq k (w t),
    Continuous.subtype_mk
      (continuous_pi fun i ↦ (continuous_apply (i + k)).comp
        (continuous_subtype_val.comp w.continuous)) _⟩

/-- Definitional unfolding of `shiftOrderedZPath`. -/
theorem shiftOrderedZPath_def (k : ℤ) (w : OrderedZPath) :
    shiftOrderedZPath k w =
      ⟨fun t ↦ shiftOrderedZSeq k (w t),
        Continuous.subtype_mk
          (continuous_pi fun i ↦ (continuous_apply (i + k)).comp
            (continuous_subtype_val.comp w.continuous)) _⟩ := rfl

/-- Time-`t` evaluation of `shiftOrderedZPath`. -/
@[simp, grind =]
theorem shiftOrderedZPath_apply (k : ℤ) (w : OrderedZPath) (t : ℝ≥0) :
    shiftOrderedZPath k w t = shiftOrderedZSeq k (w t) := rfl

/-- Shifting by `0` is the identity on `OrderedZPath`. -/
@[simp]
theorem shiftOrderedZPath_zero (w : OrderedZPath) : shiftOrderedZPath 0 w = w := by
  ext t i
  simp

/-- Index-shift group action on `OrderedZPath`. -/
theorem shiftOrderedZPath_add (k l : ℤ) (w : OrderedZPath) :
    shiftOrderedZPath k (shiftOrderedZPath l w) = shiftOrderedZPath (k + l) w := by
  ext t i
  simp [add_assoc]

/-- Continuity of `shiftOrderedZPath k`. -/
@[fun_prop]
theorem continuous_shiftOrderedZPath (k : ℤ) : Continuous (shiftOrderedZPath k) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun i ↦
    (continuous_apply (i + k)).comp (continuous_subtype_val.comp continuous_eval)

/-- Measurability of `shiftOrderedZPath k`. -/
@[fun_prop]
theorem measurable_shiftOrderedZPath (k : ℤ) : Measurable (shiftOrderedZPath k) :=
  (continuous_shiftOrderedZPath k).measurable

end DysonPrimitives

/-! ### 2. Constructive Disintegration Kernels -/

section DisintegrationKernels

local instance instNonemptyInnerOrderedPath (m : ℕ) : Nonempty (InnerOrderedPath m) :=
  nonempty_innerOrderedPath m

private theorem nonempty_orderedZPath : Nonempty OrderedZPath := by
  let s₀ : OrderedZSeq := ⟨fun i : ℤ ↦ (i : ℝ), fun _ _ h ↦ Int.cast_lt.mpr h⟩
  exact ⟨⟨fun _ ↦ s₀, continuous_const⟩⟩

local instance instNonemptyOrderedZPath : Nonempty OrderedZPath :=
  nonempty_orderedZPath

local instance instNonemptyOrderedZSeq : Nonempty OrderedZSeq :=
  ⟨⟨fun i : ℤ ↦ (i : ℝ), fun _ _ h ↦ Int.cast_lt.mpr h⟩⟩

/-- Constructive regular conditional distribution `P_w^m` of the inner particle path
`pathInnerProj m` given the outer particle path `pathOuterProj m`. -/
@[expose] def dysonCondKernel (m : ℕ) (P : Measure OrderedZPath) (w : OrderedZPath) :
    Measure (InnerOrderedPath m) :=
  @dite _ (IsFiniteMeasure P) (Classical.propDecidable _)
    (fun _ ↦ condDistrib (pathInnerProj m) (pathOuterProj m) P (pathOuterProj m w))
    (fun _ ↦ 0)

/-- Identification of `dysonCondKernel` with `ProbabilityTheory.condDistrib`. -/
theorem dysonCondKernel_eq_condDistrib (m : ℕ) (P : Measure OrderedZPath)
    [hP : IsFiniteMeasure P] (w : OrderedZPath) :
    dysonCondKernel m P w =
      condDistrib (pathInnerProj m) (pathOuterProj m) P (pathOuterProj m w) := by
  dsimp only [dysonCondKernel]; split_ifs; rfl

/-- Measurability of `dysonCondKernel m P`. -/
@[fun_prop]
theorem measurable_dysonCondKernel (m : ℕ) (P : Measure OrderedZPath) :
    Measurable (dysonCondKernel m P) := by
  classical
  by_cases hP : IsFiniteMeasure P
  · have heq : dysonCondKernel m P =
        fun w ↦ condDistrib (pathInnerProj m) (pathOuterProj m) P (pathOuterProj m w) := by
      ext w; dsimp only [dysonCondKernel]; split_ifs; rfl
    rw [heq]
    exact (condDistrib (pathInnerProj m) (pathOuterProj m) P).measurable.comp
      (measurable_pathOuterProj m)
  · have heq : dysonCondKernel m P = fun _ ↦ 0 := by
      ext w; dsimp only [dysonCondKernel]; split_ifs; rfl
    rw [heq]; exact measurable_const

/-- Every conditional measure `dysonCondKernel m P w` is a probability measure whenever
`IsProbabilityMeasure P`. -/
theorem isProbabilityMeasure_dysonCondKernel (m : ℕ) {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] (w : OrderedZPath) :
    IsProbabilityMeasure (dysonCondKernel m P w) := by
  rw [dysonCondKernel_eq_condDistrib]
  exact IsMarkovKernel.isProbabilityMeasure (pathOuterProj m w)

/-- `dysonCondKernel m P w` depends only on the outer path projection `pathOuterProj m w`. -/
theorem dysonCondKernel_outer_invariant (m : ℕ) (P : Measure OrderedZPath)
    {w₁ w₂ : OrderedZPath} (hw : pathOuterProj m w₁ = pathOuterProj m w₂) :
    dysonCondKernel m P w₁ = dysonCondKernel m P w₂ := by
  simp only [dysonCondKernel, hw]

/-- Disintegration of `P` along `(pathInnerProj m, pathOuterProj m)` via `dysonCondKernel`. -/
theorem dysonCondKernel_disintegration (m : ℕ) {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] {f : InnerOrderedPath m → OuterOrderedPath m → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ w, f (pathInnerProj m w) (pathOuterProj m w) ∂P =
      ∫⁻ w, (∫⁻ u, f u (pathOuterProj m w) ∂(dysonCondKernel m P w)) ∂P := by
  simp_rw [dysonCondKernel_eq_condDistrib]
  let g : OuterOrderedPath m × InnerOrderedPath m → ℝ≥0∞ := fun p ↦ f p.2 p.1
  have hg : Measurable g := hf.comp measurable_swap
  have hmeas_inner : Measurable (fun y : OuterOrderedPath m ↦
      ∫⁻ u, g (y, u) ∂(condDistrib (pathInnerProj m) (pathOuterProj m) P y)) :=
    hg.lintegral_kernel_prod_right'
  have hdis := compProd_map_condDistrib (μ := P)
    (measurable_pathOuterProj m).aemeasurable (measurable_pathInnerProj m).aemeasurable
  calc
    ∫⁻ w, f (pathInnerProj m w) (pathOuterProj m w) ∂P
      = ∫⁻ p, g p ∂(P.map (fun w ↦ (pathOuterProj m w, pathInnerProj m w))) :=
        (lintegral_map hg ((measurable_pathOuterProj m).prodMk (measurable_pathInnerProj m))).symm
    _ = ∫⁻ p, g p ∂(P.map (pathOuterProj m) ⊗ₘ
          condDistrib (pathInnerProj m) (pathOuterProj m) P) := by
        rw [hdis]
    _ = ∫⁻ y, (∫⁻ u, g (y, u) ∂(condDistrib (pathInnerProj m) (pathOuterProj m) P y))
          ∂(P.map (pathOuterProj m)) :=
        Measure.lintegral_compProd hg
    _ = ∫⁻ w, (∫⁻ u, f u (pathOuterProj m w)
          ∂(condDistrib (pathInnerProj m) (pathOuterProj m) P (pathOuterProj m w))) ∂P := by
        rw [lintegral_map hmeas_inner (measurable_pathOuterProj m)]

private lemma prob_eq_one_of_compl_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) (h0 : μ Sᶜ = 0) : μ S = 1 := by
  rw [measure_compl hS (measure_ne_top μ _), measure_univ, tsub_eq_zero_iff_le] at h0
  exact le_antisymm prob_le_one h0

private lemma forall_nnreal_pos_iff_natDiv {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) :
    (∀ t : ℝ≥0, 0 < φ t) ↔
      ∀ N : ℕ, ∃ k : ℕ, ∀ ab : ℕ × ℕ,
        ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1) ≤ (N : ℝ≥0)) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ φ ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)) := by
  constructor
  · intro hpos N
    obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ≥0), le_rfl, NNReal.coe_nonneg _⟩ hφ.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hpos t₀)
    exact ⟨k, fun ab hab ↦ hk.le.trans (ht₀_min ⟨NNReal.coe_nonneg _, hab⟩)⟩
  · intro hforall t
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    obtain ⟨k, hk⟩ := hforall N
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    suffices hle : 1 / ((k : ℝ) + 1) ≤ φ t from hk_pos.trans_le hle
    by_contra hlt
    have hφ_lt : φ t < 1 / ((k : ℝ) + 1) := lt_of_not_ge hlt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuous_iff.mp hφ t (1 / ((k : ℝ) + 1) - φ t) (sub_pos.mpr hφ_lt)
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt hδ_pos
    let a : ℕ := Nat.floor ((t : ℝ) * ((b : ℝ) + 1))
    let s : ℝ≥0 := (a : ℝ≥0) / ((b : ℝ≥0) + 1)
    have hden_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hs_real : (s : ℝ) = (a : ℝ) / ((b : ℝ) + 1) := by simp [s]
    have hs_le_t : s ≤ t := by
      change (s : ℝ) ≤ (t : ℝ); rw [hs_real, div_le_iff₀ hden_pos]
      exact Nat.floor_le (mul_nonneg t.coe_nonneg hden_pos.le)
    have ht_lt_s : (t : ℝ) < (s : ℝ) + 1 / ((b : ℝ) + 1) := by
      rw [hs_real, ← add_div, lt_div_iff₀ hden_pos]; exact Nat.lt_floor_add_one _
    have hdist_st : dist s t < δ := by
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_le_t))]
      linarith
    have hdist_φ := hδ s hdist_st; rw [Real.dist_eq] at hdist_φ
    have hφs_ge : 1 / ((k : ℝ) + 1) ≤ φ s := hk (a, b) (hs_le_t.trans (by exact_mod_cast hN))
    linarith [(abs_lt.mp hdist_φ).2]

private lemma measurableSet_innerChamber_prod (m : ℕ) (hm : 1 ≤ m) :
    MeasurableSet { p : InnerOrderedPath m × OuterOrderedPath m |
      ∀ t : ℝ≥0, (p.1 t).1 ∈ innerChamber m (p.2 t).1 } := by
  let idxLo : OuterIdx m := ⟨-(m : ℤ), by simp⟩
  let idxLoIn : InnerIdx m := ⟨-(m : ℤ) + 1, by rw [abs_lt]; omega⟩
  let idxHiIn : InnerIdx m := ⟨(m : ℤ) - 1, by rw [abs_lt]; omega⟩
  let idxHi : OuterIdx m := ⟨(m : ℤ), by simp⟩
  let gLo : InnerOrderedPath m × OuterOrderedPath m → ℝ≥0 → ℝ :=
    fun p t ↦ (p.1 t).1 idxLoIn - (p.2 t).1 idxLo
  let gHi : InnerOrderedPath m × OuterOrderedPath m → ℝ≥0 → ℝ :=
    fun p t ↦ (p.2 t).1 idxHi - (p.1 t).1 idxHiIn
  have hmeas_side : ∀ {g : InnerOrderedPath m × OuterOrderedPath m → ℝ≥0 → ℝ},
      (∀ t : ℝ≥0, Continuous (fun p ↦ g p t)) →
      MeasurableSet (⋂ N : ℕ, ⋃ k : ℕ, ⋂ ab : ℕ × ℕ,
        { p | (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1) ≤ (N : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ g p ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)) }) := fun hg ↦
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun ab ↦ by
      by_cases hq : (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1) ≤ (N : ℝ≥0)
      · simpa [hq] using measurableSet_le measurable_const
          (hg ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1))).measurable
      · simp [hq]
  have hG_eq : { p : InnerOrderedPath m × OuterOrderedPath m |
        ∀ t : ℝ≥0, (p.1 t).1 ∈ innerChamber m (p.2 t).1 } =
      (⋂ N : ℕ, ⋃ k : ℕ, ⋂ ab : ℕ × ℕ,
        { p | (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1) ≤ (N : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ gLo p ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)) }) ∩
      (⋂ N : ℕ, ⋃ k : ℕ, ⋂ ab : ℕ × ℕ,
        { p | (ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1) ≤ (N : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ gHi p ((ab.1 : ℝ≥0) / ((ab.2 : ℝ≥0) + 1)) }) := by
    ext p
    have hgLo_t : Continuous (gLo p) :=
      ((EuclideanSpace.proj idxLoIn).continuous.comp
        (continuous_subtype_val.comp p.1.continuous)).sub
        ((continuous_apply idxLo).comp (continuous_subtype_val.comp p.2.continuous))
    have hgHi_t : Continuous (gHi p) :=
      ((continuous_apply idxHi).comp (continuous_subtype_val.comp p.2.continuous)).sub
        ((EuclideanSpace.proj idxHiIn).continuous.comp
          (continuous_subtype_val.comp p.1.continuous))
    have h1 : (∀ t : ℝ≥0, (p.1 t).1 ∈ innerChamber m (p.2 t).1) ↔
        (∀ t : ℝ≥0, 0 < gLo p t) ∧ (∀ t : ℝ≥0, 0 < gHi p t) := by
      simp_rw [mem_innerChamber_iff hm]
      exact ⟨fun h ↦ ⟨fun t ↦ sub_pos.mpr (h t).2.1, fun t ↦ sub_pos.mpr (h t).2.2⟩,
        fun ⟨hlo, hhi⟩ t ↦ ⟨(p.1 t).2, sub_pos.mp (hlo t), sub_pos.mp (hhi t)⟩⟩
    rw [mem_ofPred_eq, h1, forall_nnreal_pos_iff_natDiv hgLo_t, forall_nnreal_pos_iff_natDiv hgHi_t]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  rw [hG_eq]
  refine (hmeas_side fun t ↦ ?_).inter (hmeas_side fun t ↦ ?_)
  · exact ((EuclideanSpace.proj idxLoIn).continuous.comp
      (continuous_subtype_val.comp ((continuous_eval_const t).comp continuous_fst))).sub
      ((continuous_apply idxLo).comp
        (continuous_subtype_val.comp ((continuous_eval_const t).comp continuous_snd)))
  · exact ((continuous_apply (A := fun _ : OuterIdx m ↦ ℝ) idxHi).comp
      (continuous_subtype_val.comp ((continuous_eval_const t).comp continuous_snd))).sub
      ((EuclideanSpace.proj idxHiIn).continuous.comp
        (continuous_subtype_val.comp ((continuous_eval_const t).comp continuous_fst)))

private lemma measurableSet_innerChamber_path (m : ℕ) (w : OrderedZPath) :
    MeasurableSet { u : InnerOrderedPath m |
      ∀ t : ℝ≥0, (u t).1 ∈ innerChamber m (pathOuterEval m t w) } := by
  by_cases hm : 1 ≤ m
  · exact (measurableSet_innerChamber_prod m hm).preimage
      (measurable_id.prodMk (measurable_const (a := pathOuterProj m w)))
  · obtain rfl : m = 0 := by omega
    convert MeasurableSet.univ using 1; ext u; simp [innerChamber_def]

/-- For `P`-almost every `w`, `dysonCondKernel m P w` is concentrated on paths staying inside
`innerChamber m (pathOuterEval m t w)` for all `t : ℝ≥0`. -/
theorem dysonCondKernel_innerChamber_ae (m : ℕ) {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] :
    ∀ᵐ w ∂P, (dysonCondKernel m P w)
      { u | ∀ t : ℝ≥0, (u t).1 ∈ innerChamber m (pathOuterEval m t w) } = 1 := by
  by_cases hm : 1 ≤ m
  · let G : Set (InnerOrderedPath m × OuterOrderedPath m) :=
      { p | ∀ t : ℝ≥0, (p.1 t).1 ∈ innerChamber m (p.2 t).1 }
    let f : InnerOrderedPath m → OuterOrderedPath m → ℝ≥0∞ := fun u y ↦ Gᶜ.indicator 1 (u, y)
    have hf_meas : Measurable (Function.uncurry f) :=
      measurable_const.indicator (measurableSet_innerChamber_prod m hm).compl
    have hzero : ∫⁻ w, (∫⁻ u, f u (pathOuterProj m w) ∂(dysonCondKernel m P w)) ∂P = 0 := by
      rw [← dysonCondKernel_disintegration m hf_meas]
      simp [f, G, Set.indicator_of_notMem, innerRestrict_mem_innerChamber]
    have hmeas_rhs : Measurable (fun w : OrderedZPath ↦
        ∫⁻ u, f u (pathOuterProj m w) ∂(dysonCondKernel m P w)) := by
      simp_rw [dysonCondKernel_eq_condDistrib]
      exact ((hf_meas.comp measurable_swap).lintegral_kernel_prod_right').comp
        (measurable_pathOuterProj m)
    filter_upwards [(lintegral_eq_zero_iff hmeas_rhs).mp hzero] with w hw
    dsimp only [Pi.zero_apply] at hw
    let S_ch : Set (InnerOrderedPath m) :=
      { u | ∀ t : ℝ≥0, (u t).1 ∈ innerChamber m (pathOuterEval m t w) }
    have hS_ch_meas : MeasurableSet S_ch := measurableSet_innerChamber_path m w
    have hind_eq : (fun u ↦ f u (pathOuterProj m w)) = S_chᶜ.indicator 1 := rfl
    rw [hind_eq, lintegral_indicator_one hS_ch_meas.compl] at hw
    have _ : IsProbabilityMeasure (dysonCondKernel m P w) :=
      isProbabilityMeasure_dysonCondKernel m w
    exact prob_eq_one_of_compl_eq_zero hS_ch_meas hw
  · obtain rfl : m = 0 := by omega
    refine Filter.Eventually.of_forall fun w ↦ ?_
    have _ : IsProbabilityMeasure (dysonCondKernel 0 P w) :=
      isProbabilityMeasure_dysonCondKernel 0 w
    rw [show { u : InnerOrderedPath 0 |
        ∀ t : ℝ≥0, (u t).1 ∈ innerChamber 0 (pathOuterEval 0 t w) } = Set.univ by
      ext u; simp [innerChamber_def], measure_univ]

/-- For `P`-almost every `w`, `dysonCondKernel m P w` is concentrated on paths starting in
`labelZeroChamber m` and remaining in `innerChamber m (pathOuterEval m t w)` for all `t : ℝ≥0`. -/
theorem dysonCondKernel_support_ae (m : ℕ) {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P : Measure OrderedZPath} [IsProbabilityMeasure P] (hμ : IsSine2PointField θ μ)
    (hP0 : P.map (fun w ↦ w 0) = μ.map canonicalLabel) :
    ∀ᵐ w ∂P, (dysonCondKernel m P w) { u | (u 0).1 ∈ labelZeroChamber m ∧
      ∀ t : ℝ≥0, (u t).1 ∈ innerChamber m (pathOuterEval m t w) } = 1 := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let S₀ : Set (InnerOrderedPath m) := { u | (u 0).1 ∈ labelZeroChamber m }
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_labelZeroChamber m).preimage
    (continuous_subtype_val.comp (continuous_eval_const 0)).measurable
  let f₀ : InnerOrderedPath m → OuterOrderedPath m → ℝ≥0∞ := fun u _ ↦ S₀ᶜ.indicator 1 u
  have hf₀_meas : Measurable (Function.uncurry f₀) :=
    (measurable_const.indicator hS₀_meas.compl).comp measurable_fst
  let B₀ : Set OrderedZSeq := { s | innerRestrict m s.1 ∈ labelZeroChamber m }
  have hB₀_meas : MeasurableSet B₀ := (measurableSet_labelZeroChamber m).preimage
    ((measurable_innerRestrict m).comp continuous_subtype_val.measurable)
  have heval0_meas : Measurable (fun w : OrderedZPath ↦ w 0) := (continuous_eval_const 0).measurable
  have hP_null : P { w : OrderedZPath | (pathInnerProj m w 0).1 ∉ labelZeroChamber m } = 0 := by
    change P ((fun w : OrderedZPath ↦ w 0) ⁻¹' B₀ᶜ) = 0
    rw [← Measure.map_apply heval0_meas hB₀_meas.compl, hP0,
      Measure.map_apply measurable_canonicalLabel hB₀_meas.compl]
    have hsub : canonicalLabel ⁻¹' B₀ᶜ ⊆ twoSidedInfiniteConfigᶜ := fun ω hω_not hω_two ↦
      hω_not (innerRestrict_canonicalLabel_mem_labelZeroChamber m hω_two)
    have hcompl0 : μ twoSidedInfiniteConfigᶜ = 0 := by
      rw [measure_compl measurableSet_twoSidedInfiniteConfig (measure_ne_top μ _),
        hμ.measure_twoSidedInfiniteConfig, measure_univ, tsub_self]
    exact measure_mono_null hsub hcompl0
  have hrhs_eq : (fun w : OrderedZPath ↦ (dysonCondKernel m P w) S₀ᶜ) =
      fun w ↦ ∫⁻ u, f₀ u (pathOuterProj m w) ∂(dysonCondKernel m P w) := funext fun w ↦ by
    dsimp only [f₀]; rw [lintegral_indicator_one hS₀_meas.compl]
  have hzero : ∫⁻ w, (dysonCondKernel m P w) S₀ᶜ ∂P = 0 := by
    rw [hrhs_eq, ← dysonCondKernel_disintegration m hf₀_meas]
    have hlhs_eq : (fun w : OrderedZPath ↦ f₀ (pathInnerProj m w) (pathOuterProj m w)) =
        ((fun w : OrderedZPath ↦ w 0) ⁻¹' B₀ᶜ).indicator 1 := rfl
    rw [hlhs_eq, lintegral_indicator_one (hB₀_meas.compl.preimage heval0_meas)]
    exact hP_null
  have hmeas_S₀c : Measurable (fun w : OrderedZPath ↦ (dysonCondKernel m P w) S₀ᶜ) := by
    rw [hrhs_eq]; simp_rw [dysonCondKernel_eq_condDistrib]
    exact ((hf₀_meas.comp measurable_swap).lintegral_kernel_prod_right').comp
      (measurable_pathOuterProj m)
  filter_upwards [(lintegral_eq_zero_iff hmeas_S₀c).mp hzero,
    dysonCondKernel_innerChamber_ae m] with w hw0 hwch
  have _ : IsProbabilityMeasure (dysonCondKernel m P w) := isProbabilityMeasure_dysonCondKernel m w
  let S_ch : Set (InnerOrderedPath m) :=
    { u | ∀ t : ℝ≥0, (u t).1 ∈ innerChamber m (pathOuterEval m t w) }
  have hS_ch_meas : MeasurableSet S_ch := measurableSet_innerChamber_path m w
  have hS_ch_c : (dysonCondKernel m P w) S_chᶜ = 0 := by
    rw [measure_compl hS_ch_meas (measure_ne_top _ _), hwch, measure_univ, tsub_self]
  change (dysonCondKernel m P w) (S₀ ∩ S_ch) = 1
  exact prob_eq_one_of_compl_eq_zero (hS₀_meas.inter hS_ch_meas)
    (by rw [Set.compl_inter]; exact measure_union_null hw0 hS_ch_c)

/-- Constructive quenched regular conditional distribution `P_x^\infty` given `w ↦ w 0`. -/
@[expose] def dysonQuenchedKernel (P : Measure OrderedZPath) (x : OrderedZSeq) :
    Measure OrderedZPath :=
  @dite _ (IsFiniteMeasure P) (Classical.propDecidable _)
    (fun _ ↦ condDistrib id (fun w : OrderedZPath ↦ w 0) P x)
    (fun _ ↦ 0)

/-- Identification of `dysonQuenchedKernel` with `ProbabilityTheory.condDistrib`. -/
theorem dysonQuenchedKernel_eq_condDistrib (P : Measure OrderedZPath)
    [hP : IsFiniteMeasure P] (x : OrderedZSeq) :
    dysonQuenchedKernel P x = condDistrib id (fun w : OrderedZPath ↦ w 0) P x := by
  dsimp only [dysonQuenchedKernel]; split_ifs; rfl

/-- Measurability of `dysonQuenchedKernel P`. -/
@[fun_prop]
theorem measurable_dysonQuenchedKernel (P : Measure OrderedZPath) :
    Measurable (dysonQuenchedKernel P) := by
  classical
  by_cases hP : IsFiniteMeasure P
  · convert (condDistrib id (fun w : OrderedZPath ↦ w 0) P).measurable using 1
    ext x; simp [dysonQuenchedKernel, hP]
  · convert (measurable_const (a := (0 : Measure OrderedZPath))) using 1
    ext x; simp [dysonQuenchedKernel, hP]

/-- Every quenched measure `dysonQuenchedKernel P x` is a probability measure whenever
`IsProbabilityMeasure P`. -/
theorem isProbabilityMeasure_dysonQuenchedKernel {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] (x : OrderedZSeq) :
    IsProbabilityMeasure (dysonQuenchedKernel P x) := by
  rw [dysonQuenchedKernel_eq_condDistrib]; exact IsMarkovKernel.isProbabilityMeasure x

/-- Quenched initial-configuration disintegration of `P` along `w ↦ w 0`. -/
theorem dysonQuenchedKernel_disintegration {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] {A : Set OrderedZPath} (hA : MeasurableSet A) :
    P A = ∫⁻ x, dysonQuenchedKernel P x A ∂(P.map (fun w ↦ w 0)) := by
  simp_rw [dysonQuenchedKernel_eq_condDistrib]
  let π : OrderedZPath → OrderedZSeq := fun w ↦ w 0
  have hπ : Measurable π := (continuous_eval_const 0).measurable
  have happly := congrArg (fun ν : Measure (OrderedZSeq × OrderedZPath) ↦ ν (Set.univ ×ˢ A))
    (compProd_map_condDistrib (μ := P) hπ.aemeasurable measurable_id.aemeasurable)
  rw [Measure.compProd_apply (MeasurableSet.univ.prod hA),
    Measure.map_apply (hπ.prodMk measurable_id) (MeasurableSet.univ.prod hA)] at happly
  have hpre : (fun w : OrderedZPath ↦ (π w, w)) ⁻¹' (Set.univ ×ˢ A) = A := by ext w; simp
  change ∫⁻ a, (condDistrib id π P a) (Prod.mk a ⁻¹' (Set.univ ×ˢ A)) ∂(P.map π) =
      P ((fun w ↦ (π w, w)) ⁻¹' (Set.univ ×ˢ A)) at happly
  rw [hpre] at happly; rw [← happly]
  exact lintegral_congr fun x ↦ by simp [π]

/-- For `(P.map (fun w ↦ w 0))`-almost every `x`, `dysonQuenchedKernel P x` is concentrated on
paths starting at `x`. -/
theorem dysonQuenchedKernel_eval_zero_ae {P : Measure OrderedZPath}
    [IsProbabilityMeasure P] :
    ∀ᵐ x ∂(P.map (fun w ↦ w 0)), dysonQuenchedKernel P x { w | w 0 = x } = 1 := by
  let π : OrderedZPath → OrderedZSeq := fun w ↦ w 0
  have hπ : Measurable π := (continuous_eval_const 0).measurable
  have h1 : condDistrib π π P =ᵐ[P.map π] (condDistrib id π P).map π :=
    condDistrib_comp (X := π) (Y := id) hπ.aemeasurable aemeasurable_id hπ
  filter_upwards [h1, condDistrib_self hπ.aemeasurable] with x hx1 hx2
  rw [dysonQuenchedKernel_eq_condDistrib]
  have hmap : (condDistrib id π P x).map π = Measure.dirac x := by
    rw [← Kernel.map_apply _ hπ, ← hx1, hx2, Kernel.id_apply]
  change (condDistrib id π P x) (π ⁻¹' {x}) = 1
  rw [← Measure.map_apply hπ (measurableSet_singleton x), hmap,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp

end DisintegrationKernels

/-! ### 3. Equilibrium Dyson Law, Proved Consistency, and Four Published Pillars -/

section EquilibriumPillars

/-- Equilibrium Dyson diffusion (`β = 2`) law predicate at inverse-temperature scale `θ > 0`:
`(μ, P_inf)` supports a canonical coordinate ISDE solution on `OrderedZPath`, satisfies pathwise
ISDE uniqueness in law across probability spaces in universe `u`, and exhibits `P_inf`-a.e.
convergent time-`0` principal-value interaction drift at index `0`. -/
@[expose] def IsEquilibriumDysonLaw.{u} (θ : ℝ) (μ : Measure (PointConfig ℝ))
    (P_inf : Measure OrderedZPath) : Prop :=
  (∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath))
    (B : ℤ → ℝ≥0 → OrderedZPath → ℝ), IsDysonISDESolution θ μ ℱ id B P_inf) ∧
  (∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : Ω → OrderedZPath)
    (B : ℤ → ℝ≥0 → Ω → ℝ) (P : Measure Ω),
    IsDysonISDESolution θ μ ℱ X B P → P.map X = P_inf) ∧
  (∀ᵐ w ∂P_inf, ∃ L : ℝ, Tendsto (fun n : ℕ ↦
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if 1 ≤ |j| then ((w 0).1 0 - (w 0).1 j)⁻¹ else 0) atTop (𝓝 L))

/-- Definitional unfolding of `IsEquilibriumDysonLaw`. -/
theorem isEquilibriumDysonLaw_def.{u} (θ : ℝ) (μ : Measure (PointConfig ℝ))
    (P_inf : Measure OrderedZPath) :
    IsEquilibriumDysonLaw.{u} θ μ P_inf ↔
      (∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath))
        (B : ℤ → ℝ≥0 → OrderedZPath → ℝ), IsDysonISDESolution θ μ ℱ id B P_inf) ∧
      (∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : Ω → OrderedZPath)
        (B : ℤ → ℝ≥0 → Ω → ℝ) (P : Measure Ω),
        IsDysonISDESolution θ μ ℱ X B P → P.map X = P_inf) ∧
      (∀ᵐ w ∂P_inf, ∃ L : ℝ, Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if 1 ≤ |j| then ((w 0).1 0 - (w 0).1 j)⁻¹ else 0) atTop (𝓝 L)) :=
  Iff.rfl

/-- Canonical ISDE solution projection from `IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.exists_isde.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath))
      (B : ℤ → ℝ≥0 → OrderedZPath → ℝ), IsDysonISDESolution θ μ ℱ id B P_inf :=
  h.1

/-- Pathwise ISDE uniqueness in law projection from `IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.isde_uniqueness.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf)
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → OrderedZPath} {B : ℤ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsDysonISDESolution θ μ ℱ X B P) : P.map X = P_inf :=
  h.2.1 Ω mΩ ℱ X B P hX

/-- Time-`0` principal-value interaction drift convergence projection from
`IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.timeZero_drift_ae.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    ∀ᵐ w ∂P_inf, ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if 1 ≤ |j| then ((w 0).1 0 - (w 0).1 j)⁻¹ else 0) atTop (𝓝 L) :=
  h.2.2

/-- Determinantal sine$_2$ point-field projection from `IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.isSine2PointField.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    IsSine2PointField θ μ :=
  let ⟨_, _, hB⟩ := h.1
  hB.1

/-- Probability-measure projection from `IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.isProbabilityMeasure.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    IsProbabilityMeasure P_inf :=
  let ⟨_, _, hB⟩ := h.1
  hB.2.1

/-- Initial-law identity `P_inf.map (fun w ↦ w 0) = μ.map canonicalLabel` from
`IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.map_eval_zero.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    P_inf.map (fun w ↦ w 0) = μ.map canonicalLabel :=
  let ⟨_, _, hB⟩ := h.1
  hB.map_eval_zero

/-- Unlabeled marginal stationarity `P_inf.map (fun w ↦ unlabelConfig (w t)) = μ` from
`IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.unlabeled_stationary.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) (t : ℝ≥0) :
    P_inf.map (fun w ↦ unlabelConfig (w t)) = μ :=
  let ⟨_, _, hB⟩ := h.1
  hB.2.2.2.2.2.1 t

/-- Pathwise density-box confinement and local finiteness on `[0, T]` from
`IsEquilibriumDysonLaw`. -/
theorem IsEquilibriumDysonLaw.densityBox_ae.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) (T : ℕ) :
    ∀ᵐ w ∂P_inf, ∃ n : ℕ, 1 ≤ n ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
        unlabelConfig (w t) ∈ configDensityBox n ∧ IsLocallyFiniteOrderedSeq (w t) :=
  let ⟨_, _, hB⟩ := h.1
  hB.2.2.2.2.2.2.1 T

/-- **Cross-universe law uniqueness of equilibrium Dyson diffusions**: any two equilibrium
Dyson laws `(μ₁, P₁)` and `(μ₂, P₂)` at the same scale `θ` coincide (`μ₁ = μ₂ ∧ P₁ = P₂`), proved
under standard Lean axioms by combining determinantal `sine₂` point-field uniqueness
(`eq_of_isSine2PointField`) with `ULift` transport into `IsEquilibriumDysonLaw.isde_uniqueness`. -/
theorem eq_of_isEquilibriumDysonLaw.{u, v} {θ : ℝ}
    {μ₁ μ₂ : Measure (PointConfig ℝ)} {P₁ P₂ : Measure OrderedZPath}
    (h₁ : IsEquilibriumDysonLaw.{u} θ μ₁ P₁) (h₂ : IsEquilibriumDysonLaw.{v} θ μ₂ P₂) :
    μ₁ = μ₂ ∧ P₁ = P₂ := by
  have hμ : μ₁ = μ₂ := eq_of_isSine2PointField h₁.isSine2PointField h₂.isSine2PointField
  refine ⟨hμ, ?_⟩
  obtain ⟨ℱ, B, hSol⟩ := h₁.exists_isde
  subst hμ
  let mΩ := uliftOrderedZPathSpace.{v}
  let P' : @Measure (ULift.{v} OrderedZPath) mΩ :=
    @Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance mΩ ULift.up P₁
  have _ : IsProbabilityMeasure P₁ := hSol.2.1
  have hSol' : @IsDysonISDESolution (ULift.{v} OrderedZPath) mΩ θ μ₁
      (uliftOrderedZPathFiltration.{v} ℱ) ULift.down (fun i t ω ↦ B i t ω.down) P' :=
    ⟨hSol.1, isProbabilityMeasure_map_uliftUp.{v}, measurable_uliftDown_orderedZPath.{v},
      fun i t ↦ (hSol.2.2.2.1 i t).comp (comap_measurable ULift.down),
      (map_comp_uliftDown_map_uliftUp.{v} P₁ (continuous_eval_const 0).measurable).trans
        hSol.2.2.2.2.1,
      fun t ↦ (map_comp_uliftDown_map_uliftUp.{v} P₁
        (measurable_unlabelConfig.comp (continuous_eval_const t).measurable)).trans
          (hSol.2.2.2.2.2.1 t),
      fun T ↦ ae_ulift_of_ae.{v} (hSol.2.2.2.2.2.2.1 T),
      isIndepBrownian_ulift.{v} hSol.2.2.2.2.2.2.2.1 hSol.2.2.2.2.2.2.2.2.1,
      isFilteredIndepPreBrownian_ulift.{v} hSol.2.2.2.2.2.2.2.1 hSol.2.2.2.2.2.2.2.2.1,
      fun i t ↦ ae_ulift_of_ae.{v} (hSol.2.2.2.2.2.2.2.2.2 i t)⟩
  have huniq := h₂.isde_uniqueness hSol'
  rwa [map_uliftDown_map_uliftUp.{v} P₁] at huniq

/-- **Existence, ISDE uniqueness, and finite-horizon unlabeled time-reversibility of the
infinite-dimensional equilibrium Dyson diffusion (`β = 2`)**: for every scale parameter `θ > 0`,
there exist a `θ`-scaled determinantal sine$_2$ point field `μ` on `ℝ` and a `μ`-reversible
equilibrium path law `P_inf` on `OrderedZPath` satisfying `IsEquilibriumDysonLaw.{u} θ μ P_inf`
and `P_inf.map (unlabelReverse T) = P_inf.map (unlabelRestrict T)` for every horizon `T : ℝ≥0`.

Citations:
* H. Osada, *Dirichlet form approach to infinite-dimensional Wiener processes with singular
  interactions*, Comm. Math. Phys. **176** (1996), 117–131 (symmetric Dirichlet form construction
  of infinite-dimensional interacting Brownian motions).
* H. Osada, *Infinite-dimensional stochastic differential equations related to random matrices*,
  Probab. Theory Relat. Fields **153** (2012), 471–509 (logarithmic derivative of the sine$_2$
  point field and infinite-dimensional Dyson SDE).
* H. Osada, *Interacting Brownian motions in infinite dimensions with logarithmic interaction
  potentials*, Ann. Probab. **41**(1) (2013), 1–49 (strong existence and ISDE formulation for
  `β = 1, 2, 4`).
* H. Osada and H. Tanemura, *Infinite-dimensional stochastic differential equations and tail
  $\sigma$-fields*, Probab. Theory Relat. Fields **178** (2020), 1137–1157,
  DOI: `10.1007/s00440-020-00981-y`, Theorems 3.1 and 3.3 (pathwise ISDE uniqueness under
  tail-triviality and equilibrium initial law).
* Y. Kawamoto, H. Osada, and H. Tanemura, *Uniqueness of Dirichlet forms related to infinite
  systems of interacting Brownian motions*, Potential Anal. **55** (2021), 639–676,
  DOI: `10.1007/s11118-020-09872-2`, Theorem 2.1 (uniqueness of symmetric Dirichlet forms and ISDE
  characterization).
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd
  ed., De Gruyter Studies in Mathematics **19**, Walter de Gruyter, Berlin (2011),
  DOI: `10.1515/9783110218091`, Lemma 4.1.2 & Section 5.7 (time-reversibility of equilibrium path
  measures of symmetric Dirichlet-form diffusions). -/
megatheorem osada_tanemura_exists_reversible_sine2_dyson_isde.{u} {θ : ℝ} (hθ : 0 < θ) :
    ∃ (μ : Measure (PointConfig ℝ)) (P_inf : Measure OrderedZPath),
      IsEquilibriumDysonLaw.{u} θ μ P_inf ∧
      ∀ T : ℝ≥0, P_inf.map (unlabelReverse T) = P_inf.map (unlabelRestrict T)

/-- **Existence and ISDE uniqueness of the infinite-dimensional equilibrium Dyson diffusion
(`β = 2`)**: derived from `osada_tanemura_exists_reversible_sine2_dyson_isde`. -/
@[megatheorem_corollary]
theorem osada_tanemura_exists_sine2_dyson_isde.{u} {θ : ℝ} (hθ : 0 < θ) :
    ∃ (μ : Measure (PointConfig ℝ)) (P_inf : Measure OrderedZPath),
      IsEquilibriumDysonLaw.{u} θ μ P_inf :=
  let ⟨μ, P_inf, hEq, _⟩ := osada_tanemura_exists_reversible_sine2_dyson_isde.{u} hθ
  ⟨μ, P_inf, hEq⟩

/-- **Unlabeled time-reversibility of every equilibrium Dyson law**: any `IsEquilibriumDysonLaw`
at scale `θ` satisfies `P_inf.map (unlabelReverse T) = P_inf.map (unlabelRestrict T)` for every
`T : ℝ≥0`, derived from `osada_tanemura_exists_reversible_sine2_dyson_isde` and
`eq_of_isEquilibriumDysonLaw`. -/
@[megatheorem_corollary]
theorem isEquilibriumDysonLaw_reversible.{u} {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    {P_inf : Measure OrderedZPath} (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) (T : ℝ≥0) :
    P_inf.map (unlabelReverse T) = P_inf.map (unlabelRestrict T) := by
  obtain ⟨μ₀, P₀, h₀, hrev₀⟩ :=
    osada_tanemura_exists_reversible_sine2_dyson_isde.{0} h.isSine2PointField.theta_pos
  have hEq : P_inf = P₀ := (eq_of_isEquilibriumDysonLaw h h₀).2
  exact hEq ▸ hrev₀ T

/-- **Path-tail zero-one law for the equilibrium Dyson diffusion (`β = 2`)**: every event
measurable with respect to `pathTailSigmaField` has `P_inf`-probability `0` or `1`.

Citations:
* H. Osada and H. Tanemura, *Infinite-dimensional stochastic differential equations and tail
  $\sigma$-fields*, Probab. Theory Relat. Fields **178** (2020), 1137–1157, Theorem 5.3
  (triviality of the path tail $\sigma$-algebra for determinantal sine$_2$ Dyson Brownian
  motion). -/
megatheorem osada_tanemura_sine2_dyson_pathTail_zero_one.{u} {θ : ℝ}
    {μ : Measure (PointConfig ℝ)} {P_inf : Measure OrderedZPath}
    (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    ∀ A : Set OrderedZPath, MeasurableSet[pathTailSigmaField] A → P_inf A = 0 ∨ P_inf A = 1

/-- **Consistency of `m`-labeled, unlabeled, and quenched equilibrium Dyson path laws**:
from any equilibrium Dyson law `IsEquilibriumDysonLaw.{u} θ μ P_inf`, there exist `m`-labeled
probability path families `P_labeled m`, an unlabeled probability path family `P_unlabeled`, and
a Borel-measurable labeling path map `l_path` compatible with `canonicalLabel` at time `0`,
`recombinePoint`, `partialUnlabel`, and `partialUnlabelPath` under `dysonQuenchedKernel`.
Proved under standard Lean axioms via standard Borel disintegration and Lusin–Souslin inversion
(`PaperLib.Probability.Diffusion.Dyson.PathLabeling`). -/
theorem osada_sine2_dyson_labeled_consistency.{u} {θ : ℝ}
    {μ : Measure (PointConfig ℝ)} {P_inf : Measure OrderedZPath}
    (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) :
    ∃ (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
        Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
      (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
      (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath),
      Measurable l_path ∧
      (∀ w₀ : ℝ≥0 → PointConfig ℝ, w₀ 0 ∈ twoSidedInfiniteConfig →
        l_path w₀ 0 = canonicalLabel (w₀ 0)) ∧
      (∀ s : PointConfig ℝ, IsProbabilityMeasure (P_unlabeled s)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        IsProbabilityMeasure (P_labeled m p)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        (P_labeled m p).map (fun w_m t ↦ recombinePoint (w_m t)) =
          P_unlabeled (recombinePoint p)) ∧
      (∀ (m : ℕ) (s : PointConfig ℝ), s ∈ twoSidedInfiniteConfig →
        (P_unlabeled s).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t)) =
          P_labeled m (partialUnlabel m (canonicalLabel s))) ∧
      (∀ m : ℕ, ∀ᵐ x ∂(P_inf.map (fun w ↦ w 0)),
        (dysonQuenchedKernel P_inf x).map (partialUnlabelPath m) =
          P_labeled m (partialUnlabel m x)) := by
  have _ : IsProbabilityMeasure μ := h.isSine2PointField.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_inf := h.isProbabilityMeasure
  exact exists_consistent_quenched_labeled_laws h.isSine2PointField.measure_twoSidedInfiniteConfig
    h.map_eval_zero h.densityBox_ae (measurable_dysonQuenchedKernel P_inf)
    isProbabilityMeasure_dysonQuenchedKernel dysonQuenchedKernel_disintegration
    recombinePoint fun _ _ ↦ rfl

/-- **Lyons–Zheng forward/backward Brownian decomposition with measurable net-flux index shift**:
derived from `isEquilibriumDysonLaw_reversible` via `exists_lyonsZheng_of_reversible_isde`
(`PaperLib.Probability.Diffusion.Dyson.LyonsZheng`) using the Borel sequential drift
`dysonFullDriftNat` and canonical time-reversal relabeling. -/
@[megatheorem_corollary]
theorem kawamoto_osada_tanemura_sine2_dyson_lyonsZheng.{u} {θ : ℝ}
    {μ : Measure (PointConfig ℝ)} {P_inf : Measure OrderedZPath}
    (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) (T : ℕ) :
    ∃ (B_fwd B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ) (K : OrderedZPath → ℤ),
      IsIndepBrownian B_fwd P_inf ∧
      IsIndepBrownian B_bwd P_inf ∧
      Measurable K ∧
      ∀ᵐ w ∂P_inf, ∀ (j : ℤ) (t u : ℝ≥0), t ≤ T → u ≤ T →
        (w t).1 j - (w u).1 j =
          (1 / 2 : ℝ) * ((B_fwd j t w - B_fwd j u w) +
            (B_bwd (j + K w) ((T : ℝ≥0) - t) w - B_bwd (j + K w) ((T : ℝ≥0) - u) w)) := by
  obtain ⟨ℱ, B_fwd, hSol⟩ := h.exists_isde
  have _ : IsProbabilityMeasure μ := h.isSine2PointField.isProbabilityMeasure
  have h0_can := ae_eval_zero_canonicalLabel_of_map_eq
    h.isSine2PointField.measure_twoSidedInfiniteConfig h.map_eval_zero
  have hISDE : ∀ (i : ℤ) (t : ℝ≥0), t ≤ (T : ℝ≥0) → ∀ᵐ w ∂P_inf,
      IntervalIntegrable (fun u : ℝ ↦ dysonFullDriftNat (w u.toNNReal) i) volume 0 (t : ℝ) ∧
      (w t).1 i - (w 0).1 i =
        B_fwd i t w + ∫ u in (0 : ℝ)..(t : ℝ), dysonFullDriftNat (w u.toNNReal) i := fun i t ht ↦ by
    filter_upwards [h.densityBox_ae T, hSol.2.2.2.2.2.2.2.2.2 i t]
      with w ⟨_, _, hn⟩ ⟨hHas, hInt, hEq⟩
    exact dysonFullDriftNat_isde_bridge ht (fun s hs ↦ (hn s hs).2) hHas hInt hEq
  obtain ⟨B_bwd, K, hB_bwd, hK, hDecomp⟩ :=
    exists_lyonsZheng_of_reversible_isde T measurable_dysonFullDriftNat
      (fun k _ i hs ↦ dysonFullDriftNat_shift k hs i) hSol.2.2.2.1 h0_can (h.densityBox_ae T)
      hSol.2.2.2.2.2.2.2.1 hSol.2.2.2.2.2.2.2.2.1 hISDE (isEquilibriumDysonLaw_reversible h T)
  exact ⟨B_fwd, B_bwd, K, hSol.2.2.2.2.2.2.2.1, hB_bwd, hK, hDecomp⟩

/-- **Conditional finite-dimensional Dyson SDE equivalence on `[0, T]`**: for `1 ≤ m`, `k : ℤ`,
and `1 ≤ T`, for `(P_inf.map (shiftOrderedZPath k))`-almost every outer path `w`, the conditional
inner law `dysonCondKernel m (P_inf.map (shiftOrderedZPath k)) w` is mutually absolutely
continuous on all `[0, T]`-adapted cylindrical events with a filtered solution `Q` to the
`m`-particle Dyson drift SDE `dysonInnerDrift m w (T : ℝ)` staying inside
`innerChamber m (pathOuterEval m s w)` on `[0, T]`.

Citations:
* H. Osada and H. Tanemura, *Infinite-dimensional stochastic differential equations and tail
  $\sigma$-fields*, Probab. Theory Relat. Fields **178** (2020), 1137–1157, Theorem 3.1
  (conditional finite-dimensional SDE characterization for frozen exterior particle trajectories).
* Y. Kawamoto, H. Osada, and H. Tanemura, *Infinite-dimensional stochastic differential equations
  and tail $\sigma$-fields II: the IFC condition*, J. Math. Soc. Japan **74**(1) (2022), 199–256,
  Theorems 2.1 and 2.2 (strong uniqueness and regular conditional SDE mutual absolute continuity on
  `[0, T]` for the `m`-particle Dyson diffusion). -/
megatheorem kawamoto_osada_tanemura_sine2_dyson_cond_sde_equiv.{u} {θ : ℝ}
    {μ : Measure (PointConfig ℝ)} {P_inf : Measure OrderedZPath}
    (h : IsEquilibriumDysonLaw.{u} θ μ P_inf) {m : ℕ} (hm : 1 ≤ m) (k : ℤ)
    {T : ℕ} (hT : 1 ≤ T) :
    ∀ᵐ w ∂(P_inf.map (shiftOrderedZPath k)),
      ∃ (Q : Measure (InnerOrderedPath m))
        (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (InnerOrderedPath m)))
        (B : InnerIdx m → ℝ≥0 → InnerOrderedPath m → ℝ),
        IsFilteredDriftDiffusion (dysonInnerDrift m w (T : ℝ)) (T : ℝ≥0) ℱ
          (fun u s ↦ (u s).1) B Q ∧
        Q { u : InnerOrderedPath m | ∀ s ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
          (u s).1 ∈ innerChamber m (pathOuterEval m s w) } = 1 ∧
        ∀ S : Set (InnerOrderedPath m), MeasurableSet S →
          (∀ u₁ u₂ : InnerOrderedPath m, (∀ s ≤ (T : ℝ≥0), u₁ s = u₂ s) →
            (u₁ ∈ S ↔ u₂ ∈ S)) →
          ((dysonCondKernel m (P_inf.map (shiftOrderedZPath k)) w) S = 0 ↔ Q S = 0)

end EquilibriumPillars

/-! ### 4. Packaged Equilibrium Dyson Diffusion Predicate and Corollaries -/

section DysonPackage

/-- Packaged equilibrium Dyson diffusion (`β = 2`) specification at inverse-temperature scale
`θ > 0`: equilibrium law `IsEquilibriumDysonLaw.{u} θ μ P_inf`, quenched kernel
`P_inf_x = dysonQuenchedKernel P_inf`, inner marginals `P_m`, conditional inner kernels
`P_m_cond`, consistent `m`-labeled and unlabeled diffusions (`P_labeled`, `P_unlabeled`, `l_path`),
Lyons–Zheng decompositions, and `pathTailSigmaField` triviality. -/
@[expose] def IsSine2DysonDiffusion.{u} (θ : ℝ)
    (μ : Measure (PointConfig ℝ))
    (P_inf : Measure OrderedZPath)
    (P_inf_x : OrderedZSeq → Measure OrderedZPath)
    (P_m : ∀ m : ℕ, Measure (InnerOrderedPath m))
    (P_m_cond : ∀ m : ℕ, OrderedZPath → Measure (InnerOrderedPath m))
    (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
      Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
    (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
    (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath) : Prop :=
  IsEquilibriumDysonLaw.{u} θ μ P_inf ∧
  P_inf_x = dysonQuenchedKernel P_inf ∧
  (∀ m : ℕ, P_m m = P_inf.map (pathInnerProj m)) ∧
  (∀ m : ℕ, P_m_cond m = dysonCondKernel m P_inf) ∧
  Measurable l_path ∧
  (∀ w₀ : ℝ≥0 → PointConfig ℝ, w₀ 0 ∈ twoSidedInfiniteConfig →
    l_path w₀ 0 = canonicalLabel (w₀ 0)) ∧
  (∀ s : PointConfig ℝ, IsProbabilityMeasure (P_unlabeled s)) ∧
  (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
    IsProbabilityMeasure (P_labeled m p)) ∧
  (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
    (P_labeled m p).map (fun w_m t ↦ recombinePoint (w_m t)) =
      P_unlabeled (recombinePoint p)) ∧
  (∀ (m : ℕ) (s : PointConfig ℝ), s ∈ twoSidedInfiniteConfig →
    (P_unlabeled s).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t)) =
      P_labeled m (partialUnlabel m (canonicalLabel s))) ∧
  (∀ m : ℕ, ∀ᵐ x ∂(P_inf.map (fun w ↦ w 0)),
    (P_inf_x x).map (partialUnlabelPath m) = P_labeled m (partialUnlabel m x)) ∧
  (∀ T : ℕ, ∃ (B_fwd B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ) (K : OrderedZPath → ℤ),
    IsIndepBrownian B_fwd P_inf ∧ IsIndepBrownian B_bwd P_inf ∧ Measurable K ∧
    ∀ᵐ w ∂P_inf, ∀ (j : ℤ) (t u : ℝ≥0), t ≤ T → u ≤ T →
      (w t).1 j - (w u).1 j =
        (1 / 2 : ℝ) * ((B_fwd j t w - B_fwd j u w) +
          (B_bwd (j + K w) ((T : ℝ≥0) - t) w - B_bwd (j + K w) ((T : ℝ≥0) - u) w))) ∧
  (∀ A : Set OrderedZPath, MeasurableSet[pathTailSigmaField] A → P_inf A = 0 ∨ P_inf A = 1)

/-- Definitional unfolding of `IsSine2DysonDiffusion`. -/
theorem isSine2DysonDiffusion_def.{u} (θ : ℝ)
    (μ : Measure (PointConfig ℝ))
    (P_inf : Measure OrderedZPath)
    (P_inf_x : OrderedZSeq → Measure OrderedZPath)
    (P_m : ∀ m : ℕ, Measure (InnerOrderedPath m))
    (P_m_cond : ∀ m : ℕ, OrderedZPath → Measure (InnerOrderedPath m))
    (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
      Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
    (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
    (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath) :
    IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path ↔
      IsEquilibriumDysonLaw.{u} θ μ P_inf ∧
      P_inf_x = dysonQuenchedKernel P_inf ∧
      (∀ m : ℕ, P_m m = P_inf.map (pathInnerProj m)) ∧
      (∀ m : ℕ, P_m_cond m = dysonCondKernel m P_inf) ∧
      Measurable l_path ∧
      (∀ w₀ : ℝ≥0 → PointConfig ℝ, w₀ 0 ∈ twoSidedInfiniteConfig →
        l_path w₀ 0 = canonicalLabel (w₀ 0)) ∧
      (∀ s : PointConfig ℝ, IsProbabilityMeasure (P_unlabeled s)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        IsProbabilityMeasure (P_labeled m p)) ∧
      (∀ (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ),
        (P_labeled m p).map (fun w_m t ↦ recombinePoint (w_m t)) =
          P_unlabeled (recombinePoint p)) ∧
      (∀ (m : ℕ) (s : PointConfig ℝ), s ∈ twoSidedInfiniteConfig →
        (P_unlabeled s).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t)) =
          P_labeled m (partialUnlabel m (canonicalLabel s))) ∧
      (∀ m : ℕ, ∀ᵐ x ∂(P_inf.map (fun w ↦ w 0)),
        (P_inf_x x).map (partialUnlabelPath m) = P_labeled m (partialUnlabel m x)) ∧
      (∀ T : ℕ, ∃ (B_fwd B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ) (K : OrderedZPath → ℤ),
        IsIndepBrownian B_fwd P_inf ∧ IsIndepBrownian B_bwd P_inf ∧ Measurable K ∧
        ∀ᵐ w ∂P_inf, ∀ (j : ℤ) (t u : ℝ≥0), t ≤ T → u ≤ T →
          (w t).1 j - (w u).1 j =
            (1 / 2 : ℝ) * ((B_fwd j t w - B_fwd j u w) +
              (B_bwd (j + K w) ((T : ℝ≥0) - t) w - B_bwd (j + K w) ((T : ℝ≥0) - u) w))) ∧
      (∀ A : Set OrderedZPath, MeasurableSet[pathTailSigmaField] A →
        P_inf A = 0 ∨ P_inf A = 1) :=
  Iff.rfl

section Projections

variable {θ : ℝ} {μ : Measure (PointConfig ℝ)}
  {P_inf : Measure OrderedZPath}
  {P_inf_x : OrderedZSeq → Measure OrderedZPath}
  {P_m : ∀ m : ℕ, Measure (InnerOrderedPath m)}
  {P_m_cond : ∀ m : ℕ, OrderedZPath → Measure (InnerOrderedPath m)}
  {P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
    Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ)}
  {P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ)}
  {l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath}

/-- Underlying `IsEquilibriumDysonLaw` projection from `IsSine2DysonDiffusion`. -/
theorem IsSine2DysonDiffusion.isEquilibriumDysonLaw.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path) :
    IsEquilibriumDysonLaw.{u} θ μ P_inf := h.1

/-- Determinantal sine$_2$ point-field projection from `IsSine2DysonDiffusion`. -/
theorem IsSine2DysonDiffusion.isSine2PointField.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path) :
    IsSine2PointField θ μ := h.1.isSine2PointField

/-- Probability-measure projection from `IsSine2DysonDiffusion`. -/
theorem IsSine2DysonDiffusion.isProbabilityMeasure.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path) :
    IsProbabilityMeasure P_inf := h.1.isProbabilityMeasure

/-- Time-`0` principal-value interaction drift projection from `IsSine2DysonDiffusion`. -/
theorem IsSine2DysonDiffusion.timeZero_drift_ae.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path) :
    ∀ᵐ w ∂P_inf, ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if 1 ≤ |j| then ((w 0).1 0 - (w 0).1 j)⁻¹ else 0) atTop (𝓝 L) :=
  h.1.timeZero_drift_ae

/-- Quenched kernel identification `P_inf_x = dysonQuenchedKernel P_inf`. -/
theorem IsSine2DysonDiffusion.quenched_eq.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path) :
    P_inf_x = dysonQuenchedKernel P_inf := h.2.1

/-- Inner marginal identification `P_m m = P_inf.map (pathInnerProj m)`. -/
theorem IsSine2DysonDiffusion.marginal_eq.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (m : ℕ) : P_m m = P_inf.map (pathInnerProj m) := h.2.2.1 m

/-- Conditional inner kernel identification `P_m_cond m = dysonCondKernel m P_inf`. -/
theorem IsSine2DysonDiffusion.cond_eq.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (m : ℕ) : P_m_cond m = dysonCondKernel m P_inf := h.2.2.2.1 m

/-- Labeled-to-unlabeled consistency under `recombinePoint`. -/
theorem IsSine2DysonDiffusion.labeled_to_unlabeled.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (m : ℕ) (p : EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ) :
    (P_labeled m p).map (fun w_m t ↦ recombinePoint (w_m t)) =
      P_unlabeled (recombinePoint p) :=
  h.2.2.2.2.2.2.2.2.1 m p

/-- Unlabeled-to-labeled consistency under `partialUnlabel` and `l_path`. -/
theorem IsSine2DysonDiffusion.unlabeled_to_labeled.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (m : ℕ) {s : PointConfig ℝ} (hs : s ∈ twoSidedInfiniteConfig) :
    (P_unlabeled s).map (fun w₀ t ↦ partialUnlabel m (l_path w₀ t)) =
      P_labeled m (partialUnlabel m (canonicalLabel s)) :=
  h.2.2.2.2.2.2.2.2.2.1 m s hs

/-- Quenched infinite-to-`m`-labeled consistency under `partialUnlabelPath m`. -/
theorem IsSine2DysonDiffusion.infinite_to_labeled.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (m : ℕ) :
    ∀ᵐ x ∂(P_inf.map (fun w ↦ w 0)),
      (P_inf_x x).map (partialUnlabelPath m) = P_labeled m (partialUnlabel m x) :=
  h.2.2.2.2.2.2.2.2.2.2.1 m

/-- Lyons–Zheng forward/backward Brownian decomposition with measurable net-flux index shift `K`. -/
theorem IsSine2DysonDiffusion.lyonsZheng_decomposition.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    (T : ℕ) :
    ∃ (B_fwd B_bwd : ℤ → ℝ≥0 → OrderedZPath → ℝ) (K : OrderedZPath → ℤ),
      IsIndepBrownian B_fwd P_inf ∧ IsIndepBrownian B_bwd P_inf ∧ Measurable K ∧
      ∀ᵐ w ∂P_inf, ∀ (j : ℤ) (t u : ℝ≥0), t ≤ T → u ≤ T →
        (w t).1 j - (w u).1 j =
          (1 / 2 : ℝ) * ((B_fwd j t w - B_fwd j u w) +
            (B_bwd (j + K w) ((T : ℝ≥0) - t) w - B_bwd (j + K w) ((T : ℝ≥0) - u) w)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 T

/-- `0`–`1` triviality of `pathTailSigmaField` under `P_inf`. -/
theorem IsSine2DysonDiffusion.pathTail_trivial.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    {A : Set OrderedZPath} (hA : MeasurableSet[pathTailSigmaField] A) :
    P_inf A = 0 ∨ P_inf A = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 A hA

/-- Unshifted conditional finite-dimensional Dyson SDE equivalence on `[0, T]`, derived from
`kawamoto_osada_tanemura_sine2_dyson_cond_sde_equiv` at `k = 0`. -/
@[megatheorem_corollary]
theorem IsSine2DysonDiffusion.cond_finiteDim_sde_equiv.{u}
    (h : IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path)
    {m : ℕ} (hm : 1 ≤ m) {T : ℕ} (hT : 1 ≤ T) :
    ∀ᵐ w ∂P_inf, ∃ (Q : Measure (InnerOrderedPath m))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (InnerOrderedPath m)))
      (B : InnerIdx m → ℝ≥0 → InnerOrderedPath m → ℝ),
      IsFilteredDriftDiffusion (dysonInnerDrift m w (T : ℝ)) (T : ℝ≥0) ℱ
        (fun u s ↦ (u s).1) B Q ∧
      Q { u : InnerOrderedPath m | ∀ s ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0),
        (u s).1 ∈ innerChamber m (pathOuterEval m s w) } = 1 ∧
      ∀ S : Set (InnerOrderedPath m), MeasurableSet S →
        (∀ u₁ u₂ : InnerOrderedPath m, (∀ s ≤ (T : ℝ≥0), u₁ s = u₂ s) →
          (u₁ ∈ S ↔ u₂ ∈ S)) →
        (P_m_cond m w S = 0 ↔ Q S = 0) := by
  have h0 := kawamoto_osada_tanemura_sine2_dyson_cond_sde_equiv h.isEquilibriumDysonLaw hm 0 hT
  have hid : shiftOrderedZPath 0 = id := funext shiftOrderedZPath_zero
  rw [hid, Measure.map_id] at h0
  filter_upwards [h0] with w ⟨Q, ℱ, B, hSDE, hsupp, hequiv⟩
  refine ⟨Q, ℱ, B, hSDE, hsupp, fun S hS hcyl ↦ ?_⟩
  rw [h.cond_eq m]
  exact hequiv S hS hcyl

end Projections

/-- **Canonical equilibrium Dyson diffusion realization**: for every `θ > 0`, there exist `μ`,
`P_inf`, `P_inf_x`, `P_m`, `P_m_cond`, `P_labeled`, `P_unlabeled`, and `l_path` satisfying
`IsSine2DysonDiffusion.{u}`. -/
@[megatheorem_corollary]
theorem exists_sine2_dyson_diffusion.{u} {θ : ℝ} (hθ : 0 < θ) :
    ∃ (μ : Measure (PointConfig ℝ))
      (P_inf : Measure OrderedZPath)
      (P_inf_x : OrderedZSeq → Measure OrderedZPath)
      (P_m : ∀ m : ℕ, Measure (InnerOrderedPath m))
      (P_m_cond : ∀ m : ℕ, OrderedZPath → Measure (InnerOrderedPath m))
      (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
        Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
      (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
      (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath),
      IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path := by
  obtain ⟨μ, P_inf, hEq⟩ := osada_tanemura_exists_sine2_dyson_isde.{u} hθ
  obtain ⟨P_labeled, P_unlabeled, l_path, hl_m, hl0, hPu, hPl, hlu, hul, hil⟩ :=
    osada_sine2_dyson_labeled_consistency hEq
  exact ⟨μ, P_inf, dysonQuenchedKernel P_inf, fun m ↦ P_inf.map (pathInnerProj m),
    fun m ↦ dysonCondKernel m P_inf, P_labeled, P_unlabeled, l_path,
    hEq, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hl_m, hl0, hPu, hPl, hlu, hul, hil,
    fun T ↦ kawamoto_osada_tanemura_sine2_dyson_lyonsZheng hEq T,
    fun _ hA ↦ osada_tanemura_sine2_dyson_pathTail_zero_one hEq _ hA⟩

/-- **Existence of determinantal sine$_2$ point fields** for every `θ > 0`, extracted from
`exists_sine2_dyson_diffusion`. -/
@[megatheorem_corollary]
theorem exists_sine2_point_field {θ : ℝ} (hθ : 0 < θ) :
    ∃ μ : Measure (PointConfig ℝ), IsSine2PointField θ μ := by
  obtain ⟨μ, _, _, _, _, _, _, _, h⟩ := exists_sine2_dyson_diffusion.{0} hθ
  exact ⟨μ, h.isSine2PointField⟩

end DysonPackage

/-! ### 5. Unconditional Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Nontrivial positive witness**: the integer lattice `i ↦ (i : ℝ)` is a locally finite
strictly ordered $\mathbb{Z}$-sequence whose unlabeling belongs to `twoSidedInfiniteConfig`. -/
theorem exists_isLocallyFiniteOrderedSeq_int :
    ∃ s : OrderedZSeq,
      IsLocallyFiniteOrderedSeq s ∧ unlabelConfig s ∈ twoSidedInfiniteConfig := by
  let s : OrderedZSeq := ⟨fun i : ℤ ↦ (i : ℝ), fun _ _ h ↦ Int.cast_lt.mpr h⟩
  have hs : IsLocallyFiniteOrderedSeq s := by
    rw [isLocallyFiniteOrderedSeq_iff]
    refine ⟨tendsto_intCast_atTop_atTop, Filter.tendsto_atBot_atBot.mpr fun b ↦ ?_⟩
    obtain ⟨N, _⟩ := exists_nat_ge (-b)
    exact ⟨-(N : ℤ), fun i hi ↦ by
      have : (i : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hi
      linarith⟩
  exact ⟨s, hs, unlabelConfig_mem_twoSidedInfiniteConfig hs⟩

/-- **Scale-positivity sharpness (`IsSine2PointField`)**: no measure satisfies
`IsSine2PointField θ μ` when `θ ≤ 0`. -/
theorem not_isSine2PointField_nonpos {θ : ℝ} (hθ : θ ≤ 0) (μ : Measure (PointConfig ℝ)) :
    ¬ IsSine2PointField θ μ := fun h ↦ not_lt_of_ge hθ h.theta_pos

/-- **Scale-positivity sharpness (`IsEquilibriumDysonLaw`)**: no pair `(μ, P_inf)` satisfies
`IsEquilibriumDysonLaw θ μ P_inf` when `θ ≤ 0`. -/
theorem not_isEquilibriumDysonLaw_nonpos.{u} {θ : ℝ} (hθ : θ ≤ 0)
    (μ : Measure (PointConfig ℝ)) (P_inf : Measure OrderedZPath) :
    ¬ IsEquilibriumDysonLaw.{u} θ μ P_inf := fun h ↦
  not_isSine2PointField_nonpos hθ μ h.isSine2PointField

/-- **Scale-positivity sharpness (`IsSine2DysonDiffusion`)**: no tuple satisfies
`IsSine2DysonDiffusion θ` when `θ ≤ 0`. -/
theorem not_isSine2DysonDiffusion_nonpos.{u} {θ : ℝ} (hθ : θ ≤ 0)
    (μ : Measure (PointConfig ℝ)) (P_inf : Measure OrderedZPath)
    (P_inf_x : OrderedZSeq → Measure OrderedZPath)
    (P_m : ∀ m : ℕ, Measure (InnerOrderedPath m))
    (P_m_cond : ∀ m : ℕ, OrderedZPath → Measure (InnerOrderedPath m))
    (P_labeled : ∀ m : ℕ, EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ →
      Measure (ℝ≥0 → EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ))
    (P_unlabeled : PointConfig ℝ → Measure (ℝ≥0 → PointConfig ℝ))
    (l_path : (ℝ≥0 → PointConfig ℝ) → OrderedZPath) :
    ¬ IsSine2DysonDiffusion.{u} θ μ P_inf P_inf_x P_m P_m_cond P_labeled P_unlabeled l_path :=
  fun h ↦ not_isSine2PointField_nonpos hθ μ h.isSine2PointField

/-- **Two-sided infinity sharpness**: the half-infinite simple configuration `ℕ ⊆ ℝ` is locally
finite (`PointConfig ℝ`), yet lies outside `twoSidedInfiniteConfig` and admits no `OrderedZSeq`
parametrization. -/
theorem not_exists_orderedZSeq_unlabel_nat :
    ∃ ω : PointConfig ℝ, ω.pts = Set.range (Nat.cast : ℕ → ℝ) ∧
      ω ∉ twoSidedInfiniteConfig ∧ ¬ ∃ s : OrderedZSeq, Set.range s.1 = ω.pts := by
  have hlf : IsLocallyFiniteSet (Set.range (Nat.cast : ℕ → ℝ)) := by
    rw [isLocallyFiniteSet_iff]; intro Λ hΛ
    obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ((Set.finite_le_nat N).image (Nat.cast : ℕ → ℝ)).subset ?_
    rintro x ⟨⟨n, rfl⟩, hx⟩
    have hdist := hR hx
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hdist
    exact ⟨n, by exact_mod_cast hdist.trans hN, rfl⟩
  let ω : PointConfig ℝ := ⟨Set.range (Nat.cast : ℕ → ℝ), hlf⟩
  refine ⟨ω, rfl, fun hmem ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hemp : ω.pts ∩ Iio 0 = ∅ := by
      ext x; simp only [ω, mem_inter_iff, mem_range, mem_Iio, mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨n, rfl⟩; exact not_lt_of_ge (Nat.cast_nonneg n)
    have hinf := hmem.2; rw [hemp] at hinf; exact hinf Set.finite_empty
  · obtain ⟨i₀, hi₀⟩ : (0 : ℝ) ∈ Set.range s.1 := hs ▸ ⟨0, by simp⟩
    have hlt : s.1 (i₀ - 1) < (0 : ℝ) := hi₀ ▸ s.2 (by omega)
    obtain ⟨n, hn⟩ : s.1 (i₀ - 1) ∈ ω.pts := hs ▸ ⟨i₀ - 1, rfl⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Local-finiteness sharpness**: the bounded strictly increasing sequence
`i ↦ Real.arctan i : OrderedZSeq` fails both `IsLocallyFiniteOrderedSeq` and
`IsLocallyFiniteSet (Set.range s.1)`. -/
theorem not_isLocallyFiniteSet_atanSeq :
    ∃ s : OrderedZSeq, ¬ IsLocallyFiniteOrderedSeq s ∧ ¬ IsLocallyFiniteSet (Set.range s.1) := by
  let s : OrderedZSeq := ⟨fun i : ℤ ↦ Real.arctan i, fun _ _ hij ↦
    Real.arctan_strictMono (Int.cast_lt.mpr hij)⟩
  have hnlf : ¬ IsLocallyFiniteSet (Set.range s.1) := fun hlf ↦
    (Set.infinite_range_of_injective s.2.injective) <|
      ((isLocallyFiniteSet_iff.mp hlf) (Metric.isBounded_Ioo (-Real.pi / 2) (Real.pi / 2))).subset
        fun _ ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ by simpa [s, neg_div] using Real.arctan_mem_Ioo (i : ℝ)⟩
  exact ⟨s, fun hs ↦ hnlf (isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq hs), hnlf⟩

end WitnessesAndSharpness

end PaperLib.ProbabilityTheory
