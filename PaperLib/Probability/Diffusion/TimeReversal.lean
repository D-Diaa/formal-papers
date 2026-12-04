module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Time Reversal of Multidimensional Additive-Noise Diffusions and Girsanov Entropy Bounds

This module formalizes multidimensional additive-noise forward and reverse Itô stochastic
differential equations on $[0, T]$, topological support invariance under mutual absolute continuity,
the Haussmann–Pardoux / Cattiaux–Conforti–Gentil–Léonard time-reversal and Girsanov
relative-entropy stability pillar, topological support and exact-score corollaries, and
unconditional base-case, Gaussian heat-kernel, and hypothesis-sharpness theorems:

1. **Topological support under mutual absolute continuity and discrete mixtures**
   (`MeasureTheory.Measure.support_eq_of_absolutelyContinuous`,
   `MeasureTheory.Measure.support_finset_sum_time_reversal`,
   `MeasureTheory.Measure.support_finset_sum_smul_dirac`): equality of `Measure.support` under
   mutual absolute continuity, finite-sum union law, and exact evaluation `{x k : k ∈ s}` for
   finite positive Dirac mixtures on $T_1$ spaces.
2. **Spatial logarithmic density score, Girsanov penalty, additive-noise SDEs, and regularity**
   (`ProbabilityTheory.logDensityScore`, `ProbabilityTheory.girsanovScorePenalty`,
   `ProbabilityTheory.IsForwardAdditiveSDE`, `ProbabilityTheory.IsReverseAdditiveSDE`,
   `ProbabilityTheory.IsHaussmannPardouxRegular`):
   Euclidean score $\nabla_x \log p(t, x)$, path-space Girsanov relative-entropy penalty
   $\frac{1}{2}\delta^2 \int_0^T b(t)^2\,\mathrm{d}t$, pathwise-continuous filtered Brownian
   realizations of the forward SDE $\mathrm{d}X_t = a(X_t, t)\,\mathrm{d}t + b(t)\,\mathrm{d}B_t$ on
   $[0, T]$ and reverse SDE on $[0, T - \varepsilon]$ ($\varepsilon \in (0, T)$) with continuous
   sample paths up to $\tau = T$, and parabolic positive-density / local-Lipschitz score regularity.
3. **Time-reversal and Girsanov relative-entropy megatheorem and corollaries**
   (`ProbabilityTheory.haussmann_pardoux_reverse_diffusion`,
   `ProbabilityTheory.support_reverse_eq_support_initial`,
   `ProbabilityTheory.exact_score_reverse_diffusion`): existence of a reverse SDE realization on
   $[0, T]$ with mutual absolute continuity at terminal time $\tau = T$, forward and reverse
   Kullback–Leibler divergence bounds with Girsanov score-mismatch penalty
   `girsanovScorePenalty b T δ`, topological support preservation, and exact terminal marginal
   recovery when $\delta = 0$ and $\nu_0 = (X_T)_* P_{\mathrm{F}}$.
4. **Unconditional zero-dimensional base case, Brownian heat-kernel witness, and sharpness**
   (`ProbabilityTheory.exists_reverseAdditiveSDE_fin_zero`,
   `ProbabilityTheory.exists_wiener_forwardSDE_and_haussmannPardouxRegular`,
   `ProbabilityTheory.not_absolutelyContinuous_reverse_of_zero_diffusion`,
   `ProbabilityTheory.not_support_eq_of_not_absolutelyContinuous_init`): proved under standard Lean
   axioms without invoking the time-reversal pillar.

## Main declarations

* `MeasureTheory.Measure.support_eq_of_absolutelyContinuous`,
  `MeasureTheory.Measure.support_finset_sum_time_reversal`,
  `MeasureTheory.Measure.support_finset_sum_smul_dirac`
* `ProbabilityTheory.logDensityScore`, `ProbabilityTheory.logDensityScore_eq_inv_smul_gradient`,
  `ProbabilityTheory.girsanovScorePenalty`
* `ProbabilityTheory.IsForwardAdditiveSDE`, `ProbabilityTheory.IsReverseAdditiveSDE`,
  `ProbabilityTheory.IsHaussmannPardouxRegular`
* `ProbabilityTheory.haussmann_pardoux_reverse_diffusion`,
  `ProbabilityTheory.support_reverse_eq_support_initial`,
  `ProbabilityTheory.exact_score_reverse_diffusion`
* `ProbabilityTheory.exists_reverseAdditiveSDE_fin_zero`,
  `ProbabilityTheory.exists_wiener_forwardSDE_and_haussmannPardouxRegular`,
  `ProbabilityTheory.not_absolutelyContinuous_reverse_of_zero_diffusion`,
  `ProbabilityTheory.not_support_eq_of_not_absolutelyContinuous_init`

*:
  * `\label{sec:diff-time-reversal}`: module overview.
  * `\label{prop:diff-tr-measure-support}`: `support_eq_of_absolutelyContinuous`,
    `support_finset_sum_time_reversal`, `support_finset_sum_smul_dirac`.
  * `\label{def:diff-tr-sde-and-regularity}`: `logDensityScore`,
    `logDensityScore_eq_inv_smul_gradient`, `girsanovScorePenalty`, `IsForwardAdditiveSDE`,
    `IsReverseAdditiveSDE`, `IsHaussmannPardouxRegular`.
  * `\label{thm:diff-tr-haussmann-pardoux}`: `haussmann_pardoux_reverse_diffusion`
    (U. G. Haussmann and E. Pardoux, *Annals of Probability* 14(4):1188–1205, 1986;
    P. Cattiaux, G. Conforti, I. Gentil, and C. Léonard, *Annals of Probability* 51(5):1860–1916,
    2023; R. S. Liptser and A. N. Shiryaev, *Statistics of Random Processes I*, 2nd ed., Springer,
    2001, Ch. 7; D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*,
    Springer, 2006, Chs. 6–7).
  * `\label{cor:diff-tr-support}`: `support_reverse_eq_support_initial` (J. Pidstrigach,
    *Advances in Neural Information Processing Systems* 35:18812–18825, 2022),
    `exact_score_reverse_diffusion`.
  * `\label{prop:diff-tr-sharpness}`: `exists_reverseAdditiveSDE_fin_zero`,
    `exists_wiener_forwardSDE_and_haussmannPardouxRegular`,
    `not_absolutelyContinuous_reverse_of_zero_diffusion`,
    `not_support_eq_of_not_absolutelyContinuous_init`.
-/

public section

noncomputable section

universe u

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Section 1: Mutual absolute continuity and topological support of discrete mixtures -/

namespace MeasureTheory.Measure

section MeasureSupport

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Mutually absolutely continuous measures have identical topological supports. -/
theorem support_eq_of_absolutelyContinuous {μ ν : Measure X} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    μ.support = ν.support :=
  Set.Subset.antisymm hμν.support_mono hνμ.support_mono

/-- The topological support of a finite sum of measures is the union of their supports. -/
theorem support_finset_sum_time_reversal {ι : Type*} (s : Finset ι) (μ : ι → Measure X) :
    (∑ k ∈ s, μ k).support = ⋃ k ∈ s, (μ k).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, support_add, ih, Finset.set_biUnion_insert]

/-- On a `T1Space` with measurable open sets, the topological support of a finite discrete
combination `∑ k ∈ s, w k • Measure.dirac (x k)` with strictly positive weights `0 < w k` equals
the finite point set `x '' (s : Set ι)`. -/
theorem support_finset_sum_smul_dirac {ι : Type*} [T1Space X] [OpensMeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (x : ι → X) (hw : ∀ k ∈ s, 0 < w k) :
    (∑ k ∈ s, w k • Measure.dirac (x k)).support = x '' (s : Set ι) := by
  rw [support_finset_sum_time_reversal]
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨k, hks, hy⟩
    have hsmul : (w k • Measure.dirac (x k)).support = (Measure.dirac (x k)).support :=
      support_smul_measure (w k : ℝ≥0∞) (Measure.dirac (x k))
        (ENNReal.coe_ne_zero.mpr (hw k hks).ne')
    rw [hsmul, support_dirac, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hy
    exact ⟨k, hks, hy.symm⟩
  · rintro ⟨k, hks, rfl⟩
    refine ⟨k, hks, ?_⟩
    have hsmul : (w k • Measure.dirac (x k)).support = (Measure.dirac (x k)).support :=
      support_smul_measure (w k : ℝ≥0∞) (Measure.dirac (x k))
        (ENNReal.coe_ne_zero.mpr (hw k hks).ne')
    rw [hsmul, support_dirac, isClosed_singleton.closure_eq]
    exact Set.mem_singleton _

end MeasureSupport

end MeasureTheory.Measure

/-! ### Section 2: Multidimensional additive-noise forward/reverse SDEs and score regularity -/

namespace ProbabilityTheory

section SDEDefs

/-- Spatial logarithmic density score `∇_x (log p(t, ·))(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def logDensityScore {d : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun z ↦ Real.log (p t z)) x

/-- Function-level unfolding of `ProbabilityTheory.logDensityScore`. -/
theorem logDensityScore_def {d : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    logDensityScore p = fun t x ↦ gradient (fun z ↦ Real.log (p t z)) x := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.logDensityScore`. -/
@[simp, grind =]
theorem logDensityScore_apply {d : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logDensityScore p t x = gradient (fun z ↦ Real.log (p t z)) x := by
  rfl

/-- When `p t x > 0` and `p t` is differentiable at `x`, the spatial score satisfies the chain-rule
identity `logDensityScore p t x = (p t x)⁻¹ • gradient (p t) x`. -/
theorem logDensityScore_eq_inv_smul_gradient {d : ℕ} {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p t x)
    (hp_diff : DifferentiableAt ℝ (p t) x) :
    logDensityScore p t x = (p t x)⁻¹ • gradient (p t) x := by
  have hgrad : HasGradientAt (p t) (gradient (p t) x) x := hp_diff.hasGradientAt
  have hfderiv : HasFDerivAt (fun z ↦ Real.log (p t z))
      ((p t x)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (p t) x)) x := by
    have hlog := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_log hp_pos.ne') hgrad.hasFDerivAt
    refine hlog.congr_fderiv ?_
    ext v
    simp
  have hgrad_log : HasGradientAt (fun z ↦ Real.log (p t z)) ((p t x)⁻¹ • gradient (p t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hfderiv
  exact (hp_diff.log hp_pos.ne').hasGradientAt.unique hgrad_log

/-- Path-space Girsanov score-mismatch relative-entropy penalty
`ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in 0..T, b t ^ 2)` on `[0, T]`. -/
def girsanovScorePenalty (b : ℝ → ℝ) (T δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2)

/-- Function-level unfolding of `ProbabilityTheory.girsanovScorePenalty`. -/
theorem girsanovScorePenalty_def (b : ℝ → ℝ) :
    girsanovScorePenalty b =
      fun T δ ↦ ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.girsanovScorePenalty`. -/
@[simp, grind =]
theorem girsanovScorePenalty_apply (b : ℝ → ℝ) (T δ : ℝ) :
    girsanovScorePenalty b T δ =
      ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) := by
  rfl

/-- When `δ = 0`, the Girsanov score-mismatch penalty vanishes. -/
theorem girsanovScorePenalty_zero_right (b : ℝ → ℝ) (T : ℝ) :
    girsanovScorePenalty b T 0 = 0 := by
  simp

/-- Realization on `[0, T]` of the `d`-dimensional additive-noise forward Itô SDE
`dX_t = a(X_t, t) dt + b(t) dB_t` driven by a filtered independent Brownian family `B` with
almost-surely continuous sample paths. -/
structure IsForwardAdditiveSDE {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Almost every sample path of each driving coordinate `B i` is continuous on `ℝ≥0`. -/
  driver_continuous_ae : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)
  /-- The initial state `X 0` belongs to `L²(P)`. -/
  memLp_init : MemLp (X 0) 2 P
  /-- At every nonnegative time `t ≤ T`, `X t` is strongly `ℱ t`-measurable. -/
  adapted_on : ∀ t : ℝ≥0, (t : ℝ) ≤ T → StronglyMeasurable[ℱ t] (X t)
  /-- Almost every sample path of `X` is continuous on `[0, T]`. -/
  continuousOn_ae : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)
  /-- Pathwise Lebesgue integrability of each drift coordinate `s ↦ a(X_s, s)_i` on `[0, t]`. -/
  drift_integrable_ae : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin d,
    ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ a (X s ω) s i) volume 0 t
  /-- Coordinatewise Itô integral identity on `[0, T]`. -/
  integral_eq : ∀ t : ℝ≥0, (t : ℝ) ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin d, ∀ᵐ ω ∂P,
    X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), a (X s ω) s i) +
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral
        (fun s _ ↦ (Set.Icc 0 T).indicator b s) t ω

/-- Logical characterization of `ProbabilityTheory.IsForwardAdditiveSDE`. -/
@[simp, grind =]
theorem isForwardAdditiveSDE_iff {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsForwardAdditiveSDE ℱ P hB T a b X ↔
      (∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
      MemLp (X 0) 2 P ∧
      (∀ t : ℝ≥0, (t : ℝ) ≤ T → StronglyMeasurable[ℱ t] (X t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin d,
        ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ a (X s ω) s i) volume 0 t) ∧
      (∀ t : ℝ≥0, (t : ℝ) ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin d, ∀ᵐ ω ∂P,
        X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), a (X s ω) s i) +
          (hB.coord_isFilteredPreBrownianReal i).itoIntegral
            (fun s _ ↦ (Set.Icc 0 T).indicator b s) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Strong measurability of `X t` in the ambient measurable space for every `t ∈ [0, T]`. -/
theorem IsForwardAdditiveSDE.stronglyMeasurable_eval {d : ℕ} {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsForwardAdditiveSDE ℱ P hB T a b X)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : StronglyMeasurable (X t) := by
  have heq : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.1
  rw [← heq]
  exact (hX.adapted_on (Real.toNNReal t) (heq.trans_le ht.2)).mono (ℱ.le _)

/-- Every marginal `P.map (X t)` (`t ∈ [0, T]`) of a forward SDE realization is a probability
measure. -/
theorem IsForwardAdditiveSDE.isProbabilityMeasure_map {d : ℕ} {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsForwardAdditiveSDE ℱ P hB T a b X)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IsProbabilityMeasure (P.map (X t)) := by
  have := hB.isProbabilityMeasure
  refine ⟨?_⟩
  rw [Measure.map_apply (hX.stronglyMeasurable_eval ht).measurable MeasurableSet.univ]
  simp

/-- Realization on `[0, T]` of the approximate reverse-time additive-noise Itô SDE
`dY_τ = (-a(Y_τ, T - τ) + b(T - τ)^2 sHat(T - τ, Y_τ)) dτ + b(T - τ) dW'_τ` on `[0, T - ε]` for
every `ε ∈ (0, T)`, with continuous sample paths on the closed interval `[0, T]` and initial law
`ν₀`. -/
structure IsReverseAdditiveSDE {d : ℕ} {Ω' : Type u} [mΩ' : MeasurableSpace Ω']
    (ℱ' : Filtration ℝ≥0 mΩ') (P' : Measure Ω')
    {W' : Fin d → ℝ≥0 → Ω' → ℝ} (hW' : IsFilteredIndepPreBrownian ℱ' W' P')
    (T : ℝ) (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The initial marginal `P'.map (Y 0)` equals `ν₀`. -/
  init_law : P'.map (Y 0) = ν₀
  /-- The initial state `Y 0` belongs to `L²(P')`. -/
  memLp_init : MemLp (Y 0) 2 P'
  /-- Almost every sample path of each driving coordinate `W' i` is continuous on `ℝ≥0`. -/
  driver_continuous_ae : ∀ i : Fin d, ∀ᵐ ω' ∂P', Continuous (fun τ ↦ W' i τ ω')
  /-- At every nonnegative time `τ ≤ T`, `Y τ` is strongly `ℱ' τ`-measurable. -/
  adapted_on : ∀ τ : ℝ≥0, (τ : ℝ) ≤ T → StronglyMeasurable[ℱ' τ] (Y τ)
  /-- Almost every sample path of `Y` extends continuously to the closed interval `[0, T]`. -/
  continuousOn_ae : ∀ᵐ ω' ∂P', ContinuousOn (fun τ ↦ Y τ ω') (Set.Icc 0 T)
  /-- Pathwise Lebesgue integrability of the reverse drift on `[0, T - ε]` for every `ε ∈ (0, T)`.
  -/
  drift_integrable_ae : ∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ ∈ Set.Icc (0 : ℝ) (T - ε), ∀ i : Fin d,
    ∀ᵐ ω' ∂P', IntervalIntegrable
      (fun u ↦ -a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i) volume 0 τ
  /-- Coordinatewise reverse Itô integral identity on `[0, T - ε]` for every `ε ∈ (0, T)`. -/
  integral_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ≥0, (τ : ℝ) ∈ Set.Icc (0 : ℝ) (T - ε) →
    ∀ i : Fin d, ∀ᵐ ω' ∂P',
      Y τ ω' i = Y 0 ω' i +
        (∫ u in (0 : ℝ)..(τ : ℝ),
          (-a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i)) +
        (hW'.coord_isFilteredPreBrownianReal i).itoIntegral
          (fun u _ ↦ (Set.Icc 0 T).indicator b (T - u)) τ ω'

/-- Logical characterization of `ProbabilityTheory.IsReverseAdditiveSDE`. -/
@[simp, grind =]
theorem isReverseAdditiveSDE_iff {d : ℕ} {Ω' : Type u} [mΩ' : MeasurableSpace Ω']
    {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'} {W' : Fin d → ℝ≥0 → Ω' → ℝ}
    {hW' : IsFilteredIndepPreBrownian ℱ' W' P'} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} {Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)} :
    IsReverseAdditiveSDE ℱ' P' hW' T a b sHat ν₀ Y ↔
      P'.map (Y 0) = ν₀ ∧
      MemLp (Y 0) 2 P' ∧
      (∀ i : Fin d, ∀ᵐ ω' ∂P', Continuous (fun τ ↦ W' i τ ω')) ∧
      (∀ τ : ℝ≥0, (τ : ℝ) ≤ T → StronglyMeasurable[ℱ' τ] (Y τ)) ∧
      (∀ᵐ ω' ∂P', ContinuousOn (fun τ ↦ Y τ ω') (Set.Icc 0 T)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ ∈ Set.Icc (0 : ℝ) (T - ε), ∀ i : Fin d,
        ∀ᵐ ω' ∂P', IntervalIntegrable
          (fun u ↦ -a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i)
          volume 0 τ) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ≥0, (τ : ℝ) ∈ Set.Icc (0 : ℝ) (T - ε) →
        ∀ i : Fin d, ∀ᵐ ω' ∂P',
          Y τ ω' i = Y 0 ω' i +
            (∫ u in (0 : ℝ)..(τ : ℝ),
              (-a (Y u ω') (T - u) i + b (T - u) ^ 2 * sHat (T - u) (Y u ω') i)) +
            (hW'.coord_isFilteredPreBrownianReal i).itoIntegral
              (fun u _ ↦ (Set.Icc 0 T).indicator b (T - u)) τ ω') :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Strong measurability of `Y τ` in the ambient measurable space for every `τ ∈ [0, T]`. -/
theorem IsReverseAdditiveSDE.stronglyMeasurable_eval {d : ℕ} {Ω' : Type u}
    [mΩ' : MeasurableSpace Ω'] {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {W' : Fin d → ℝ≥0 → Ω' → ℝ} {hW' : IsFilteredIndepPreBrownian ℱ' W' P'} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} {Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsReverseAdditiveSDE ℱ' P' hW' T a b sHat ν₀ Y)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) : StronglyMeasurable (Y τ) := by
  have heq : (Real.toNNReal τ : ℝ) = τ := Real.coe_toNNReal τ hτ.1
  rw [← heq]
  exact (hY.adapted_on (Real.toNNReal τ) (heq.trans_le hτ.2)).mono (ℱ'.le _)

/-- Every marginal `P'.map (Y τ)` (`τ ∈ [0, T]`) of a reverse SDE realization is a probability
measure. -/
theorem IsReverseAdditiveSDE.isProbabilityMeasure_map {d : ℕ} {Ω' : Type u}
    [mΩ' : MeasurableSpace Ω'] {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {W' : Fin d → ℝ≥0 → Ω' → ℝ} {hW' : IsFilteredIndepPreBrownian ℱ' W' P'} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} {Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsReverseAdditiveSDE ℱ' P' hW' T a b sHat ν₀ Y)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) : IsProbabilityMeasure (P'.map (Y τ)) := by
  have := hW'.isProbabilityMeasure
  refine ⟨?_⟩
  rw [Measure.map_apply (hY.stronglyMeasurable_eval hτ).measurable MeasurableSet.univ]
  simp

/-- Haussmann–Pardoux regularity conditions on `[0, T]` for an additive-noise diffusion `X` with
drift `a`, uniformly elliptic diffusion coefficient `b`, and positive `C¹` marginal Lebesgue
densities `p` on `(0, T] × ℝ^d` whose score `logDensityScore p` has linear growth and is locally
Lipschitz on closed balls uniformly on `[ε, T]` for every `ε ∈ (0, T)`. -/
structure IsHaussmannPardouxRegular {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (P_F : Measure Ω) (T bMin bMax L_a : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Strictly positive terminal horizon `T > 0`. -/
  horizon_pos : 0 < T
  /-- Uniform ellipticity lower bound `bMin > 0`. -/
  ellipticity_pos : 0 < bMin
  /-- Nonnegative spatial Lipschitz and origin bound `L_a ≥ 0` on the drift `a`. -/
  lipschitz_nonneg : 0 ≤ L_a
  /-- Joint Borel measurability of `(x, t) ↦ a x t`. -/
  drift_measurable : Measurable (Function.uncurry a)
  /-- Uniform spatial `L_a`-Lipschitz continuity of `a(·, t)` on `[0, T]`. -/
  drift_lipschitz : ∀ t ∈ Set.Icc 0 T, ∀ x y, ‖a x t - a y t‖ ≤ L_a * ‖x - y‖
  /-- Uniform bound `‖a 0 t‖ ≤ L_a` at the origin on `[0, T]`. -/
  drift_zero_le : ∀ t ∈ Set.Icc 0 T, ‖a 0 t‖ ≤ L_a
  /-- Continuity of the scalar diffusion coefficient `b` on `[0, T]`. -/
  diffusion_continuousOn : ContinuousOn b (Set.Icc 0 T)
  /-- Uniform two-sided bounds `bMin ≤ |b t| ≤ bMax` on `[0, T]`. -/
  diffusion_bounds : ∀ t ∈ Set.Icc 0 T, bMin ≤ |b t| ∧ |b t| ≤ bMax
  /-- At every positive time `t ∈ (0, T]`, `P_F.map (X t)` has Lebesgue density `p t`. -/
  marginal_hasDensity : ∀ t ∈ Set.Ioc 0 T,
    P_F.map (X t) = Measure.withDensity volume (fun x ↦ ENNReal.ofReal (p t x))
  /-- Strict positivity `p t x > 0` everywhere on `(0, T] × ℝ^d`. -/
  density_pos : ∀ t ∈ Set.Ioc 0 T, ∀ x, 0 < p t x
  /-- Joint `C¹` regularity of `(t, x) ↦ p t x` on `(0, T] × ℝ^d`. -/
  density_contDiffOn : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioc 0 T ×ˢ Set.univ)
  /-- Spatial differentiability of `x ↦ p t x` on `ℝ^d` for every `t ∈ (0, T]`. -/
  density_differentiable : ∀ t ∈ Set.Ioc 0 T, Differentiable ℝ (p t)
  /-- Uniform linear growth of `logDensityScore p` on `[ε, T] × ℝ^d` for every `ε ∈ (0, T)`. -/
  score_linear_growth : ∀ ε ∈ Set.Ioo 0 T, ∃ K ≥ 0, ∀ t ∈ Set.Icc ε T, ∀ x,
    ‖logDensityScore p t x‖ ≤ K * (1 + ‖x‖)
  /-- Local Lipschitz continuity of `logDensityScore p` on closed balls uniformly on `[ε, T]`. -/
  score_loc_lipschitz : ∀ ε ∈ Set.Ioo 0 T, ∀ R > 0, ∃ L_R ≥ 0, ∀ t ∈ Set.Icc ε T,
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖logDensityScore p t x - logDensityScore p t y‖ ≤ L_R * ‖x - y‖

/-- Logical characterization of `ProbabilityTheory.IsHaussmannPardouxRegular`. -/
@[simp, grind =]
theorem isHaussmannPardouxRegular_iff {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {P_F : Measure Ω} {T bMin bMax L_a : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {b : ℝ → ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHaussmannPardouxRegular P_F T bMin bMax L_a a b X p ↔
      0 < T ∧ 0 < bMin ∧ 0 ≤ L_a ∧
      Measurable (Function.uncurry a) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x y, ‖a x t - a y t‖ ≤ L_a * ‖x - y‖) ∧
      (∀ t ∈ Set.Icc 0 T, ‖a 0 t‖ ≤ L_a) ∧
      ContinuousOn b (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, bMin ≤ |b t| ∧ |b t| ≤ bMax) ∧
      (∀ t ∈ Set.Ioc 0 T,
        P_F.map (X t) = Measure.withDensity volume (fun x ↦ ENNReal.ofReal (p t x))) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, 0 < p t x) ∧
      ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ioc 0 T, Differentiable ℝ (p t)) ∧
      (∀ ε ∈ Set.Ioo 0 T, ∃ K ≥ 0, ∀ t ∈ Set.Icc ε T, ∀ x,
        ‖logDensityScore p t x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ ε ∈ Set.Ioo 0 T, ∀ R > 0, ∃ L_R ≥ 0, ∀ t ∈ Set.Icc ε T,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ‖logDensityScore p t x - logDensityScore p t y‖ ≤ L_R * ‖x - y‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end SDEDefs

/-! ### Section 3: Time-reversal megatheorem and topological-support / exact-score corollaries -/

section TimeReversalPillar

/-- **Haussmann–Pardoux Diffusion Time Reversal and Girsanov Relative-Entropy Stability**
(Haussmann–Pardoux, *Ann. Probab.* 14(4):1188–1205, 1986; Cattiaux–Conforti–Gentil–Léonard,
*Ann. Probab.* 51(5):1860–1916, 2023; Liptser–Shiryaev, *Statistics of Random Processes I*, 2nd
ed., Springer, 2001, Ch. 7; Stroock–Varadhan, *Multidimensional Diffusion Processes*, Springer,
2006, Chs. 6–7): given a forward additive-noise SDE realization `X` on `[0, T]` satisfying
`IsHaussmannPardouxRegular` with positive `C¹` marginal densities `p`, a continuous approximate
score `sHat` on `(0, T] × ℝ^d` satisfying `‖sHat t x - logDensityScore p t x‖ ≤ δ` (`δ ≥ 0`), and
a square-integrable initial probability measure `ν₀` mutually absolutely continuous with
`P_F.map (X T)`, there exist a filtered probability space `(Ω', mΩ', P_R, ℱ')` in universe `u`, a
filtered independent Brownian family `W'`, and a reverse SDE realization `Y` on `[0, T]` started
from `ν₀` whose terminal law `P_R.map (Y T)` is mutually absolutely continuous with `P_F.map (X 0)`
and obeys both forward and reverse Kullback–Leibler divergence bounds with Girsanov penalty
`(1 / 2) * δ ^ 2 * ∫ t in 0..T, b t ^ 2`. -/
megatheorem haussmann_pardoux_reverse_diffusion {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P_F : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P_F)
    {T bMin bMax L_a : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hReg : IsHaussmannPardouxRegular P_F T bMin bMax L_a a b X p)
    (hFwd : IsForwardAdditiveSDE ℱ P_F hB T a b X)
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsHat_cont : ContinuousOn (Function.uncurry sHat) (Set.Ioc 0 T ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsHat_err : ∀ t ∈ Set.Ioc 0 T, ∀ x, ‖sHat t x - logDensityScore p t x‖ ≤ δ)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀]
    (hν₀_memLp : MemLp id 2 ν₀)
    (hν₀_ac : ν₀ ≪ P_F.map (X T)) (hXT_ac : P_F.map (X T) ≪ ν₀) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin d → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)),
      IsReverseAdditiveSDE ℱ' P_R hW' T a b sHat ν₀ Y ∧
      (P_R.map (Y T) ≪ P_F.map (X 0) ∧ P_F.map (X 0) ≪ P_R.map (Y T)) ∧
      InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤
        InformationTheory.klDiv ν₀ (P_F.map (X T)) + girsanovScorePenalty b T δ ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤
        InformationTheory.klDiv (P_F.map (X T)) ν₀ + girsanovScorePenalty b T δ

/-- **Topological Support Equality of the Reverse Diffusion Terminal Law**
(Pidstrigach, *NeurIPS* 35:18812–18825, 2022): under `IsHaussmannPardouxRegular`, a uniformly
`δ`-accurate continuous score approximation `sHat`, and a square-integrable initial law `ν₀`
mutually absolutely continuous with `P_F.map (X T)`, there exists a reverse SDE realization `Y` on
`[0, T]` satisfying the Girsanov Kullback–Leibler bounds whose terminal distribution `P_R.map (Y T)`
has the exact same topological support as the initial data distribution `P_F.map (X 0)`. -/
@[megatheorem_corollary]
theorem support_reverse_eq_support_initial {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P_F : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P_F)
    {T bMin bMax L_a : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hReg : IsHaussmannPardouxRegular P_F T bMin bMax L_a a b X p)
    (hFwd : IsForwardAdditiveSDE ℱ P_F hB T a b X)
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsHat_cont : ContinuousOn (Function.uncurry sHat) (Set.Ioc 0 T ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsHat_err : ∀ t ∈ Set.Ioc 0 T, ∀ x, ‖sHat t x - logDensityScore p t x‖ ≤ δ)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀]
    (hν₀_memLp : MemLp id 2 ν₀)
    (hν₀_ac : ν₀ ≪ P_F.map (X T)) (hXT_ac : P_F.map (X T) ≪ ν₀) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin d → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)),
      IsReverseAdditiveSDE ℱ' P_R hW' T a b sHat ν₀ Y ∧
      (P_R.map (Y T)).support = (P_F.map (X 0)).support ∧
      InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤
        InformationTheory.klDiv ν₀ (P_F.map (X T)) +
          ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤
        InformationTheory.klDiv (P_F.map (X T)) ν₀ +
          ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) := by
  obtain ⟨Ω', mΩ', P_R, ℱ', W', hW', Y, hY, ⟨hac₁, hac₂⟩, hkl₁, hkl₂⟩ :=
    haussmann_pardoux_reverse_diffusion hB hReg hFwd hsHat_cont hδ hsHat_err ν₀ hν₀_memLp
      hν₀_ac hXT_ac
  rw [girsanovScorePenalty_apply] at hkl₁ hkl₂
  exact ⟨Ω', mΩ', P_R, ℱ', W', hW', Y, hY,
    Measure.support_eq_of_absolutelyContinuous hac₁ hac₂, hkl₁, hkl₂⟩

/-- **Exact-Score Reverse Diffusion Specialization**: when `sHat` agrees with `logDensityScore p`
on `(0, T] × ℝ^d` (`δ = 0`) and is continuous on `(0, T] × ℝ^d`, the reverse SDE realization `Y`
satisfies the contraction bounds `klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤ klDiv ν₀ (P_F.map (X T))`
and `klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤ klDiv (P_F.map (X T)) ν₀`, and recovers
`P_R.map (Y T) = P_F.map (X 0)` whenever `ν₀ = P_F.map (X T)`. -/
@[megatheorem_corollary]
theorem exact_score_reverse_diffusion {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P_F : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P_F)
    {T bMin bMax L_a : ℝ} {a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {b : ℝ → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hReg : IsHaussmannPardouxRegular P_F T bMin bMax L_a a b X p)
    (hFwd : IsForwardAdditiveSDE ℱ P_F hB T a b X)
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsHat_cont : ContinuousOn (Function.uncurry sHat) (Set.Ioc 0 T ×ˢ Set.univ))
    (hsHat_exact : ∀ t ∈ Set.Ioc 0 T, ∀ x, sHat t x = logDensityScore p t x)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀]
    (hν₀_memLp : MemLp id 2 ν₀)
    (hν₀_ac : ν₀ ≪ P_F.map (X T)) (hXT_ac : P_F.map (X T) ≪ ν₀) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin d → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)),
      IsReverseAdditiveSDE ℱ' P_R hW' T a b sHat ν₀ Y ∧
      (P_R.map (Y T)).support = (P_F.map (X 0)).support ∧
      InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤
        InformationTheory.klDiv ν₀ (P_F.map (X T)) ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤
        InformationTheory.klDiv (P_F.map (X T)) ν₀ ∧
      (ν₀ = P_F.map (X T) → P_R.map (Y T) = P_F.map (X 0)) := by
  obtain ⟨Ω', mΩ', P_R, ℱ', W', hW', Y, hY, hsupp, hkl₁, hkl₂⟩ :=
    support_reverse_eq_support_initial hB hReg hFwd hsHat_cont le_rfl
      (fun t ht x ↦ by simp [hsHat_exact t ht x]) ν₀ hν₀_memLp hν₀_ac hXT_ac
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    ENNReal.ofReal_zero, add_zero] at hkl₁ hkl₂
  refine ⟨Ω', mΩ', P_R, ℱ', W', hW', Y, hY, hsupp, hkl₁, hkl₂, fun hν_eq ↦ ?_⟩
  have hYT_prob : IsProbabilityMeasure (P_R.map (Y T)) :=
    hY.isProbabilityMeasure_map ⟨hReg.horizon_pos.le, le_rfl⟩
  have hX0_prob : IsProbabilityMeasure (P_F.map (X 0)) :=
    hFwd.isProbabilityMeasure_map ⟨le_rfl, hReg.horizon_pos.le⟩
  have hXT_prob : IsProbabilityMeasure (P_F.map (X T)) :=
    hFwd.isProbabilityMeasure_map ⟨hReg.horizon_pos.le, le_rfl⟩
  have hkl0 : InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) = 0 := by
    refine le_antisymm ?_ zero_le
    simpa [hν_eq] using hkl₁
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl0

end TimeReversalPillar

/-! ### Section 4: Unmarked base cases, Brownian heat-kernel witness, and sharpness theorems -/

section BaseCasesAndSharpness

private lemma eq_dirac_zero_of_isProbabilityMeasure_fin_zero
    (μ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ] :
    μ = Measure.dirac 0 := by
  have h0 : μ = μ Set.univ • Measure.dirac 0 :=
    μ.eq_smul_dirac_of_forall_notMem 0 fun s _ hx0 ↦ by
      have hempty : s = ∅ := by
        ext x
        simp [Subsingleton.elim x 0, hx0]
      simp [hempty]
  simpa using h0

/-- **Unconditional Zero-Dimensional Base Case (`d = 0`)**: on `EuclideanSpace ℝ (Fin 0)`, the full
existential conclusion of `haussmann_pardoux_reverse_diffusion` holds under standard Lean axioms
without invoking the time-reversal megatheorem. -/
theorem exists_reverseAdditiveSDE_fin_zero {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P_F : Measure Ω} {B : Fin 0 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P_F) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin 0) → ℝ → EuclideanSpace ℝ (Fin 0))
    (b : ℝ → ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 0)}
    {δ : ℝ} (ν₀ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure ν₀] :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin 0 → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin 0)),
      IsReverseAdditiveSDE ℱ' P_R hW' T a b sHat ν₀ Y ∧
      (P_R.map (Y T) ≪ P_F.map (X 0) ∧ P_F.map (X 0) ≪ P_R.map (Y T)) ∧
      InformationTheory.klDiv (P_R.map (Y T)) (P_F.map (X 0)) ≤
        InformationTheory.klDiv ν₀ (P_F.map (X T)) +
          ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) ≤
        InformationTheory.klDiv (P_F.map (X T)) ν₀ +
          ENNReal.ofReal ((1 / 2) * δ ^ 2 * ∫ t in (0 : ℝ)..T, b t ^ 2) := by
  have := hB.isProbabilityMeasure
  have hX0_eq : X 0 = fun _ ↦ 0 := funext fun ω ↦ Subsingleton.elim (X 0 ω) 0
  have hmap_zero : P_F.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
    (TauCeti.MeasureTheory.measurePreserving_const_dirac 0).map_eq
  have hν₀_eq : ν₀ = Measure.dirac 0 := eq_dirac_zero_of_isProbabilityMeasure_fin_zero ν₀
  refine ⟨Ω, mΩ, P_F, ℱ, B, hB, fun _ _ ↦ 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨hmap_zero.trans hν₀_eq.symm, memLp_const 0, fun i ↦ i.elim0,
      fun _ _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuousOn_const,
      fun _ _ _ _ i ↦ i.elim0, fun _ _ _ _ i ↦ i.elim0⟩
  · rw [hX0_eq, hmap_zero]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  · rw [hX0_eq, hmap_zero, InformationTheory.klDiv_self]
    exact zero_le
  · rw [hX0_eq, hmap_zero, InformationTheory.klDiv_self]
    exact zero_le

private def wienerEuclideanProcess (d : ℕ) (t : ℝ)
    (ω : Fin d → ℕ → C(unitInterval, ℝ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ piGluedWienerProcess (Fin d) i (Real.toNNReal t) ω)

private def heatKernelDensity (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∏ i : Fin d, gaussianPDFReal 0 (Real.toNNReal t) (x i) else 1

private abbrev wienerFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural (fun u ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable

private lemma heatKernel_formula {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    heatKernelDensity d t x =
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t)) := by
  have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  have hpos_2pt : 0 < 2 * Real.pi * t := by positivity
  rw [heatKernelDensity, ite_eq_left ht]
  simp_rw [gaussianPDFReal_def, hcoe, sub_zero]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hprod_cst : (∏ _i : Fin d, (√(2 * Real.pi * t))⁻¹) =
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_neg_one (√(2 * Real.pi * t)),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hpos_2pt.le,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hpos_2pt.le]
    congr 1
    ring
  have hsum_exp : (∑ i : Fin d, -x i ^ 2 / (2 * t)) = -‖x‖ ^ 2 / (2 * t) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hprod_cst, hsum_exp]

private lemma logDensityScore_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    logDensityScore (heatKernelDensity d) t x = -t⁻¹ • x := by
  have hlog_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log (heatKernelDensity d t z)) =
      fun z ↦ Real.log ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) + (-(2 * t)⁻¹) * ‖z‖ ^ 2 := by
    ext z
    rw [heatKernel_formula ht z, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [logDensityScore_apply, hlog_eq]
  have hnorm_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  have htot : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.log ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) + (-(2 * t)⁻¹) * ‖z‖ ^ 2)
      (-t⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦
        Real.log ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := hasFDerivAt_const _ x
    have h2 := (hnorm_grad.hasFDerivAt).const_mul (-(2 * t)⁻¹)
    refine (h1.add h2).congr_fderiv ?_
    ext v
    rw [zero_add]
    simp only [smul_apply, map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    field_simp [ht.ne']
  exact htot.differentiableAt.hasGradientAt.unique htot

/-- **Multidimensional Wiener Forward SDE and Haussmann–Pardoux Regularity Witness**: for every
dimension `d : ℕ` and horizon `T > 0`, canonical `d`-dimensional Wiener space admits a filtered
independent Brownian motion `B`, a forward additive-noise SDE realization `X` starting from
`Measure.dirac 0` (`X_t = B_t`, `a = 0`, `b = 1`), and the Gaussian heat-kernel density `p`
jointly satisfying `IsForwardAdditiveSDE` and `IsHaussmannPardouxRegular` under standard Lean
axioms. -/
theorem exists_wiener_forwardSDE_and_haussmannPardouxRegular (d : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ))))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin d))
        (piGluedWienerMeasure (Fin d)))
      (X : ℝ → (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d))
      (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (piGluedWienerMeasure (Fin d)).map (X 0) = Measure.dirac 0 ∧
      IsForwardAdditiveSDE ℱ (piGluedWienerMeasure (Fin d)) hB T 0 (fun _ ↦ 1) X ∧
      IsHaussmannPardouxRegular (piGluedWienerMeasure (Fin d)) T 1 1 0 0 (fun _ ↦ 1) X p := by
  let P := piGluedWienerMeasure (Fin d)
  let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hprob : IsProbabilityMeasure P := inferInstance
  have hc : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ piGluedWienerProcess (Fin d) i t ω) :=
    fun i ↦ (isIndepBrownian_piGluedWienerProcess (Fin d)).ae_continuous i
  have hind := isIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hX0_ae : wienerEuclideanProcess d 0 =ᵐ[P] fun _ ↦ 0 :=
    .of_forall fun ω ↦ by
      ext i
      simp [wienerEuclideanProcess]
  refine ⟨wienerFiltration d, hB, wienerEuclideanProcess d, heatKernelDensity d, ?_, ?_, ?_⟩
  · rw [Measure.map_congr hX0_ae]
    exact (TauCeti.MeasureTheory.measurePreserving_const_dirac 0).map_eq
  · refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
    · exact (MemLp.zero (p := 2) (μ := P)).ae_eq hX0_ae.symm
    · intro t _
      have hm_vec : Measurable[wienerFiltration d t]
          (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i t ω) :=
        (@measurable_pi_iff _ _ _ (wienerFiltration d t) _).mpr fun i ↦ hB.2.2.1 i t
      have heq_proc : wienerEuclideanProcess d (t : ℝ) =
          WithLp.toLp 2 ∘ fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i t ω := by
        ext ω i
        simp [wienerEuclideanProcess]
      have hm_toLp : Measurable[wienerFiltration d t] (wienerEuclideanProcess d (t : ℝ)) := by
        rw [heq_proc]
        exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hm_vec
      exact hm_toLp.stronglyMeasurable
    · refine .of_forall fun ω ↦ ?_
      have hcont_nn : Continuous Real.toNNReal := by
        have heq : Real.toNNReal = fun r : ℝ ↦ (⟨max r 0, le_max_right r 0⟩ : ℝ≥0) :=
          funext fun r ↦ NNReal.eq (Real.coe_toNNReal' r)
        rw [heq]
        exact (continuous_id.max continuous_const).subtype_mk _
      have hcont : Continuous (fun t : ℝ ↦ wienerEuclideanProcess d t ω) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ (continuous_gluedWienerProcess (ω i)).comp hcont_nn)
      exact hcont.continuousOn
    · intro t _ _
      exact .of_forall fun _ ↦ intervalIntegrable_const
    · intro t ht i
      have hW := hB.coord_isFilteredPreBrownianReal i
      have hbi_one : TauCeti.BrownianIntegrable (wienerFiltration d) P 1 :=
        (TauCeti.brownianIntegrable_const_iff (P := P)).mpr
          ⟨stronglyMeasurable_const, memLp_const 1⟩
      have hind_eq : (fun (s : ℝ≥0) (_ : Fin d → ℕ → C(unitInterval, ℝ)) ↦
          (Set.Icc 0 T).indicator (fun _ ↦ (1 : ℝ)) (s : ℝ)) =
          fun s ω ↦ if s ≤ Real.toNNReal T then
            (1 : ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ) s ω else 0 := by
        ext s ω
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
        have hiff : (s : ℝ) ∈ Set.Icc 0 T ↔ s ≤ Real.toNNReal T := by
          rw [Set.mem_Icc, and_iff_right hs0, Real.le_toNNReal_iff_coe_le hT.le]
        by_cases hsT : s ≤ Real.toNNReal T
        · rw [Set.indicator_of_mem (hiff.mpr hsT), ite_eq_left hsT]; rfl
        · rw [Set.indicator_of_notMem (mt hiff.mp hsT), ite_eq_right hsT]
      rw [hind_eq]
      have hstop :=
        (hW.itoIntegral_indicator_Iic_indist (hc i) hbi_one (Real.toNNReal T)).ae_eq_eval t
      have hone := (hW.itoIntegral_one_indist (hc i)).ae_eq_eval (min t (Real.toNNReal T))
      have hmin : min t (Real.toNNReal T) = t :=
        min_eq_left ((Real.le_toNNReal_iff_coe_le hT.le).mpr ht.2)
      filter_upwards [hstop, hone] with ω hs1 hs2
      rw [hmin] at hs1 hs2
      change (wienerEuclideanProcess d (t : ℝ) ω).ofLp i =
        ((wienerEuclideanProcess d 0 ω).ofLp i +
          ∫ s in (0 : ℝ)..(t : ℝ), (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
            (wienerEuclideanProcess d s ω) s i) +
          hW.itoIntegral (fun s ω ↦ if s ≤ Real.toNNReal T then
            (1 : ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ) s ω else 0) t ω
      rw [hs1, hs2]
      simp [wienerEuclideanProcess]
  · refine ⟨hT, zero_lt_one, le_rfl, measurable_const,
      fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, continuousOn_const, fun _ _ ↦ by simp,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht_nn : Real.toNNReal t ≠ 0 := by
        simp [Real.toNNReal_eq_zero, not_le.mpr ht.1]
      have hmeas_coord (i : Fin d) :
          Measurable (fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
            piGluedWienerProcess (Fin d) i (Real.toNNReal t) ω) :=
        (measurable_gluedWienerProcess (Real.toNNReal t)).comp (measurable_pi_apply i)
      have hmeas_vec :
          Measurable (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i (Real.toNNReal t) ω) :=
        Measurable.of_eval hmeas_coord
      have hpi_map :
          P.map (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i (Real.toNNReal t) ω) =
            Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal t) := by
        rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas_coord i).aemeasurable).mp
          (hind.iIndepFun_eval (Real.toNNReal t))]
        congr 1
        funext i
        exact ((hind.coord i).hasLaw_eval (Real.toNNReal t)).map_eq
      have hmap_toLp :
          P.map (wienerEuclideanProcess d t) =
            (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal t)).map
              (WithLp.toLp 2) := by
        rw [← hpi_map, Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hmeas_vec]
        rfl
      rw [hmap_toLp]
      have hgauss_wd : (fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal t)) =
          fun _ : Fin d ↦ volume.withDensity
            (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal t) u)) := by
        funext _
        rw [gaussianReal_of_var_ne_zero 0 ht_nn, gaussianPDF_def]
      let _ (i : Fin d) : SigmaFinite (volume.withDensity
          (fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal t) u))) := by
        rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 ht_nn]
        infer_instance
      rw [hgauss_wd, TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
        (fun _ ↦ (measurable_gaussianPDFReal 0 _).ennreal_ofReal)]
      have heq_prod : (fun y : Fin d → ℝ ↦
          ∏ i : Fin d, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal t) (y i))) =
          fun y ↦ ENNReal.ofReal (heatKernelDensity d t (WithLp.toLp 2 y)) := by
        ext y
        rw [heatKernelDensity, ite_eq_left ht.1]
        exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 _ (y i)).symm
      rw [heq_prod]
      have hf_meas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
        WithLp.measurable_toLp 2 (Fin d → ℝ)
      have hvol : (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).map
          (@WithLp.toLp 2 (Fin d → ℝ)) = volume :=
        (PiLp.volume_preserving_toLp (Fin d)).map_eq
      have hc_hk : Continuous (heatKernelDensity d t) := by
        rw [funext (heatKernel_formula ht.1)]; fun_prop
      ext s hs
      rw [Measure.map_apply hf_meas hs,
        withDensity_apply _ (hs.preimage hf_meas),
        withDensity_apply _ hs, ← lintegral_indicator hs,
        ← lintegral_indicator (hs.preimage hf_meas),
        ← hvol, lintegral_map (hc_hk.measurable.ennreal_ofReal.indicator hs) hf_meas]
      rfl
    · intro t ht x
      have ht_pos : 0 < t := ht.1
      rw [heatKernel_formula ht_pos x]
      positivity
    · have hopen_sub : Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
          Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
        Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
      refine ContDiffOn.mono ?_ hopen_sub
      have hcongr : Set.EqOn (Function.uncurry (heatKernelDensity d))
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun ⟨t, x⟩ hq ↦ heatKernel_formula hq.1 x
      refine ContDiffOn.congr ?_ hcongr
      intro ⟨t, x⟩ hq
      have ht : 0 < t := hq.1
      have h2pt : 2 * Real.pi * t ≠ 0 := by positivity
      have h2t : 2 * t ≠ 0 := by positivity
      have hc1 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2)) (t, x) :=
        (contDiffAt_const.mul contDiffAt_fst).rpow_const_of_ne h2pt
      have hc_norm : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
        contDiff_norm_sq ℝ
      have hc2 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-‖q.2‖ ^ 2 / (2 * q.1))) (t, x) :=
        (((hc_norm.contDiffAt.comp (t, x) contDiffAt_snd).neg).div
          (contDiffAt_const.mul contDiffAt_fst) h2t).exp
      exact (hc1.mul hc2).contDiffWithinAt
    · intro t ht
      rw [funext (heatKernel_formula ht.1)]
      have hc_pt : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t))) :=
        contDiff_const.mul ((((contDiff_norm_sq ℝ).neg).div_const (2 * t)).exp)
      exact hc_pt.differentiable one_ne_zero
    · intro ε hε
      refine ⟨ε⁻¹, inv_nonneg.mpr hε.1.le, fun t ht x ↦ ?_⟩
      rw [logDensityScore_heatKernel (hε.1.trans_le ht.1) x, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (inv_pos.mpr (hε.1.trans_le ht.1))]
      calc t⁻¹ * ‖x‖
          ≤ ε⁻¹ * ‖x‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 ht.1) (norm_nonneg x)
        _ ≤ ε⁻¹ * (1 + ‖x‖) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (inv_nonneg.mpr hε.1.le)
    · intro ε hε R _
      refine ⟨ε⁻¹, inv_nonneg.mpr hε.1.le, fun t ht x _ y _ ↦ ?_⟩
      rw [logDensityScore_heatKernel (hε.1.trans_le ht.1) x,
        logDensityScore_heatKernel (hε.1.trans_le ht.1) y, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (hε.1.trans_le ht.1))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 ht.1) (norm_nonneg (x - y))

/-- Product-space augmentation of `wienerFiltration 1` with an independent initial state space
`EuclideanSpace ℝ (Fin 1)` carrying a probability measure `ν₀`. -/
private def augmentedWienerFiltration :
    Filtration ℝ≥0 (inferInstance :
      MeasurableSpace ((Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1))) where
  seq t := MeasurableSpace.comap Prod.fst (wienerFiltration 1 t) ⊔
    MeasurableSpace.comap Prod.snd inferInstance
  mono' _ _ hst := sup_le_sup (MeasurableSpace.comap_mono ((wienerFiltration 1).mono hst)) le_rfl
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((wienerFiltration 1).le t)).trans measurable_fst.comap_le)
    measurable_snd.comap_le

private lemma isFilteredIndepPreBrownian_augmented
    (ν₀ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν₀] :
    IsFilteredIndepPreBrownian augmentedWienerFiltration
      (fun i t p ↦ piGluedWienerProcess (Fin 1) i t p.1)
      ((piGluedWienerMeasure (Fin 1)).prod ν₀) := by
  let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
  let Ξ := EuclideanSpace ℝ (Fin 1)
  let P₀ := piGluedWienerMeasure (Fin 1)
  let P := P₀.prod ν₀
  have hB₀ := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  have hprob₀ : IsProbabilityMeasure P₀ := inferInstance
  have hprob : IsProbabilityMeasure P := inferInstance
  have hmp_fst : MeasurePreserving Prod.fst P P₀ := MeasureTheory.measurePreserving_fst
  refine ⟨hprob, fun i ↦ ⟨fun I ↦ ((hB₀.2.1 i).hasLaw I).comp hmp_fst.hasLaw⟩,
    fun i t ↦ ((hB₀.2.2.1 i t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl,
    fun s t hst ↦ ⟨iIndepFun.of_subsingleton, ?_⟩⟩
  let Δ₀ : Ω₀ → (Fin 1 → ℝ) := fun ω i ↦
    piGluedWienerProcess (Fin 1) i t ω - piGluedWienerProcess (Fin 1) i s ω
  have hmΔ₀_le : MeasurableSpace.comap Δ₀ inferInstance ≤ (inferInstance : MeasurableSpace Ω₀) := by
    refine Measurable.comap_le (Measurable.of_eval fun i ↦ ?_)
    exact (((hB₀.2.2.1 i t).mono ((wienerFiltration 1).le t) le_rfl).sub
      ((hB₀.2.2.1 i s).mono ((wienerFiltration 1).le s) le_rfl))
  let p₁ : Set (Set (Ω₀ × Ξ)) :=
    {S | ∃ A, MeasurableSet[MeasurableSpace.comap Δ₀ inferInstance] A ∧ S = A ×ˢ Set.univ}
  let p₂ : Set (Set (Ω₀ × Ξ)) :=
    {S | ∃ B C, MeasurableSet[wienerFiltration 1 s] B ∧ MeasurableSet C ∧ S = B ×ˢ C}
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, by rw [Set.prod_inter_prod, Set.univ_inter]⟩
  have hp₂_pi : IsPiSystem p₂ := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, Set.prod_inter_prod⟩
  have hgen₁ : MeasurableSpace.comap (fun (p : Ω₀ × Ξ) i ↦ Δ₀ p.1 i) inferInstance =
      MeasurableSpace.generateFrom p₁ := by
    rw [show (fun (p : Ω₀ × Ξ) i ↦ Δ₀ p.1 i) = Δ₀ ∘ Prod.fst from rfl,
      ← MeasurableSpace.comap_comp]
    apply le_antisymm
    · rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, by ext ⟨x, y⟩; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨A, hA, by ext ⟨x, y⟩; simp⟩
  have hgen₂ : augmentedWienerFiltration s = MeasurableSpace.generateFrom p₂ := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨B, Set.univ, hB, MeasurableSet.univ, by ext ⟨x, y⟩; simp⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, C, MeasurableSet.univ, hC, by ext ⟨x, y⟩; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, C, hB, hC, rfl⟩
      have hBC : B ×ˢ C = (Prod.fst ⁻¹' B) ∩ (Prod.snd ⁻¹' C) := by
        ext ⟨x, y⟩; simp
      rw [hBC]
      exact (((comap_measurable Prod.fst).mono le_sup_left le_rfl) hB).inter
        (((comap_measurable Prod.snd).mono le_sup_right le_rfl) hC)
  have hm₁_le : MeasurableSpace.comap (fun (p : Ω₀ × Ξ) i ↦ Δ₀ p.1 i) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω₀ × Ξ)) := by
    rw [show (fun (p : Ω₀ × Ξ) i ↦ Δ₀ p.1 i) = Δ₀ ∘ Prod.fst from rfl,
      ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hmΔ₀_le).trans measurable_fst.comap_le
  refine IndepSets.indep hm₁_le (augmentedWienerFiltration.le s) hp₁_pi hp₂_pi hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, C, hB, hC, rfl⟩
  have hAB_indep : P₀ (A ∩ B) = P₀ A * P₀ B :=
    (Indep_iff _ _ P₀).mp (hB₀.2.2.2 hst).2 A B hA hB
  have hA_meas : MeasurableSet A := hmΔ₀_le A hA
  have hB_meas : MeasurableSet B := (wienerFiltration 1).le s B hB
  rw [Set.prod_inter_prod, Set.univ_inter,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    hAB_indep, measure_univ, mul_one, mul_assoc]

private def realToFinOneEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- One-dimensional standard Gaussian law on `EuclideanSpace ℝ (Fin 1)`. -/
private def stdGaussianFinOne : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (gaussianReal 0 1).map realToFinOneEquiv

private instance instIsProbabilityMeasureStdGaussianFinOne :
    IsProbabilityMeasure stdGaussianFinOne := by
  refine ⟨?_⟩
  rw [stdGaussianFinOne,
    Measure.map_apply realToFinOneEquiv.continuous.measurable MeasurableSet.univ]
  simp

private lemma memLp_id_stdGaussianFinOne : MemLp id 2 stdGaussianFinOne := by
  have hm : AEMeasurable realToFinOneEquiv (gaussianReal 0 1) :=
    realToFinOneEquiv.continuous.measurable.aemeasurable
  rw [stdGaussianFinOne, memLp_map_measure_iff aestronglyMeasurable_id hm]
  exact realToFinOneEquiv.toContinuousLinearMap.comp_memLp' (memLp_id_gaussianReal 2)

private lemma support_stdGaussianFinOne :
    stdGaussianFinOne.support = Set.univ := by
  let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) := realToFinOneEquiv.toHomeomorph
  rw [Measure.support_eq_forall_isOpen]
  ext y
  simp only [Set.mem_univ, Set.mem_ofPred_eq, iff_true]
  intro U hyU hU
  rw [stdGaussianFinOne, show (realToFinOneEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) = e from rfl,
    Measure.map_apply e.continuous.measurable hU.measurableSet]
  have hsupp_g : (gaussianReal 0 1).support = Set.univ := by
    simp [TauCeti.Probability.support_gaussianReal]
  have hmem : e.symm y ∈ (gaussianReal 0 1).support := by simp [hsupp_g]
  rw [Measure.mem_support_iff_forall] at hmem
  exact hmem (e ⁻¹' U) ((hU.preimage e.continuous).mem_nhds (by simp [hyU]))

private lemma not_stdGaussianFinOne_ac_dirac_zero :
    ¬ (stdGaussianFinOne ≪ Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) := by
  intro hac
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {0}ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_singleton 0).compl
  have hdirac0 : Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) S = 0 := by simp [S]
  have hg_zero : stdGaussianFinOne S = 0 := hac hdirac0
  have hpre : realToFinOneEquiv ⁻¹' S = ({0} : Set ℝ)ᶜ := by
    ext r
    simp [S]
  have hg_one : stdGaussianFinOne S = 1 := by
    rw [stdGaussianFinOne,
      Measure.map_apply realToFinOneEquiv.continuous.measurable hS_meas, hpre]
    have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ]
    simp
  exact one_ne_zero (hg_one.symm.trans hg_zero)

private lemma stationary_reverseAdditiveSDE_of_zero_diffusion {T : ℝ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν₀]
    (hν₀_lp : MemLp id 2 ν₀) :
    IsReverseAdditiveSDE augmentedWienerFiltration
      ((piGluedWienerMeasure (Fin 1)).prod ν₀)
      (isFilteredIndepPreBrownian_augmented ν₀) T 0 0 0 ν₀
      (fun _ p ↦ p.2) := by
  let P := (piGluedWienerMeasure (Fin 1)).prod ν₀
  let hW := isFilteredIndepPreBrownian_augmented ν₀
  have hprob : IsProbabilityMeasure P := inferInstance
  have hc : ∀ i : Fin 1, ∀ᵐ p ∂P,
      Continuous (fun τ ↦ piGluedWienerProcess (Fin 1) i τ p.1) :=
    fun i ↦ .of_forall fun p ↦ continuous_gluedWienerProcess (p.1 i)
  have hsnd_sm : ∀ τ : ℝ≥0,
      StronglyMeasurable[augmentedWienerFiltration τ]
        (Prod.snd : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1)) := fun τ ↦ by
    have hm : Measurable[augmentedWienerFiltration τ]
        (Prod.snd : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1)) :=
      (comap_measurable Prod.snd).mono le_sup_right le_rfl
    exact hm.stronglyMeasurable
  refine ⟨MeasureTheory.measurePreserving_snd.map_eq,
    hν₀_lp.comp_measurePreserving MeasureTheory.measurePreserving_snd, hc,
    fun τ _ ↦ hsnd_sm τ,
    .of_forall fun _ ↦ continuousOn_const,
    fun _ _ _ _ _ ↦ .of_forall fun _ ↦ by simp,
    fun _ _ τ _ i ↦ ?_⟩
  have hzero_ind : (fun (u : ℝ≥0)
      (_ : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1)) ↦
      (Set.Icc 0 T).indicator (0 : ℝ → ℝ) (T - u)) = 0 := by
    ext u p; simp
  rw [hzero_ind]
  filter_upwards [((hW.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist
    (hc i)).ae_eq_eval τ] with p hp
  simp only [Pi.zero_apply] at hp
  rw [hp]
  simp

private lemma stationary_forwardAdditiveSDE_of_zero_diffusion {T : ℝ}
    (ν₀ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν₀]
    (hν₀_lp : MemLp id 2 ν₀) :
    IsForwardAdditiveSDE augmentedWienerFiltration
      ((piGluedWienerMeasure (Fin 1)).prod ν₀)
      (isFilteredIndepPreBrownian_augmented ν₀) T 0 0
      (fun _ p ↦ p.2) := by
  let P := (piGluedWienerMeasure (Fin 1)).prod ν₀
  let hB := isFilteredIndepPreBrownian_augmented ν₀
  have hprob : IsProbabilityMeasure P := inferInstance
  have hc : ∀ i : Fin 1, ∀ᵐ p ∂P,
      Continuous (fun t ↦ piGluedWienerProcess (Fin 1) i t p.1) :=
    fun i ↦ .of_forall fun p ↦ continuous_gluedWienerProcess (p.1 i)
  have hsnd_sm : ∀ t : ℝ≥0,
      StronglyMeasurable[augmentedWienerFiltration t]
        (Prod.snd : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1)) := fun t ↦ by
    have hm : Measurable[augmentedWienerFiltration t]
        (Prod.snd : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1) →
          EuclideanSpace ℝ (Fin 1)) :=
      (comap_measurable Prod.snd).mono le_sup_right le_rfl
    exact hm.stronglyMeasurable
  refine ⟨hc, hν₀_lp.comp_measurePreserving MeasureTheory.measurePreserving_snd,
    fun t _ ↦ hsnd_sm t,
    .of_forall fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ .of_forall fun _ ↦ by simp,
    fun t _ i ↦ ?_⟩
  have hzero_ind : (fun (s : ℝ≥0)
      (_ : (Fin 1 → ℕ → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 1)) ↦
      (Set.Icc 0 T).indicator (0 : ℝ → ℝ) s) = 0 := by
    ext s p; simp
  rw [hzero_ind]
  filter_upwards [((hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist
    (hc i)).ae_eq_eval t] with p hp
  simp only [Pi.zero_apply] at hp
  rw [hp]
  simp

/-- **Sharpness of Uniform Ellipticity (`b = 0`)**: in dimension `d = 1` for every `T : ℝ`, when
uniform ellipticity `0 < bMin ≤ |b t|` is dropped by taking `b = 0` and `a = 0`, there exist a
forward additive-noise SDE realization `X` (starting from `δ_0` with support `{0}`) and a reverse
additive-noise SDE realization `Y` (started from standard Gaussian noise on `ℝ¹` with support
`Set.univ`) under standard Lean axioms such that `¬ (P_R.map (Y T) ≪ P_F.map (X 0))` and
`(P_R.map (Y T)).support ≠ (P_F.map (X 0)).support`. -/
theorem not_absolutelyContinuous_reverse_of_zero_diffusion (T : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P_F : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P_F)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1))
      (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin 1 → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (ν₀ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure ν₀)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin 1)),
      MemLp id 2 ν₀ ∧
      IsForwardAdditiveSDE ℱ P_F hB T 0 0 X ∧
      IsReverseAdditiveSDE ℱ' P_R hW' T 0 0 0 ν₀ Y ∧
      ¬ (P_R.map (Y T) ≪ P_F.map (X 0)) ∧
      (P_R.map (Y T)).support ≠ (P_F.map (X 0)).support := by
  let dir0 : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have hdir0_ae : (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[dir0] id :=
    ae_iff.mpr (by simp [dir0])
  have hdir0_lp : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 dir0 :=
    (MemLp.zero (p := 2) (μ := dir0)).ae_eq hdir0_ae
  refine ⟨_, inferInstance, (piGluedWienerMeasure (Fin 1)).prod dir0, augmentedWienerFiltration,
    _, isFilteredIndepPreBrownian_augmented dir0, fun _ p ↦ p.2,
    _, inferInstance, (piGluedWienerMeasure (Fin 1)).prod stdGaussianFinOne,
    augmentedWienerFiltration, _, isFilteredIndepPreBrownian_augmented stdGaussianFinOne,
    stdGaussianFinOne, inferInstance, fun _ p ↦ p.2,
    memLp_id_stdGaussianFinOne,
    stationary_forwardAdditiveSDE_of_zero_diffusion dir0 hdir0_lp,
    stationary_reverseAdditiveSDE_of_zero_diffusion stdGaussianFinOne
      memLp_id_stdGaussianFinOne, ?_, ?_⟩
  · rw [MeasureTheory.measurePreserving_snd.map_eq, MeasureTheory.measurePreserving_snd.map_eq]
    exact not_stdGaussianFinOne_ac_dirac_zero
  · rw [MeasureTheory.measurePreserving_snd.map_eq, MeasureTheory.measurePreserving_snd.map_eq,
      support_stdGaussianFinOne, show dir0 = Measure.dirac 0 from rfl,
      Measure.support_dirac, isClosed_singleton.closure_eq]
    intro heq
    have h1 : realToFinOneEquiv 1 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
      Set.mem_univ _
    rw [heq, Set.mem_singleton_iff, map_eq_zero_iff realToFinOneEquiv
      realToFinOneEquiv.injective] at h1
    exact one_ne_zero h1

/-- **Sharpness of Initial Mutual Absolute Continuity**: in dimension `d = 1` for every `T : ℝ`,
when mutual absolute continuity between `ν₀` and `P_F.map (X T)` is dropped in the zero-drift,
zero-noise stationary Gaussian regime (`X_t ~ N(0, 1)`, `ν₀ = δ_0`), the reverse realization
`Y_τ = 0` started from `ν₀` fails terminal support equality
`(P_R.map (Y T)).support ≠ (P_F.map (X 0)).support` and has infinite reverse Kullback–Leibler
divergence `klDiv (P_F.map (X 0)) (P_R.map (Y T)) = ⊤`. -/
theorem not_support_eq_of_not_absolutelyContinuous_init (T : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P_F : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P_F)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1))
      (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P_R : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (W' : Fin 1 → ℝ≥0 → Ω' → ℝ)
      (hW' : IsFilteredIndepPreBrownian ℱ' W' P_R)
      (ν₀ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure ν₀)
      (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin 1)),
      MemLp id 2 ν₀ ∧
      ¬ (P_F.map (X T) ≪ ν₀) ∧
      IsForwardAdditiveSDE ℱ P_F hB T 0 0 X ∧
      IsReverseAdditiveSDE ℱ' P_R hW' T 0 0 0 ν₀ Y ∧
      (P_R.map (Y T)).support ≠ (P_F.map (X 0)).support ∧
      InformationTheory.klDiv (P_F.map (X 0)) (P_R.map (Y T)) = ⊤ := by
  let dir0 : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have hdir0_ae : (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[dir0] id :=
    ae_iff.mpr (by simp [dir0])
  have hdir0_lp : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 dir0 :=
    (MemLp.zero (p := 2) (μ := dir0)).ae_eq hdir0_ae
  refine ⟨_, inferInstance, (piGluedWienerMeasure (Fin 1)).prod stdGaussianFinOne,
    augmentedWienerFiltration, _, isFilteredIndepPreBrownian_augmented stdGaussianFinOne,
    fun _ p ↦ p.2,
    _, inferInstance, (piGluedWienerMeasure (Fin 1)).prod dir0,
    augmentedWienerFiltration, _, isFilteredIndepPreBrownian_augmented dir0,
    dir0, inferInstance, fun _ p ↦ p.2,
    hdir0_lp, ?_,
    stationary_forwardAdditiveSDE_of_zero_diffusion stdGaussianFinOne
      memLp_id_stdGaussianFinOne,
    stationary_reverseAdditiveSDE_of_zero_diffusion dir0 hdir0_lp, ?_, ?_⟩
  · rw [MeasureTheory.measurePreserving_snd.map_eq]
    exact not_stdGaussianFinOne_ac_dirac_zero
  · rw [MeasureTheory.measurePreserving_snd.map_eq, MeasureTheory.measurePreserving_snd.map_eq,
      support_stdGaussianFinOne, show dir0 = Measure.dirac 0 from rfl,
      Measure.support_dirac, isClosed_singleton.closure_eq]
    intro heq
    have h1 : realToFinOneEquiv 1 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
      Set.mem_univ _
    rw [← heq, Set.mem_singleton_iff, map_eq_zero_iff realToFinOneEquiv
      realToFinOneEquiv.injective] at h1
    exact one_ne_zero h1
  · rw [MeasureTheory.measurePreserving_snd.map_eq, MeasureTheory.measurePreserving_snd.map_eq]
    exact InformationTheory.klDiv_of_not_ac not_stdGaussianFinOne_ac_dirac_zero

end BaseCasesAndSharpness

end ProbabilityTheory

end
end
