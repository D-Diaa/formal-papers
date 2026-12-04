module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# De Giorgi Classes, Local Boundedness, and the Density-to-Supremum Lemma

This module formalizes the scalar De Giorgi classes $\mathrm{DG}^+$, $\mathrm{DG}^-$,
$\mathrm{DG}$, and the level-unrestricted classes $\mathrm{DG}_{\mathrm{free}}^\pm$ on an open
subset $\Omega$ of a finite-dimensional real inner product space $E$ equipped with an additive Haar
measure $\mu$, together with the two foundational De Giorgi iteration estimates in the subcritical
regime $1 < p < \dim E$:

1. **Local boundedness** (`MeasureTheory.exists_ae_abs_le_max_of_memDeGiorgiAll`, Giusti
   Theorems 7.2 and 7.4): every function $v \in \mathrm{DG}(\Omega; p, \lambda, \lambda^*, \chi,
   \varepsilon, R_0)$ is locally essentially bounded on $\Omega$, with a quantitative $L^\infty$
   bound on $B_{\tau \varrho}(x_0)$ controlled by the $L^p$-average on $B_\varrho(x_0)$ and the
   inhomogeneous scale $\lambda^* \varrho^{n \varepsilon / p}$.
2. **Density-to-supremum lemma** (`MeasureTheory.exists_density_threshold_of_memDeGiorgiFreePlus`,
   Giusti Lemma 7.2): for $v \in \mathrm{DG}_{\mathrm{free}}^+(\Omega; p, D_1, D_2, \varepsilon,
   R_0)$ bounded above by $M$ on $B_R(x_0)$, if the superlevel set $\{v > k_0\} \cap B_R(x_0)$ has
   relative measure below a universal threshold $\theta_0 = \theta_0(E, \mu, p, D_1, \varepsilon) >
   0$ and $2 D_2^{1/p} R^{n \varepsilon / p} \le M - k_0$, then $v \le (k_0 + M) / 2$ almost
   everywhere on $B_{R/2}(x_0)$.

## Main declarations

* `MeasureTheory.MemDeGiorgiPlus`, `MeasureTheory.MemDeGiorgiMinus`, `MeasureTheory.MemDeGiorgi`,
  `MeasureTheory.MemDeGiorgiAll`: De Giorgi classes with lower-order threshold $k_0$.
* `MeasureTheory.MemDeGiorgiFreePlus`, `MeasureTheory.MemDeGiorgiFreeMinus`,
  `MeasureTheory.MemDeGiorgiFree`: level-unrestricted De Giorgi classes and restriction to open
  subsets (`MemDeGiorgiFreePlus.restrict`, `MemDeGiorgiFree.restrict`).
* `MeasureTheory.exists_ae_abs_le_max_of_memDeGiorgiAll`: quantitative local boundedness.
* `MeasureTheory.exists_density_threshold_of_memDeGiorgiFreePlus`: density-to-supremum lemma.
* `MeasureTheory.memDeGiorgiAll_zero`, `MeasureTheory.memDeGiorgiFree_zero`,
  `MeasureTheory.memDeGiorgiFree_const`: non-vacuity witnesses.

## References

* E. Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, 2003, Chapter 7
  (Theorems 7.2, 7.4 and Lemma 7.2).
* M. Giaquinta and E. Giusti, *On the regularity of minima of variational integrals*, Acta Math.
  148 (1983), 285--298.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### De Giorgi classes -/

/-- The upper De Giorgi class $\mathrm{DG}^+(\Omega; p, \lambda, \lambda^*, \chi, \varepsilon,
R_0, k_0)$: for every $k \ge \max(k_0, 0)$ and concentric balls $B_\varrho(x_0) \subset B_R(x_0)$
with $0 < \varrho < R < R_0$ and $\overline{B_R(x_0)} \subseteq \Omega$, the gradient $p$-energy on
$B_\varrho(x_0) \cap \{v > k\}$ satisfies the Caccioppoli-type De Giorgi estimate. -/
@[nolint unusedArguments]
def MemDeGiorgiPlus [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p lam lamStar chi eps R0 k0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  ∀ k : ℝ, k0 ≤ k → 0 ≤ k → ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
    Metric.closedBall x₀ R ⊆ (Ω : Set E) →
    ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
      lam / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
          (TauCeti.W1p.value v x - k) ^ p ∂μ +
      lamStar * (chi ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) *
        (μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y})) ^
          (1 - p / (Module.finrank ℝ E : ℝ) + eps)

/-- Unfolding identity for `MemDeGiorgiPlus`. -/
theorem memDeGiorgiPlus_def [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 k0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 k0 v =
      (∀ k : ℝ, k0 ≤ k → 0 ≤ k → ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
        Metric.closedBall x₀ R ⊆ (Ω : Set E) →
        ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
          lam / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
              (TauCeti.W1p.value v x - k) ^ p ∂μ +
          lamStar * (chi ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) *
            (μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y})) ^
              (1 - p / (Module.finrank ℝ E : ℝ) + eps)) := by rw [MemDeGiorgiPlus]

/-- Characterization of `MemDeGiorgiPlus`. -/
theorem memDeGiorgiPlus_iff [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 k0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 k0 v ↔
      ∀ k : ℝ, k0 ≤ k → 0 ≤ k → ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
        Metric.closedBall x₀ R ⊆ (Ω : Set E) →
        ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
          lam / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
              (TauCeti.W1p.value v x - k) ^ p ∂μ +
          lamStar * (chi ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) *
            (μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y})) ^
              (1 - p / (Module.finrank ℝ E : ℝ) + eps) := by rw [MemDeGiorgiPlus]

/-- The lower De Giorgi class $\mathrm{DG}^-(\Omega; p, \lambda, \lambda^*, \chi, \varepsilon,
R_0, k_0)$: the sublevel counterpart of `MemDeGiorgiPlus` for $k \le \min(-k_0, 0)$. -/
@[nolint unusedArguments]
def MemDeGiorgiMinus [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p lam lamStar chi eps R0 k0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  ∀ k : ℝ, k ≤ -k0 → k ≤ 0 → ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
    Metric.closedBall x₀ R ⊆ (Ω : Set E) →
    ∫ x in Metric.ball x₀ ϱ ∩ {y | TauCeti.W1p.value v y < k},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
      lam / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k},
          (k - TauCeti.W1p.value v x) ^ p ∂μ +
      lamStar * (chi ^ p + |k| ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) *
        (μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k})) ^
          (1 - p / (Module.finrank ℝ E : ℝ) + eps)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem aeEqSet_inter_lt_of_ae_eq {s : Set E} (hs : MeasurableSet s)
    {f g : E → ℝ} (hfg : f =ᵐ[μ.restrict s] g) (k : ℝ) :
    (s ∩ {y | k < f y} : Set E) =ᵐ[μ] (s ∩ {y | k < g y} : Set E) := by
  filter_upwards [(ae_restrict_iff' hs).1 hfg] with x hx
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by change k < g x; rw [← hx h1]; exact h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by change k < f x; rw [hx h1]; exact h2⟩⟩

private theorem neg_sublevel_integrals_eq {Ω : Opens E} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (v : TauCeti.W1p μ Ω (ENNReal.ofReal p))
    (k : ℝ) {x₀ : E} {ϱ R : ℝ} (hϱR : ϱ < R) (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) :
    (∫ x in Metric.ball x₀ ϱ ∩ {y | TauCeti.W1p.value v y < k},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ =
      ∫ x in Metric.ball x₀ ϱ ∩ {y | -k < TauCeti.W1p.value (-v) y},
        ‖TauCeti.W1p.gradient (-v) x‖ ^ p ∂μ) ∧
    (∫ x in Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k},
        (k - TauCeti.W1p.value v x) ^ p ∂μ =
      ∫ x in Metric.ball x₀ R ∩ {y | -k < TauCeti.W1p.value (-v) y},
        (TauCeti.W1p.value (-v) x - (-k)) ^ p ∂μ) ∧
    (μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k}) =
      μ.real (Metric.ball x₀ R ∩ {y | -k < TauCeti.W1p.value (-v) y})) := by
  have hRΩ : Metric.ball x₀ R ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans hsub
  have hϱΩ : Metric.ball x₀ ϱ ⊆ (Ω : Set E) := (Metric.ball_subset_ball hϱR.le).trans hRΩ
  have hval_Ω : ⇑(TauCeti.W1p.value (-v)) =ᵐ[μ.restrict Ω] fun x => -(TauCeti.W1p.value v x) :=
    TauCeti.W1p.value_neg_ae v
  have hgrad_Ω :
      ⇑(TauCeti.W1p.gradient (-v)) =ᵐ[μ.restrict Ω] fun x => -(TauCeti.W1p.gradient v x) := by
    rw [TauCeti.W1p.gradient_neg]; exact Lp.coeFn_neg (TauCeti.W1p.gradient v)
  have hval_R := Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hRΩ hval_Ω)
  have hval_ϱ := Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hϱΩ hval_Ω)
  have hgrad_ϱ := ae_restrict_of_ae_restrict_of_subset hϱΩ hgrad_Ω
  have hset_eq : ∀ s : Set E,
      (s ∩ {y | TauCeti.W1p.value v y < k}) = (s ∩ {y | -k < -(TauCeti.W1p.value v y)}) :=
    fun s => by ext y; simp [neg_lt_neg_iff]
  have hset_R : (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k}) =ᵐ[μ]
      (Metric.ball x₀ R ∩ {y | -k < TauCeti.W1p.value (-v) y}) := by
    rw [hset_eq]; exact aeEqSet_inter_lt_of_ae_eq Metric.isOpen_ball.measurableSet hval_R (-k)
  have hset_ϱ : (Metric.ball x₀ ϱ ∩ {y | TauCeti.W1p.value v y < k}) =ᵐ[μ]
      (Metric.ball x₀ ϱ ∩ {y | -k < TauCeti.W1p.value (-v) y}) := by
    rw [hset_eq]; exact aeEqSet_inter_lt_of_ae_eq Metric.isOpen_ball.measurableSet hval_ϱ (-k)
  refine ⟨?_, ?_, by rw [measureReal_def, measureReal_def, measure_congr hset_R]⟩
  · rw [setIntegral_congr_set hset_ϱ]
    refine setIntegral_congr_ae (Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)) ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hgrad_ϱ] with x hx hmem
    rw [hx hmem.1, norm_neg]
  · rw [setIntegral_congr_set hset_R]
    refine setIntegral_congr_ae (Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)) ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hval_R] with x hx hmem
    rw [← hx hmem.1]; ring_nf

/-- Membership in `MemDeGiorgiMinus` for `v` is equivalent to membership in `MemDeGiorgiPlus`
for `-v`. -/
theorem memDeGiorgiMinus_iff_neg [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 k0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiMinus μ Ω p lam lamStar chi eps R0 k0 v ↔
      MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 k0 (-v) := by
  constructor
  · intro hv k hk0 hk x₀ ϱ R hϱ hϱR hR0 hsub
    have hspec := hv (-k) (by linarith) (by linarith) x₀ ϱ R hϱ hϱR hR0 hsub
    obtain ⟨h1, h2, h3⟩ := neg_sublevel_integrals_eq v (-k) hϱR hsub
    rw [abs_neg, abs_of_nonneg hk] at hspec; rw [neg_neg] at h1 h2 h3
    rwa [h1, h2, h3] at hspec
  · intro hv k hk0 hk x₀ ϱ R hϱ hϱR hR0 hsub
    have hspec := hv (-k) (by linarith) (by linarith) x₀ ϱ R hϱ hϱR hR0 hsub
    obtain ⟨h1, h2, h3⟩ := neg_sublevel_integrals_eq v k hϱR hsub
    rw [abs_of_nonpos hk]; rwa [h1, h2, h3]

/-- The two-sided De Giorgi class $\mathrm{DG}(\Omega; p, \lambda, \lambda^*, \chi, \varepsilon,
R_0, k_0) = \mathrm{DG}^+ \cap \mathrm{DG}^-$. -/
def MemDeGiorgi [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p lam lamStar chi eps R0 k0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 k0 v ∧
    MemDeGiorgiMinus μ Ω p lam lamStar chi eps R0 k0 v

/-- Characterization of `MemDeGiorgi`. -/
@[simp]
theorem memDeGiorgi_iff [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 k0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgi μ Ω p lam lamStar chi eps R0 k0 v ↔
      MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 k0 v ∧
        MemDeGiorgiMinus μ Ω p lam lamStar chi eps R0 k0 v := by rw [MemDeGiorgi]

/-- The De Giorgi class holding at every nonnegative threshold $k_0 \ge 0$. -/
def MemDeGiorgiAll [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p lam lamStar chi eps R0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  ∀ k0 : ℝ, 0 ≤ k0 → MemDeGiorgi μ Ω p lam lamStar chi eps R0 k0 v

/-- Membership in `MemDeGiorgiAll` is equivalent to membership in `MemDeGiorgi` at threshold
$k_0 = 0$. -/
@[simp]
theorem memDeGiorgiAll_iff_zero [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiAll μ Ω p lam lamStar chi eps R0 v ↔
      MemDeGiorgi μ Ω p lam lamStar chi eps R0 0 v := by
  refine ⟨fun h => h 0 le_rfl, fun h k0 hk0 => ⟨?_, ?_⟩⟩
  · intro k _ hk x₀ ϱ R hϱ hϱR hR0 hsub; exact h.1 k hk hk x₀ ϱ R hϱ hϱR hR0 hsub
  · intro k _ hk x₀ ϱ R hϱ hϱR hR0 hsub; exact h.2 k (by linarith) hk x₀ ϱ R hϱ hϱR hR0 hsub

/-- The level-unrestricted upper De Giorgi class $\mathrm{DG}_{\mathrm{free}}^+(\Omega; p, D_1,
D_2, \varepsilon, R_0)$: the Caccioppoli-type De Giorgi estimate holds for every real level
$k \in \mathbb{R}$. -/
@[nolint unusedArguments]
def MemDeGiorgiFreePlus [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p D1 D2 eps R0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  ∀ k : ℝ, ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
    Metric.closedBall x₀ R ⊆ (Ω : Set E) →
    ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
      D1 / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
          (TauCeti.W1p.value v x - k) ^ p ∂μ +
      D2 * (μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y})) ^
        (1 - p / (Module.finrank ℝ E : ℝ) + eps)

/-- Characterization of `MemDeGiorgiFreePlus`. -/
theorem memDeGiorgiFreePlus_iff [FiniteDimensional ℝ E] {Ω : Opens E}
    {p D1 D2 eps R0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v ↔
      ∀ k : ℝ, ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
        Metric.closedBall x₀ R ⊆ (Ω : Set E) →
        ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
          D1 / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
              (TauCeti.W1p.value v x - k) ^ p ∂μ +
          D2 * (μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y})) ^
            (1 - p / (Module.finrank ℝ E : ℝ) + eps) := Iff.rfl

/-- The level-unrestricted lower De Giorgi class $\mathrm{DG}_{\mathrm{free}}^-(\Omega; p, D_1,
D_2, \varepsilon, R_0)$. -/
@[nolint unusedArguments]
def MemDeGiorgiFreeMinus [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) (p D1 D2 eps R0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  ∀ k : ℝ, ∀ (x₀ : E) (ϱ R : ℝ), 0 < ϱ → ϱ < R → R < R0 →
    Metric.closedBall x₀ R ⊆ (Ω : Set E) →
    ∫ x in Metric.ball x₀ ϱ ∩ {y | TauCeti.W1p.value v y < k},
        ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
      D1 / (R - ϱ) ^ p * ∫ x in Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k},
          (k - TauCeti.W1p.value v x) ^ p ∂μ +
      D2 * (μ.real (Metric.ball x₀ R ∩ {y | TauCeti.W1p.value v y < k})) ^
        (1 - p / (Module.finrank ℝ E : ℝ) + eps)

/-- Membership in `MemDeGiorgiFreeMinus` for `v` is equivalent to membership in
`MemDeGiorgiFreePlus` for `-v`. -/
theorem memDeGiorgiFreeMinus_iff_neg [FiniteDimensional ℝ E] {Ω : Opens E}
    {p D1 D2 eps R0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiFreeMinus μ Ω p D1 D2 eps R0 v ↔
      MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 (-v) := by
  constructor
  · intro hv k x₀ ϱ R hϱ hϱR hR0 hsub
    have hspec := hv (-k) x₀ ϱ R hϱ hϱR hR0 hsub
    obtain ⟨h1, h2, h3⟩ := neg_sublevel_integrals_eq v (-k) hϱR hsub
    rw [neg_neg] at h1 h2 h3; rwa [h1, h2, h3] at hspec
  · intro hv k x₀ ϱ R hϱ hϱR hR0 hsub
    have hspec := hv (-k) x₀ ϱ R hϱ hϱR hR0 hsub
    obtain ⟨h1, h2, h3⟩ := neg_sublevel_integrals_eq v k hϱR hsub
    rwa [h1, h2, h3]

/-- The two-sided level-unrestricted De Giorgi class $\mathrm{DG}_{\mathrm{free}} =
\mathrm{DG}_{\mathrm{free}}^+ \cap \mathrm{DG}_{\mathrm{free}}^-$. -/
def MemDeGiorgiFree [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p D1 D2 eps R0 : ℝ) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : TauCeti.W1p μ Ω (ENNReal.ofReal p)) : Prop :=
  MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v ∧
    MemDeGiorgiFreeMinus μ Ω p D1 D2 eps R0 v

/-- Characterization of `MemDeGiorgiFree`. -/
@[simp]
theorem memDeGiorgiFree_iff [FiniteDimensional ℝ E] {Ω : Opens E}
    {p D1 D2 eps R0 : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)} :
    MemDeGiorgiFree μ Ω p D1 D2 eps R0 v ↔
      MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v ∧
        MemDeGiorgiFreeMinus μ Ω p D1 D2 eps R0 v := by rw [MemDeGiorgiFree]

/-! ### Non-vacuity witnesses and integrability helpers -/

private theorem setIntegral_norm_gradient_rpow_eq_zero_of_ae_zero {Ω : Opens E} {p : ℝ}
    (hp : 0 < p) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hg : ⇑(TauCeti.W1p.gradient v) =ᵐ[μ.restrict Ω] 0)
    {x₀ : E} {ϱ R : ℝ} (hϱR : ϱ < R) (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) (k : ℝ) :
    ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
      ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ = 0 := by
  have hϱΩ : Metric.ball x₀ ϱ ⊆ (Ω : Set E) :=
    (Metric.ball_subset_ball hϱR.le).trans (Metric.ball_subset_closedBall.trans hsub)
  have h0 : ∀ᵐ x ∂μ.restrict (Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y}),
      ‖TauCeti.W1p.gradient v x‖ ^ p = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hϱΩ) hg] with x hx
    rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne']
  rw [integral_congr_ae h0, integral_zero]

private theorem memDeGiorgiFreePlus_of_gradient_ae_zero [FiniteDimensional ℝ E] {Ω : Opens E}
    {p D1 D2 eps R0 : ℝ} (hp : 0 < p) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hg : ⇑(TauCeti.W1p.gradient v) =ᵐ[μ.restrict Ω] 0) :
    MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v := by
  intro k x₀ ϱ R _ hϱR _ hsub
  rw [setIntegral_norm_gradient_rpow_eq_zero_of_ae_zero hp hg hϱR hsub k]
  have hRr : 0 < R - ϱ := sub_pos.2 hϱR
  have hint_nn : 0 ≤ ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
      (TauCeti.W1p.value v x - k) ^ p ∂μ :=
    setIntegral_nonneg (Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable))
      fun _ hx => Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p
  positivity

/-- The zero Sobolev function belongs to `MemDeGiorgiAll` for all nonnegative parameters and
exponent $p > 0$. -/
theorem memDeGiorgiAll_zero [FiniteDimensional ℝ E] {Ω : Opens E}
    {p lam lamStar chi eps R0 : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) (hlamStar : 0 ≤ lamStar)
    (hchi : 0 ≤ chi) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    MemDeGiorgiAll μ Ω p lam lamStar chi eps R0 (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p)) := by
  rw [memDeGiorgiAll_iff_zero]
  have hgrad0 : ⇑(TauCeti.W1p.gradient (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p))) =ᵐ[μ.restrict Ω]
      0 := by simpa only [← TauCeti.W1p.gradientL_apply, map_zero] using Lp.coeFn_zero E _ _
  have hplus : MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 0
      (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p)) := by
    intro k _ hk x₀ ϱ R hϱ hϱR _ hsub
    rw [setIntegral_norm_gradient_rpow_eq_zero_of_ae_zero hp hgrad0 hϱR hsub k]
    have hR : 0 < R := hϱ.trans hϱR; have hRr : 0 < R - ϱ := sub_pos.2 hϱR
    have hint_nn : 0 ≤ ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value
          (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p)) y},
        (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p)) x - k) ^ p ∂μ :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.inter
        (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable))
        fun _ hx => Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p
    positivity
  exact ⟨hplus, by rwa [memDeGiorgiMinus_iff_neg, neg_zero]⟩

/-- The zero Sobolev function belongs to `MemDeGiorgiFree` for all nonnegative parameters and
exponent $p > 0$. -/
theorem memDeGiorgiFree_zero [FiniteDimensional ℝ E] {Ω : Opens E}
    {p D1 D2 eps R0 : ℝ} (hp : 0 < p) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    MemDeGiorgiFree μ Ω p D1 D2 eps R0 (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p)) := by
  have hgrad0 : ⇑(TauCeti.W1p.gradient (0 : TauCeti.W1p μ Ω (ENNReal.ofReal p))) =ᵐ[μ.restrict Ω]
      0 := by simpa only [← TauCeti.W1p.gradientL_apply, map_zero] using Lp.coeFn_zero E _ _
  have hplus := memDeGiorgiFreePlus_of_gradient_ae_zero hp hD1 hD2 (eps := eps) (R0 := R0) hgrad0
  exact ⟨hplus, by rwa [memDeGiorgiFreeMinus_iff_neg, neg_zero]⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem finrank_pos_of_lt {p : ℝ} (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ)) :
    0 < Module.finrank ℝ E := by
  by_contra h; rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at hpn; linarith

private theorem integrableOn_abs_rpow_value {Ω : Opens E} {p : ℝ} (hp : 0 < p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (v : TauCeti.W1p μ Ω (ENNReal.ofReal p))
    {x₀ : E} {R : ℝ} (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) :
    IntegrableOn (fun x => |TauCeti.W1p.value v x| ^ p) (Metric.ball x₀ R) μ := by
  have hmem := (Lp.memLp (TauCeti.W1p.value v)).mono_measure
    (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl)
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top

private theorem integrableOn_norm_rpow_gradient {Ω : Opens E} {p : ℝ} (hp : 0 < p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (v : TauCeti.W1p μ Ω (ENNReal.ofReal p))
    {x₀ : E} {R : ℝ} (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) :
    IntegrableOn (fun x => ‖TauCeti.W1p.gradient v x‖ ^ p) (Metric.ball x₀ R) μ := by
  have hmem := (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
    (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl)
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.le] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top

end Definitions

/-! ### Restriction, constant witnesses, and De Giorgi iteration -/

section Iteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Restriction of a `MemDeGiorgiFreePlus` function to an open subset `U ≤ Ω`. -/
theorem MemDeGiorgiFreePlus.restrict {Ω U : Opens E} {p D1 D2 eps R0 : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hv : MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v) (hU : U ≤ Ω) :
    MemDeGiorgiFreePlus μ U p D1 D2 eps R0 (TauCeti.W1p.restrictL hU v) := by
  intro k x₀ ϱ R hϱ hϱR hR0 hsubU
  have hRU : Metric.ball x₀ R ⊆ (U : Set E) := Metric.ball_subset_closedBall.trans hsubU
  have hϱU : Metric.ball x₀ ϱ ⊆ (U : Set E) := (Metric.ball_subset_ball hϱR.le).trans hRU
  have hval_R := ae_restrict_of_ae_restrict_of_subset hRU (TauCeti.W1p.value_restrictL_ae hU v)
  have hval_ϱ := ae_restrict_of_ae_restrict_of_subset hϱU (TauCeti.W1p.value_restrictL_ae hU v)
  have hgrad_ϱ := ae_restrict_of_ae_restrict_of_subset hϱU (TauCeti.W1p.gradient_restrictL_ae hU v)
  have hset_R := aeEqSet_inter_lt_of_ae_eq Metric.isOpen_ball.measurableSet hval_R k
  have hset_ϱ := aeEqSet_inter_lt_of_ae_eq Metric.isOpen_ball.measurableSet hval_ϱ k
  have h1 :
      ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value (TauCeti.W1p.restrictL hU v) y},
          ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU v) x‖ ^ p ∂μ =
        ∫ x in Metric.ball x₀ ϱ ∩ {y | k < TauCeti.W1p.value v y},
          ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ := by
    rw [setIntegral_congr_set hset_ϱ]
    refine setIntegral_congr_ae (Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)) ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hgrad_ϱ] with x hx hmem
    rw [hx hmem.1]
  have h2 :
      ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value (TauCeti.W1p.restrictL hU v) y},
          (TauCeti.W1p.value (TauCeti.W1p.restrictL hU v) x - k) ^ p ∂μ =
        ∫ x in Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y},
          (TauCeti.W1p.value v x - k) ^ p ∂μ := by
    rw [setIntegral_congr_set hset_R]
    refine setIntegral_congr_ae (Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)) ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hval_R] with x hx hmem
    rw [hx hmem.1]
  have h3 :
      μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value (TauCeti.W1p.restrictL hU v) y}) =
        μ.real (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y}) := by
    rw [measureReal_def, measureReal_def, measure_congr hset_R]
  rw [h1, h2, h3]
  exact hv k x₀ ϱ R hϱ hϱR hR0 (hsubU.trans (SetLike.coe_subset_coe.2 hU))

/-- Restriction of a `MemDeGiorgiFreeMinus` function to an open subset `U ≤ Ω`. -/
theorem MemDeGiorgiFreeMinus.restrict {Ω U : Opens E} {p D1 D2 eps R0 : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hv : MemDeGiorgiFreeMinus μ Ω p D1 D2 eps R0 v) (hU : U ≤ Ω) :
    MemDeGiorgiFreeMinus μ U p D1 D2 eps R0 (TauCeti.W1p.restrictL hU v) := by
  rw [memDeGiorgiFreeMinus_iff_neg, ← map_neg]
  exact (memDeGiorgiFreeMinus_iff_neg.1 hv).restrict hU

/-- Restriction of a `MemDeGiorgiFree` function to an open subset `U ≤ Ω`. -/
theorem MemDeGiorgiFree.restrict {Ω U : Opens E} {p D1 D2 eps R0 : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hv : MemDeGiorgiFree μ Ω p D1 D2 eps R0 v) (hU : U ≤ Ω) :
    MemDeGiorgiFree μ U p D1 D2 eps R0 (TauCeti.W1p.restrictL hU v) :=
  ⟨hv.1.restrict hU, hv.2.restrict hU⟩

/-- On a domain of finite measure, every constant Sobolev function belongs to `MemDeGiorgiFree`. -/
theorem memDeGiorgiFree_const {Ω : Opens E} [IsFiniteMeasure (μ.restrict Ω)]
    {p D1 D2 eps R0 : ℝ} (hp : 0 < p) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (c : ℝ) :
    MemDeGiorgiFree μ Ω p D1 D2 eps R0 (TauCeti.W1p.const c) := by
  have hplus : ∀ c' : ℝ, MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 (TauCeti.W1p.const c') := fun c' =>
    memDeGiorgiFreePlus_of_gradient_ae_zero hp hD1 hD2 (eps := eps) (R0 := R0) (by
      rw [TauCeti.W1p.gradient_const]
      exact Lp.coeFn_zero E (ENNReal.ofReal p) (μ.restrict Ω))
  refine ⟨hplus c, ?_⟩
  rw [memDeGiorgiFreeMinus_iff_neg]
  have hneg : -(TauCeti.W1p.const c : TauCeti.W1p μ Ω (ENNReal.ofReal p)) =
      TauCeti.W1p.const (-c) := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [TauCeti.W1p.value_neg_ae (TauCeti.W1p.const c :
        TauCeti.W1p μ Ω (ENNReal.ofReal p)),
      Lp.coeFn_const (ENNReal.ofReal p) (μ.restrict Ω) c,
      Lp.coeFn_const (ENNReal.ofReal p) (μ.restrict Ω) (-c)] with x hx hc hnc
    rw [TauCeti.W1p.value_const] at hx ⊢
    rw [hx, Pi.neg_apply, hc, hnc]; rfl
  rw [hneg]; exact hplus (-c)

private theorem deGiorgi_radius_le {R : ℝ} (hR : 0 < R) (j : ℕ) :
    R / 2 + R / 2 ^ (j + 1) ≤ R := by
  have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le j))
  linarith [div_le_div_of_nonneg_left hR.le two_pos h2j]

private theorem rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

private theorem integrableOn_sub_rpow_superlevel {Ω : Opens E} {p : ℝ} (hp : 0 < p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (v : TauCeti.W1p μ Ω (ENNReal.ofReal p))
    {x₀ : E} {R : ℝ} (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) (k : ℝ) :
    IntegrableOn (fun x => (TauCeti.W1p.value v x - k) ^ p)
      (Metric.ball x₀ R ∩ {y | k < TauCeti.W1p.value v y}) μ := by
  have hRΩ : Metric.ball x₀ R ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans hsub
  have : IsFiniteMeasure (μ.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem : MemLp (fun x => TauCeti.W1p.value v x - k) (ENNReal.ofReal p)
      (μ.restrict (Metric.ball x₀ R)) :=
    ((Lp.memLp (TauCeti.W1p.value v)).mono_measure (Measure.restrict_mono hRΩ le_rfl)).sub
      (memLp_const k)
  have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  refine (hint.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable))] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.2.le)]

/-- One Sobolev--Hölder localization step on concentric balls `B_{r₁}(x₀) ⊂ B_{r₂}(x₀) ⊂ B_R(x₀)`.
-/
private theorem sobolev_holder_superlevel_step {Ω : Opens E} {p c : ℝ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ)) (hc : 0 ≤ c)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (v : TauCeti.W1p μ Ω (ENNReal.ofReal p))
    {x₀ : E} {r₁ r₂ R : ℝ} (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (hsub : Metric.closedBall x₀ R ⊆ (Ω : Set E)) (k : ℝ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψr : range ψ ⊆ Icc 0 1)
    (hψ1 : EqOn ψ 1 (Metric.closedBall x₀ r₁)) (hψt : tsupport ψ ⊆ Metric.closedBall x₀ r₂)
    (hψg : ∀ x, ‖∇ ψ x‖ ≤ c / (r₂ - r₁)) :
    ∫ x in Metric.ball x₀ r₁ ∩ {y | k < TauCeti.W1p.value v y},
        (TauCeti.W1p.value v x - k) ^ p ∂μ ≤
      (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) ^ p *
        (2 ^ p * ∫ x in Metric.ball x₀ r₂ ∩ {y | k < TauCeti.W1p.value v y},
            ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ +
         2 ^ p * (c / (r₂ - r₁)) ^ p *
            ∫ x in Metric.ball x₀ r₂ ∩ {y | k < TauCeti.W1p.value v y},
              (TauCeti.W1p.value v x - k) ^ p ∂μ) *
        (μ.real (Metric.ball x₀ r₂ ∩ {y | k < TauCeti.W1p.value v y})) ^
          (p / (Module.finrank ℝ E : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_pos : 0 < Module.finrank ℝ E := finrank_pos_of_lt hp1 hpn
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 hn_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn_pos
  set B : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hBΩ : B ≤ Ω := SetLike.coe_subset_coe.1 (Metric.ball_subset_closedBall.trans hsub)
  have : IsFiniteMeasure (μ.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set vB := TauCeti.W1p.restrictL hBΩ v
  have hvB_val := TauCeti.W1p.value_restrictL_ae hBΩ v
  have hvB_grad := TauCeti.W1p.gradient_restrictL_ae hBΩ v
  have hmem_trunc :
      MemLp (fun x => max (TauCeti.W1p.value vB x - k) 0) (ENNReal.ofReal p)
        (μ.restrict (B : Set E)) := by
    refine MemLp.of_le ((Lp.memLp (TauCeti.W1p.value vB)).norm.add (memLp_const |k|))
      (((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
      (Eventually.of_forall fun x => ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self (TauCeti.W1p.value vB x), neg_le_abs k])
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  set w := TauCeti.W1p.posPartAboveOfMemLp ENNReal.ofReal_ne_top k vB hmem_trunc
  set M : ℝ := max 1 (c / (r₂ - r₁))
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hψM : ∀ x ∈ B, |ψ x| ≤ M := fun x _ => by
    have hx := hψr (mem_range_self x)
    rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_left _ _)
  have hgradM : ∀ x ∈ B, ‖∇ ψ x‖ ≤ M := fun x _ => (hψg x).trans (le_max_right _ _)
  have hψcpt : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ r₂).of_isClosed_subset (isClosed_tsupport ψ) hψt
  set z := TauCeti.W1p.contDiffSMul ψ hψ hM0 hψM hgradM w
  have hz0 : z ∈ TauCeti.w1p0Submodule μ B (ENNReal.ofReal p) :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofReal_ne_top
      hψ hM0 hψM hgradM hψcpt (hψt.trans (Metric.closedBall_subset_ball hr₂R)) w
  set pstarR : ℝ := (Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)
  have hnp : 0 < (Module.finrank ℝ E : ℝ) - p := sub_pos.2 hpn
  have hpstar_pos : 0 < pstarR := by positivity
  set pstar : ℝ≥0∞ := ENNReal.ofReal pstarR
  have hexp : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_real,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [pstarR]; field_simp; ring
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient ENNReal.ofReal_ne_top hexp hz0
  rw [ENNReal.toReal_ofReal hp0.le] at hsob
  set A₁ : Set E := Metric.ball x₀ r₁ ∩ {y | k < TauCeti.W1p.value v y}
  set A₂ : Set E := Metric.ball x₀ r₂ ∩ {y | k < TauCeti.W1p.value v y}
  have hA₁_meas : MeasurableSet A₁ := Metric.isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hA₂_meas : MeasurableSet A₂ := Metric.isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hA₂B : A₂ ⊆ (B : Set E) := inter_subset_left.trans (Metric.ball_subset_ball hr₂R.le)
  have hA₁B : A₁ ⊆ (B : Set E) :=
    inter_subset_left.trans (Metric.ball_subset_ball (hr₁₂.trans hr₂R).le)
  have hnot_sphere : ∀ᵐ x ∂μ.restrict (B : Set E),
      x ∈ Metric.closedBall x₀ r₂ → x ∈ Metric.ball x₀ r₂ := by
    have hnull : μ (Metric.closedBall x₀ r₂ \ Metric.ball x₀ r₂) = 0 := by
      rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with x hx hcb
    by_contra hnb; exact hx ⟨hcb, hnb⟩
  have hz_val : ∀ᵐ x ∂μ.restrict (B : Set E),
      TauCeti.W1p.value z x = ψ x * max (TauCeti.W1p.value v x - k) 0 := by
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM0 hψM hgradM w,
      TauCeti.W1p.value_posPartAboveOfMemLp_ae ENNReal.ofReal_ne_top k vB hmem_trunc,
      hvB_val] with x h1 h2 h3
    rw [h1, smul_eq_mul, h2, h3]
  have hind_z : (TauCeti.W1p.value z : E → ℝ) =ᵐ[μ.restrict (B : Set E)]
      A₂.indicator (TauCeti.W1p.value z) := by
    filter_upwards [hz_val, hnot_sphere] with x hval hs
    by_cases hxA₂ : x ∈ A₂
    · simp [hxA₂]
    · simp only [indicator_of_notMem hxA₂, hval]
      by_cases hcb : x ∈ Metric.closedBall x₀ r₂
      · rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun hlt => hxA₂ ⟨hs hcb, hlt⟩)), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun ht => hcb (hψt ht)), zero_mul]
  have hppstar : ENNReal.ofReal p ≤ pstar :=
    ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hnp]; nlinarith)
  have hβ_eq : 1 / (ENNReal.ofReal p).toReal - 1 / pstar.toReal = 1 / (Module.finrank ℝ E : ℝ) := by
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hpstar_pos.le]
    simp only [pstarR]; field_simp; ring
  have hA₂_fin : μ A₂ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hholder_e : eLpNorm (TauCeti.W1p.value z : E → ℝ) (ENNReal.ofReal p)
      (μ.restrict (B : Set E)) ≤
      (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ≥0∞) * ‖TauCeti.W1p.gradient z‖ₑ *
        (μ A₂) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
    calc eLpNorm (TauCeti.W1p.value z : E → ℝ) (ENNReal.ofReal p) (μ.restrict (B : Set E))
        = eLpNorm (TauCeti.W1p.value z : E → ℝ) (ENNReal.ofReal p)
            ((μ.restrict (B : Set E)).restrict A₂) := by
          rw [eLpNorm_congr_ae hind_z,
            eLpNorm_indicator_eq_eLpNorm_restrict hA₂_meas.nullMeasurableSet]
      _ ≤ eLpNorm (TauCeti.W1p.value z : E → ℝ) pstar ((μ.restrict (B : Set E)).restrict A₂) *
            (((μ.restrict (B : Set E)).restrict A₂) univ) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
          rw [← hβ_eq]
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hppstar
            (Lp.aestronglyMeasurable _).restrict
      _ ≤ (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ≥0∞) * ‖TauCeti.W1p.gradient z‖ₑ *
            (μ A₂) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Measure.restrict_apply hA₂_meas, inter_eq_left.2 hA₂B]
          gcongr; exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hsob
  have hholder_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA₂_fin))
    hholder_e
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm,
    ENNReal.coe_toReal, ← measureReal_def] at hholder_real
  have hz_val_eLp :
      (eLpNorm (TauCeti.W1p.value z : E → ℝ) (ENNReal.ofReal p) (μ.restrict (B : Set E))).toReal ^
          p = ∫ x in (B : Set E), ‖TauCeti.W1p.value z x‖ ^ p ∂μ := by
    have hI : 0 ≤ ∫ x in (B : Set E), ‖TauCeti.W1p.value z x‖ ^ p ∂μ :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [(Lp.memLp (TauCeti.W1p.value z)).eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
      Real.rpow_inv_rpow hI hp0.ne']
  have hz_grad_eLp : ‖TauCeti.W1p.gradient z‖ ^ p =
      ∫ x in (B : Set E), ‖TauCeti.W1p.gradient z x‖ ^ p ∂μ := by
    have hI : 0 ≤ ∫ x in (B : Set E), ‖TauCeti.W1p.gradient z x‖ ^ p ∂μ :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Lp.norm_def, (Lp.memLp (TauCeti.W1p.gradient z)).eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
      Real.rpow_inv_rpow hI hp0.ne']
  have hlhs_le : ∫ x in A₁, (TauCeti.W1p.value v x - k) ^ p ∂μ ≤
      ∫ x in (B : Set E), ‖TauCeti.W1p.value z x‖ ^ p ∂μ := by
    have hmemz_int : Integrable (fun x => ‖TauCeti.W1p.value z x‖ ^ p)
        (μ.restrict (B : Set E)) := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp (TauCeti.W1p.value z)).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    calc ∫ x in A₁, (TauCeti.W1p.value v x - k) ^ p ∂μ
        = ∫ x in A₁, ‖TauCeti.W1p.value z x‖ ^ p ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₁B hz_val,
            ae_restrict_mem hA₁_meas] with x hzv hxA₁
          rw [hzv, hψ1 (Metric.ball_subset_closedBall hxA₁.1), Pi.one_apply, one_mul,
            max_eq_left (sub_nonneg.2 hxA₁.2.le), Real.norm_of_nonneg (sub_nonneg.2 hxA₁.2.le)]
      _ ≤ ∫ x in (B : Set E), ‖TauCeti.W1p.value z x‖ ^ p ∂μ :=
          setIntegral_mono_set hmemz_int
            (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hA₁B.eventuallySubset
  have hgrad_le : ∫ x in (B : Set E), ‖TauCeti.W1p.gradient z x‖ ^ p ∂μ ≤
      2 ^ p * ∫ x in A₂, ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ +
        2 ^ p * (c / (r₂ - r₁)) ^ p * ∫ x in A₂, (TauCeti.W1p.value v x - k) ^ p ∂μ := by
    have hmemg_int : Integrable (fun x => ‖TauCeti.W1p.gradient z x‖ ^ p)
        (μ.restrict (B : Set E)) := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp (TauCeti.W1p.gradient z)).integrable_norm_rpow
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    have hI1 : Integrable (A₂.indicator fun x => ‖TauCeti.W1p.gradient v x‖ ^ p)
        (μ.restrict (B : Set E)) := by
      rw [integrable_indicator_iff hA₂_meas]
      exact ((integrableOn_norm_rpow_gradient hp0 v hsub).mono_set
        (inter_subset_left.trans (Metric.ball_subset_ball hr₂R.le))).mono_measure
        Measure.restrict_le_self
    have hI2 : Integrable (A₂.indicator fun x => (TauCeti.W1p.value v x - k) ^ p)
        (μ.restrict (B : Set E)) := by
      rw [integrable_indicator_iff hA₂_meas]
      exact ((integrableOn_sub_rpow_superlevel hp0 v hsub k).mono_set
        (inter_subset_inter_left _ (Metric.ball_subset_ball hr₂R.le))).mono_measure
        Measure.restrict_le_self
    have hae_grad : ∀ᵐ x ∂μ.restrict (B : Set E),
        ‖TauCeti.W1p.gradient z x‖ ^ p ≤
          2 ^ p * A₂.indicator (fun y => ‖TauCeti.W1p.gradient v y‖ ^ p) x +
          2 ^ p * (c / (r₂ - r₁)) ^ p *
            A₂.indicator (fun y => (TauCeti.W1p.value v y - k) ^ p) x := by
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hψ hM0 hψM hgradM w,
        TauCeti.W1p.value_posPartAboveOfMemLp_ae ENNReal.ofReal_ne_top k vB hmem_trunc,
        TauCeti.W1p.gradient_posPartAboveOfMemLp_ae ENNReal.ofReal_ne_top k vB hmem_trunc,
        hvB_val, hvB_grad, hnot_sphere] with x hgz hvw hgw hvv hvg hs
      have hvv' : TauCeti.W1p.value vB x = TauCeti.W1p.value v x := hvv
      have hvg' : TauCeti.W1p.gradient vB x = TauCeti.W1p.gradient v x := hvg
      rw [hgz, hvw, hgw]
      by_cases hxA₂ : x ∈ A₂
      · have hψ01 := hψr (mem_range_self x)
        have hlt_vB : x ∈ {y | k < TauCeti.W1p.value vB y} := by
          change k < TauCeti.W1p.value vB x; rw [hvv']; exact hxA₂.2
        have h1 : ‖ψ x • {y | k < TauCeti.W1p.value vB y}.indicator
            (⇑(TauCeti.W1p.gradient vB)) x‖ ≤ ‖TauCeti.W1p.gradient v x‖ := by
          rw [indicator_of_mem hlt_vB, norm_smul, Real.norm_eq_abs, abs_of_nonneg hψ01.1, hvg']
          exact mul_le_of_le_one_left (norm_nonneg _) hψ01.2
        have h2 : ‖max (TauCeti.W1p.value vB x - k) 0 • ∇ ψ x‖ ≤
            (c / (r₂ - r₁)) * (TauCeti.W1p.value v x - k) := by
          rw [hvv', max_eq_left (sub_nonneg.2 hxA₂.2.le), norm_smul,
            Real.norm_of_nonneg (sub_nonneg.2 hxA₂.2.le), mul_comm]
          exact mul_le_mul_of_nonneg_right (hψg x) (sub_nonneg.2 hxA₂.2.le)
        rw [indicator_of_mem hxA₂, indicator_of_mem hxA₂]
        calc ‖ψ x • {y | k < TauCeti.W1p.value vB y}.indicator (⇑(TauCeti.W1p.gradient vB)) x +
              max (TauCeti.W1p.value vB x - k) 0 • ∇ ψ x‖ ^ p
            ≤ 2 ^ p * (‖TauCeti.W1p.gradient v x‖ ^ p +
                ((c / (r₂ - r₁)) * (TauCeti.W1p.value v x - k)) ^ p) :=
              (Real.rpow_le_rpow (norm_nonneg _)
                ((norm_add_le _ _).trans (add_le_add h1 h2)) hp0.le).trans
                (rpow_add_le_two_rpow_mul (norm_nonneg _)
                  (mul_nonneg (div_nonneg hc (sub_pos.2 hr₁₂).le) (sub_nonneg.2 hxA₂.2.le)) hp0.le)
          _ = 2 ^ p * ‖TauCeti.W1p.gradient v x‖ ^ p +
                2 ^ p * (c / (r₂ - r₁)) ^ p * (TauCeti.W1p.value v x - k) ^ p := by
              rw [Real.mul_rpow (div_nonneg hc (sub_pos.2 hr₁₂).le) (sub_nonneg.2 hxA₂.2.le)]; ring
      · have hzero :
            ψ x • {y | k < TauCeti.W1p.value vB y}.indicator (⇑(TauCeti.W1p.gradient vB)) x +
              max (TauCeti.W1p.value vB x - k) 0 • ∇ ψ x = 0 := by
          by_cases hcb : x ∈ Metric.closedBall x₀ r₂
          · have hle : TauCeti.W1p.value v x ≤ k := not_lt.1 fun hlt => hxA₂ ⟨hs hcb, hlt⟩
            have hnot_vB : x ∉ {y | k < TauCeti.W1p.value vB y} := by
              change ¬ k < TauCeti.W1p.value vB x; rw [hvv']; exact not_lt.2 hle
            rw [indicator_of_notMem hnot_vB, smul_zero, zero_add, hvv',
              max_eq_right (sub_nonpos.2 hle), zero_smul]
          · have hnot : x ∉ tsupport ψ := fun ht => hcb (hψt ht)
            rw [image_eq_zero_of_notMem_tsupport hnot,
              show ∇ ψ x = 0 by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero],
              zero_smul, smul_zero, add_zero]
        rw [hzero, norm_zero, Real.zero_rpow hp0.ne', indicator_of_notMem hxA₂,
          indicator_of_notMem hxA₂, mul_zero, mul_zero, add_zero]
    calc ∫ x in (B : Set E), ‖TauCeti.W1p.gradient z x‖ ^ p ∂μ
        ≤ ∫ x in (B : Set E),
            (2 ^ p * A₂.indicator (fun y => ‖TauCeti.W1p.gradient v y‖ ^ p) x +
             2 ^ p * (c / (r₂ - r₁)) ^ p *
               A₂.indicator (fun y => (TauCeti.W1p.value v y - k) ^ p) x) ∂μ :=
          integral_mono_ae hmemg_int ((hI1.const_mul _).add (hI2.const_mul _)) hae_grad
      _ = 2 ^ p * ∫ x in A₂, ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ +
            2 ^ p * (c / (r₂ - r₁)) ^ p * ∫ x in A₂, (TauCeti.W1p.value v x - k) ^ p ∂μ := by
          rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
            integral_const_mul, integral_indicator hA₂_meas, integral_indicator hA₂_meas,
            Measure.restrict_restrict hA₂_meas, inter_eq_left.2 hA₂B]
  calc ∫ x in A₁, (TauCeti.W1p.value v x - k) ^ p ∂μ
      ≤ (eLpNorm (TauCeti.W1p.value z : E → ℝ) (ENNReal.ofReal p)
          (μ.restrict (B : Set E))).toReal ^ p := by rw [hz_val_eLp]; exact hlhs_le
    _ ≤ ((SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) * ‖TauCeti.W1p.gradient z‖ *
          (μ.real A₂) ^ (1 / (Module.finrank ℝ E : ℝ))) ^ p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hholder_real hp0.le
    _ = (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) ^ p *
          (∫ x in (B : Set E), ‖TauCeti.W1p.gradient z x‖ ^ p ∂μ) *
          (μ.real A₂) ^ (p / (Module.finrank ℝ E : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (NNReal.coe_nonneg _) (norm_nonneg _),
          ← Real.rpow_mul measureReal_nonneg, hz_grad_eLp]
        congr 2; ring
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) ^ p *
          (2 ^ p * ∫ x in A₂, ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ +
           2 ^ p * (c / (r₂ - r₁)) ^ p * ∫ x in A₂, (TauCeti.W1p.value v x - k) ^ p ∂μ) *
          (μ.real A₂) ^ (p / (Module.finrank ℝ E : ℝ)) := by gcongr

/-- Fast geometric convergence for a sequence whose superlinear recurrence holds whenever
`Y j ≤ 1`, delegating to `TauCeti.le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_rpow`. -/
private theorem tendsto_zero_of_deGiorgi_conditional_recurrence {Y : ℕ → ℝ} {C b α : ℝ}
    (hY : ∀ j, 0 ≤ Y j) (hC : 1 ≤ C) (hb : 1 < b) (hα : 0 < α)
    (h0 : Y 0 ≤ C ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹))
    (hstep : ∀ j, Y j ≤ 1 → Y (j + 1) ≤ C * b ^ j * Y j ^ (1 + α)) :
    Tendsto Y atTop (𝓝 0) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hbpos : 0 < b := zero_lt_one.trans hb
  have hq_lt1 : b ^ (-α⁻¹) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by simpa)
  have hY0_le1 : Y 0 ≤ 1 := by
    refine h0.trans ?_
    have h1 : C ^ (-α⁻¹) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hC (neg_nonpos.2 (inv_nonneg.2 hα.le))
    have h2 : b ^ (-(α ^ 2)⁻¹) ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.2 (inv_pos.2 (sq_pos_of_pos hα)))).le
    nlinarith [Real.rpow_nonneg hCpos.le (-α⁻¹)]
  have hbound : ∀ N, ∀ j ≤ N, Y j ≤ (b ^ (-α⁻¹)) ^ j * Y 0 := by
    intro N
    induction N with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp
    | succ N ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.1 hlt)
      · let W : ℕ → ℝ := fun m => if m ≤ N + 1 then Y m else 0
        have hWnn : ∀ m, 0 ≤ W m := fun m => by dsimp only [W]; split_ifs; exacts [hY m, le_rfl]
        have hWrec : ∀ m, W (m + 1) ≤ C * b ^ m * W m ^ (1 + α) := by
          intro m; dsimp only [W]
          split_ifs with h1 h2
          · refine hstep m ((ih m (Nat.succ_le_succ_iff.1 h1)).trans ?_)
            have hp : (b ^ (-α⁻¹)) ^ m ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hbpos.le _) hq_lt1.le
            nlinarith [hY 0]
          · omega
          · exact mul_nonneg (mul_nonneg hCpos.le (pow_nonneg hbpos.le _))
              (Real.rpow_nonneg (hY m) _)
          · exact mul_nonneg (mul_nonneg hCpos.le (pow_nonneg hbpos.le _))
              (Real.rpow_nonneg le_rfl _)
        simpa [W] using TauCeti.le_rpow_neg_inv_pow_mul_of_le_mul_pow_mul_rpow
          hWnn hbpos.le hα (by simpa [W] using h0) hWrec (N + 1)
  exact squeeze_zero hY (fun j => hbound j j le_rfl)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hbpos.le _)
      hq_lt1).mul_const (Y 0))

/-- Shared dimensionless De Giorgi iteration engine powering both Theorem 7.2/7.4 (local
boundedness) and Lemma 7.2 (density-to-supremum). -/
private theorem exists_deGiorgi_iteration_threshold {p D1 KQ eps : ℝ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ)) (hD1 : 0 < D1) (hKQ : 0 ≤ KQ)
    (heps : 0 < eps) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Ω : Opens E} {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
        {x₀ : E} {R k₀ d : ℝ}, 0 < R → 0 < d →
        Metric.closedBall x₀ R ⊆ (Ω : Set E) →
        (∀ j : ℕ,
          let rj : ℝ := R / 2 + R / 2 ^ (j + 1)
          let rj1 : ℝ := R / 2 + R / 2 ^ (j + 2)
          let rBar : ℝ := (rj + rj1) / 2
          let kj1 : ℝ := k₀ + d * (1 - (2 : ℝ)⁻¹ ^ (j + 1))
          ∫ x in Metric.ball x₀ rBar ∩ {y | kj1 < TauCeti.W1p.value v y},
              ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ ≤
            D1 / (rj - rBar) ^ p *
              ∫ x in Metric.ball x₀ rj ∩ {y | kj1 < TauCeti.W1p.value v y},
                (TauCeti.W1p.value v x - kj1) ^ p ∂μ +
            KQ * d ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps) *
              (μ.real (Metric.ball x₀ rj ∩ {y | kj1 < TauCeti.W1p.value v y})) ^
                (1 - p / (Module.finrank ℝ E : ℝ) + eps)) →
        ∫ x in Metric.ball x₀ R ∩ {y | k₀ < TauCeti.W1p.value v y},
            (TauCeti.W1p.value v x - k₀) ^ p ∂μ ≤
          η * d ^ p * μ.real (Metric.ball x₀ R) →
        ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)),
          TauCeti.W1p.value v x ≤ k₀ + d := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (finrank_pos_of_lt hp1 hpn)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set S : ℝ := (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ)
  have hS : 0 ≤ S := NNReal.coe_nonneg _
  obtain ⟨c, hc, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  set ω : ℝ := μ.real (Metric.ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set α : ℝ := min (p / n) eps
  have hα : 0 < α := lt_min (div_pos hp0 hn_real) heps
  set β : ℝ := max (p / n) eps
  have hβ : 0 < β := lt_max_of_lt_left (div_pos hp0 hn_real)
  set b : ℝ := (2 : ℝ) ^ (p * (1 + β))
  have hb : 1 < b := Real.one_lt_rpow one_lt_two (by positivity)
  set C1 : ℝ := S ^ p * 2 ^ p * (D1 + c ^ p) * 2 ^ (3 * p) * ω ^ (p / n) * 2 ^ (p * (p / n))
  set C2 : ℝ := S ^ p * 2 ^ p * KQ * ω ^ eps * 2 ^ (p * (1 + eps))
  set Crec : ℝ := max 1 (C1 + C2)
  have hCrec1 : 1 ≤ Crec := le_max_left _ _
  set η : ℝ := Crec ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹)
  refine ⟨η, mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCrec1) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _),
    fun {Ω v x₀ R k₀ d} hR hd hsub hcacc hinit => ?_⟩
  let r : ℕ → ℝ := fun j => R / 2 + R / 2 ^ (j + 1)
  let rBar : ℕ → ℝ := fun j => (r j + r (j + 1)) / 2
  let k : ℕ → ℝ := fun j => k₀ + d * (1 - (2 : ℝ)⁻¹ ^ j)
  let A : ℝ → ℝ → Set E := fun lv rad => Metric.ball x₀ rad ∩ {y | lv < TauCeti.W1p.value v y}
  let VR : ℝ := μ.real (Metric.ball x₀ R)
  have hVR_eq : VR = ω * R ^ n := by
    rw [show VR = (μ (Metric.ball x₀ R)).toReal from rfl,
      Measure.addHaar_ball_of_pos (μ := μ) x₀ hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), mul_comm, Real.rpow_natCast]
    rfl
  have hVR_pos : 0 < VR := by rw [hVR_eq]; positivity
  let U : ℕ → ℝ := fun j => ∫ x in A (k j) (r j), (TauCeti.W1p.value v x - k j) ^ p ∂μ
  let Y : ℕ → ℝ := fun j => U j / (d ^ p * VR)
  have hA_meas : ∀ lv rad, MeasurableSet (A lv rad) := fun lv rad =>
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hU_nn : ∀ j, 0 ≤ U j := fun j =>
    setIntegral_nonneg (hA_meas _ _) fun _ hx => Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p
  have hY_nn : ∀ j, 0 ≤ Y j := fun j => div_nonneg (hU_nn j) (by positivity)
  have hY0 : Y 0 ≤ η := by
    rw [show Y 0 = U 0 / (d ^ p * VR) from rfl, div_le_iff₀ (by positivity)]
    have hr0 : r 0 = R := by simp [r]
    have hk0 : k 0 = k₀ := by simp [k]
    simpa only [U, A, hr0, hk0, VR, mul_assoc] using hinit
  have hstep : ∀ j, Y j ≤ 1 → Y (j + 1) ≤ Crec * b ^ j * Y j ^ (1 + α) := by
    intro j hYj1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hgap1 : r j - rBar j = R / (2 : ℝ) ^ (j + 3) := by simp only [rBar, r]; ring
    have hgap2 : rBar j - r (j + 1) = R / (2 : ℝ) ^ (j + 3) := by simp only [rBar, r]; ring
    have hrj1_pos : 0 < r (j + 1) := by dsimp only [r]; positivity
    have hrj1_lt : r (j + 1) < rBar j := by
      linarith [hgap2, div_pos hR (by positivity : (0 : ℝ) < 2 ^ (j + 3))]
    have hrBar_lt_rj : rBar j < r j := by
      linarith [hgap1, div_pos hR (by positivity : (0 : ℝ) < 2 ^ (j + 3))]
    have hrj_le_R : r j ≤ R := deGiorgi_radius_le hR j
    have hk_gap : k (j + 1) - k j = d / (2 : ℝ) ^ (j + 1) := by
      simp only [k, pow_succ, inv_pow]; ring
    have hk_lt : k j < k (j + 1) := by linarith [hk_gap, div_pos hd hpow_pos]
    have hA_sub_ball : A (k (j + 1)) (rBar j) ⊆ A (k (j + 1)) (r j) :=
      inter_subset_inter_left _ (Metric.ball_subset_ball hrBar_lt_rj.le)
    have hA_sub_prev : A (k (j + 1)) (r j) ⊆ A (k j) (r j) :=
      inter_subset_inter_right _ fun _ hy => hk_lt.trans hy
    have hA_fin : μ (A (k (j + 1)) (r j)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    have hint_j : IntegrableOn (fun x => (TauCeti.W1p.value v x - k j) ^ p) (A (k j) (r j)) μ :=
      (integrableOn_sub_rpow_superlevel hp0 v hsub (k j)).mono_set
        (inter_subset_inter_left _ (Metric.ball_subset_ball hrj_le_R))
    have hint_j1 : IntegrableOn (fun x => (TauCeti.W1p.value v x - k (j + 1)) ^ p)
        (A (k (j + 1)) (r j)) μ :=
      (integrableOn_sub_rpow_superlevel hp0 v hsub (k (j + 1))).mono_set
        (inter_subset_inter_left _ (Metric.ball_subset_ball hrj_le_R))
    have hInt_le_U :
        ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ ≤ U j := by
      calc ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ
          ≤ ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k j) ^ p ∂μ :=
            setIntegral_mono_on hint_j1 (hint_j.mono_set hA_sub_prev) (hA_meas _ _) fun _ hx =>
              Real.rpow_le_rpow (sub_nonneg.2 hx.2.le) (by linarith) hp0.le
        _ ≤ U j := setIntegral_mono_set hint_j
            ((ae_restrict_mem (hA_meas _ _)).mono fun _ hx =>
              Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p) hA_sub_prev.eventuallySubset
    set mj : ℝ := μ.real (A (k (j + 1)) (r j))
    have hmj_nn : 0 ≤ mj := measureReal_nonneg
    have hcheb : mj / VR ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) * Y j := by
      have hconst_le : (d / (2 : ℝ) ^ (j + 1)) ^ p * mj ≤ U j := by
        calc (d / (2 : ℝ) ^ (j + 1)) ^ p * mj
            = ∫ _ in A (k (j + 1)) (r j), (d / (2 : ℝ) ^ (j + 1)) ^ p ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k j) ^ p ∂μ :=
              setIntegral_mono_on (integrableOn_const hA_fin) (hint_j.mono_set hA_sub_prev)
                (hA_meas _ _) fun _ hx => by
                  have hxlt : k (j + 1) < TauCeti.W1p.value v _ := hx.2
                  exact Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
          _ ≤ U j := setIntegral_mono_set hint_j
              ((ae_restrict_mem (hA_meas _ _)).mono fun _ hx =>
                Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p) hA_sub_prev.eventuallySubset
      have hpow_eq : (d / (2 : ℝ) ^ (j + 1)) ^ p = d ^ p / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) := by
        rw [Real.div_rpow hd.le hpow_pos.le, ← Real.rpow_natCast (2 : ℝ) (j + 1),
          ← Real.rpow_mul zero_le_two]
      rw [hpow_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hconst_le
      rw [div_le_iff₀ hVR_pos]
      calc mj ≤ U j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) / d ^ p := by
            rw [le_div_iff₀ (by positivity)]; linarith
        _ = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) * Y j * VR := by dsimp only [Y]; field_simp
    obtain ⟨ψ, hψ, hψr, hψ1, hψt, hψg, -⟩ := hcut x₀ hrj1_pos.le hrj1_lt
    have hstep_sob := sobolev_holder_superlevel_step hp1 hpn hc v hrj1_lt
      (hrBar_lt_rj.trans_le hrj_le_R) hsub (k (j + 1)) hψ hψr hψ1 hψt hψg
    have hm_mono : μ.real (A (k (j + 1)) (rBar j)) ≤ mj := measureReal_mono hA_sub_ball hA_fin
    have hInt_mono :
        ∫ x in A (k (j + 1)) (rBar j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ ≤
          ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ :=
      setIntegral_mono_set hint_j1
        ((ae_restrict_mem (hA_meas _ _)).mono fun _ hx =>
          Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p) hA_sub_ball.eventuallySubset
    have hcacc_j := hcacc j; dsimp only at hcacc_j
    have hgap_pow : (R / (2 : ℝ) ^ (j + 3)) ^ p = R ^ p / (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) := by
      rw [Real.div_rpow hR.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 3),
        ← Real.rpow_mul zero_le_two]
    have henergy :
        2 ^ p * ∫ x in A (k (j + 1)) (rBar j), ‖TauCeti.W1p.gradient v x‖ ^ p ∂μ +
          2 ^ p * (c / (rBar j - r (j + 1))) ^ p *
            ∫ x in A (k (j + 1)) (rBar j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ ≤
        2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) * (d ^ p * VR * Y j) +
          2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps) := by
      have hcdiv : (c / (rBar j - r (j + 1))) ^ p = c ^ p / (R / (2 : ℝ) ^ (j + 3)) ^ p := by
        rw [hgap2, Real.div_rpow hc (by positivity)]
      have hUj_eq : U j = d ^ p * VR * Y j := by dsimp only [Y]; field_simp
      calc _ ≤ 2 ^ p * (D1 / (r j - rBar j) ^ p *
                ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ +
              KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) +
            2 ^ p * (c / (rBar j - r (j + 1))) ^ p *
              ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ := by gcongr
        _ = 2 ^ p * (D1 + c ^ p) / (R / (2 : ℝ) ^ (j + 3)) ^ p *
              ∫ x in A (k (j + 1)) (r j), (TauCeti.W1p.value v x - k (j + 1)) ^ p ∂μ +
            2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps) := by
            rw [hgap1, hcdiv]; ring
        _ ≤ 2 ^ p * (D1 + c ^ p) / (R / (2 : ℝ) ^ (j + 3)) ^ p * U j +
            2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps) := by gcongr
        _ = _ := by rw [hgap_pow, hUj_eq, Real.rpow_neg hR.le]; field_simp
    have hR_cancel_1 : R ^ (-p) * VR ^ (p / n) = ω ^ (p / n) := by
      rw [hVR_eq, Real.mul_rpow hω.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        mul_div_cancel₀ p hn_real.ne', mul_comm (ω ^ (p / n)), ← mul_assoc, ← Real.rpow_add hR,
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hR_cancel_2 : R ^ (-n * eps) * VR ^ eps = ω ^ eps := by
      rw [hVR_eq, Real.mul_rpow hω.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        mul_comm (ω ^ eps), ← mul_assoc, ← Real.rpow_add hR,
        show -n * eps + n * eps = 0 by ring, Real.rpow_zero, one_mul]
    have hmj_split : mj = VR * (mj / VR) := (mul_div_cancel₀ mj hVR_pos.ne').symm
    have hbj : b ^ j = (2 : ℝ) ^ ((j : ℝ) * (p * (1 + β))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    have hterm1 :
        S ^ p * (2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) *
            (d ^ p * VR * Y j)) * mj ^ (p / n) / (d ^ p * VR) ≤ C1 * b ^ j * Y j ^ (1 + α) := by
      have h1 :
          S ^ p * (2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) *
              (d ^ p * VR * Y j)) * mj ^ (p / n) / (d ^ p * VR) =
            S ^ p * 2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) *
              ω ^ (p / n) * Y j * (mj / VR) ^ (p / n) := by
        conv_lhs => rw [hmj_split, Real.mul_rpow hVR_pos.le (div_nonneg hmj_nn hVR_pos.le)]
        rw [← hR_cancel_1]
        have : d ^ p ≠ 0 := (Real.rpow_pos_of_pos hd p).ne'
        have : VR ≠ 0 := hVR_pos.ne'
        field_simp
      rw [h1]
      have hcheb_pow : (mj / VR) ^ (p / n) ≤
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (p / n)) * Y j ^ (p / n) := by
        calc (mj / VR) ^ (p / n)
            ≤ ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) * Y j) ^ (p / n) :=
              Real.rpow_le_rpow (div_nonneg hmj_nn hVR_pos.le) hcheb (by positivity)
          _ = _ := by rw [Real.mul_rpow (by positivity) (hY_nn j), ← Real.rpow_mul zero_le_two]
      have hY_exp : Y j * Y j ^ (p / n) ≤ Y j ^ (1 + α) := by
        rw [← Real.rpow_one_add' (hY_nn j) (by positivity)]
        rcases eq_or_lt_of_le (hY_nn j) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hYj1 (by linarith [min_le_left (p / n) eps])
      have h2_pow :
          (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (p / n)) ≤
            2 ^ (3 * p) * 2 ^ (p * (p / n)) * b ^ j := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hbj, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hle : (j : ℝ) * p * (1 + p / n) ≤ (j : ℝ) * p * (1 + β) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _))
            (mul_nonneg (Nat.cast_nonneg j) hp0.le)
        push_cast; linarith
      have hYj := hY_nn j
      calc _ ≤ S ^ p * 2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) *
              ω ^ (p / n) * Y j *
              ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (p / n)) * Y j ^ (p / n)) := by gcongr
        _ = S ^ p * 2 ^ p * (D1 + c ^ p) * ω ^ (p / n) *
              ((2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) *
                (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (p / n))) * (Y j * Y j ^ (p / n)) := by ring
        _ ≤ S ^ p * 2 ^ p * (D1 + c ^ p) * ω ^ (p / n) *
              (2 ^ (3 * p) * 2 ^ (p * (p / n)) * b ^ j) * Y j ^ (1 + α) := by gcongr
        _ = C1 * b ^ j * Y j ^ (1 + α) := by dsimp only [C1]; ring
    have hterm2 :
        S ^ p * (2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
            mj ^ (p / n) / (d ^ p * VR) ≤ C2 * b ^ j * Y j ^ (1 + α) := by
      have hmj_combine : mj ^ (1 - p / n + eps) * mj ^ (p / n) = mj ^ (1 + eps) := by
        rcases eq_or_lt_of_le hmj_nn with h0 | hpos
        · have he1 : 0 < 1 - p / n + eps := by linarith [(div_lt_one hn_real).2 hpn]
          rw [← h0, Real.zero_rpow he1.ne', zero_mul, Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add hpos]; congr 1; ring
      have h2 :
          S ^ p * (2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
              mj ^ (p / n) / (d ^ p * VR) =
            S ^ p * 2 ^ p * KQ * ω ^ eps * (mj / VR) ^ (1 + eps) := by
        have hmul : mj ^ (1 - p / n + eps) * mj ^ (p / n) =
            VR * VR ^ eps * (mj / VR) ^ (1 + eps) := by
          conv_lhs => rw [hmj_combine, hmj_split,
            Real.mul_rpow hVR_pos.le (div_nonneg hmj_nn hVR_pos.le),
            Real.rpow_one_add' hVR_pos.le (by positivity)]
        have hrew : S ^ p * (2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
            mj ^ (p / n) = S ^ p * 2 ^ p * KQ * d ^ p * R ^ (-n * eps) *
            (mj ^ (1 - p / n + eps) * mj ^ (p / n)) := by ring
        have : d ^ p ≠ 0 := (Real.rpow_pos_of_pos hd p).ne'
        have : VR ≠ 0 := hVR_pos.ne'
        rw [hrew, hmul]
        calc _ = S ^ p * 2 ^ p * KQ * d ^ p * (R ^ (-n * eps) * VR ^ eps) * VR *
                (mj / VR) ^ (1 + eps) / (d ^ p * VR) := by ring
          _ = _ := by rw [hR_cancel_2]; field_simp
      rw [h2]
      have hcheb_pow : (mj / VR) ^ (1 + eps) ≤
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (1 + eps)) * Y j ^ (1 + eps) := by
        calc (mj / VR) ^ (1 + eps)
            ≤ ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p) * Y j) ^ (1 + eps) :=
              Real.rpow_le_rpow (div_nonneg hmj_nn hVR_pos.le) hcheb (by positivity)
          _ = _ := by rw [Real.mul_rpow (by positivity) (hY_nn j), ← Real.rpow_mul zero_le_two]
      have hY_exp : Y j ^ (1 + eps) ≤ Y j ^ (1 + α) := by
        rcases eq_or_lt_of_le (hY_nn j) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hYj1 (by linarith [min_le_right (p / n) eps])
      have h2_pow : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (1 + eps)) ≤
          2 ^ (p * (1 + eps)) * b ^ j := by
        rw [hbj, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hle : (j : ℝ) * p * (1 + eps) ≤ (j : ℝ) * p * (1 + β) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_right _ _))
            (mul_nonneg (Nat.cast_nonneg j) hp0.le)
        push_cast; linarith
      have hYj := hY_nn j
      calc _ ≤ S ^ p * 2 ^ p * KQ * ω ^ eps *
              ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * p * (1 + eps)) * Y j ^ (1 + eps)) := by gcongr
        _ ≤ S ^ p * 2 ^ p * KQ * ω ^ eps * ((2 ^ (p * (1 + eps)) * b ^ j) * Y j ^ (1 + α)) := by
            gcongr
        _ = C2 * b ^ j * Y j ^ (1 + α) := by dsimp only [C2]; ring
    have hYj := hY_nn j
    have hU_next : U (j + 1) ≤
        S ^ p * (2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) *
            (d ^ p * VR * Y j) + 2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
          mj ^ (p / n) := hstep_sob.trans (by gcongr)
    calc Y (j + 1)
        ≤ (S ^ p * (2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) *
              (d ^ p * VR * Y j) + 2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
            mj ^ (p / n)) / (d ^ p * VR) := by dsimp only [Y]; gcongr
      _ = S ^ p * (2 ^ p * (D1 + c ^ p) * (2 : ℝ) ^ (((j + 3 : ℕ) : ℝ) * p) * R ^ (-p) *
              (d ^ p * VR * Y j)) * mj ^ (p / n) / (d ^ p * VR) +
          S ^ p * (2 ^ p * KQ * d ^ p * R ^ (-n * eps) * mj ^ (1 - p / n + eps)) *
              mj ^ (p / n) / (d ^ p * VR) := by ring
      _ ≤ (C1 + C2) * b ^ j * Y j ^ (1 + α) := by linarith [hterm1, hterm2]
      _ ≤ Crec * b ^ j * Y j ^ (1 + α) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (zero_lt_one.trans hb).le _)) (Real.rpow_nonneg hYj _)
  have hU_tendsto : Tendsto U atTop (𝓝 0) := by
    have hY_tendsto := tendsto_zero_of_deGiorgi_conditional_recurrence hY_nn hCrec1 hb hα hY0 hstep
    simpa only [zero_mul] using (hY_tendsto.mul_const (d ^ p * VR)).congr fun j =>
      div_mul_cancel₀ _ (by positivity)
  set S_lim : Set E := A (k₀ + d) (R / 2)
  have hS_meas : MeasurableSet S_lim := hA_meas _ _
  have hS_int : IntegrableOn (fun x => (TauCeti.W1p.value v x - (k₀ + d)) ^ p) S_lim μ :=
    (integrableOn_sub_rpow_superlevel hp0 v hsub (k₀ + d)).mono_set
      (inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith)))
  have hS_le_U : ∀ j, ∫ x in S_lim, (TauCeti.W1p.value v x - (k₀ + d)) ^ p ∂μ ≤ U j := by
    intro j
    have hr_ge : R / 2 ≤ r j := by
      dsimp only [r]; linarith [div_pos hR (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
    have hk_le : k j ≤ k₀ + d := by
      dsimp only [k]; nlinarith [pow_nonneg (inv_nonneg.2 (zero_le_two : (0 : ℝ) ≤ 2)) j]
    have hsub_j : S_lim ⊆ A (k j) (r j) :=
      inter_subset_inter (Metric.ball_subset_ball hr_ge) fun _ hy => lt_of_le_of_lt hk_le hy
    have hint_j : IntegrableOn (fun x => (TauCeti.W1p.value v x - k j) ^ p) (A (k j) (r j)) μ :=
      (integrableOn_sub_rpow_superlevel hp0 v hsub (k j)).mono_set
        (inter_subset_inter_left _ (Metric.ball_subset_ball (deGiorgi_radius_le hR j)))
    calc ∫ x in S_lim, (TauCeti.W1p.value v x - (k₀ + d)) ^ p ∂μ
        ≤ ∫ x in S_lim, (TauCeti.W1p.value v x - k j) ^ p ∂μ :=
          setIntegral_mono_on hS_int (hint_j.mono_set hsub_j) hS_meas fun _ hx =>
            Real.rpow_le_rpow (sub_nonneg.2 hx.2.le) (by linarith) hp0.le
      _ ≤ U j := setIntegral_mono_set hint_j
          ((ae_restrict_mem (hA_meas _ _)).mono fun _ hx =>
            Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p) hsub_j.eventuallySubset
  have hS_int_zero : ∫ x in S_lim, (TauCeti.W1p.value v x - (k₀ + d)) ^ p ∂μ = 0 :=
    le_antisymm (ge_of_tendsto hU_tendsto (Eventually.of_forall hS_le_U))
      (setIntegral_nonneg hS_meas fun _ hx => Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p)
  have hae_zero : (fun x => (TauCeti.W1p.value v x - (k₀ + d)) ^ p) =ᵐ[μ.restrict S_lim] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hS_meas).mono fun _ hx => Real.rpow_nonneg (sub_nonneg.2 hx.2.le) p)
      hS_int).1 hS_int_zero
  have hS_null : μ S_lim = 0 := by
    have hfalse : ∀ᵐ x ∂μ.restrict S_lim, False := by
      filter_upwards [hae_zero, ae_restrict_mem hS_meas] with x hx hmem
      exact (Real.rpow_pos_of_pos (sub_pos.2 hmem.2) p).ne' hx
    simpa [Measure.restrict_eq_zero] using hfalse
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS_null] with x hx hxball
  by_contra hnot; exact hx ⟨hxball, not_le.1 hnot⟩

/-! ### Main Theorem A: Local boundedness for De Giorgi classes (Giusti Theorems 7.2 & 7.4) -/

private theorem memDeGiorgiPlus_rescale_chi {Ω : Opens E}
    {p lam lamStar chi eps R0 : ℝ} (hlamStar : 0 < lamStar) (hchi : 0 < chi)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)}
    (hv : MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 0 v) :
    MemDeGiorgiPlus μ Ω p lam (lamStar * max 1 ((chi / lamStar) ^ p)) lamStar eps R0 0 v := by
  intro k _ hk x₀ ϱ R hϱ hϱR hR0 hsub
  refine (hv k hk hk x₀ ϱ R hϱ hϱR hR0 hsub).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _)
  set m : ℝ := max 1 ((chi / lamStar) ^ p)
  have hchi_eq : chi ^ p = (chi / lamStar) ^ p * lamStar ^ p := by
    rw [Real.div_rpow hchi.le hlamStar.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlamStar p).ne']
  have hR_pos : 0 < R := hϱ.trans hϱR
  have hinner : chi ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps) ≤
      m * (lamStar ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) := by
    rw [mul_add, hchi_eq]
    have h1 : (chi / lamStar) ^ p * lamStar ^ p ≤ m * lamStar ^ p :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlamStar.le p)
    have h2 : k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps) ≤
        m * (k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    linarith
  calc lamStar * (chi ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps))
      ≤ lamStar * (m * (lamStar ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps))) :=
        mul_le_mul_of_nonneg_left hinner hlamStar.le
    _ = lamStar * m * (lamStar ^ p + k ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps)) := by ring

/-- **Local boundedness for De Giorgi classes (Giusti Theorems 7.2 & 7.4).**
In the subcritical regime $1 < p < \dim E$, there is a constant $C > 1$ depending only on
$(E, \mu, p, \lambda, \lambda^*, \chi, \varepsilon)$ such that every function $v \in
\mathrm{DG}(\Omega; p, \lambda, \lambda^*, \chi, \varepsilon, R_0)$ satisfies the quantitative
interior $L^\infty$ bound on $B_{\tau \varrho}(x_0)$ for every concentric ball
$\overline{B_\varrho(x_0)} \subseteq \Omega$ with $0 < \varrho < R_0$ and $\tau \in (0, 1)$. -/
theorem exists_ae_abs_le_max_of_memDeGiorgiAll
    {p lam lamStar chi eps : ℝ}
    (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hlam : 0 < lam) (hlamStar : 0 < lamStar) (hchi : 0 < chi)
    (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 1 < C ∧ ∀ {Ω : Opens E} {R0 : ℝ} {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
      MemDeGiorgiAll μ Ω p lam lamStar chi eps R0 v →
      ∀ {x₀ : E} {ϱ τ : ℝ}, 0 < ϱ → ϱ < R0 → 0 < τ → τ < 1 →
        Metric.closedBall x₀ ϱ ⊆ (Ω : Set E) →
        ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (τ * ϱ)),
          |TauCeti.W1p.value v x| ≤
            max (lamStar * ϱ ^ ((Module.finrank ℝ E : ℝ) * eps / p))
              (C / (1 - τ) ^ ((Module.finrank ℝ E : ℝ) / p) *
                ((μ.real (Metric.ball x₀ ϱ))⁻¹ *
                  ∫ y in Metric.ball x₀ ϱ, |TauCeti.W1p.value v y| ^ p ∂μ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_real : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (finrank_pos_of_lt hp1 hpn)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set lamStar' : ℝ := lamStar * max 1 ((chi / lamStar) ^ p)
  have hlamStar' : 0 < lamStar' := mul_pos hlamStar (zero_lt_one.trans_le (le_max_left _ _))
  set KQ : ℝ := lamStar' * (1 + (2 : ℝ) ^ (n * eps))
  obtain ⟨η, hη, hiter⟩ := exists_deGiorgi_iteration_threshold (μ := μ)
    hp1 hpn hlam (by positivity : 0 ≤ KQ) heps
  set C : ℝ := max 2 (η ^ (-1 / p))
  have hhalf : ∀ {Ω : Opens E} {R0 : ℝ} {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
      MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 0 v →
      ∀ {y : E} {r : ℝ}, 0 < r → r < R0 → Metric.closedBall y r ⊆ (Ω : Set E) →
        ∀ᵐ x ∂μ.restrict (Metric.ball y (r / 2)),
          TauCeti.W1p.value v x ≤
            max (lamStar * r ^ (n * eps / p))
              (η ^ (-1 / p) * ((μ.real (Metric.ball y r))⁻¹ *
                ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p)) := by
    intro Ω R0 v hv y r hr hrR0 hsub
    have hv' := memDeGiorgiPlus_rescale_chi hlamStar hchi hv
    set d : ℝ := max (lamStar * r ^ (n * eps / p))
      (η ^ (-1 / p) * ((μ.real (Metric.ball y r))⁻¹ *
        ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p))
    have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hd1 : lamStar * r ^ (n * eps / p) ≤ d := le_max_left _ _
    have hd2 : η ^ (-1 / p) * ((μ.real (Metric.ball y r))⁻¹ *
        ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p) ≤ d := le_max_right _ _
    have hlam_d : lamStar ^ p ≤ d ^ p * r ^ (-n * eps) := by
      have hpow := Real.rpow_le_rpow (by positivity) hd1 hp0.le
      rw [Real.mul_rpow hlamStar.le (by positivity), ← Real.rpow_mul hr.le,
        div_mul_cancel₀ _ hp0.ne'] at hpow
      calc lamStar ^ p = lamStar ^ p * r ^ (n * eps) * r ^ (-n * eps) := by
            rw [mul_assoc, ← Real.rpow_add hr, show n * eps + -n * eps = 0 by ring,
              Real.rpow_zero, mul_one]
        _ ≤ d ^ p * r ^ (-n * eps) := by gcongr
    have hiter_res := hiter (v := v) (x₀ := y) (R := r) (k₀ := 0) (d := d) hr hd_pos hsub
      (fun j => by
        dsimp only
        set rj : ℝ := r / 2 + r / 2 ^ (j + 1)
        set rBar : ℝ := (rj + (r / 2 + r / 2 ^ (j + 2))) / 2
        set kj1 : ℝ := 0 + d * (1 - (2 : ℝ)⁻¹ ^ (j + 1))
        have hrj_le : rj ≤ r := deGiorgi_radius_le hr j
        have hrj_ge : r / 2 ≤ rj := by
          dsimp only [rj]; linarith [div_pos hr (by positivity : (0 : ℝ) < 2 ^ (j + 1))]
        have hrBar_lt : rBar < rj := by
          have : rj - rBar = r / (2 : ℝ) ^ (j + 3) := by dsimp only [rBar, rj]; ring
          linarith [div_pos hr (by positivity : (0 : ℝ) < 2 ^ (j + 3))]
        have hkj1_nn : 0 ≤ kj1 := by
          dsimp only [kj1]
          nlinarith [pow_le_one₀ (inv_nonneg.2 (zero_le_two : (0 : ℝ) ≤ 2))
            (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := j + 1)]
        have hkj1_le : kj1 ≤ d := by
          dsimp only [kj1]
          nlinarith [pow_nonneg (inv_nonneg.2 (zero_le_two : (0 : ℝ) ≤ 2)) (j + 1)]
        refine (hv' kj1 hkj1_nn hkj1_nn y rBar rj (by dsimp only [rBar, rj]; positivity) hrBar_lt
          (hrj_le.trans_lt hrR0) ((Metric.closedBall_subset_closedBall hrj_le).trans hsub)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg measureReal_nonneg _)))
        have hrj_neg : rj ^ (-n * eps) ≤ (2 : ℝ) ^ (n * eps) * r ^ (-n * eps) := by
          calc rj ^ (-n * eps)
              ≤ (r / 2) ^ (-n * eps) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hrj_ge (by nlinarith)
            _ = (2 : ℝ) ^ (n * eps) * r ^ (-n * eps) := by
                rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv,
                  ← Real.rpow_neg zero_le_two, neg_mul, neg_neg, mul_comm]
        have hkj_pow : kj1 ^ p ≤ d ^ p := Real.rpow_le_rpow hkj1_nn hkj1_le hp0.le
        calc lamStar' * (lamStar ^ p + kj1 ^ p * rj ^ (-n * eps))
            ≤ lamStar' * (d ^ p * r ^ (-n * eps) +
                d ^ p * ((2 : ℝ) ^ (n * eps) * r ^ (-n * eps))) := by gcongr
          _ = KQ * d ^ p * r ^ (-n * eps) := by dsimp only [KQ]; ring)
      (by
        have hVr_pos : 0 < μ.real (Metric.ball y r) :=
          ENNReal.toReal_pos (Metric.measure_ball_pos μ y hr).ne' measure_ball_lt_top.ne
        have hI_nn : 0 ≤ ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ :=
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _
        have hpow := Real.rpow_le_rpow (by positivity) hd2 hp0.le
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le,
          ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne',
          Real.rpow_neg_one, Real.rpow_one, inv_mul_eq_div, div_le_iff₀ hη,
          inv_mul_eq_div, div_le_iff₀ hVr_pos] at hpow
        calc ∫ z in Metric.ball y r ∩ {z | (0 : ℝ) < TauCeti.W1p.value v z},
                (TauCeti.W1p.value v z - 0) ^ p ∂μ
            = ∫ z in Metric.ball y r ∩ {z | (0 : ℝ) < TauCeti.W1p.value v z},
                |TauCeti.W1p.value v z| ^ p ∂μ :=
              setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.inter
                (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable))
                fun _ hz => by rw [sub_zero, abs_of_pos hz.2]
          _ ≤ ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ :=
              setIntegral_mono_set (integrableOn_abs_rpow_value hp0 v hsub)
                (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
                inter_subset_left.eventuallySubset
          _ ≤ η * d ^ p * μ.real (Metric.ball y r) := by linarith)
    simpa only [zero_add] using hiter_res
  have hone_sided : ∀ {Ω : Opens E} {R0 : ℝ} {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
      MemDeGiorgiPlus μ Ω p lam lamStar chi eps R0 0 v →
      ∀ {x₀ : E} {ϱ τ : ℝ}, 0 < ϱ → ϱ < R0 → 0 < τ → τ < 1 →
        Metric.closedBall x₀ ϱ ⊆ (Ω : Set E) →
        ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (τ * ϱ)),
          TauCeti.W1p.value v x ≤
            max (lamStar * ϱ ^ (n * eps / p))
              (C / (1 - τ) ^ (n / p) * ((μ.real (Metric.ball x₀ ϱ))⁻¹ *
                ∫ y in Metric.ball x₀ ϱ, |TauCeti.W1p.value v y| ^ p ∂μ) ^ (1 / p)) := by
    intro Ω R0 v hv x₀ ϱ τ hϱ hϱR0 hτ0 hτ1 hsub
    set B : ℝ := max (lamStar * ϱ ^ (n * eps / p))
      (C / (1 - τ) ^ (n / p) * ((μ.real (Metric.ball x₀ ϱ))⁻¹ *
        ∫ y in Metric.ball x₀ ϱ, |TauCeti.W1p.value v y| ^ p ∂μ) ^ (1 / p))
    set r : ℝ := (1 - τ) * ϱ
    have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
    have hr_pos : 0 < r := mul_pos h1τ hϱ
    have hr_lt : r < ϱ := by nlinarith
    set N : Set E := Metric.ball x₀ (τ * ϱ) ∩ {x | B < TauCeti.W1p.value v x}
    have hN : μ N = 0 := by
      refine measure_null_of_locally_null N fun y hy => ?_
      have hcb_sub : Metric.closedBall y r ⊆ Metric.closedBall x₀ ϱ := fun z hz => by
        rw [Metric.mem_closedBall] at hz ⊢
        calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
          _ ≤ r + τ * ϱ := by linarith [Metric.mem_ball.1 hy.1]
          _ = ϱ := by dsimp only [r]; ring
      have hball_sub : Metric.ball y r ⊆ Metric.ball x₀ ϱ := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
          _ < r + τ * ϱ := by linarith [Metric.mem_ball.1 hy.1]
          _ = ϱ := by dsimp only [r]; ring
      have hy_ae := hhalf hv hr_pos (hr_lt.trans hϱR0) (hcb_sub.trans hsub)
      have hbound_le :
          max (lamStar * r ^ (n * eps / p))
            (η ^ (-1 / p) * ((μ.real (Metric.ball y r))⁻¹ *
              ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p)) ≤ B := by
        refine max_le_max (by gcongr) ?_
        have hvol_ratio : μ.real (Metric.ball y r) = (1 - τ) ^ n * μ.real (Metric.ball x₀ ϱ) := by
          rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos μ y hr_pos,
            Measure.addHaar_ball_of_pos μ x₀ hϱ, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _),
            ENNReal.toReal_ofReal (pow_nonneg hϱ.le _), Real.rpow_natCast]
          dsimp only [r]; rw [mul_pow]; ring
        have hI_mono : ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ ≤
            ∫ z in Metric.ball x₀ ϱ, |TauCeti.W1p.value v z| ^ p ∂μ :=
          setIntegral_mono_set (integrableOn_abs_rpow_value hp0 v hsub)
            (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
              hball_sub.eventuallySubset
        have hI_nn : 0 ≤ ∫ z in Metric.ball x₀ ϱ, |TauCeti.W1p.value v z| ^ p ∂μ :=
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _
        calc η ^ (-1 / p) * ((μ.real (Metric.ball y r))⁻¹ *
                ∫ z in Metric.ball y r, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p)
            ≤ C * (((1 - τ) ^ n * μ.real (Metric.ball x₀ ϱ))⁻¹ *
                ∫ z in Metric.ball x₀ ϱ, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p) := by
              rw [hvol_ratio]; gcongr; exact le_max_right _ _
          _ = C / (1 - τ) ^ (n / p) * ((μ.real (Metric.ball x₀ ϱ))⁻¹ *
                ∫ z in Metric.ball x₀ ϱ, |TauCeti.W1p.value v z| ^ p ∂μ) ^ (1 / p) := by
              rw [mul_inv, mul_assoc,
                Real.mul_rpow (inv_nonneg.2 (Real.rpow_nonneg h1τ.le _))
                  (mul_nonneg (inv_nonneg.2 measureReal_nonneg) hI_nn),
                ← Real.rpow_neg h1τ.le, ← Real.rpow_mul h1τ.le,
                show -n * (1 / p) = -(n / p) by ring, Real.rpow_neg h1τ.le, div_eq_mul_inv]; ring
      refine ⟨N ∩ Metric.ball y (r / 2),
        inter_mem_nhdsWithin N (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))),
        ?_⟩
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff] at hy_ae
      refine measure_mono_null (fun x hx => ?_) hy_ae
      intro h; exact not_lt.2 ((h hx.2).trans hbound_le) hx.1.2
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx hxball
    by_contra hnot; exact hx ⟨hxball, not_le.1 hnot⟩
  refine ⟨C, lt_of_lt_of_le one_lt_two (le_max_left _ _),
    fun {Ω R0 v} hv {x₀ ϱ τ} hϱ hϱR0 hτ0 hτ1 hsub => ?_⟩
  have hv0 := memDeGiorgiAll_iff_zero.1 hv
  have hpos := hone_sided hv0.1 hϱ hϱR0 hτ0 hτ1 hsub
  have hneg := hone_sided (memDeGiorgiMinus_iff_neg.1 hv0.2) hϱ hϱR0 hτ0 hτ1 hsub
  have hϱΩ : Metric.ball x₀ ϱ ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans hsub
  have hτϱΩ : Metric.ball x₀ (τ * ϱ) ⊆ (Ω : Set E) :=
    (Metric.ball_subset_ball (by nlinarith)).trans hϱΩ
  have hInt_neg : ∫ y in Metric.ball x₀ ϱ, |TauCeti.W1p.value (-v) y| ^ p ∂μ =
      ∫ y in Metric.ball x₀ ϱ, |TauCeti.W1p.value v y| ^ p ∂μ := by
    refine setIntegral_congr_ae Metric.isOpen_ball.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1
      (ae_restrict_of_ae_restrict_of_subset hϱΩ (TauCeti.W1p.value_neg_ae v))] with y hy hyb
    rw [hy hyb, Pi.neg_apply, abs_neg]
  rw [hInt_neg] at hneg
  filter_upwards [hpos, hneg,
    ae_restrict_of_ae_restrict_of_subset hτϱΩ (TauCeti.W1p.value_neg_ae v)] with x h1 h2 hnv
  rw [abs_le]; exact ⟨by rw [hnv, Pi.neg_apply] at h2; linarith, h1⟩

/-! ### Main Theorem B: Density-to-supremum lemma (Giusti Lemma 7.2) -/

/-- **Density-to-supremum lemma for level-unrestricted De Giorgi classes (Giusti Lemma 7.2).**
In the subcritical regime $1 < p < \dim E$, there is a threshold $\theta_0 > 0$ depending only on
$(E, \mu, p, D_1, \varepsilon)$ — independent of $D_2$ and $R_0$ — such that whenever
$v \in \mathrm{DG}_{\mathrm{free}}^+(\Omega; p, D_1, D_2, \varepsilon, R_0)$ satisfies $v \le M$
almost everywhere on $B_R(x_0)$, $2 D_2^{1/p} R^{n \varepsilon / p} \le M - k_0$, and
$\mu(B_R(x_0) \cap \{v > k_0\}) \le \theta_0 \mu(B_R(x_0))$, we have $v \le (k_0 + M) / 2$ almost
everywhere on $B_{R/2}(x_0)$. -/
theorem exists_density_threshold_of_memDeGiorgiFreePlus
    {p D1 eps : ℝ} (hp1 : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (hD1 : 0 < D1) (heps : 0 < eps)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ {Ω : Opens E} {D2 R0 : ℝ}, 0 ≤ D2 → 0 < R0 →
      ∀ {v : TauCeti.W1p μ Ω (ENNReal.ofReal p)},
      MemDeGiorgiFreePlus μ Ω p D1 D2 eps R0 v →
      ∀ {x₀ : E} {R k₀ M : ℝ}, 0 < R → R < R0 → Metric.closedBall x₀ R ⊆ (Ω : Set E) →
        k₀ < M →
        (∀ᵐ x ∂μ.restrict (Metric.ball x₀ R), TauCeti.W1p.value v x ≤ M) →
        2 * D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ M - k₀ →
        μ.real (Metric.ball x₀ R ∩ {y | k₀ < TauCeti.W1p.value v y}) ≤
          θ₀ * μ.real (Metric.ball x₀ R) →
        ∀ᵐ x ∂μ.restrict (Metric.ball x₀ (R / 2)),
          TauCeti.W1p.value v x ≤ (k₀ + M) / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨η, hη, hiter⟩ := exists_deGiorgi_iteration_threshold (μ := μ)
    hp1 hpn hD1 (zero_le_one : (0 : ℝ) ≤ 1) heps
  refine ⟨η / (2 : ℝ) ^ p, div_pos hη (by positivity),
    fun {Ω D2 R0} hD2 _ {v} hv {x₀ R k₀ M} hR hRR0 hsub hkM hleM hD2_gap hmeas => ?_⟩
  set d : ℝ := (M - k₀) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  have hD2_le : D2 ≤ 1 * d ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps) := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (by dsimp only [d]; linarith : D2 ^ (1 / p) * R ^ ((Module.finrank ℝ E : ℝ) * eps / p) ≤ d)
      hp0.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD2, ← Real.rpow_mul hR.le,
      one_div_mul_cancel hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_one] at hpow
    rw [one_mul]
    calc D2 = D2 * R ^ ((Module.finrank ℝ E : ℝ) * eps) *
            R ^ (-(Module.finrank ℝ E : ℝ) * eps) := by
          rw [mul_assoc, ← Real.rpow_add hR, neg_mul, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ d ^ p * R ^ (-(Module.finrank ℝ E : ℝ) * eps) := by gcongr
  have hres := hiter (v := v) (x₀ := x₀) (R := R) (k₀ := k₀) (d := d) hR hd hsub
    (fun j => by
      dsimp only; set rj : ℝ := R / 2 + R / 2 ^ (j + 1)
      set rBar : ℝ := (rj + (R / 2 + R / 2 ^ (j + 2))) / 2
      set kj1 : ℝ := k₀ + d * (1 - (2 : ℝ)⁻¹ ^ (j + 1))
      have hrj_le : rj ≤ R := deGiorgi_radius_le hR j
      have hrBar_lt : rBar < rj := by
        have : rj - rBar = R / (2 : ℝ) ^ (j + 3) := by dsimp only [rBar, rj]; ring
        linarith [div_pos hR (by positivity : (0 : ℝ) < 2 ^ (j + 3))]
      exact (hv kj1 x₀ rBar rj (by dsimp only [rBar, rj]; positivity) hrBar_lt
        (hrj_le.trans_lt hRR0) ((Metric.closedBall_subset_closedBall hrj_le).trans hsub)).trans
        (by gcongr))
    (by
      set A0 : Set E := Metric.ball x₀ R ∩ {y | k₀ < TauCeti.W1p.value v y}
      have hA0_meas : MeasurableSet A0 := Metric.isOpen_ball.measurableSet.inter
        (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
      have hA0_fin : μ A0 ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
      have hbound_ae : ∀ᵐ x ∂μ.restrict A0, (TauCeti.W1p.value v x - k₀) ^ p ≤ (2 * d) ^ p := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hleM,
          ae_restrict_mem hA0_meas] with x hxM hxA0
        exact Real.rpow_le_rpow (sub_nonneg.2 hxA0.2.le) (by dsimp only [d]; linarith) hp0.le
      calc ∫ x in A0, (TauCeti.W1p.value v x - k₀) ^ p ∂μ ≤ ∫ _ in A0, (2 * d) ^ p ∂μ :=
            integral_mono_ae (integrableOn_sub_rpow_superlevel hp0 v hsub k₀)
              (integrableOn_const hA0_fin) hbound_ae
        _ = (2 : ℝ) ^ p * d ^ p * μ.real A0 := by
            rw [setIntegral_const, smul_eq_mul, Real.mul_rpow zero_le_two hd.le, mul_comm]
        _ ≤ (2 : ℝ) ^ p * d ^ p * (η / (2 : ℝ) ^ p * μ.real (Metric.ball x₀ R)) := by gcongr
        _ = η * d ^ p * μ.real (Metric.ball x₀ R) := by
            have : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'; field_simp)
  simpa only [show k₀ + d = (k₀ + M) / 2 by dsimp only [d]; ring] using hres

end Iteration

end MeasureTheory
