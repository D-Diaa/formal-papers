module

public import PaperLib.Dynamics.Semigroup.OmegaLimit
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Cocycles, Skew-Product Semigroups, and Compact Global Attractors

This module develops continuous-time cocycles over topological and metric flows and proves
existence of compact global attractors via the skew-product semigroup reduction:
1. Continuous cocycles (`PaperLib.Dynamics.IsCocycle`), skew-product semigroups
   (`PaperLib.Dynamics.skewProductSemigroup`), dissipativity
   (`PaperLib.Dynamics.IsDissipativeCocycle`), forward-invariant asymptotic compactness
   (`PaperLib.Dynamics.IsForwardInvariantAsymptoticallyCompact`,
   `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`), and compact global attractors
   (`PaperLib.Dynamics.IsCocycleCompactGlobalAttractor`), with
   $\mathbb{R}_{\ge 0}^\infty$-to-$\mathbb{R}$ supremum Hausdorff semidistance bridges.
2. Continuity and semigroup laws for `PaperLib.Dynamics.skewProductSemigroup` and tail-orbit
   reduction for $B_1 = \overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)}$.
3. Existence of a compact global attractor $\{I_y\}_{y \in Y}$ with compact union, nonempty
   fibers when $W$ is nonempty, and uniform attraction of bounded sets.
4. Contraction witnesses ($\gamma > 0$) and stationary counterexamples ($\gamma = 0$) over
   $Y = \mathrm{Unit}$, including finite- vs. infinite-dimensional sharpness ($\ell^2(\mathbb{N})$).

## Main declarations

- `PaperLib.Dynamics.IsCocycle`, `PaperLib.Dynamics.skewProductSemigroup`,
  `PaperLib.Dynamics.IsDissipativeCocycle`,
  `PaperLib.Dynamics.IsForwardInvariantAsymptoticallyCompact`,
  `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`,
  `PaperLib.Dynamics.IsCocycleCompactGlobalAttractor`
- `tendsto_iSup_hausdorffESemidist_cocycle_iff_tendsto_sSup_range_hausdorffSemidist` (in
  `PaperLib.Dynamics`)
- `PaperLib.Dynamics.IsCocycle.isContinuousSemigroup_skewProductSemigroup`,
  `exists_isCocycleCompactGlobalAttractor_of_isDissipative_of_isAsymptoticallyCompact` (in
  `PaperLib.Dynamics`)
- `PaperLib.Dynamics.isCocycleCompactGlobalAttractor_expContractionFlow_unit`,
  `PaperLib.Dynamics.not_isDissipativeCocycle_const_unit`,
  `PaperLib.Dynamics.not_isCocycleAsymptoticallyCompact_const_unit_of_infiniteDimensional`,
  `PaperLib.Dynamics.not_isCocycleAsymptoticallyCompact_const_unit_lp`

## References

- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs, vol. 176, American Mathematical Society, 2011. DOI: `10.1090/surv/176`.
- V. V. Chepyzhov and M. I. Vishik, *Attractors for Equations of Mathematical Physics*,
  Colloquium Publications, vol. 49, American Mathematical Society, 2002. DOI: `10.1090/coll/049`.
- J. K. Hale, *Asymptotic Behavior of Dissipative Systems*, Mathematical Surveys and Monographs,
  vol. 25, American Mathematical Society, 2010 (originally 1988). DOI: `10.1090/surv/025`.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Bornology Metric
open scoped ENNReal

/-! ### Cocycles, skew-product semigroups, dissipativity, and compact global attractors -/

section CocycleDefs

/-- A continuous-time cocycle $\varphi : \mathbb{R} \to W \to Y \to W$ over
$\sigma : \mathrm{Flow}\;\mathbb{R}\;Y$: jointly continuous on $[0, \infty) \times W \times Y$,
$\varphi(0, w, y) = w$, and
$\varphi(t + \tau, w, y) = \varphi(t, \varphi(\tau, w, y), \sigma_\tau(y))$ for $t, \tau \ge 0$. -/
def IsCocycle (W : Type*) {Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (σ : Flow ℝ Y) (φ : ℝ → W → Y → W) : Prop :=
  ContinuousOn (fun p : ℝ × W × Y ↦ φ p.1 p.2.1 p.2.2) (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
    (∀ w y, φ 0 w y = w) ∧
    ∀ ⦃t τ : ℝ⦄, 0 ≤ t → 0 ≤ τ → ∀ w y, φ (t + τ) w y = φ t (φ τ w y) (σ τ y)

/-- Function-level definitional equality for `PaperLib.Dynamics.IsCocycle`. -/
lemma isCocycle_def (W : Type*) {Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (σ : Flow ℝ Y) (φ : ℝ → W → Y → W) :
    IsCocycle W σ φ = (ContinuousOn (fun p : ℝ × W × Y ↦ φ p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) ∧ (∀ w y, φ 0 w y = w) ∧
      ∀ ⦃t τ : ℝ⦄, 0 ≤ t → 0 ≤ τ → ∀ w y, φ (t + τ) w y = φ t (φ τ w y) (σ τ y)) := by
  rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsCocycle`. -/
@[grind =]
lemma isCocycle_iff {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {σ : Flow ℝ Y} {φ : ℝ → W → Y → W} :
    IsCocycle W σ φ ↔ ContinuousOn (fun p : ℝ × W × Y ↦ φ p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) ∧ (∀ w y, φ 0 w y = w) ∧
      ∀ ⦃t τ : ℝ⦄, 0 ≤ t → 0 ≤ τ → ∀ w y, φ (t + τ) w y = φ t (φ τ w y) (σ τ y) := Iff.rfl

section IsCocycleAPI

variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] {σ : Flow ℝ Y}
  {φ : ℝ → W → Y → W}

/-- Joint continuity on $[0, \infty) \times W \times Y$ for a cocycle. -/
lemma IsCocycle.continuousOn (hφ : IsCocycle W σ φ) :
    ContinuousOn (fun p : ℝ × W × Y ↦ φ p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := hφ.1

/-- Identity law $\varphi(0, w, y) = w$ for a cocycle. -/
lemma IsCocycle.map_zero (hφ : IsCocycle W σ φ) (w : W) (y : Y) : φ 0 w y = w := hφ.2.1 w y

/-- Cocycle composition law for $t, \tau \ge 0$. -/
lemma IsCocycle.map_add (hφ : IsCocycle W σ φ) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (w : W) (y : Y) : φ (t + τ) w y = φ t (φ τ w y) (σ τ y) := hφ.2.2 ht hτ w y

/-- For $t \ge 0$, $(w, y) \mapsto \varphi(t, w, y)$ is continuous on $W \times Y$. -/
lemma IsCocycle.continuous_prod (hφ : IsCocycle W σ φ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun p : W × Y ↦ φ t p.1 p.2) :=
  hφ.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, mem_univ _, mem_univ _⟩

/-- For $t \ge 0$ and $y \in Y$, $w \mapsto \varphi(t, w, y)$ is continuous on $W$. -/
lemma IsCocycle.continuous_apply (hφ : IsCocycle W σ φ) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    Continuous (fun w ↦ φ t w y) :=
  (hφ.continuous_prod ht).comp (continuous_id.prodMk continuous_const)

/-- For $(w, y) \in W \times Y$, $t \mapsto \varphi(t, w, y)$ is continuous on $[0, \infty)$. -/
lemma IsCocycle.continuousOn_time (hφ : IsCocycle W σ φ) (w : W) (y : Y) :
    ContinuousOn (fun t ↦ φ t w y) (Set.Ici 0) :=
  hφ.continuousOn.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩

end IsCocycleAPI

/-- The skew-product semigroup $S_t(w, y) = (\varphi(t, w, y), \sigma_t(y))$ on $W \times Y$. -/
def skewProductSemigroup {W Y : Type*} [TopologicalSpace Y] (φ : ℝ → W → Y → W) (σ : Flow ℝ Y)
    (t : ℝ) (p : W × Y) : W × Y := (φ t p.1 p.2, σ t p.2)

/-- Definitional equality for `PaperLib.Dynamics.skewProductSemigroup`. -/
lemma skewProductSemigroup_def {W Y : Type*} [TopologicalSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) :
    skewProductSemigroup φ σ = fun t p ↦ (φ t p.1 p.2, σ t p.2) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.skewProductSemigroup`. -/
@[simp, grind =]
lemma skewProductSemigroup_apply {W Y : Type*} [TopologicalSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) (t : ℝ) (p : W × Y) :
    skewProductSemigroup φ σ t p = (φ t p.1 p.2, σ t p.2) := by rfl

/-- A cocycle $\varphi$ on a pseudometric fiber space $W$ is dissipative if a bounded set
$K \subseteq W$ absorbs every bounded $B \subseteq W$ uniformly in $y \in Y$ after some $L > 0$. -/
def IsDissipativeCocycle {W Y : Type*} [PseudoMetricSpace W] (φ : ℝ → W → Y → W) : Prop :=
  ∃ K : Set W, Bornology.IsBounded K ∧
    ∀ B : Set W, Bornology.IsBounded B → ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K

/-- Definitional equality for `PaperLib.Dynamics.IsDissipativeCocycle`. -/
lemma isDissipativeCocycle_def {W Y : Type*} [PseudoMetricSpace W] (φ : ℝ → W → Y → W) :
    IsDissipativeCocycle φ = (∃ K : Set W, Bornology.IsBounded K ∧
      ∀ B : Set W, Bornology.IsBounded B →
        ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K) := by rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsDissipativeCocycle`. -/
@[grind =]
lemma isDissipativeCocycle_iff {W Y : Type*} [PseudoMetricSpace W] {φ : ℝ → W → Y → W} :
    IsDissipativeCocycle φ ↔ (∃ K : Set W, Bornology.IsBounded K ∧
      ∀ B : Set W, Bornology.IsBounded B →
        ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K) := Iff.rfl

/-- A family $S : \mathbb{R} \to X \to X$ is forward-invariant asymptotically compact if every
bounded, closed, forward-invariant $B \subseteq X$ is uniformly attracted by a nonempty compact
set $K \subseteq X$. -/
def IsForwardInvariantAsymptoticallyCompact {X : Type*} [PseudoMetricSpace X]
    (S : ℝ → X → X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B → IsClosed B → IsForwardInvariant S B →
    ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧
      _root_.PaperLib.Dynamics.Semigroup.UniformlyAttracts S K B

/-- Definitional equality for `PaperLib.Dynamics.IsForwardInvariantAsymptoticallyCompact`. -/
lemma isForwardInvariantAsymptoticallyCompact_def {X : Type*} [PseudoMetricSpace X]
    (S : ℝ → X → X) :
    IsForwardInvariantAsymptoticallyCompact S =
      (∀ B : Set X, Bornology.IsBounded B → IsClosed B → IsForwardInvariant S B →
        ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧
          _root_.PaperLib.Dynamics.Semigroup.UniformlyAttracts S K B) := by rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsForwardInvariantAsymptoticallyCompact`. -/
@[grind =]
lemma isForwardInvariantAsymptoticallyCompact_iff {X : Type*} [PseudoMetricSpace X]
    {S : ℝ → X → X} :
    IsForwardInvariantAsymptoticallyCompact S ↔
      ∀ B : Set X, Bornology.IsBounded B → IsClosed B → IsForwardInvariant S B →
        ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧
          _root_.PaperLib.Dynamics.Semigroup.UniformlyAttracts S K B := Iff.rfl

/-- On a nonempty pseudometric space, `PaperLib.Dynamics.Semigroup.HasCompactAttractingSet`
implies `PaperLib.Dynamics.IsForwardInvariantAsymptoticallyCompact`. -/
lemma isForwardInvariantAsymptoticallyCompact_of_hasCompactAttractingSet {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] {S : ℝ → X → X}
    (hS : _root_.PaperLib.Dynamics.Semigroup.HasCompactAttractingSet S) :
    IsForwardInvariantAsymptoticallyCompact S := by
  rcases _root_.PaperLib.Dynamics.Semigroup.hasCompactAttractingSet_iff.mp hS with
    ⟨K, hK_compact, hK_attr⟩
  intro B hB_bdd _ _
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨{Classical.arbitrary X}, singleton_nonempty _, isCompact_singleton,
      (hK_attr B hB_bdd).mono_left (empty_subset _)⟩
  · exact ⟨K, hK_ne, hK_compact, hK_attr B hB_bdd⟩

/-- A cocycle $\varphi$ over $\sigma : \mathrm{Flow}\;\mathbb{R}\;Y$ on metric spaces $W, Y$ is
asymptotically compact if its skew-product semigroup on $W \times Y$ (`Prod.metricSpaceMax`) is
forward-invariant asymptotically compact. -/
def IsCocycleAsymptoticallyCompact {W Y : Type*} [MetricSpace W] [MetricSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) : Prop :=
  IsForwardInvariantAsymptoticallyCompact (skewProductSemigroup φ σ)

/-- Definitional equality for `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`. -/
lemma isCocycleAsymptoticallyCompact_def {W Y : Type*} [MetricSpace W] [MetricSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) :
    IsCocycleAsymptoticallyCompact φ σ =
      IsForwardInvariantAsymptoticallyCompact (skewProductSemigroup φ σ) := by rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`. -/
@[simp, grind =]
lemma isCocycleAsymptoticallyCompact_iff {W Y : Type*} [MetricSpace W] [MetricSpace Y]
    {φ : ℝ → W → Y → W} {σ : Flow ℝ Y} :
    IsCocycleAsymptoticallyCompact φ σ ↔
      IsForwardInvariantAsymptoticallyCompact (skewProductSemigroup φ σ) := Iff.rfl

/-- A family $I : Y \to \mathrm{Set}\;W$ is a compact global attractor for $\varphi$ over $\sigma$
if each $I(y)$ is compact, $\overline{\bigcup_y I(y)}$ is compact,
$\varphi(t, I(y), y) = I(\sigma_t(y))$ for $t \ge 0$, and every compact $M \subseteq W$ is
uniformly attracted to $\bigcup_z I(z)$ uniformly in $y \in Y$. -/
def IsCocycleCompactGlobalAttractor {W Y : Type*} [MetricSpace W] [TopologicalSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) (I : Y → Set W) : Prop :=
  (∀ y, IsCompact (I y)) ∧ IsCompact (closure (⋃ y, I y)) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ y : Y, (fun u ↦ φ t u y) '' I y = I (σ t y)) ∧
    ∀ M : Set W, IsCompact M →
      Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
        atTop (𝓝 0)

/-- Definitional equality for `PaperLib.Dynamics.IsCocycleCompactGlobalAttractor`. -/
lemma isCocycleCompactGlobalAttractor_def {W Y : Type*} [MetricSpace W] [TopologicalSpace Y]
    (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) (I : Y → Set W) :
    IsCocycleCompactGlobalAttractor φ σ I = ((∀ y, IsCompact (I y)) ∧
      IsCompact (closure (⋃ y, I y)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ y : Y, (fun u ↦ φ t u y) '' I y = I (σ t y)) ∧
      ∀ M : Set W, IsCompact M →
        Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
          atTop (𝓝 0)) := by rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsCocycleCompactGlobalAttractor`. -/
@[grind =]
lemma isCocycleCompactGlobalAttractor_iff {W Y : Type*} [MetricSpace W] [TopologicalSpace Y]
    {φ : ℝ → W → Y → W} {σ : Flow ℝ Y} {I : Y → Set W} :
    IsCocycleCompactGlobalAttractor φ σ I ↔ (∀ y, IsCompact (I y)) ∧
      IsCompact (closure (⋃ y, I y)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ y : Y, (fun u ↦ φ t u y) '' I y = I (σ t y)) ∧
      ∀ M : Set W, IsCompact M →
        Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
          atTop (𝓝 0) := Iff.rfl

section CompactGlobalAttractorAPI

variable {W Y : Type*} [MetricSpace W] [TopologicalSpace Y] {φ : ℝ → W → Y → W}
  {σ : Flow ℝ Y} {I : Y → Set W}

/-- Each fiber $I(y)$ of a cocycle compact global attractor is compact. -/
lemma IsCocycleCompactGlobalAttractor.isCompact (hI : IsCocycleCompactGlobalAttractor φ σ I)
    (y : Y) : IsCompact (I y) := hI.1 y

/-- The closure of the union $\overline{\bigcup_{y \in Y} I(y)}$ is compact. -/
lemma IsCocycleCompactGlobalAttractor.isCompact_closure_iUnion
    (hI : IsCocycleCompactGlobalAttractor φ σ I) : IsCompact (closure (⋃ y, I y)) := hI.2.1

/-- Strict fiber invariance $\varphi(t, I(y), y) = I(\sigma_t(y))$ for $t \ge 0$. -/
lemma IsCocycleCompactGlobalAttractor.image_eq (hI : IsCocycleCompactGlobalAttractor φ σ I)
    {t : ℝ} (ht : 0 ≤ t) (y : Y) : (fun u ↦ φ t u y) '' I y = I (σ t y) := hI.2.2.1 ht y

/-- Uniform extended Hausdorff semidistance attraction of compact sets $M \subseteq W$ to
$\bigcup_{z \in Y} I(z)$. -/
lemma IsCocycleCompactGlobalAttractor.tendsto_iSup_hausdorffESemidist
    (hI : IsCocycleCompactGlobalAttractor φ σ I) {M : Set W} (hM : IsCompact M) :
    Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
      atTop (𝓝 0) := hI.2.2.2 M hM

/-- When $W$ and $Y$ are nonempty, the union $\bigcup_{z \in Y} I(z)$ is nonempty. -/
lemma IsCocycleCompactGlobalAttractor.iUnion_nonempty [Nonempty W] [Nonempty Y]
    (hI : IsCocycleCompactGlobalAttractor φ σ I) : (⋃ z, I z).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have w₀ : W := Classical.arbitrary W
  have y₀ : Y := Classical.arbitrary Y
  have hlim := hI.tendsto_iSup_hausdorffESemidist (M := {w₀}) isCompact_singleton
  have htop : (fun t : ℝ ↦
      ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' ({w₀} : Set W)) (⋃ z, I z)) =
      fun _ ↦ ⊤ := by
    ext t
    refine top_unique ?_
    calc
      (⊤ : ℝ≥0∞) = hausdorffESemidist ((fun u ↦ φ t u y₀) '' ({w₀} : Set W)) ∅ :=
        (hausdorffESemidist_empty_right (by simp)).symm
      _ = hausdorffESemidist ((fun u ↦ φ t u y₀) '' ({w₀} : Set W)) (⋃ z, I z) := by rw [h_empty]
      _ ≤ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' ({w₀} : Set W)) (⋃ z, I z) :=
        le_iSup (fun y : Y ↦
          hausdorffESemidist ((fun u ↦ φ t u y) '' ({w₀} : Set W)) (⋃ z, I z)) y₀
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds (htop ▸ hlim))

end CompactGlobalAttractorAPI

private lemma toReal_iSup_eq_sSup_range {Y : Type*} (g : Y → ℝ≥0∞) (hg : ⨆ y : Y, g y ≠ ⊤) :
    (⨆ y : Y, g y).toReal = sSup (Set.range fun y : Y ↦ (g y).toReal) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [Set.range_eq_empty]
  have hg_lt : ∀ y : Y, g y ≠ ⊤ := fun y ↦ ne_top_of_le_ne_top hg (le_iSup g y)
  have hbdd : BddAbove (Set.range fun y : Y ↦ (g y).toReal) :=
    ⟨(⨆ y, g y).toReal, fun _ ⟨y, hy⟩ ↦ hy ▸ ENNReal.toReal_mono hg (le_iSup g y)⟩
  have hne : (Set.range fun y : Y ↦ (g y).toReal).Nonempty :=
    ⟨(g (Classical.arbitrary Y)).toReal, ⟨Classical.arbitrary Y, rfl⟩⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨y, hy⟩ ↦ hy ▸ ENNReal.toReal_mono hg (le_iSup g y))
  have hsup_nn : 0 ≤ sSup (Set.range fun y : Y ↦ (g y).toReal) :=
    le_csSup_of_le hbdd ⟨Classical.arbitrary Y, rfl⟩ ENNReal.toReal_nonneg
  have hle_enn :
      ⨆ y : Y, g y ≤ ENNReal.ofReal (sSup (Set.range fun y : Y ↦ (g y).toReal)) := by
    refine iSup_le fun y ↦ ?_
    rw [← ENNReal.ofReal_toReal (hg_lt y)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨y, rfl⟩)
  exact ENNReal.toReal_le_of_le_ofReal hsup_nn hle_enn

/-- Convergence to $0$ of the extended supremum Hausdorff semidistance over $Y$ implies
convergence to $0$ of the real-valued supremum Hausdorff semidistance over $Y$. -/
lemma tendsto_sSup_range_hausdorffSemidist_of_tendsto_iSup_hausdorffESemidist
    {W Y : Type*} [PseudoMetricSpace W] (F : ℝ → Y → Set W) (J : Set W)
    (h : Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist (F t y) J) atTop (𝓝 0)) :
    Tendsto (fun t ↦ sSup (Set.range fun y : Y ↦ hausdorffSemidist (F t y) J)) atTop (𝓝 0) := by
  have hev : ∀ᶠ t in atTop, ⨆ y : Y, hausdorffESemidist (F t y) J ≠ ⊤ := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp h) 1 zero_lt_one] with t ht
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ht
  have h_toReal :
      Tendsto (fun t ↦ (⨆ y : Y, hausdorffESemidist (F t y) J).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h_toReal.congr' ?_
  filter_upwards [hev] with t ht
  simp_rw [← toReal_hausdorffESemidist]
  exact toReal_iSup_eq_sSup_range (fun y ↦ hausdorffESemidist (F t y) J) ht

/-- When $J$ is nonempty and $\bigcup_{y \in Y} F(t, y)$ is eventually bounded, extended and
real-valued supremum Hausdorff convergence to $0$ over $Y$ are equivalent. -/
theorem tendsto_iSup_hausdorffESemidist_iff_tendsto_sSup_range_hausdorffSemidist
    {W Y : Type*} [PseudoMetricSpace W] (F : ℝ → Y → Set W) (J : Set W)
    (hJ : J.Nonempty) (hbdd : ∀ᶠ t in atTop, IsBounded (⋃ y : Y, F t y)) :
    Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist (F t y) J) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ sSup (Set.range fun y : Y ↦ hausdorffSemidist (F t y) J))
        atTop (𝓝 0) := by
  refine ⟨tendsto_sSup_range_hausdorffSemidist_of_tendsto_iSup_hausdorffESemidist F J, fun h ↦ ?_⟩
  have h_eq :
      (fun t ↦ ENNReal.ofReal (sSup (Set.range fun y : Y ↦ hausdorffSemidist (F t y) J))) =ᶠ[atTop]
        fun t ↦ ⨆ y : Y, hausdorffESemidist (F t y) J := by
    filter_upwards [hbdd] with t ht
    have hfin : (⨆ y : Y, hausdorffESemidist (F t y) J) ≠ ⊤ := by
      rw [← hausdorffESemidist_iUnion_left]
      exact hausdorffESemidist_ne_top ht hJ
    simp_rw [← toReal_hausdorffESemidist]
    rw [← toReal_iSup_eq_sSup_range (fun y ↦ hausdorffESemidist (F t y) J) hfin,
      ENNReal.ofReal_toReal hfin]
  have h_ofReal :
      Tendsto
        (fun t ↦ ENNReal.ofReal (sSup (Set.range fun y : Y ↦ hausdorffSemidist (F t y) J)))
        atTop (𝓝 0) := ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h
  exact h_ofReal.congr' h_eq

/-- Every cocycle compact global attractor attracts compact sets in the real-valued supremum
Hausdorff semidistance over $Y$. -/
lemma IsCocycleCompactGlobalAttractor.tendsto_sSup_range_hausdorffSemidist
    {W Y : Type*} [MetricSpace W] [TopologicalSpace Y]
    {φ : ℝ → W → Y → W} {σ : Flow ℝ Y} {I : Y → Set W}
    (hI : IsCocycleCompactGlobalAttractor φ σ I) {M : Set W} (hM : IsCompact M) :
    Tendsto (fun t ↦ sSup (Set.range fun y : Y ↦
        hausdorffSemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))) atTop (𝓝 0) :=
  tendsto_sSup_range_hausdorffSemidist_of_tendsto_iSup_hausdorffESemidist
    (fun t y ↦ (fun u ↦ φ t u y) '' M) (⋃ z, I z) (hI.tendsto_iSup_hausdorffESemidist hM)

/-- For a continuous cocycle over a compact space $Y$, when $\bigcup_{z \in Y} I(z)$ is nonempty,
extended and real-valued uniform Hausdorff attraction of a compact set $M \subseteq W$ are
equivalent. -/
theorem tendsto_iSup_hausdorffESemidist_cocycle_iff_tendsto_sSup_range_hausdorffSemidist
    {W Y : Type*} [MetricSpace W] [TopologicalSpace Y] [CompactSpace Y]
    {σ : Flow ℝ Y} {φ : ℝ → W → Y → W} (hφ : IsCocycle W σ φ) (I : Y → Set W)
    (hI_ne : (⋃ z, I z).Nonempty) {M : Set W} (hM : IsCompact M) :
    Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
        atTop (𝓝 0) ↔
      Tendsto (fun t ↦ sSup (Set.range fun y : Y ↦
          hausdorffSemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))) atTop (𝓝 0) := by
  refine tendsto_iSup_hausdorffESemidist_iff_tendsto_sSup_range_hausdorffSemidist
    (fun t y ↦ (fun u ↦ φ t u y) '' M) (⋃ z, I z) hI_ne ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have himg_compact : IsCompact ((fun p : W × Y ↦ φ t p.1 p.2) '' (M ×ˢ (univ : Set Y))) :=
    (hM.prod isCompact_univ).image (hφ.continuous_prod ht)
  refine himg_compact.isBounded.subset ?_
  intro w hw
  rw [mem_iUnion] at hw
  rcases hw with ⟨y, u, hu, rfl⟩
  exact ⟨(u, y), ⟨hu, mem_univ y⟩, rfl⟩

end CocycleDefs

/-! ### Skew-product semigroup and absorbing tail-orbit reduction -/

section SkewProductReduction

open _root_.Dynamics.Semigroup _root_.PaperLib.Dynamics.Semigroup

/-- The skew-product semigroup of a continuous cocycle is a continuous semigroup on $W \times Y$.
-/
theorem IsCocycle.isContinuousSemigroup_skewProductSemigroup {W Y : Type*}
    [TopologicalSpace W] [TopologicalSpace Y] {σ : Flow ℝ Y} {φ : ℝ → W → Y → W}
    (hφ : IsCocycle W σ φ) : IsContinuousSemigroup (skewProductSemigroup φ σ) := by
  rw [isContinuousSemigroup_iff]
  exact ⟨fun _ ↦ by simp [hφ.map_zero, σ.map_zero_apply],
    fun _ _ ht hs _ ↦ by simp [hφ.map_add ht hs, σ.map_add],
    fun _ ht ↦ (hφ.continuous_prod ht).prodMk ((σ.continuous_toFun _).comp continuous_snd)⟩

/-- Any absorbing set $K \subseteq W$ for $\varphi$ induces an absorbing set
$\overline{K} \times Y$ for `skewProductSemigroup`. -/
lemma isAbsorbingSet_closure_prod_univ_of_isDissipativeCocycle {W Y : Type*}
    [PseudoMetricSpace W] [MetricSpace Y] {σ : Flow ℝ Y} {φ : ℝ → W → Y → W}
    {K : Set W}
    (hK_abs : ∀ B : Set W, IsBounded B → ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K) :
    IsAbsorbingSet (skewProductSemigroup φ σ) (closure K ×ˢ (univ : Set Y)) := by
  rw [isAbsorbingSet_iff]
  intro D hD_bdd
  rcases hK_abs (Prod.fst '' D) hD_bdd.image_fst with ⟨L, hL_pos, hL_abs⟩
  refine ⟨L, hL_pos.le, fun t ht _ hp ↦ ?_⟩
  rcases hp with ⟨⟨u, y⟩, hmem, rfl⟩
  exact ⟨subset_closure (hL_abs t ht u ⟨(u, y), hmem, rfl⟩ y), mem_univ _⟩

/-- Identification of $\overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)}$ with
`closure (tailOrbit ...)`. -/
lemma closure_iUnion_skewProductSemigroup_eq_closure_tailOrbit {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] (φ : ℝ → W → Y → W) (σ : Flow ℝ Y) (K : Set W) (L₀ : ℝ) :
    closure (⋃ t ≥ L₀, skewProductSemigroup φ σ t '' (closure K ×ˢ (univ : Set Y))) =
      closure (tailOrbit (skewProductSemigroup φ σ) (closure K ×ˢ (univ : Set Y)) L₀) := by
  rw [tailOrbit_def]

/-- If $\varphi(t, \overline{K}, Y) \subseteq \overline{K}$ for $t \ge L_0$, then
$\overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)} \subseteq \overline{K} \times Y$. -/
lemma closure_iUnion_skewProductSemigroup_subset {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] {φ : ℝ → W → Y → W} {σ : Flow ℝ Y} {K : Set W} {L₀ : ℝ}
    (h_self : ∀ ⦃t : ℝ⦄, L₀ ≤ t → ∀ u ∈ closure K, ∀ y : Y, φ t u y ∈ closure K) :
    closure (⋃ t ≥ L₀, skewProductSemigroup φ σ t '' (closure K ×ˢ (univ : Set Y))) ⊆
      closure K ×ˢ (univ : Set Y) := by
  refine closure_minimal ?_ (isClosed_closure.prod isClosed_univ)
  rw [← tailOrbit_def]
  intro p hp
  rcases mem_tailOrbit_iff.mp hp with ⟨τ, hτ, q, hq, rfl⟩
  exact ⟨h_self hτ q.1 hq.1 q.2, mem_univ _⟩

/-- Boundedness of $\overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)}$ when $K$ is
bounded, $Y$ is compact, and $\varphi(t, \overline{K}, Y) \subseteq \overline{K}$ for
$t \ge L_0$. -/
lemma isBounded_closure_iUnion_skewProductSemigroup {W Y : Type*} [PseudoMetricSpace W]
    [MetricSpace Y] [CompactSpace Y] {φ : ℝ → W → Y → W} {σ : Flow ℝ Y} {K : Set W}
    (hK_bdd : IsBounded K) {L₀ : ℝ}
    (h_self : ∀ ⦃t : ℝ⦄, L₀ ≤ t → ∀ u ∈ closure K, ∀ y : Y, φ t u y ∈ closure K) :
    IsBounded
      (closure (⋃ t ≥ L₀, skewProductSemigroup φ σ t '' (closure K ×ˢ (univ : Set Y)))) :=
  (hK_bdd.closure.prod isCompact_univ.isBounded).subset
    (closure_iUnion_skewProductSemigroup_subset h_self)

/-- Forward invariance of $\overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)}$ for
$L_0 \ge 0$. -/
lemma isForwardInvariant_closure_iUnion_skewProductSemigroup {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] {σ : Flow ℝ Y} {φ : ℝ → W → Y → W} (hφ : IsCocycle W σ φ)
    (K : Set W) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    IsForwardInvariant (skewProductSemigroup φ σ)
      (closure (⋃ t ≥ L₀, skewProductSemigroup φ σ t '' (closure K ×ˢ (univ : Set Y)))) := by
  rw [closure_iUnion_skewProductSemigroup_eq_closure_tailOrbit]
  have hS := hφ.isContinuousSemigroup_skewProductSemigroup
  exact IsForwardInvariant.closure_of_isContinuousSemigroup hS
    (isForwardInvariant_tailOrbit hS (closure K ×ˢ (univ : Set Y)) hL₀)

/-- If $K$ absorbs bounded sets uniformly in $y \in Y$ and $L_0 \ge 0$, then
$\overline{\bigcup_{t \ge L_0} S_t(\overline{K} \times Y)}$ is an absorbing set for the
skew-product semigroup. -/
lemma isAbsorbingSet_closure_iUnion_skewProductSemigroup {W Y : Type*} [PseudoMetricSpace W]
    [MetricSpace Y] {σ : Flow ℝ Y} {φ : ℝ → W → Y → W}
    (hφ : IsCocycle W σ φ) {K : Set W}
    (hK_abs : ∀ B : Set W, IsBounded B → ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    IsAbsorbingSet (skewProductSemigroup φ σ)
      (closure (⋃ t ≥ L₀, skewProductSemigroup φ σ t '' (closure K ×ˢ (univ : Set Y)))) := by
  have hS := hφ.isContinuousSemigroup_skewProductSemigroup
  have h_prod_abs := isAbsorbingSet_closure_prod_univ_of_isDissipativeCocycle (σ := σ) hK_abs
  rw [isAbsorbingSet_iff] at h_prod_abs ⊢
  intro D hD_bdd
  rcases h_prod_abs D hD_bdd with ⟨t_D, ht_D, hD_sub⟩
  refine ⟨L₀ + t_D, add_nonneg hL₀ ht_D, fun t ht _ ⟨p, hpD, hpeq⟩ ↦ ?_⟩
  subst hpeq
  have hts : L₀ ≤ t - t_D := by linarith
  have h1 : skewProductSemigroup φ σ t p =
      skewProductSemigroup φ σ (t - t_D + t_D) p := by rw [sub_add_cancel]
  rw [h1, hS.map_add (hL₀.trans hts) ht_D p]
  refine subset_closure ?_
  rw [← tailOrbit_def]
  exact mem_tailOrbit_iff.mpr ⟨t - t_D, hts, skewProductSemigroup φ σ t_D p,
    hD_sub le_rfl ⟨p, hpD, rfl⟩, rfl⟩

end SkewProductReduction

/-! ### Existence of compact global attractors for cocycles -/

section CocycleCompactAttractor

open _root_.Dynamics.Semigroup _root_.PaperLib.Dynamics.Semigroup

private lemma exists_fiber_mem_omegaLimit_of_skewProduct {W Y : Type*} [MetricSpace W]
    [MetricSpace Y] [CompactSpace Y] {σ : Flow ℝ Y} {φ : ℝ → W → Y → W}
    {A B₁ : Set (W × Y)} (hA_compact : IsCompact A)
    (hA_attr : UniformlyAttracts (skewProductSemigroup φ σ) A B₁)
    (hB₁_abs : IsAbsorbingSet (skewProductSemigroup φ σ) B₁)
    (hB₁_bdd : IsBounded B₁) (hS : IsContinuousSemigroup (skewProductSemigroup φ σ))
    (w₀ : W) (y : Y) : ∃ u : W, (u, y) ∈ A := by
  let S := skewProductSemigroup φ σ
  let D : Set (W × Y) := ({w₀} : Set W) ×ˢ (univ : Set Y)
  have hD_bdd : IsBounded D := isBounded_singleton.prod isCompact_univ.isBounded
  have hA_attr_D : UniformlyAttracts S A D :=
    uniformlyAttracts_of_isAbsorbingSet hS hB₁_abs hA_attr hD_bdd
  have hA_ne : A.Nonempty := hA_attr_D.nonempty_of_nonempty ⟨(w₀, y), rfl, mem_univ y⟩
  let p : ℕ → W × Y := fun n ↦ (w₀, σ (-(n : ℝ)) y)
  have h_choose : ∀ n : ℕ, ∃ a ∈ A,
      Metric.infDist (S (n : ℝ) (p n)) A = dist (S (n : ℝ) (p n)) a :=
    fun n ↦ hA_compact.exists_infDist_eq_dist hA_ne (S (n : ℝ) (p n))
  choose a ha_mem ha_dist using h_choose
  rcases hA_compact.isSeqCompact ha_mem with ⟨a_lim, ha_lim_mem, ψ, hψ_mono, hψ_tendsto⟩
  rcases isAbsorbingSet_iff.mp hB₁_abs D hD_bdd with ⟨t_D, _, hD_sub⟩
  have h_inf_tendsto :
      Tendsto (fun k ↦ dist (S (ψ k : ℝ) (p (ψ k))) (a (ψ k))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      ((hA_attr_D.tendsto_hausdorffSemidist.comp tendsto_natCast_atTop_atTop).comp
        hψ_mono.tendsto_atTop)
    have hψ_top : Tendsto (fun k : ℕ ↦ (ψ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop
    filter_upwards [hψ_top.eventually (eventually_ge_atTop t_D)] with k hk
    rw [← ha_dist (ψ k)]
    exact infDist_le_hausdorffSemidist (hB₁_bdd.subset (hD_sub hk))
      ⟨p (ψ k), ⟨rfl, mem_univ _⟩, rfl⟩
  have hS_tendsto : Tendsto (fun k ↦ S (ψ k : ℝ) (p (ψ k))) atTop (𝓝 a_lim) := by
    rw [Metric.tendsto_nhds] at hψ_tendsto ⊢
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp h_inf_tendsto) (ε / 2) (half_pos hε),
      hψ_tendsto (ε / 2) (half_pos hε)] with k hk₁ hk₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk₁
    calc
      dist (S (ψ k : ℝ) (p (ψ k))) a_lim ≤
          dist (S (ψ k : ℝ) (p (ψ k))) (a (ψ k)) + dist (a (ψ k)) a_lim := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hk₁ hk₂
      _ = ε := add_halves ε
  have hy_eq : y = a_lim.2 := tendsto_nhds_unique tendsto_const_nhds
    ((continuous_snd.continuousAt.tendsto.comp hS_tendsto).congr fun k ↦ by
      simp [S, p, ← σ.map_add])
  exact ⟨a_lim.1, hy_eq ▸ ha_lim_mem⟩

/-- Every dissipative, asymptotically compact continuous cocycle over a compact metric flow
$(\sigma, Y)$ admits a compact global attractor $\{I(y)\}_{y \in Y}$ whose fiber union
$\bigcup_{y \in Y} I(y)$ is compact, whose fibers are nonempty whenever $W$ is nonempty, and which
uniformly attracts every bounded subset $M \subseteq W$ uniformly over $y \in Y$. -/
theorem exists_isCocycleCompactGlobalAttractor_of_isDissipative_of_isAsymptoticallyCompact
    {W Y : Type*} [MetricSpace W] [MetricSpace Y] [CompactSpace Y]
    (σ : Flow ℝ Y) {φ : ℝ → W → Y → W}
    (hφ : IsCocycle W σ φ) (hdiss : IsDissipativeCocycle φ)
    (hac : IsCocycleAsymptoticallyCompact φ σ) :
    ∃ I : Y → Set W,
      IsCocycleCompactGlobalAttractor φ σ I ∧
      (Nonempty W → ∀ y, (I y).Nonempty) ∧
      IsCompact (⋃ y, I y) ∧
      ∀ M : Set W, IsBounded M →
        Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
          atTop (𝓝 0) := by
  let S := skewProductSemigroup φ σ
  have hS : IsContinuousSemigroup S := hφ.isContinuousSemigroup_skewProductSemigroup
  rcases isDissipativeCocycle_iff.mp hdiss with ⟨K, hK_bdd, hK_abs⟩
  rcases hK_abs (closure K) hK_bdd.closure with ⟨L₀, hL₀_pos, hL₀_self⟩
  have h_self_cl : ∀ ⦃t : ℝ⦄, L₀ ≤ t → ∀ u ∈ closure K, ∀ y : Y, φ t u y ∈ closure K :=
    fun _ ht _ hu y ↦ subset_closure (hL₀_self _ ht _ hu y)
  let B₁ : Set (W × Y) := closure (⋃ t ≥ L₀, S t '' (closure K ×ˢ (univ : Set Y)))
  have hB₁_bdd : IsBounded B₁ := isBounded_closure_iUnion_skewProductSemigroup hK_bdd h_self_cl
  have hB₁_inv : IsForwardInvariant S B₁ :=
    isForwardInvariant_closure_iUnion_skewProductSemigroup hφ K hL₀_pos.le
  have hB₁_abs : IsAbsorbingSet S B₁ :=
    isAbsorbingSet_closure_iUnion_skewProductSemigroup hφ hK_abs hL₀_pos.le
  rcases (isCocycleAsymptoticallyCompact_iff.mp hac) B₁ hB₁_bdd isClosed_closure hB₁_inv with
    ⟨K_attr, _, hK_attr_compact, hK_attr_attr⟩
  let A : Set (W × Y) := omegaLimit atTop S B₁
  have hA_compact : IsCompact A :=
    isCompact_omegaLimit_of_uniformlyAttracts hB₁_bdd hB₁_inv hK_attr_compact hK_attr_attr
  have hA_inv : IsStrictlyInvariant S A :=
    isStrictlyInvariant_omegaLimit_of_uniformlyAttracts hS hB₁_bdd hB₁_inv hK_attr_compact
      hK_attr_attr
  have hA_attr_B₁ : UniformlyAttracts S A B₁ :=
    uniformlyAttracts_omegaLimit_of_uniformlyAttracts hB₁_bdd hB₁_inv hK_attr_compact hK_attr_attr
  let I : Y → Set W := fun y ↦ {u : W | (u, y) ∈ A}
  have hI_union_eq : (⋃ y : Y, I y) = Prod.fst '' A := by ext u; simp [I]
  have hI_union_compact : IsCompact (⋃ y : Y, I y) := hI_union_eq ▸ hA_compact.image continuous_fst
  have hI_compact : ∀ y : Y, IsCompact (I y) := fun y ↦ by
    have hslice_eq : I y = Prod.fst '' (A ∩ ((univ : Set W) ×ˢ {y})) := by ext u; simp [I]
    exact hslice_eq ▸
      (hA_compact.inter_right (isClosed_univ.prod isClosed_singleton)).image continuous_fst
  have hI_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ y : Y, (fun u ↦ φ t u y) '' I y = I (σ t y) := by
    intro t ht y; ext v
    constructor
    · rintro ⟨u, hu, rfl⟩; change S t (u, y) ∈ A
      rw [← isStrictlyInvariant_iff.mp hA_inv ht]; exact ⟨(u, y), hu, rfl⟩
    · intro hv
      have hmem : (v, σ t y) ∈ S t '' A := (isStrictlyInvariant_iff.mp hA_inv ht).symm ▸ hv
      rcases hmem with ⟨⟨u, y'⟩, huy', heq⟩
      have hsnd : σ t y' = σ t y := congrArg Prod.snd heq
      have hy'_eq : y' = y := calc
        y' = σ (-t + t) y' := by simp
        _ = σ (-t) (σ t y') := σ.map_add (-t) t y'
        _ = σ (-t) (σ t y) := by rw [hsnd]
        _ = σ (-t + t) y := (σ.map_add (-t) t y).symm
        _ = y := by simp
      subst hy'_eq; exact ⟨u, huy', congrArg Prod.fst heq⟩
  have h_bdd_attr : ∀ M : Set W, IsBounded M →
      Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
        atTop (𝓝 0) := by
    intro M hM_bdd
    have hD_attr : UniformlyAttracts S A (M ×ˢ (univ : Set Y)) :=
      uniformlyAttracts_of_isAbsorbingSet hS hB₁_abs hA_attr_B₁
        (hM_bdd.prod isCompact_univ.isBounded)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (uniformlyAttracts_iff.mp hD_attr) (fun _ ↦ zero_le) fun t ↦
      iSup_le fun y ↦ hausdorffESemidist_le_iff.mpr ?_
    rintro _ ⟨u, huM, rfl⟩
    refine le_trans ?_ (infEDist_le_hausdorffESemidist
      (s := S t '' (M ×ˢ (univ : Set Y))) ⟨(u, y), ⟨huM, mem_univ y⟩, rfl⟩)
    refine le_infEDist.mpr ?_; rintro ⟨a₁, a₂⟩ haA
    calc
      infEDist (φ t u y) (⋃ z, I z) ≤ edist (φ t u y) a₁ :=
        infEDist_le_edist_of_mem (mem_iUnion.mpr ⟨a₂, haA⟩)
      _ ≤ max (edist (φ t u y) a₁) (edist (σ t y) a₂) := le_max_left _ _
      _ = edist (φ t u y, σ t y) (a₁, a₂) := (Prod.edist_eq (φ t u y, σ t y) (a₁, a₂)).symm
  refine ⟨I, ⟨hI_compact, hI_union_compact.isClosed.closure_eq.symm ▸ hI_union_compact, hI_inv,
    fun M hM ↦ h_bdd_attr M hM.isBounded⟩, ?_, hI_union_compact, h_bdd_attr⟩
  rintro ⟨w₀⟩ y
  exact exists_fiber_mem_omegaLimit_of_skewProduct hA_compact hA_attr_B₁ hB₁_abs hB₁_bdd hS w₀ y

end CocycleCompactAttractor

/-! ### Concrete cocycle witnesses and stationary counterexamples -/

section CocycleWitnesses

open _root_.Dynamics.Semigroup _root_.PaperLib.Dynamics.Semigroup

private lemma isBounded_fst_image_of_pseudoMetric_prod {E : Type*} [NormedAddCommGroup E]
    {B : Set (E × Unit)} (hB : @Bornology.IsBounded (E × Unit) PseudoMetricSpace.toBornology B) :
    IsBounded (Prod.fst '' B) := by
  rcases Metric.isBounded_iff.mp hB with ⟨C, hC⟩
  exact Metric.isBounded_iff.mpr ⟨C, fun _ ⟨p, hp, hpx⟩ _ ⟨q, hq, hqy⟩ ↦
    hpx ▸ hqy ▸ (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans (hC hp hq)⟩

private lemma isBounded_closedBall_prod_univ_pseudoMetric {E : Type*} [NormedAddCommGroup E] :
    @Bornology.IsBounded (E × Unit) PseudoMetricSpace.toBornology
      (closedBall (0 : E) 1 ×ˢ (univ : Set Unit)) := by
  refine Metric.isBounded_iff.mpr ⟨2, fun p hp q hq ↦ ?_⟩
  have hd1 : dist p.1 q.1 ≤ 2 := calc
    dist p.1 q.1 ≤ dist p.1 0 + dist 0 q.1 := dist_triangle p.1 0 q.1
    _ = dist p.1 0 + dist q.1 0 := by rw [dist_comm 0 q.1]
    _ ≤ 1 + 1 := add_le_add (mem_closedBall.mp hp.1) (mem_closedBall.mp hq.1)
    _ = 2 := by norm_num
  rw [Prod.dist_eq, show dist p.2 q.2 = 0 by simp]
  exact max_le hd1 (by norm_num)

private lemma exists_norm_gt_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (R : ℝ) : ∃ x : E, R < ‖x‖ := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((max R 0 + 1) / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  linarith [le_max_left R 0]

/-- Over $Y = \mathrm{Unit}$ with the trivial flow,
`PaperLib.Dynamics.Semigroup.expContractionFlow` defines a continuous cocycle for every
$\gamma \in \mathbb{R}$. -/
theorem isCocycle_expContractionFlow_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) : IsCocycle E (Flow.id ℝ Unit) (fun t u (_ : Unit) ↦ expContractionFlow γ t u) := by
  rw [isCocycle_iff]
  refine ⟨?_, fun w _ ↦ expContractionFlow_zero γ w,
    fun t s _ _ w _ ↦ expContractionFlow_add γ t s w⟩
  have hcont : Continuous (fun p : ℝ × E × Unit ↦ Real.exp (-γ * p.1) • p.2.1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (continuous_fst.comp continuous_snd)
  simpa only [expContractionFlow_apply] using hcont.continuousOn

/-- For $\gamma > 0$, the exponential contraction cocycle over $Y = \mathrm{Unit}$ is
dissipative. -/
theorem isDissipativeCocycle_expContractionFlow_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) :
    IsDissipativeCocycle (fun t (u : E) (_ : Unit) ↦ expContractionFlow γ t u) := by
  rw [isDissipativeCocycle_iff]
  refine ⟨closedBall 0 1, isBounded_closedBall, fun B hB_bdd ↦ ?_⟩
  rcases isAbsorbingSet_iff.mp
      (isAbsorbingSet_closedBall_expContractionFlow (E := E) hγ zero_lt_one) B hB_bdd with
    ⟨t_B, _, h_abs⟩
  exact ⟨max t_B 1, lt_of_lt_of_le zero_lt_one (le_max_right t_B 1), fun t ht u hu _ ↦
    h_abs ((le_max_left t_B 1).trans ht) ⟨u, hu, rfl⟩⟩

/-- For $\gamma > 0$, the exponential contraction cocycle over $Y = \mathrm{Unit}$ with the trivial
flow is asymptotically compact. -/
theorem isCocycleAsymptoticallyCompact_expContractionFlow_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) :
    IsCocycleAsymptoticallyCompact (fun t (u : E) (_ : Unit) ↦ expContractionFlow γ t u)
      (Flow.id ℝ Unit) := by
  rw [isCocycleAsymptoticallyCompact_iff, isForwardInvariantAsymptoticallyCompact_iff]
  intro B hB_bdd _ _
  refine ⟨{(0, ())}, singleton_nonempty _, isCompact_singleton, ?_⟩
  have h_attr : UniformlyAttracts (expContractionFlow γ) ({0} : Set E) (Prod.fst '' B) :=
    (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).uniformlyAttracts
      (isBounded_fst_image_of_pseudoMetric_prod hB_bdd)
  rw [uniformlyAttracts_iff] at h_attr ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_attr
    (fun _ ↦ zero_le) fun t ↦ hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨⟨u, y⟩, hmem, rfl⟩
  calc
    infEDist (skewProductSemigroup (fun t (u : E) (_ : Unit) ↦ expContractionFlow γ t u)
          (Flow.id ℝ Unit) t (u, y)) {(0, ())} =
        edist (skewProductSemigroup (fun t (u : E) (_ : Unit) ↦ expContractionFlow γ t u)
          (Flow.id ℝ Unit) t (u, y)) (0, ()) := infEDist_singleton
    _ = edist (expContractionFlow γ t u) 0 := by simp [Prod.edist_eq]
    _ = infEDist (expContractionFlow γ t u) ({0} : Set E) := infEDist_singleton.symm
    _ ≤ hausdorffESemidist (expContractionFlow γ t '' (Prod.fst '' B)) {0} :=
      infEDist_le_hausdorffESemidist ⟨u, ⟨(u, y), hmem, rfl⟩, rfl⟩

/-- For $\gamma > 0$, $y \mapsto \{0\}$ is a compact global attractor for the exponential
contraction cocycle over $Y = \mathrm{Unit}$. -/
theorem isCocycleCompactGlobalAttractor_expContractionFlow_unit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) :
    IsCocycleCompactGlobalAttractor (fun t (u : E) (_ : Unit) ↦ expContractionFlow γ t u)
      (Flow.id ℝ Unit) (fun _ ↦ {0}) := by
  rw [isCocycleCompactGlobalAttractor_iff]
  have hiUnion : (⋃ _ : Unit, ({0} : Set E)) = {0} := by ext x; simp
  refine ⟨fun _ ↦ isCompact_singleton, ?_, fun t ht _ ↦ ?_, fun M hM ↦ ?_⟩
  · rw [hiUnion, closure_singleton]; exact isCompact_singleton
  · exact isStrictlyInvariant_iff.mp (isStrictlyInvariant_singleton_zero_expContractionFlow γ) ht
  · simp_rw [hiUnion, iSup_const]
    exact (isCompactGlobalAttractor_singleton_zero_expContractionFlow (E := E) hγ).uniformlyAttracts
      hM.isBounded

/-- The stationary map $(t, u, y) \mapsto u$ over $Y = \mathrm{Unit}$ with the trivial flow is a
continuous cocycle on any topological space $W$. -/
theorem isCocycle_const_unit (W : Type*) [TopologicalSpace W] :
    IsCocycle W (Flow.id ℝ Unit) (fun (_ : ℝ) (u : W) (_ : Unit) ↦ u) := by
  rw [isCocycle_iff]
  exact ⟨(continuous_fst.comp continuous_snd).continuousOn, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

/-- On any nontrivial real normed space $E$, $(t, u, y) \mapsto u$ ($\gamma = 0$) over
$Y = \mathrm{Unit}$ is not dissipative. -/
theorem not_isDissipativeCocycle_const_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsDissipativeCocycle (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) := by
  intro hdiss
  rcases isDissipativeCocycle_iff.mp hdiss with ⟨K, hK_bdd, hK_abs⟩
  rcases hK_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rcases exists_norm_gt_of_nontrivial (E := E) R with ⟨x, hx_gt⟩
  rcases hK_abs {x} isBounded_singleton with ⟨L, _, hL⟩
  exact not_lt_of_ge (mem_closedBall_zero_iff.mp (hR (hL L le_rfl x rfl ()))) hx_gt

/-- On any nontrivial real normed space $E$, the skew-product semigroup of $(t, u, y) \mapsto u$
over $Y = \mathrm{Unit}$ fails `PaperLib.Dynamics.Semigroup.HasCompactAttractingSet`. -/
theorem not_hasCompactAttractingSet_skewProductSemigroup_const_unit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ HasCompactAttractingSet
        (skewProductSemigroup (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit)) := by
  intro hac
  rcases hasCompactAttractingSet_iff.mp hac with ⟨K, hK_compact, hK_attr⟩
  rcases (isBounded_fst_image_of_pseudoMetric_prod hK_compact.isBounded).subset_closedBall
      (0 : E) with ⟨R, hR⟩
  rcases exists_norm_gt_of_nontrivial (E := E) R with ⟨x, hx_gt⟩
  have hzero : hausdorffESemidist {(x, ())} K = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((uniformlyAttracts_iff.mp (hK_attr {(x, ())} isBounded_singleton)).congr fun _ ↦ by simp)
  have hxK : (x, ()) ∈ K :=
    (hK_compact.isClosed.hausdorffESemidist_eq_zero_iff.mp hzero) (mem_singleton (x, ()))
  exact not_lt_of_ge (mem_closedBall_zero_iff.mp (hR ⟨(x, ()), hxK, rfl⟩)) hx_gt

/-- Whenever the closed unit ball of $E$ is not compact, $(t, u, y) \mapsto u$ ($\gamma = 0$)
over $Y = \mathrm{Unit}$ fails `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`. -/
theorem not_isCocycleAsymptoticallyCompact_const_unit_of_not_isCompact_closedBall {E : Type*}
    [NormedAddCommGroup E] (hnc : ¬ IsCompact (closedBall (0 : E) 1)) :
    ¬ IsCocycleAsymptoticallyCompact (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) := by
  intro hac
  let B : Set (E × Unit) := closedBall (0 : E) 1 ×ˢ (univ : Set Unit)
  have hB_closed : IsClosed B := isClosed_closedBall.prod isClosed_univ
  have hB_img : ∀ t : ℝ,
      skewProductSemigroup (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) t '' B = B :=
    fun _ ↦ by ext ⟨u, y⟩; simp [B, skewProductSemigroup_apply]
  have hB_inv : IsForwardInvariant
      (skewProductSemigroup (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit)) B :=
    isForwardInvariant_iff_image_subset.mpr fun t _ ↦ (hB_img t).subset
  rcases (isCocycleAsymptoticallyCompact_iff.mp hac) B isBounded_closedBall_prod_univ_pseudoMetric
      hB_closed hB_inv with ⟨K, _, hK_compact, hK_attr⟩
  have hzero : hausdorffESemidist B K = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((uniformlyAttracts_iff.mp hK_attr).congr fun t ↦ by rw [hB_img t])
  have hB_compact : IsCompact B := hK_compact.of_isClosed_subset hB_closed
    (hK_compact.isClosed.hausdorffESemidist_eq_zero_iff.mp hzero)
  have hfst : Prod.fst '' B = closedBall (0 : E) 1 := by ext u; simp [B]
  exact hnc (hfst ▸ hB_compact.image continuous_fst)

/-- On any infinite-dimensional real normed space $E$, $(t, u, y) \mapsto u$ ($\gamma = 0$) over
$Y = \mathrm{Unit}$ fails `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`. -/
theorem not_isCocycleAsymptoticallyCompact_const_unit_of_infiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) :
    ¬ IsCocycleAsymptoticallyCompact (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) :=
  not_isCocycleAsymptoticallyCompact_const_unit_of_not_isCompact_closedBall
    fun hc ↦ hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hc)

/-- Sharpness witness: on any finite-dimensional real normed space $E$, $(t, u, y) \mapsto u$
($\gamma = 0$) over $Y = \mathrm{Unit}$ is asymptotically compact. -/
theorem isCocycleAsymptoticallyCompact_const_unit_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCocycleAsymptoticallyCompact (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) := by
  rw [isCocycleAsymptoticallyCompact_iff, isForwardInvariantAsymptoticallyCompact_iff]
  intro B hB_bdd hB_closed _
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact ⟨{(0, ())}, singleton_nonempty _, isCompact_singleton, uniformlyAttracts_empty _ _⟩
  · refine ⟨B, hB_ne, Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd, ?_⟩
    rw [uniformlyAttracts_iff]
    have h_zero : (fun t : ℝ ↦ hausdorffESemidist
        (skewProductSemigroup (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) t '' B) B) =
        fun _ ↦ 0 := by
      ext t
      have himg : skewProductSemigroup (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) t ''
          B = B := by ext ⟨u, y⟩; simp [skewProductSemigroup_apply]
      rw [himg, hausdorffESemidist_self]
    rw [h_zero]; exact tendsto_const_nhds

/-- On any nontrivial real normed space $E$, $(t, u, y) \mapsto u$ ($\gamma = 0$) over
$Y = \mathrm{Unit}$ does not admit a cocycle compact global attractor. -/
theorem not_exists_isCocycleCompactGlobalAttractor_const_unit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∃ I : Unit → Set E, IsCocycleCompactGlobalAttractor
      (fun (_ : ℝ) (u : E) (_ : Unit) ↦ u) (Flow.id ℝ Unit) I := by
  rintro ⟨I, hI⟩
  rcases hI.isCompact_closure_iUnion.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  rcases exists_norm_gt_of_nontrivial (E := E) R with ⟨x, hx_gt⟩
  have hlim := hI.tendsto_iSup_hausdorffESemidist (M := {x}) isCompact_singleton
  have hzero : hausdorffESemidist ({x} : Set E) (⋃ z : Unit, I z) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun _ ↦ by simp)
  have hx_mem : x ∈ closure (⋃ z : Unit, I z) :=
    hausdorffESemidist_eq_zero_iff_subset_closure.mp hzero (mem_singleton x)
  exact not_lt_of_ge (mem_closedBall_zero_iff.mp (hR hx_mem)) hx_gt

/-- Concrete infinite-dimensional counterexample on $\ell^2(\mathbb{N})$: $(t, u, y) \mapsto u$
($\gamma = 0$) over $Y = \mathrm{Unit}$ fails `PaperLib.Dynamics.IsCocycleAsymptoticallyCompact`.
-/
theorem not_isCocycleAsymptoticallyCompact_const_unit_lp :
    ¬ IsCocycleAsymptoticallyCompact
        (fun (_ : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) (_ : Unit) ↦ u) (Flow.id ℝ Unit) := by
  refine not_isCocycleAsymptoticallyCompact_const_unit_of_not_isCompact_closedBall ?_
  intro hc
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]; norm_num
  rcases hc.isSeqCompact he_mem with ⟨_, _, φ, hφ_mono, hφ_lim⟩
  rcases Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (1 / 2) (by norm_num) with ⟨N, hN⟩
  have h_dist := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_def] at h_dist
  have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have h_one_le : (1 : ℝ) ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    rw [dist_eq_norm]
    have hcoord : (e (φ N) - e (φ (N + 1))) (φ N) = 1 := by
      simp [e, Pi.single_eq_same, Pi.single_eq_of_ne hne]
    calc
      (1 : ℝ) = ‖(e (φ N) - e (φ (N + 1))) (φ N)‖ := by rw [hcoord, norm_one]
      _ ≤ ‖e (φ N) - e (φ (N + 1))‖ :=
        lp.norm_apply_le_norm (by norm_num) (e (φ N) - e (φ (N + 1))) (φ N)
  linarith

end CocycleWitnesses

end PaperLib.Dynamics
