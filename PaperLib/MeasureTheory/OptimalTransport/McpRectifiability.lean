/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.GCBAStrainer
public import PaperLib.MeasureTheory.Geometric.MetricDensity
public import PaperLib.Topology.MetricSpace.PointedGromovHausdorff
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.MeasureContraction

/-!
# Conditional Rectifiability Hypothesis for Non-Collapsed $\mathrm{MCP}(K, N)$ Spaces

This module formalizes as an explicit `Prop` hypothesis the Magnabosco–Mondino–Rossi rectifiability
and Banach tangent cone statement (2025, Theorem 1.2; extended to $K \le 0$, $N = 1$ by
Fujioka–Tashiro, 2026, Remark 5.15) for non-collapsed metric-measure spaces
$(X, d, \mu_{\mathrm{H}}^N)$ satisfying Ohta–Sturm's measure contraction property
$\mathrm{MCP}(K, N)$ (`TauCeti.MetricMeasureSpace.MeasureContraction`), together with conditional
specializations and three unconditional companions proved under standard Lean axioms: the
one-dimensional Euclidean base case $(\mathbb{R}, |\cdot|, \mu_{\mathrm{H}}^1)$ and two sharpness
counterexamples showing necessity of full topological support.

## Main definitions

* `MeasureTheory.MagnaboscoMondinoRossiRectifiabilityHypothesis`: explicit `Prop` predicate
  formulating the non-collapsed $\mathrm{MCP}(K, N)$ rectifiability and Banach tangent cone claim
  for $1 < N$ or ($K \le 0$ and $N = 1$).
* `MeasureTheory.realHausdorffSpace`: canonical metric-measure space structure on $\mathbb{R}$
  with reference measure $\mu_{\mathrm{H}}^1$.

## Main results

* `MeasureTheory.magnaboscoMondinoRossiRectifiabilityHypothesis_def`,
  `MeasureTheory.magnaboscoMondinoRossiRectifiabilityHypothesis_iff`: definitional unfolding API.
* `MeasureTheory.magnaboscoMondinoRossi_rectifiability_of_isOpenPosMeasure`,
  `MeasureTheory.magnaboscoMondinoRossi_rectifiability_nat`,
  `MeasureTheory.magnaboscoMondinoRossi_rectifiability_nat_of_isOpenPosMeasure`: conditional
  specializations assuming `MagnaboscoMondinoRossiRectifiabilityHypothesis`.
* `MeasureTheory.realHausdorffSpace_def`, `MeasureTheory.reference_realHausdorffSpace`,
  `MeasureTheory.support_realHausdorffSpace`: definitional and support API for `realHausdorffSpace`.
* `MeasureTheory.magnaboscoMondinoRossi_real_baseCase`: unconditional base-case witness on
  $(\mathbb{R}, |\cdot|, \mu_{\mathrm{H}}^1)$ proved under standard Lean axioms.
* `MeasureTheory.not_magnaboscoMondinoRossi_without_support`,
  `MeasureTheory.not_support_eq_univ_unit_hausdorffMeasure`: unconditional hypothesis-sharpness
  counterexamples on $(\mathbb{R}, |\cdot|, \mu_{\mathrm{H}}^{3/2})$ and
  $(\mathrm{Unit}, d, \mu_{\mathrm{H}}^1)$ proved under standard Lean axioms.

## Implementation notes

* **Non-collapsing and geodesic hypotheses**: Requiring `[Nonempty X]`,
  `[TauCeti.IsGeodesicSpace X]`, `M.support = Set.univ`, and `M.reference = μH[N]` ensures that
  every nonempty open ball has strictly positive finite $\mu_{\mathrm{H}}^N$-measure, ruling out
  both collapsed fractional-dimension examples ($\mu_{\mathrm{H}}^N = 0$) and zero-dimensional
  singletons ($X = \mathrm{Unit}$).
* **Ball density normalization**: `MeasureTheory.lowerBallDensity` and
  `MeasureTheory.upperBallDensity` divide $\mu_{\mathrm{H}}^N(B(x, r))$ by $r^N$ without the
  Euclidean unit-ball factor $\omega_N$, whereas raw Carathéodory–Hausdorff measure
  $\mu_{\mathrm{H}}^N$ differs from Euclidean-normalized Hausdorff measure by $2^N / \omega_N$.
  Consequently, $0 < \Theta_*^N(\mu_{\mathrm{H}}^N, x)$ and
  $\Theta^{N,*}(\mu_{\mathrm{H}}^N, x) < \infty$ are equivalent to the Euclidean-normalized
  density bounds $0 < \Theta_{*N}(x) \le \Theta^*_N(x) < \infty$.

## References

* Magnabosco, Mondino, and Rossi (2025), Theorem 1.2, `arXiv:2505.01151`.
* Fujioka and Tashiro (2026), Remark 5.15, `arXiv:2602.05740`.
* S. Ohta, *On the measure contraction property of metric measure spaces*, Comment. Math. Helv. 82
  (2007), 805–828, Definition 2.1.
* K.-T. Sturm, *On the geometry of metric measure spaces. II*, Acta Math. 196 (2006), 133–177, §5.
* F. Cavalletti and A. Mondino, *Optimal maps in essentially non-branching spaces*, Commun.
  Contemp. Math. 19 (2017), 1750007, Definition 2.4.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995], Cambridge
  Studies in Advanced Mathematics 44, Cambridge University Press, 1995,
  doi:10.1017/CBO9780511623813, ISBN 0-521-46576-1.
* [H. Federer, *Geometric Measure Theory*][Federer1996], Classics in Mathematics,
  Springer-Verlag, 1996, doi:10.1007/978-3-642-62010-2.

## Tags

measure contraction property, rectifiability, Banach tangent cone, Hausdorff measure, metric density
-/

public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Conditional Magnabosco–Mondino–Rossi Rectifiability Hypothesis -/

/-- **Magnabosco–Mondino–Rossi Rectifiability and Banach Tangent Cone Hypothesis**
(Magnabosco–Mondino–Rossi 2025, `arXiv:2505.01151`; extended to $K \le 0$, $N = 1$ via
Fujioka–Tashiro 2026, `arXiv:2602.05740`):

For every nonempty complete separable geodesic metric space $(X, d)$ equipped with its Borel
$\sigma$-algebra and a boundedly finite metric-measure structure $M$ whose reference measure is
$\mu_{\mathrm{H}}^N$ with full topological support `M.support = Set.univ`, assuming $1 < N$ or
($K \le 0$ and $N = 1$), $\mathrm{MCP}(K, N)$, $\mu_{\mathrm{H}}^N$-almost-everywhere existence
of a proper pointed Gromov–Hausdorff blow-up limit as $\lambda \to 0^+$, and
$\mu_{\mathrm{H}}^N$-almost-everywhere positive lower and finite upper $N$-dimensional ball
densities, $N = n \ge 1$ is an integer, $X$ is countably $n$-rectifiable, and
$\mu_{\mathrm{H}}^N$-almost every $x \in X$ has a unique $n$-dimensional proper real normed
pointed Gromov–Hausdorff tangent space $(E, 0)$. -/
@[expose]
def MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v} : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    (M : MetricMeasureSpace X) {K N : ℝ},
    M.support = Set.univ →
    M.reference = (μH[N] : Measure X) →
    ((1 < N) ∨ (K ≤ 0 ∧ N = 1)) →
    M.MeasureContraction K N →
    (∀ᵐ x ∂(μH[N] : Measure X),
      ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
            T _ _ ⟨x⟩ o)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) →
    (∀ᵐ x ∂(μH[N] : Measure X),
      0 < lowerBallDensity (μH[N] : Measure X) N x ∧
        upperBallDensity (μH[N] : Measure X) N x < ⊤) →
    ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℝ) ∧
      TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
      ∀ᵐ x ∂(μH[N] : Measure X),
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
          Module.finrank ℝ E = n ∧ ProperSpace E ∧
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
              E _ inferInstance ⟨x⟩ 0)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
          (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
            (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
            Tendsto (fun k ↦
              @Metric.pointedGHDist
                (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                Y _ _ ⟨x⟩ y)
              atTop (𝓝 0) →
            Nonempty {e : E ≃ᵢ Y // e 0 = y})

/-- Definitional unfolding of `MeasureTheory.MagnaboscoMondinoRossiRectifiabilityHypothesis`. -/
theorem magnaboscoMondinoRossiRectifiabilityHypothesis_def.{u, v} :
    MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v} =
      (∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
        [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
        (M : MetricMeasureSpace X) {K N : ℝ},
        M.support = Set.univ →
        M.reference = (μH[N] : Measure X) →
        ((1 < N) ∨ (K ≤ 0 ∧ N = 1)) →
        M.MeasureContraction K N →
        (∀ᵐ x ∂(μH[N] : Measure X),
          ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
            Tendsto (fun lam : {c : ℝ // 0 < c} ↦
              @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
                T _ _ ⟨x⟩ o)
              (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) →
        (∀ᵐ x ∂(μH[N] : Measure X),
          0 < lowerBallDensity (μH[N] : Measure X) N x ∧
            upperBallDensity (μH[N] : Measure X) N x < ⊤) →
        ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℝ) ∧
          TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
          ∀ᵐ x ∂(μH[N] : Measure X),
            ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
              Module.finrank ℝ E = n ∧ ProperSpace E ∧
              Tendsto (fun lam : {c : ℝ // 0 < c} ↦
                @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
                  E _ inferInstance ⟨x⟩ 0)
                (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
              (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
                (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
                Tendsto (fun k ↦
                  @Metric.pointedGHDist
                    (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                    Y _ _ ⟨x⟩ y)
                  atTop (𝓝 0) →
                Nonempty {e : E ≃ᵢ Y // e 0 = y})) := rfl

/-- Characterization of `MeasureTheory.MagnaboscoMondinoRossiRectifiabilityHypothesis`. -/
@[simp]
theorem magnaboscoMondinoRossiRectifiabilityHypothesis_iff.{u, v} :
    MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v} ↔
      (∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
        [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
        (M : MetricMeasureSpace X) {K N : ℝ},
        M.support = Set.univ →
        M.reference = (μH[N] : Measure X) →
        ((1 < N) ∨ (K ≤ 0 ∧ N = 1)) →
        M.MeasureContraction K N →
        (∀ᵐ x ∂(μH[N] : Measure X),
          ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
            Tendsto (fun lam : {c : ℝ // 0 < c} ↦
              @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
                T _ _ ⟨x⟩ o)
              (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) →
        (∀ᵐ x ∂(μH[N] : Measure X),
          0 < lowerBallDensity (μH[N] : Measure X) N x ∧
            upperBallDensity (μH[N] : Measure X) N x < ⊤) →
        ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℝ) ∧
          TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
          ∀ᵐ x ∂(μH[N] : Measure X),
            ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
              Module.finrank ℝ E = n ∧ ProperSpace E ∧
              Tendsto (fun lam : {c : ℝ // 0 < c} ↦
                @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
                  E _ inferInstance ⟨x⟩ 0)
                (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
              (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
                (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
                Tendsto (fun k ↦
                  @Metric.pointedGHDist
                    (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                    Y _ _ ⟨x⟩ y)
                  atTop (𝓝 0) →
                Nonempty {e : E ≃ᵢ Y // e 0 = y})) := Iff.rfl

/-! ### 2. Conditional Specializations Under the MMR Hypothesis -/

private lemma support_eq_univ_of_reference_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {M : MetricMeasureSpace X} {μ : Measure X} [μ.IsOpenPosMeasure]
    (href : M.reference = μ) : M.support = Set.univ := by
  rw [M.support_def, href]
  exact Measure.support_eq_univ

/-- Conditional specialization of `MagnaboscoMondinoRossiRectifiabilityHypothesis` accepting
`[Measure.IsOpenPosMeasure (μH[N] : Measure X)]` in place of `M.support = Set.univ`. -/
theorem magnaboscoMondinoRossi_rectifiability_of_isOpenPosMeasure.{u, v}
    (hMMR : MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v})
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    (M : MetricMeasureSpace X) {K N : ℝ}
    [Measure.IsOpenPosMeasure (μH[N] : Measure X)]
    (href : M.reference = (μH[N] : Measure X))
    (hKN : (1 < N) ∨ (K ≤ 0 ∧ N = 1))
    (hmcp : M.MeasureContraction K N)
    (hTan : ∀ᵐ x ∂(μH[N] : Measure X),
      ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
            T _ _ ⟨x⟩ o)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0))
    (hDens : ∀ᵐ x ∂(μH[N] : Measure X),
      0 < lowerBallDensity (μH[N] : Measure X) N x ∧
        upperBallDensity (μH[N] : Measure X) N x < ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℝ) ∧
      TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
      ∀ᵐ x ∂(μH[N] : Measure X),
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
          Module.finrank ℝ E = n ∧ ProperSpace E ∧
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
              E _ inferInstance ⟨x⟩ 0)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
          (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
            (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
            Tendsto (fun k ↦
              @Metric.pointedGHDist
                (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                Y _ _ ⟨x⟩ y)
              atTop (𝓝 0) →
            Nonempty {e : E ≃ᵢ Y // e 0 = y}) :=
  hMMR M (support_eq_univ_of_reference_eq href) href hKN hmcp hTan hDens

/-- Conditional specialization of `MagnaboscoMondinoRossiRectifiabilityHypothesis` to a fixed
integer dimension `n : ℕ` (`1 ≤ n`) with `K = 0` and `N = (n : ℝ)`. -/
theorem magnaboscoMondinoRossi_rectifiability_nat.{u, v}
    (hMMR : MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v})
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    (M : MetricMeasureSpace X) {n : ℕ} (hn : 1 ≤ n)
    (hsupp : M.support = Set.univ)
    (href : M.reference = (μH[(n : ℝ)] : Measure X))
    (hmcp : M.MeasureContraction 0 (n : ℝ))
    (hTan : ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
      ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
            T _ _ ⟨x⟩ o)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0))
    (hDens : ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
      0 < lowerBallDensity (μH[(n : ℝ)] : Measure X) (n : ℝ) x ∧
        upperBallDensity (μH[(n : ℝ)] : Measure X) (n : ℝ) x < ⊤) :
    TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
      ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
          Module.finrank ℝ E = n ∧ ProperSpace E ∧
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
              E _ inferInstance ⟨x⟩ 0)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
          (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
            (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
            Tendsto (fun k ↦
              @Metric.pointedGHDist
                (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                Y _ _ ⟨x⟩ y)
              atTop (𝓝 0) →
            Nonempty {e : E ≃ᵢ Y // e 0 = y}) := by
  have hKN : (1 < (n : ℝ)) ∨ ((0 : ℝ) ≤ 0 ∧ (n : ℝ) = 1) := by
    rcases hn.eq_or_lt with h1 | hlt
    · exact Or.inr ⟨le_rfl, by exact_mod_cast h1.symm⟩
    · exact Or.inl (by exact_mod_cast hlt)
  obtain ⟨m, _, hmn, hrect, hbanach⟩ := hMMR M hsupp href hKN hmcp hTan hDens
  have hmeq : m = n := Nat.cast_injective hmn.symm
  subst hmeq
  exact ⟨hrect, hbanach⟩

/-- Conditional specialization of `magnaboscoMondinoRossi_rectifiability_nat` accepting
`[Measure.IsOpenPosMeasure (μH[(n : ℝ)] : Measure X)]` in place of `M.support = Set.univ`. -/
theorem magnaboscoMondinoRossi_rectifiability_nat_of_isOpenPosMeasure.{u, v}
    (hMMR : MagnaboscoMondinoRossiRectifiabilityHypothesis.{u, v})
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
    (M : MetricMeasureSpace X) {n : ℕ} (hn : 1 ≤ n)
    [Measure.IsOpenPosMeasure (μH[(n : ℝ)] : Measure X)]
    (href : M.reference = (μH[(n : ℝ)] : Measure X))
    (hmcp : M.MeasureContraction 0 (n : ℝ))
    (hTan : ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
      ∃ (T : Type u) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
            T _ _ ⟨x⟩ o)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0))
    (hDens : ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
      0 < lowerBallDensity (μH[(n : ℝ)] : Measure X) (n : ℝ) x ∧
        upperBallDensity (μH[(n : ℝ)] : Measure X) (n : ℝ) x < ⊤) :
    TauCeti.CountablyRectifiable n (Set.univ : Set X) ∧
      ∀ᵐ x ∂(μH[(n : ℝ)] : Measure X),
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
          Module.finrank ℝ E = n ∧ ProperSpace E ∧
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) X)
              E _ inferInstance ⟨x⟩ 0)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
          (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
            (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
            Tendsto (fun k ↦
              @Metric.pointedGHDist
                (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) X)
                Y _ _ ⟨x⟩ y)
              atTop (𝓝 0) →
            Nonempty {e : E ≃ᵢ Y // e 0 = y}) :=
  magnaboscoMondinoRossi_rectifiability_nat.{u, v} hMMR M hn
    (support_eq_univ_of_reference_eq href) href hmcp hTan hDens

/-! ### 3. Unconditional Base Case and Hypothesis-Sharpness Counterexamples -/

/-- Canonical metric-measure space structure on $\mathbb{R}$ with reference measure
$\mu_{\mathrm{H}}^1$. -/
@[expose]
noncomputable def realHausdorffSpace : MetricMeasureSpace ℝ where
  reference := (μH[(1 : ℝ)] : Measure ℝ)
  finite_bounded _ hs := by
    rw [hausdorffMeasure_real]
    exact hs.measure_lt_top

/-- Definitional unfolding of `MeasureTheory.realHausdorffSpace`. -/
theorem realHausdorffSpace_def :
    realHausdorffSpace =
      { reference := (μH[(1 : ℝ)] : Measure ℝ)
        finite_bounded := fun _ hs ↦ by
          rw [hausdorffMeasure_real]
          exact hs.measure_lt_top } := rfl

@[simp, grind =]
theorem reference_realHausdorffSpace :
    realHausdorffSpace.reference = (μH[(1 : ℝ)] : Measure ℝ) := rfl

@[simp, grind =]
theorem support_realHausdorffSpace :
    realHausdorffSpace.support = Set.univ := by
  rw [realHausdorffSpace.support_def, reference_realHausdorffSpace, hausdorffMeasure_real]
  exact Measure.support_eq_univ

/-- Pointed self-similarity isometry `(ℝ, c⁻¹ • |·|, x) ≃ᵢ (ℝ, |·|, 0)` given by
`a ↦ c⁻¹ * (a.val - x)` for any scale `c > 0` and basepoint `x : ℝ`. -/
private noncomputable def rescaledRealIsometryEquiv (c : ℝ) (hc : 0 < c) (x : ℝ) :
    Metric.RescaledMetric c⁻¹ (inv_pos.mpr hc) ℝ ≃ᵢ ℝ where
  toFun a := c⁻¹ * (a.val - x)
  invFun y := ⟨x + c * y⟩
  left_inv a := by
    ext
    simp [mul_inv_cancel_left₀ hc.ne']
  right_inv y := by
    dsimp only
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne']
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rw [Metric.RescaledMetric.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
      sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr hc)]

private lemma rescaledRealIsometryEquiv_basepoint (c : ℝ) (hc : 0 < c) (x : ℝ) :
    rescaledRealIsometryEquiv c hc x ⟨x⟩ = 0 := by
  change c⁻¹ * (x - x) = 0
  simp

private lemma pointedGHDist_rescaledReal_zero (c : ℝ) (hc : 0 < c) (x : ℝ) :
    @Metric.pointedGHDist (Metric.RescaledMetric c⁻¹ (inv_pos.mpr hc) ℝ) ℝ _ _ ⟨x⟩ 0 = 0 :=
  Metric.pointedGHDist_eq_zero_of_isometryEquiv (rescaledRealIsometryEquiv c hc x)
    (rescaledRealIsometryEquiv_basepoint c hc x)

private lemma countablyRectifiable_one_real_univ :
    TauCeti.CountablyRectifiable 1 (Set.univ : Set ℝ) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) 0
  have himg : f '' Set.univ = Set.univ := by
    ext x
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨WithLp.toLp 2 (fun _ ↦ x), rfl⟩
  rw [← himg]
  exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hf.lipschitzOnWith

/-- **Base case on $(\mathbb{R}, |\cdot|, \mu_{\mathrm{H}}^1)$** (proved under standard Lean
axioms): `realHausdorffSpace` satisfies every hypothesis and the full conclusion of
`MagnaboscoMondinoRossiRectifiabilityHypothesis` at `K = 0`, `N = 1`, with `n = 1`, countable
$1$-rectifiability of `Set.univ : Set ℝ`, and $E = \mathbb{R}$ as the unique proper pointed
Gromov–Hausdorff tangent cone at every point $x \in \mathbb{R}$. -/
theorem magnaboscoMondinoRossi_real_baseCase.{v} :
    realHausdorffSpace.support = Set.univ ∧
    realHausdorffSpace.reference = (μH[(1 : ℝ)] : Measure ℝ) ∧
    ((1 < (1 : ℝ)) ∨ ((0 : ℝ) ≤ 0 ∧ (1 : ℝ) = 1)) ∧
    realHausdorffSpace.MeasureContraction 0 1 ∧
    (∀ᵐ x ∂(μH[(1 : ℝ)] : Measure ℝ),
      ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
        Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ)
            T _ _ ⟨x⟩ o)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
    (∀ᵐ x ∂(μH[(1 : ℝ)] : Measure ℝ),
      0 < lowerBallDensity (μH[(1 : ℝ)] : Measure ℝ) 1 x ∧
        upperBallDensity (μH[(1 : ℝ)] : Measure ℝ) 1 x < ⊤) ∧
    ∃ n : ℕ, 1 ≤ n ∧ (1 : ℝ) = (n : ℝ) ∧
      TauCeti.CountablyRectifiable n (Set.univ : Set ℝ) ∧
      ∀ᵐ x ∂(μH[(1 : ℝ)] : Measure ℝ),
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
          Module.finrank ℝ E = n ∧ ProperSpace E ∧
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ)
              E _ inferInstance ⟨x⟩ 0)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) ∧
          (∀ {Y : Type v} [MetricSpace Y] [ProperSpace Y] (y : Y) {lam : ℕ → ℝ}
            (hlam_pos : ∀ k, 0 < lam k), Tendsto lam atTop (𝓝 0) →
            Tendsto (fun k ↦
              @Metric.pointedGHDist
                (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) ℝ)
                Y _ _ ⟨x⟩ y)
              atTop (𝓝 0) →
            Nonempty {e : E ≃ᵢ Y // e 0 = y}) := by
  have hhaar : realHausdorffSpace.reference.IsAddHaarMeasure := by
    rw [reference_realHausdorffSpace, hausdorffMeasure_real]
    infer_instance
  have hmcp : realHausdorffSpace.MeasureContraction 0 1 := by
    rw [MetricMeasureSpace.measureContraction_zero_iff_finrank_le, Module.finrank_self,
      Nat.cast_one]
  have hTan_all : ∀ x : ℝ,
      Tendsto (fun lam : {c : ℝ // 0 < c} ↦
        @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ) ℝ _ _ ⟨x⟩ 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := fun x ↦
    tendsto_const_nhds.congr fun lam ↦ (pointedGHDist_rescaledReal_zero lam.1 lam.2 x).symm
  refine ⟨support_realHausdorffSpace, rfl, Or.inr ⟨le_rfl, rfl⟩, hmcp,
    Eventually.of_forall fun x ↦ ⟨ℝ, inferInstance, inferInstance, 0, hTan_all x⟩, ?_,
    1, le_rfl, Nat.cast_one.symm, countablyRectifiable_one_real_univ,
    Eventually.of_forall fun x ↦ ⟨ℝ, inferInstance, inferInstance, Module.finrank_self ℝ,
      inferInstance, hTan_all x, ?_⟩⟩
  · refine Eventually.of_forall fun x ↦ ?_
    rw [hausdorffMeasure_real, lowerBallDensity_real_volume, upperBallDensity_real_volume]
    exact ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  · intro Y _ _ y lam hlam_pos _ hlim_Y
    have hconst : ∀ k : ℕ,
        @Metric.pointedGHDist (Metric.RescaledMetric (lam k)⁻¹ (inv_pos.mpr (hlam_pos k)) ℝ)
          Y _ _ ⟨x⟩ y = Metric.pointedGHDist (0 : ℝ) y := fun k ↦ by
      have hc := Metric.pointedGHDist_congr (rescaledRealIsometryEquiv (lam k) (hlam_pos k) x)
        (IsometryEquiv.refl Y) ⟨x⟩ y
      rw [rescaledRealIsometryEquiv_basepoint] at hc
      exact hc.symm
    have hlim_const : Tendsto (fun _ : ℕ ↦ Metric.pointedGHDist (0 : ℝ) y) atTop (𝓝 0) := by
      simpa only [hconst] using hlim_Y
    have hd0 : Metric.pointedGHDist (0 : ℝ) y = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim_const
    exact (Metric.pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv (0 : ℝ) y).mp hd0

private lemma exists_zero_metricMeasureSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : Measure X} (hμ0 : μ = 0) (K N : ℝ) :
    ∃ M : MetricMeasureSpace X,
      M.reference = μ ∧ M.MeasureContraction K N ∧ M.support ≠ Set.univ := by
  let M : MetricMeasureSpace X := { reference := μ, finite_bounded := fun _ _ ↦ by simp [hμ0] }
  refine ⟨M, rfl, ?_, ?_⟩
  · rw [MetricMeasureSpace.measureContraction_iff]
    intro _ _ A _ hpos _
    simp [M, hμ0] at hpos
  · intro hsupp
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hmem : x₀ ∈ M.support := hsupp ▸ mem_univ x₀
    rw [MetricMeasureSpace.support_def] at hmem
    simp [M, hμ0] at hmem

/-- **Sharpness counterexample 1 (necessity of `M.support = Set.univ` on fractional $N$)**
(proved under standard Lean axioms): on $X = \mathbb{R}$ with $K = 0$ and $N = 3 / 2$,
$\dim_{\mathrm{H}}(\mathbb{R}) = 1 < 3 / 2$ forces $\mu_{\mathrm{H}}^{3/2} = 0$. Consequently, the
collapsed metric-measure space $M$ with `M.reference = μH[3 / 2]` satisfies `hKN`,
`M.MeasureContraction 0 (3 / 2)`, `hTan`, and `hDens` vacuously—failing *only*
`M.support = Set.univ`—while $N = 3 / 2$ is not a natural number. -/
theorem not_magnaboscoMondinoRossi_without_support :
    dimH (Set.univ : Set ℝ) = 1 ∧
    (μH[(3 / 2 : ℝ)] : Measure ℝ) = 0 ∧
    (∃ M : MetricMeasureSpace ℝ,
      M.reference = (μH[(3 / 2 : ℝ)] : Measure ℝ) ∧
      ((1 < (3 / 2 : ℝ)) ∨ ((0 : ℝ) ≤ 0 ∧ (3 / 2 : ℝ) = 1)) ∧
      M.MeasureContraction 0 (3 / 2) ∧
      (∀ᵐ x ∂(μH[(3 / 2 : ℝ)] : Measure ℝ),
        ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
          Tendsto (fun lam : {c : ℝ // 0 < c} ↦
            @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) ℝ)
              T _ _ ⟨x⟩ o)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
      (∀ᵐ x ∂(μH[(3 / 2 : ℝ)] : Measure ℝ),
        0 < lowerBallDensity (μH[(3 / 2 : ℝ)] : Measure ℝ) (3 / 2) x ∧
          upperBallDensity (μH[(3 / 2 : ℝ)] : Measure ℝ) (3 / 2) x < ⊤) ∧
      M.support ≠ Set.univ) ∧
    ¬ ∃ n : ℕ, (3 / 2 : ℝ) = (n : ℝ) := by
  have hμ0 : (μH[(3 / 2 : ℝ)] : Measure ℝ) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by rw [Module.finrank_self]; norm_num)
  obtain ⟨M, href, hmcp, hsupp_ne⟩ := exists_zero_metricMeasureSpace hμ0 0 (3 / 2)
  refine ⟨Real.dimH_univ, hμ0, ⟨M, href, Or.inl (by norm_num), hmcp, by simp [hμ0],
    by simp [hμ0], hsupp_ne⟩, ?_⟩
  rintro ⟨n, hn⟩
  have h2n : 2 * n = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 3)
  omega

/-- **Sharpness counterexample 2 (collapsed singleton `Unit` at $N = 1$)**
(proved under standard Lean axioms): `Unit` is a nonempty complete separable geodesic Borel metric
space on which $\mu_{\mathrm{H}}^1(\mathrm{univ}) = 0$, so the metric-measure space $M$ with
`M.reference = μH[1]` satisfies `M.MeasureContraction 0 1` yet fails `M.support = Set.univ`, and no
$1$-dimensional proper real normed space can arise as a pointed Gromov–Hausdorff blow-up of
`Unit`. -/
theorem not_support_eq_univ_unit_hausdorffMeasure :
    TauCeti.IsGeodesicSpace Unit ∧
    (μH[(1 : ℝ)] : Measure Unit) Set.univ = 0 ∧
    (∃ M : MetricMeasureSpace Unit,
      M.reference = (μH[(1 : ℝ)] : Measure Unit) ∧
      M.MeasureContraction 0 1 ∧
      M.support ≠ Set.univ) ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E],
      Module.finrank ℝ E = 1 → ProperSpace E →
      ¬ Tendsto (fun lam : {c : ℝ // 0 < c} ↦
          @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) Unit)
            E _ inferInstance ⟨()⟩ 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have hgeo : TauCeti.IsGeodesicSpace Unit :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ (), ⟨rfl, rfl, fun _ _ _ _ ↦ by simp⟩⟩⟩
  have hno_atoms : NullSingletonClass (μH[(1 : ℝ)] : Measure Unit) :=
    Measure.nullSingletonClass_hausdorff Unit zero_lt_one
  have hμ_univ : (μH[(1 : ℝ)] : Measure Unit) Set.univ = 0 := by
    rw [Set.univ_unique, measure_singleton]
  have hμ0 : (μH[(1 : ℝ)] : Measure Unit) = 0 := Measure.measure_univ_eq_zero.mp hμ_univ
  obtain ⟨M, href, hmcp, hsupp_ne⟩ := exists_zero_metricMeasureSpace hμ0 0 1
  refine ⟨hgeo, hμ_univ, ⟨M, href, hmcp, hsupp_ne⟩, ?_⟩
  intro E _ _ hfin hprop htend
  have : ProperSpace E := hprop
  have heq_const : ∀ lam : {c : ℝ // 0 < c},
      @Metric.pointedGHDist (Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) Unit)
        E _ inferInstance ⟨()⟩ 0 = Metric.pointedGHDist () (0 : E) := fun lam ↦ by
    let eUnit : Metric.RescaledMetric lam.1⁻¹ (inv_pos.mpr lam.2) Unit ≃ᵢ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨()⟩
        left_inv := fun a ↦ by ext
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp }
    exact (Metric.pointedGHDist_congr eUnit (IsometryEquiv.refl E) ⟨()⟩ (0 : E)).symm
  have hseq_pos : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) := fun _ ↦ by positivity
  have hseq_tend : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), hseq_pos k⟩ : {c : ℝ // 0 < c}))
      atTop (comap Subtype.val (𝓝[>] 0)) := by
    rw [tendsto_comap_iff]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hseq_pos)
  have hlim_seq : Tendsto (fun _ : ℕ ↦ Metric.pointedGHDist () (0 : E)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heq_const] using htend.comp hseq_tend
  have hd0 : Metric.pointedGHDist () (0 : E) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim_seq
  obtain ⟨⟨e, -⟩⟩ :=
    (Metric.pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv () (0 : E)).mp hd0
  have : Subsingleton E := e.toEquiv.symm.subsingleton
  have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  omega

end MeasureTheory
