module

public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import PaperLib.Topology.Manifold.UniformContinuousLp

import PaperLib.Meta.Megatheorem

/-!
# Koshino's Theorem on Uniformly Continuous Representatives in $L^p$

This module declares the canonical missing-pillar megatheorem
`PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph` (Koshino, 2020, *Topology Appl.* 282,
107303), establishing that on any separable locally compact Borel-regular metric measure space
$(X, d, \mu)$ whose set of atoms $\{x \in X \mid \mu(\{x\}) \neq 0\}$ is not dense in $X$, and
for any finite exponent $1 \le p < \infty$, the subspace $\mathrm{UC}(X)$
(`PaperLib.MeasureTheory.unifContLpSet μ p`) of $L^p(X, \mu)$ classes admitting a uniformly
continuous representative is homeomorphic to the countable power $(\ell_2^f)^{\mathbb{N}}$
(`ℕ → ↥(TauCeti.finiteSupportL2 ℝ)`), together with joint-hypothesis witnesses,
hypothesis-sharpness counterexamples under standard Lean axioms, and convenience corollaries:

1. **Joint-hypothesis witnesses and hypothesis-sharpness counterexamples (under standard Lean
   axioms)**:
   `PaperLib.TopologicalSpace.koshino_unifContLp_real_hypotheses` verifies all hypotheses jointly on
   $(\mathbb{R}, \mathrm{volume})$;
   `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_top` and
   `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_real_top` prove sharpness of
   $p \neq \infty$ at $p = \infty$; and
   `PaperLib.TopologicalSpace.int_count_koshino_hypotheses` with
   `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_int_count` prove sharpness of
   the atom-non-density hypothesis `¬ Dense {x | μ {x} ≠ 0}` on $(\mathbb{Z}, \mathrm{count})$;
2. **Universe-polymorphic megatheorem and `@[megatheorem_corollary]` interfaces**:
   `PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph` in arbitrary universe `Type u`,
   `PaperLib.TopologicalSpace.nonempty_unifContLpSet_homeomorph` with implicit
   space/measure/exponent binders, and
   `PaperLib.TopologicalSpace.nonempty_unifContLpSet_homeomorph_real` on
   $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

- `PaperLib.TopologicalSpace.koshino_unifContLp_real_hypotheses`: verification (under standard
  Lean axioms) of all hypotheses on $(\mathbb{R}, \mathrm{volume})$.
- `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_top`,
  `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_real_top`: sharpness (under
  standard Lean axioms) of $p \neq \infty$ showing $\mathrm{UC}(X) \not\simeq_t
  (\ell_2^f)^{\mathbb{N}}$ in $L^\infty$.
- `PaperLib.TopologicalSpace.int_count_koshino_hypotheses`,
  `PaperLib.TopologicalSpace.not_nonempty_unifContLpSet_homeomorph_int_count`: sharpness (under
  standard Lean axioms) of `¬ Dense {x | μ {x} ≠ 0}` on $(\mathbb{Z}, \mathrm{count})$ for every
  $1 \le p \le \infty$.
- `PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph`: canonical universe-polymorphic
  (`Type u`) missing-pillar megatheorem establishing
  $\mathrm{UC}(X) \simeq_t (\ell_2^f)^{\mathbb{N}}$.
- `PaperLib.TopologicalSpace.nonempty_unifContLpSet_homeomorph`,
  `PaperLib.TopologicalSpace.nonempty_unifContLpSet_homeomorph_real`: implicit-binder (`Type u`)
  and $(\mathbb{R}, \mathrm{volume})$ `@[megatheorem_corollary]` consequences.

## References

- K. Koshino, *The space consisting of uniformly continuous functions on a metric measure space with
  the $L^p$ norm*, Topology Appl. 282 (2020), 107303, DOI `10.1016/j.topol.2020.107303`.
- R. Cauty, *Les fonctions continues et les fonctions intégrables au sens de Riemann comme
  sous-espaces de $\mathcal{L}_1$*, Fund. Math. 139 (1991), no. 1, 23–36,
  DOI `10.4064/fm-139-1-23-36`.
- K. Sakai, *Topology of Infinite-Dimensional Manifolds*, Springer Monographs in Mathematics,
  Springer, 2020, DOI `10.1007/978-981-15-7575-4`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

universe u

namespace PaperLib

open MeasureTheory

namespace TopologicalSpace

/-! ### 1. Joint Witnesses and Hypothesis-Sharpness Counterexamples
(under standard Lean axioms) -/

section StandardLeanAxiomsSoundnessAndSharpness

/-- Joint non-vacuity witness on $(\mathbb{R}, \mathrm{volume})$: Lebesgue measure on $\mathbb{R}$
is a separable, locally compact, Borel-regular metric measure space whose atom set
$\{x \in \mathbb{R} \mid \mathrm{volume}(\{x\}) \neq 0\}$ is empty and hence not dense in
$\mathbb{R}$. -/
theorem koshino_unifContLp_real_hypotheses :
    SeparableSpace ℝ ∧ LocallyCompactSpace ℝ ∧ OpensMeasurableSpace ℝ ∧
      IsBorelRegularMetricMeasure (volume : Measure ℝ) ∧
      ¬ Dense {x : ℝ | (volume : Measure ℝ) {x} ≠ 0} := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    isBorelRegularMetricMeasure_real_volume, ?_⟩
  have hempty : {x : ℝ | (volume : Measure ℝ) {x} ≠ 0} = ∅ := by
    ext x
    simp
  rw [hempty]
  intro hd
  exact Set.notMem_empty (0 : ℝ) (by simpa using hd (0 : ℝ))

/-- Sharpness (under standard Lean axioms) of $p \neq \infty$: under `Measure.IsOpenPosMeasure μ`,
the $L^\infty$ subspace `PaperLib.MeasureTheory.unifContLpSet μ ∞` is completely metrizable and
therefore not homeomorphic to $(\ell_2^f)^{\mathbb{N}}$. -/
theorem not_nonempty_unifContLpSet_homeomorph_top
    {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] :
    ¬ Nonempty (↥(unifContLpSet μ ∞) ≃ₜ (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) := by
  rintro ⟨e⟩
  have hCM : IsCompletelyMetrizableSpace ↥(unifContLpSet μ ∞) :=
    isCompletelyMetrizableSpace_unifContLpSet_top μ
  exact not_isCompletelyMetrizableSpace_pi_nat_finiteSupportL2
    (e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace)

/-- Concrete sharpness (under standard Lean axioms) of $p \neq \infty$ on
$(\mathbb{R}, \mathrm{volume})$: every spatial and measure-theoretic hypothesis of
`PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph` holds on
$(\mathbb{R}, \mathrm{volume})$, yet at $p = \infty$ the subspace
`PaperLib.MeasureTheory.unifContLpSet volume ∞` is not homeomorphic to
$(\ell_2^f)^{\mathbb{N}}$. -/
theorem not_nonempty_unifContLpSet_homeomorph_real_top :
    ¬ Nonempty (↥(unifContLpSet (volume : Measure ℝ) ∞) ≃ₜ
      (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) :=
  not_nonempty_unifContLpSet_homeomorph_top (volume : Measure ℝ)

/-- Verification that $(\mathbb{Z}, \mathrm{count})$ satisfies every spatial, topological, and
Borel-regular metric measure hypothesis of
`PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph` except `¬ Dense {x | μ {x} ≠ 0}`
(since every integer has counting measure $1$). -/
theorem int_count_koshino_hypotheses :
    SeparableSpace ℤ ∧ LocallyCompactSpace ℤ ∧ OpensMeasurableSpace ℤ ∧
      IsBorelRegularMetricMeasure (Measure.count : Measure ℤ) ∧
      Dense {x : ℤ | (Measure.count : Measure ℤ) {x} ≠ 0} := by
  have hopen_pos : (Measure.count : Measure ℤ).IsOpenPosMeasure :=
    ⟨fun U _ hUne ↦ Measure.count_ne_zero hUne⟩
  have hbr : IsBorelRegularMetricMeasure (Measure.count : Measure ℤ) := by
    refine isBorelRegularMetricMeasure_of_borelSpace (Measure.count : Measure ℤ)
      fun n r _ ↦ ?_
    have hsub : Metric.ball n r ⊆ Set.Icc (n - ⌈r⌉) (n + ⌈r⌉) := fun m hm ↦ by
      rw [Metric.mem_ball, Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hm
      have hle : ((|m - n| : ℤ) : ℝ) ≤ (⌈r⌉ : ℝ) := hm.le.trans (Int.le_ceil r)
      have hle' : |m - n| ≤ ⌈r⌉ := by exact_mod_cast hle
      rw [abs_le] at hle'
      exact ⟨by omega, by omega⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.count_apply_finite _ (Set.finite_Icc _ _)]
    exact ENNReal.natCast_lt_top _
  have hd : Dense {x : ℤ | (Measure.count : Measure ℤ) {x} ≠ 0} := by
    have huniv : {x : ℤ | (Measure.count : Measure ℤ) {x} ≠ 0} = Set.univ := by
      ext n
      simp
    rw [huniv]
    exact dense_univ
  exact ⟨inferInstance, inferInstance, inferInstance, hbr, hd⟩

/-- Sharpness (under standard Lean axioms) of `¬ Dense {x | μ {x} ≠ 0}`: on
$(\mathbb{Z}, \mathrm{count})$, every other hypothesis of
`PaperLib.TopologicalSpace.koshino_unifContLp_homeomorph` holds, yet for every $1 \le p \le \infty$,
`PaperLib.MeasureTheory.unifContLpSet Measure.count p` is completely metrizable and hence not
homeomorphic to $(\ell_2^f)^{\mathbb{N}}$. -/
theorem not_nonempty_unifContLpSet_homeomorph_int_count (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ Nonempty (↥(unifContLpSet (Measure.count : Measure ℤ) p) ≃ₜ
      (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) := by
  rintro ⟨e⟩
  have hCM : IsCompletelyMetrizableSpace ↥(unifContLpSet (Measure.count : Measure ℤ) p) :=
    isCompletelyMetrizableSpace_unifContLpSet_int_count p
  exact not_isCompletelyMetrizableSpace_pi_nat_finiteSupportL2
    (e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace)

end StandardLeanAxiomsSoundnessAndSharpness

/-! ### 2. Canonical Megatheorem and Corollaries -/

section MegatheoremAndCorollaries

/-- **Koshino's Theorem on Uniformly Continuous Functions in $L^p$** (Koshino, 2020,
*Topology Appl.* 282, 107303, Main Theorem, generalizing Cauty, 1991, *Fund. Math.* 139, 23–36):
for every separable locally compact Borel-regular metric measure space `(X, d, μ)` in `Type u`
whose set of atoms `{x : X | μ {x} ≠ 0}` is not dense in `X`, and every finite exponent `1 ≤ p < ∞`,
the subspace `PaperLib.MeasureTheory.unifContLpSet μ p` of `Lp ℝ p μ` classes admitting a uniformly
continuous representative is homeomorphic to `(ℕ → ↥(TauCeti.finiteSupportL2 ℝ))`
($(\ell_2^f)^{\mathbb{N}}$). -/
megatheorem koshino_unifContLp_homeomorph
    (X : Type u) [MetricSpace X] [SeparableSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsBorelRegularMetricMeasure μ]
    (hnd : ¬ Dense {x : X | μ {x} ≠ 0})
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Nonempty (↥(unifContLpSet μ p) ≃ₜ (ℕ → ↥(TauCeti.finiteSupportL2 ℝ)))

/-- **Implicit-binder Koshino corollary**: on any separable locally compact Borel-regular metric
measure space `(X, d, μ)` in `Type u` whose atom set `{x : X | μ {x} ≠ 0}` is not dense in `X`,
and for any `1 ≤ p < ∞`, `↥(PaperLib.MeasureTheory.unifContLpSet μ p)` is homeomorphic to
`(ℕ → ↥(TauCeti.finiteSupportL2 ℝ))` ($(\ell_2^f)^{\mathbb{N}}$). -/
@[megatheorem_corollary]
theorem nonempty_unifContLpSet_homeomorph
    {X : Type u} [MetricSpace X] [SeparableSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ]
    (hnd : ¬ Dense {x : X | μ {x} ≠ 0})
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Nonempty (↥(unifContLpSet μ p) ≃ₜ (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) :=
  koshino_unifContLp_homeomorph X μ hnd p hp

/-- **Concrete Euclidean corollary**: on $(\mathbb{R}, \mathrm{volume})$ and for any
$1 \le p < \infty$, `↥(PaperLib.MeasureTheory.unifContLpSet (volume : Measure ℝ) p)` is
homeomorphic to $(\ell_2^f)^{\mathbb{N}}$ (`ℕ → ↥(TauCeti.finiteSupportL2 ℝ)`). -/
@[megatheorem_corollary]
theorem nonempty_unifContLpSet_homeomorph_real
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Nonempty (↥(unifContLpSet (volume : Measure ℝ) p) ≃ₜ
      (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) := by
  have : IsBorelRegularMetricMeasure (volume : Measure ℝ) :=
    isBorelRegularMetricMeasure_real_volume
  exact nonempty_unifContLpSet_homeomorph koshino_unifContLp_real_hypotheses.2.2.2.2 hp

end MegatheoremAndCorollaries

end TopologicalSpace

end PaperLib
