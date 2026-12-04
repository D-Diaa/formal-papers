module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.MetricSpace.Plastic.Basic

import PaperLib.Topology.MetricSpace.Plastic.StrictContraction

/-!
# Non-Plasticity of Countable Dense Subsets of ℝ and Continuum Hypothesis Consequences

This module establishes the Banakh–Mazurenko–Zavarzina non-plasticity theorem for countable dense
subsets of the real line $\mathbb{R}$, its specialization to $\mathbb{Q}$, its set-theoretic
consequence under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), and the discrete
integer-lattice witness showing that the density hypothesis is essential.

Every countable dense subset $D \subseteq \mathbb{R}$ admits an order automorphism
$e : \text{`↥D`} \simeqo \text{`↥D`}$ strictly contracting all nonzero pairwise distances
(`Real.exists_strictContraction_orderIso_of_countable_dense`). Because $e$ is a non-expansive
bijection on `↥D` and density supplies at least two distinct points in $D$, `↥D` fails to be
plastic (`Metric.not_isPlastic_of_countable_dense_real`,
`Metric.not_isPlasticSet_of_countable_dense_real`). In particular, $\mathbb{Q}$ is not plastic
both as an intrinsic metric space (`Metric.not_isPlastic_rat`) and as a subset of $\mathbb{R}$
(`Metric.not_isPlasticSet_rat_range`).

Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), every subset $X \subseteq \mathbb{R}$
of cardinality $|X| < \mathfrak{c}$ satisfies $|X| < \aleph_1$ and is therefore countable
(`Metric.countable_of_mk_lt_continuum_of_continuumHypothesis`); consequently, no dense subset
$X \subseteq \mathbb{R}$ with $|X| < \mathfrak{c}$ is plastic
(`Metric.not_isPlastic_of_dense_card_lt_continuum_of_continuumHypothesis`,
`Metric.not_isPlasticSet_of_dense_card_lt_continuum_of_continuumHypothesis`). Both hypotheses on
$D \subseteq \mathbb{R}$ are essential: the countable non-dense subset
$\mathrm{range}(\mathbb{Z} \to \mathbb{R}) \subseteq \mathbb{R}$ is isometric to $\mathbb{Z}$ and
hence plastic (`Metric.isPlastic_range_int`, `Metric.isPlasticSet_range_int`), showing that
density cannot be omitted, while in a compact ambient metric space such as $[0, 1]$ the dense
improper subset $[0, 1]$ is uncountable and plastic (`Metric.IsPlastic.of_compactSpace`,
`Metric.isPlasticSet_Icc`), showing that ambient non-compactness and countability are likewise
indispensable.

## Main declarations

- `Metric.not_isPlastic_of_countable_dense_real`,
  `Metric.not_isPlasticSet_of_countable_dense_real`: no countable dense subset
  $D \subseteq \mathbb{R}$ is plastic.
- `Metric.not_isPlastic_rat`, `Metric.not_isPlasticSet_rat_range`: the rational numbers
  $\mathbb{Q}$ and their cast range in $\mathbb{R}$ are not plastic.
- `Metric.countable_of_mk_lt_continuum_of_continuumHypothesis`: under
  `Cardinal.ContinuumHypothesis`, every subset $X \subseteq \mathbb{R}$ with
  $\mathrm{mk}(\text{`↥X`}) < \mathfrak{c}$ is countable.
- `Metric.not_isPlastic_of_dense_card_lt_continuum_of_continuumHypothesis`,
  `Metric.not_isPlasticSet_of_dense_card_lt_continuum_of_continuumHypothesis`: under
  `Cardinal.ContinuumHypothesis`, no dense subset $X \subseteq \mathbb{R}$ of cardinality strictly
  below $\mathfrak{c}$ is plastic.
- `Metric.isPlastic_range_int`, `Metric.isPlasticSet_range_int`: the countable non-dense subset
  $\mathrm{range}(\mathbb{Z} \to \mathbb{R}) \subseteq \mathbb{R}$ is plastic, witnessing sharpness
  of the density hypothesis.
-/

@[expose] public section

open Function Set

namespace Metric

open PaperLib.Metric

/-! ### Non-plasticity of countable dense subsets of ℝ and of ℚ -/

section CountableDense

private lemma not_isPlastic_of_strictContraction_equiv {X : Type*} [PseudoMetricSpace X]
    (e : X ≃ X) (he : ∀ x y : X, x ≠ y → dist (e x) (e y) < dist x y)
    {x y : X} (hxy : x ≠ y) : ¬ IsPlastic X := by
  intro hP
  have hne : ∀ a b : X, dist (e a) (e b) ≤ dist a b := fun a b ↦ by
    rcases eq_or_ne a b with rfl | hab
    · simp
    · exact (he a b hab).le
  exact (he x y hxy).ne (hP e e.bijective hne x y)

/-- **Banakh–Mazurenko–Zavarzina non-plasticity theorem on $\mathbb{R}$** (subtype form): if
$D \subseteq \mathbb{R}$ is countable and dense in $\mathbb{R}$, then `↥D` equipped with the
induced metric is not plastic. -/
theorem not_isPlastic_of_countable_dense_real {D : Set ℝ} (hc : D.Countable) (hd : Dense D) :
    ¬ IsPlastic ↥D := by
  obtain ⟨e, he⟩ := Real.exists_strictContraction_orderIso_of_countable_dense hc hd
  obtain ⟨x, hxIoo, hxD⟩ :=
    hd.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  obtain ⟨y, hyIoo, hyD⟩ :=
    hd.inter_open_nonempty (Set.Ioo (1 : ℝ) 2) isOpen_Ioo (Set.nonempty_Ioo.mpr one_lt_two)
  have hxy : (⟨x, hxD⟩ : ↥D) ≠ ⟨y, hyD⟩ := fun h ↦
    (hxIoo.2.trans hyIoo.1).ne (congrArg Subtype.val h)
  exact not_isPlastic_of_strictContraction_equiv e.toEquiv he hxy

/-- **Banakh–Mazurenko–Zavarzina non-plasticity theorem on $\mathbb{R}$** (subset form): no
countable dense subset $D \subseteq \mathbb{R}$ is a plastic subset of $\mathbb{R}$. -/
theorem not_isPlasticSet_of_countable_dense_real {D : Set ℝ} (hc : D.Countable) (hd : Dense D) :
    ¬ IsPlasticSet D := by
  rw [isPlasticSet_iff]
  exact not_isPlastic_of_countable_dense_real hc hd

/-- The metric space $\mathbb{Q}$ of rational numbers is not plastic. -/
theorem not_isPlastic_rat : ¬ IsPlastic ℚ := by
  obtain ⟨e, he⟩ := Real.exists_strictContraction_orderIso_rat
  exact not_isPlastic_of_strictContraction_equiv e.toEquiv he (zero_ne_one' ℚ)

/-- The subset $\mathrm{range}(\mathbb{Q} \to \mathbb{R}) \subseteq \mathbb{R}$ of rational real
numbers is not a plastic subset of $\mathbb{R}$. -/
theorem not_isPlasticSet_rat_range : ¬ IsPlasticSet (Set.range ((↑) : ℚ → ℝ)) :=
  not_isPlasticSet_of_countable_dense_real (Set.countable_range ((↑) : ℚ → ℝ)) Rat.denseRange_cast

end CountableDense

/-! ### Continuum Hypothesis consequence for dense subsets of ℝ below the continuum -/

section ContinuumHypothesis

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), every subset
$X \subseteq \mathbb{R}$ whose cardinality is strictly smaller than the continuum $\mathfrak{c}$ is
countable. -/
theorem countable_of_mk_lt_continuum_of_continuumHypothesis (hch : Cardinal.ContinuumHypothesis)
    {X : Set ℝ} (hcard : Cardinal.mk ↥X < Cardinal.continuum) : X.Countable := by
  rw [Cardinal.continuumHypothesis_iff.mp hch] at hcard
  have hle : Cardinal.mk ↥X ≤ Cardinal.aleph0 :=
    not_lt.mp (mt Cardinal.aleph_one_le_iff.mpr hcard.not_ge)
  exact Cardinal.le_aleph0_iff_set_countable.mp hle

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), no dense subset
$X \subseteq \mathbb{R}$ of cardinality $|X| < \mathfrak{c}$ is plastic in the subspace metric. -/
theorem not_isPlastic_of_dense_card_lt_continuum_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) {X : Set ℝ} (hd : Dense X)
    (hcard : Cardinal.mk ↥X < Cardinal.continuum) : ¬ IsPlastic ↥X :=
  not_isPlastic_of_countable_dense_real
    (countable_of_mk_lt_continuum_of_continuumHypothesis hch hcard) hd

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), no dense subset
$X \subseteq \mathbb{R}$ of cardinality $|X| < \mathfrak{c}$ is a plastic subset of
$\mathbb{R}$. -/
theorem not_isPlasticSet_of_dense_card_lt_continuum_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) {X : Set ℝ} (hd : Dense X)
    (hcard : Cardinal.mk ↥X < Cardinal.continuum) : ¬ IsPlasticSet X :=
  not_isPlasticSet_of_countable_dense_real
    (countable_of_mk_lt_continuum_of_continuumHypothesis hch hcard) hd

end ContinuumHypothesis

/-! ### Sharpness of the density hypothesis -/

section Sharpness

/-- The subtype `↥(Set.range ((↑) : ℤ → ℝ))` of integer-valued real numbers equipped with the
induced Euclidean metric is plastic, via its canonical isometric equivalence with $\mathbb{Z}$. -/
theorem isPlastic_range_int : IsPlastic ↥(Set.range ((↑) : ℤ → ℝ)) := by
  let e : ℤ ≃ᵢ ↥(Set.range ((↑) : ℤ → ℝ)) :=
    { toEquiv := Equiv.ofInjective ((↑) : ℤ → ℝ) Int.cast_injective
      isometry_toFun := Isometry.of_dist_eq fun m n ↦ by
        simp [Subtype.dist_eq, Equiv.ofInjective_apply] }
  exact (PaperLib.IsometryEquiv.isPlastic_iff e).mp isPlastic_int

/-- The countable non-dense subset $\mathrm{range}(\mathbb{Z} \to \mathbb{R}) \subseteq \mathbb{R}$
is a plastic subset of $\mathbb{R}$, showing that the density hypothesis `Dense D` in
`Metric.not_isPlastic_of_countable_dense_real` and
`Metric.not_isPlasticSet_of_countable_dense_real` (as well as `Dense X` in the Continuum Hypothesis
corollaries) cannot be omitted. -/
theorem isPlasticSet_range_int : IsPlasticSet (Set.range ((↑) : ℤ → ℝ)) :=
  isPlastic_range_int

end Sharpness

end Metric
