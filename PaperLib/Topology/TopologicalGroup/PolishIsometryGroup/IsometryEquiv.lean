module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic
public import TauCeti.Topology.MetricSpace.Isometry.Group

import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.KwiatkowskaSolecki

/-!
# Topological Group Equivalence Between `PointwiseIsometryGroup M` and `M ≃ᵢ M`

For any pseudo-metric space $M$, surjective isometries are $1$-Lipschitz and therefore form an
equicontinuous family on $M$. By the equicontinuity direction of the Arzelà–Ascoli theorem
(`IsometryEquiv.isInducing_coe`), the compact-open topology placed on `M ≃ᵢ M` in
`TauCeti.Topology.MetricSpace.Isometry.Group` coincides with the topology of pointwise convergence
on `PaperLib.Metric.PointwiseIsometryGroup M`.

This module packages that identification as a canonical topological group isomorphism
`PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv` and transfers both the
Polish / Property $(*)$ theory (proved under standard Lean axioms: Polishness for complete
separable and locally compact separable metric spaces, proper and discrete base cases, and
uncountable-discrete and rational sharpness counterexamples) and the `@[megatheorem_corollary]`
consequences of the Kwiatkowska–Solecki characterization directly onto the canonical carrier
`M ≃ᵢ M`.

## Main declarations

- `PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv`: canonical topological
  group isomorphism `PaperLib.Metric.PointwiseIsometryGroup M ≃ₜ* (M ≃ᵢ M)`.
- `PaperLib.IsometryEquiv.polishSpace_of_completeSpace`, `PaperLib.IsometryEquiv.instPolishSpace`:
  Polishness of `M ≃ᵢ M` when $M$ is a complete separable or locally compact separable metric space.
- `PaperLib.IsometryEquiv.locallyCompactSpace_of_properSpace`,
  `PaperLib.IsometryEquiv.hasKwiatkowskaSoleckiProperty_of_properSpace`,
  `PaperLib.IsometryEquiv.hasKwiatkowskaSoleckiProperty_of_discreteTopology`: local compactness
  and Kwiatkowska–Solecki Property $(*)$ base cases on `M ≃ᵢ M` (under standard Lean axioms).
- `PaperLib.IsometryEquiv.not_polishSpace_discreteZeroOne`,
  `PaperLib.IsometryEquiv.not_polishSpace_of_uncountable_discrete`,
  `PaperLib.IsometryEquiv.not_polishSpace_rat`: hypothesis-sharpness counterexamples (under
  standard Lean axioms) on `M ≃ᵢ M`.
- `PaperLib.TopologicalGroup.kwiatkowska_solecki_isometryEquiv_iff`,
  `PaperLib.IsometryEquiv.hasKwiatkowskaSoleckiProperty`,
  `hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_isometryEquiv`,
  `exists_locallyCompact_separable_isometryEquiv_of_hasKwiatkowskaSoleckiProperty`,
  `not_exists_locallyCompact_separable_isometryEquiv_multiplicative_lp_two` (in
  `PaperLib.TopologicalGroup`): `@[megatheorem_corollary]` forms of the Kwiatkowska–Solecki
  characterization and its corollaries on `M ≃ᵢ M`.

## References

- A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  *Ergodic Theory Dynam. Systems* **31** (2011), no. 2, 405–421,
  DOI `10.1017/S0143385709001138`.
- S. Gao and A. S. Kechris, *On the classification of Polish metric spaces up to isometry*,
  *Mem. Amer. Math. Soc.* **161** (2003), no. 766, DOI `10.1090/memo/0766`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman and Hall/CRC (2008),
  DOI `10.1201/9781584887942`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York (1995),
  DOI `10.1007/978-1-4612-4190-4`.
-/

public section

open TopologicalSpace

/-! ### Part A: Equivalence (under standard Lean axioms), Polishness, Base Cases, and Sharpness
  Counterexamples -/

namespace PaperLib.Metric.PointwiseIsometryGroup

/-- Canonical topological group isomorphism identifying `PaperLib.Metric.PointwiseIsometryGroup M`
(endowed with the topology of pointwise convergence on $M$) with `M ≃ᵢ M` (endowed with the
compact-open topology), sending `g` to `g.toIsometryEquiv` with inverse `ofIsometryEquiv`. -/
def continuousMulEquivIsometryEquiv (M : Type*) [PseudoMetricSpace M] :
    PointwiseIsometryGroup M ≃ₜ* (M ≃ᵢ M) where
  __ := toIsometryEquivMulEquiv
  continuous_toFun :=
    IsometryEquiv.isInducing_coe.continuous_iff.mpr isInducing_coeFn.continuous
  continuous_invFun :=
    isInducing_coeFn.continuous_iff.mpr IsometryEquiv.isInducing_coe.continuous

@[simp, grind =]
lemma continuousMulEquivIsometryEquiv_apply {M : Type*} [PseudoMetricSpace M]
    (g : PointwiseIsometryGroup M) :
    continuousMulEquivIsometryEquiv M g = g.toIsometryEquiv := by
  rfl

@[simp, grind =]
lemma continuousMulEquivIsometryEquiv_symm_apply {M : Type*} [PseudoMetricSpace M]
    (e : M ≃ᵢ M) :
    (continuousMulEquivIsometryEquiv M).symm e = ofIsometryEquiv e := by
  rfl

/-- Coercion of `continuousMulEquivIsometryEquiv M` to a multiplicative equivalence is
`toIsometryEquivMulEquiv`. -/
@[simp, grind =]
lemma coe_toMulEquiv_continuousMulEquivIsometryEquiv (M : Type*) [PseudoMetricSpace M] :
    (continuousMulEquivIsometryEquiv M : PointwiseIsometryGroup M ≃* (M ≃ᵢ M)) =
      toIsometryEquivMulEquiv := by
  rfl

/-- Coercion of `(continuousMulEquivIsometryEquiv M).symm` to a multiplicative equivalence is
`toIsometryEquivMulEquiv.symm`. -/
@[simp, grind =]
lemma coe_toMulEquiv_continuousMulEquivIsometryEquiv_symm (M : Type*) [PseudoMetricSpace M] :
    ((continuousMulEquivIsometryEquiv M).symm : (M ≃ᵢ M) ≃* PointwiseIsometryGroup M) =
      toIsometryEquivMulEquiv.symm := by
  rfl

/-- Function coercion of `continuousMulEquivIsometryEquiv M` is `toIsometryEquiv`. -/
lemma coe_continuousMulEquivIsometryEquiv (M : Type*) [PseudoMetricSpace M] :
    ⇑(continuousMulEquivIsometryEquiv M) = toIsometryEquiv := by
  rfl

/-- Function coercion of `(continuousMulEquivIsometryEquiv M).symm` is `ofIsometryEquiv`. -/
lemma coe_continuousMulEquivIsometryEquiv_symm (M : Type*) [PseudoMetricSpace M] :
    ⇑(continuousMulEquivIsometryEquiv M).symm = ofIsometryEquiv := by
  rfl

end PaperLib.Metric.PointwiseIsometryGroup

namespace PaperLib.IsometryEquiv

/-- When $M$ is a complete separable metric space, the isometry group `M ≃ᵢ M` (equipped with the
compact-open, equivalently pointwise, topology) is a Polish space. -/
theorem polishSpace_of_completeSpace {M : Type*} [MetricSpace M] [CompleteSpace M]
    [SeparableSpace M] : PolishSpace (M ≃ᵢ M) :=
  (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv M).symm.toHomeomorph
    |>.isClosedEmbedding.polishSpace

/-- When $M$ is a locally compact separable metric space, the isometry group `M ≃ᵢ M` is a Polish
space. -/
scoped instance instPolishSpace {M : Type*} [MetricSpace M] [LocallyCompactSpace M]
    [SeparableSpace M] : PolishSpace (M ≃ᵢ M) :=
  (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv M).symm.toHomeomorph
    |>.isClosedEmbedding.polishSpace

/-- For every proper metric space $M$, the isometry group `M ≃ᵢ M` is locally compact. -/
theorem locallyCompactSpace_of_properSpace {M : Type*} [MetricSpace M] [ProperSpace M] :
    LocallyCompactSpace (M ≃ᵢ M) := by
  have : LocallyCompactSpace (PaperLib.Metric.PointwiseIsometryGroup M) :=
    PaperLib.Metric.locallyCompactSpace_pointwiseIsometryGroup_of_properSpace
  exact
    (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv M).symm.toHomeomorph
      |>.isClosedEmbedding.locallyCompactSpace

/-- For every proper metric space $M$, the isometry group `M ≃ᵢ M` satisfies Kwiatkowska–Solecki
Property $(*)$ unconditionally under standard Lean axioms. -/
theorem hasKwiatkowskaSoleckiProperty_of_properSpace {M : Type*} [MetricSpace M] [ProperSpace M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (M ≃ᵢ M) :=
  PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_of_properSpace
    |>.of_continuousMulEquiv
      (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv M).symm

/-- For every metric space $M$ carrying the discrete topology, the isometry group `M ≃ᵢ M`
satisfies Kwiatkowska–Solecki Property $(*)$ unconditionally under standard Lean axioms. -/
theorem hasKwiatkowskaSoleckiProperty_of_discreteTopology {M : Type*} [MetricSpace M]
    [DiscreteTopology M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (M ≃ᵢ M) :=
  PaperLib.Metric.PointwiseIsometryGroup.hasKwiatkowskaSoleckiProperty_of_discreteTopology
    |>.of_continuousMulEquiv
      (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv M).symm

/-- For any uncountable type `α`, the isometry group `PaperLib.Metric.DiscreteZeroOne α ≃ᵢ
PaperLib.Metric.DiscreteZeroOne α` of the `{0, 1}`-discrete metric space is not a Polish space. -/
theorem not_polishSpace_discreteZeroOne {α : Type*} [Uncountable α] :
    ¬ PolishSpace
      (PaperLib.Metric.DiscreteZeroOne α ≃ᵢ PaperLib.Metric.DiscreteZeroOne α) := fun hP ↦ by
  have : PolishSpace
      (PaperLib.Metric.DiscreteZeroOne α ≃ᵢ PaperLib.Metric.DiscreteZeroOne α) := hP
  exact PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_discreteZeroOne
    (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv
      (PaperLib.Metric.DiscreteZeroOne α)).toHomeomorph.isClosedEmbedding.polishSpace

/-- **Sharpness counterexample** (dropping `SeparableSpace`): on the locally compact complete
discrete metric space `PaperLib.Metric.DiscreteZeroOne (ℝ × Bool)`, the isometry group `M ≃ᵢ M`
is not a Polish space. -/
theorem not_polishSpace_of_uncountable_discrete :
    ¬ PolishSpace
      (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool) ≃ᵢ
        PaperLib.Metric.DiscreteZeroOne (ℝ × Bool)) :=
  fun hP ↦ by
    have : PolishSpace
        (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool) ≃ᵢ
          PaperLib.Metric.DiscreteZeroOne (ℝ × Bool)) := hP
    exact PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_of_uncountable_discrete
      (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv
        (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool))).toHomeomorph.isClosedEmbedding.polishSpace

/-- **Sharpness counterexample** (dropping `LocallyCompactSpace` and `CompleteSpace`): on the
separable metric space `ℚ`, the isometry group `ℚ ≃ᵢ ℚ` is second-countable and Hausdorff yet not
a Polish space. -/
theorem not_polishSpace_rat : ¬ PolishSpace (ℚ ≃ᵢ ℚ) := fun hP ↦ by
  have : PolishSpace (ℚ ≃ᵢ ℚ) := hP
  exact PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_rat
    (PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv
      ℚ).toHomeomorph.isClosedEmbedding.polishSpace

end PaperLib.IsometryEquiv

/-! ### Part B: Kwiatkowska–Solecki Corollaries on `M ≃ᵢ M` -/

namespace PaperLib.TopologicalGroup

/-- **Kwiatkowska–Solecki characterization of Polish isometry groups of locally compact separable
metric spaces** (Kwiatkowska and Solecki, 2011; forward direction after Gao and Kechris, 2003),
stated on canonical isometric self-equivalences `M ≃ᵢ M`: a Polish topological group $G$ is
topologically group-isomorphic to `M ≃ᵢ M` for some locally compact separable metric space $M$ if
and only if $G$ satisfies Kwiatkowska–Solecki Property $(*)$
(`PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty G`). -/
@[megatheorem_corollary]
theorem kwiatkowska_solecki_isometryEquiv_iff.{u}
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    (∃ (M : Type u) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧ Nonempty (G ≃ₜ* (M ≃ᵢ M))) ↔
      HasKwiatkowskaSoleckiProperty G := by
  rw [← kwiatkowska_solecki_isometryGroup_iff.{u, u} G]
  refine exists_congr fun M ↦ exists_congr fun hM ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  let eM : @PaperLib.Metric.PointwiseIsometryGroup M hM.toPseudoMetricSpace ≃ₜ* (M ≃ᵢ M) :=
    @PaperLib.Metric.PointwiseIsometryGroup.continuousMulEquivIsometryEquiv
      M hM.toPseudoMetricSpace
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans eM.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans eM⟩⟩

end PaperLib.TopologicalGroup

namespace PaperLib.IsometryEquiv

/-- **Gao–Kechris / Kwiatkowska–Solecki necessity**: for every locally compact separable metric
space $M$, the Polish isometry group `M ≃ᵢ M` satisfies Kwiatkowska–Solecki Property $(*)$. -/
@[megatheorem_corollary]
theorem hasKwiatkowskaSoleckiProperty.{u}
    {M : Type u} [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (M ≃ᵢ M) :=
  (PaperLib.TopologicalGroup.kwiatkowska_solecki_isometryEquiv_iff.{u} (M ≃ᵢ M)).mp
    ⟨M, inferInstance, inferInstance, inferInstance, ⟨ContinuousMulEquiv.refl _⟩⟩

end PaperLib.IsometryEquiv

namespace PaperLib.TopologicalGroup

/-- Any group equipped with a topology that is topologically group-isomorphic (across arbitrary
universes) to `M ≃ᵢ M` for a locally compact separable metric space $M$ satisfies
Kwiatkowska–Solecki Property $(*)$. -/
@[megatheorem_corollary]
theorem hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_isometryEquiv.{u, v}
    {G : Type u} {M : Type v} [Group G] [TopologicalSpace G]
    [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M]
    (e : G ≃ₜ* (M ≃ᵢ M)) :
    HasKwiatkowskaSoleckiProperty G :=
  PaperLib.IsometryEquiv.hasKwiatkowskaSoleckiProperty.of_continuousMulEquiv e

/-- **Kwiatkowska–Solecki metric realization**: every Polish topological group $G$ satisfying
Kwiatkowska–Solecki Property $(*)$ is topologically group-isomorphic to `M ≃ᵢ M` for some locally
compact separable metric space $M$. -/
@[megatheorem_corollary]
theorem exists_locallyCompact_separable_isometryEquiv_of_hasKwiatkowskaSoleckiProperty.{u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hG : HasKwiatkowskaSoleckiProperty G) :
    ∃ (M : Type u) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧ Nonempty (G ≃ₜ* (M ≃ᵢ M)) :=
  (kwiatkowska_solecki_isometryEquiv_iff.{u} G).mpr hG

/-- Although the additive group $(\ell^2(\mathbb{N}, \mathbb{R}), +)$
(`Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)`) is a Polish abelian group, it is not topologically
group-isomorphic to `M ≃ᵢ M` for any locally compact separable metric space $M$ in any universe. -/
@[megatheorem_corollary]
theorem not_exists_locallyCompact_separable_isometryEquiv_multiplicative_lp_two.{u} :
    ¬ ∃ (M : Type u) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2) ≃ₜ* (M ≃ᵢ M)) := by
  rintro ⟨M, hM, hLC, hSep, ⟨e⟩⟩
  exact not_hasKwiatkowskaSoleckiProperty_multiplicative_lp_two
    (@hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_isometryEquiv _ M _ _ hM hLC hSep e)

end PaperLib.TopologicalGroup
