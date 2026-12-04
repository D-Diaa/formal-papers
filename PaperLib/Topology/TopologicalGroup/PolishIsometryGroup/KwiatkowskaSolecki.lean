module

public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Necessity
import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Sufficiency

/-!
# The Kwiatkowska–Solecki Characterization of Polish Isometry Groups

This module proves the Kwiatkowska–Solecki characterization theorem
(`PaperLib.TopologicalGroup.kwiatkowska_solecki_isometryGroup_iff`, Theorem 1.2 of Kwiatkowska and
Solecki, *Ergodic Theory Dynam. Systems* **31** (2011), no. 2, 405–421; necessity originally
due to Gao and Kechris, *Mem. Amer. Math. Soc.* **161** (2003), no. 766, Theorem 5.4)
unconditionally under standard Lean axioms, derives its principal consequences, and proves the
accompanying Polishness transfer, positive two-element base-case realization, and non-Polish
sharpness counterexample.

## Main results

* `PaperLib.TopologicalGroup.kwiatkowska_solecki_isometryGroup_iff`: a Polish topological group
  `G : Type u` is topologically isomorphic to `PaperLib.Metric.PointwiseIsometryGroup M` for some
  locally compact separable metric space `M : Type v` if and only if $G$ satisfies
  `PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty` (stated across arbitrary universes
  `u, v`).
* `PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup`: for every locally compact
  separable metric space $M$, `PaperLib.Metric.PointwiseIsometryGroup M` satisfies Property $(*)$.
* `hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_pointwiseIsometryGroup` (in
  `PaperLib.TopologicalGroup`): any topological group $G$ topologically isomorphic (across
  arbitrary universes) to `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact
  separable metric space $M$ satisfies Property $(*)$.
* `exists_locallyCompact_separable_isometryGroup_of_hasKwiatkowskaSoleckiProperty` (in
  `PaperLib.TopologicalGroup`) realizes every Polish topological group `G : Type u` satisfying
  Property $(*)$ as `PaperLib.Metric.PointwiseIsometryGroup M` for some locally compact separable
  metric space `M : Type u`.
* `PaperLib.TopologicalGroup.exists_locallyCompact_separable_isometryGroup_in_universe`: every
  Polish topological group `G : Type u` satisfying Property $(*)$ is realized as
  `PaperLib.Metric.PointwiseIsometryGroup M` for some locally compact separable metric space
  `M : Type v` in any prescribed universe `v`.
* `not_exists_locallyCompact_separable_isometryGroup_multiplicative_lp_two` (in
  `PaperLib.TopologicalGroup`): the Polish group `Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)`
  ($(\ell^2(\mathbb{N}, \mathbb{R}), +)$) is not topologically isomorphic to
  `PaperLib.Metric.PointwiseIsometryGroup M` for any locally compact separable metric space $M$
  in any universe.
* `PaperLib.TopologicalGroup.polishSpace_of_continuousMulEquiv_pointwiseIsometryGroup`: under
  standard Lean axioms, any group topologically isomorphic to
  `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact separable metric space $M$ is
  a Polish space.
* `exists_locallyCompact_separable_isometryGroup_multiplicative_zmod_two` (in
  `PaperLib.TopologicalGroup`): under standard Lean axioms, `Multiplicative (ZMod 2)` is
  nontrivial, satisfies Property $(*)$, and is realized as
  `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact separable metric space
  `M : Type v` in every universe `v`.
* `PaperLib.TopologicalGroup.not_exists_locallyCompact_separable_isometryGroup_discreteZeroOne`:
  under standard Lean axioms,
  `PaperLib.Metric.PointwiseIsometryGroup (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool))` satisfies
  Property $(*)$ yet fails `PolishSpace` and is not topologically isomorphic to
  `PaperLib.Metric.PointwiseIsometryGroup M` for any locally compact separable metric space
  `M : Type v`.

## References

* A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  Ergodic Theory Dynam. Systems **31** (2011), no. 2, 405–421,
  DOI `10.1017/S0143385709001138`.
* S. Gao and A. S. Kechris, *On the classification of Polish metric spaces up to isometry*,
  Mem. Amer. Math. Soc. **161** (2003), no. 766, DOI `10.1090/memo/0766`.
* S. Gao, *Invariant Descriptive Set Theory*, Pure and Applied Mathematics (Boca Raton),
  vol. 293, Chapman and Hall/CRC, Boca Raton, FL, 2008, DOI `10.1201/9781584887942`,
  ISBN `978-0-429-14615-2`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalGroup

/-- **Kwiatkowska–Solecki characterization of Polish isometry groups of locally compact separable
metric spaces** across arbitrary universes `u, v`: for any Polish topological group `G : Type u`
and any universe level `v`, `G` is topologically group-isomorphic to the pointwise isometry group
$\mathrm{Iso}(M)$ (`PaperLib.Metric.PointwiseIsometryGroup M`) of some locally compact separable
metric space `M : Type v` if and only if `G` satisfies Kwiatkowska–Solecki Property $(*)$
(`PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty G`).

Verbatim published sources:
* Aleksandra Kwiatkowska and Sławomir Solecki, *"Spatial models of Boolean actions and groups of
  isometries"*, *Ergodic Theory and Dynamical Systems* **31** (2011), no. 2, 405–421, Theorem 1.2,
  DOI `10.1017/S0143385709001138`.
* Su Gao and Alexander S. Kechris, *"On the classification of Polish metric spaces up to
  isometry"*, *Memoirs of the American Mathematical Society* **161** (2003), no. 766, Theorem 5.4,
  DOI `10.1090/memo/0766`. -/
theorem kwiatkowska_solecki_isometryGroup_iff.{u, v}
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    (∃ (M : Type v) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty (G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M)) ↔
      HasKwiatkowskaSoleckiProperty G := by
  constructor
  · rintro ⟨M, hM, hLC, hSep, ⟨e⟩⟩
    let _ : MetricSpace M := hM
    exact (@PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_direct.{v}
      M hM hLC hSep).of_continuousMulEquiv e
  · exact exists_locallyCompact_separable_isometryGroup_direct.{u, v} G

end PaperLib.TopologicalGroup

namespace PaperLib.Metric

/-- **Gao–Kechris / Kwiatkowska–Solecki necessity**: for every locally compact separable metric
space $M$, the Polish group `PaperLib.Metric.PointwiseIsometryGroup M` satisfies
Kwiatkowska–Solecki Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup.{u}
    {M : Type u} [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (PointwiseIsometryGroup M) :=
  (PaperLib.TopologicalGroup.kwiatkowska_solecki_isometryGroup_iff.{u, u}
    (PointwiseIsometryGroup M)).mp
    ⟨M, inferInstance, inferInstance, inferInstance, ⟨ContinuousMulEquiv.refl _⟩⟩

end PaperLib.Metric

namespace PaperLib.TopologicalGroup

/-- Any group equipped with a topology that is topologically group-isomorphic (across arbitrary
universes) to `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact separable metric
space $M$ satisfies Kwiatkowska–Solecki Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_pointwiseIsometryGroup.{u, v}
    {G : Type u} {M : Type v} [Group G] [TopologicalSpace G]
    [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M]
    (e : G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) :
    HasKwiatkowskaSoleckiProperty G :=
  PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup.of_continuousMulEquiv e

/-- **Kwiatkowska–Solecki metric realization**: every Polish topological group $G$ satisfying
Kwiatkowska–Solecki Property $(*)$ is topologically isomorphic to
`PaperLib.Metric.PointwiseIsometryGroup M` for some locally compact separable metric space $M$. -/
theorem exists_locallyCompact_separable_isometryGroup_of_hasKwiatkowskaSoleckiProperty.{u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hG : HasKwiatkowskaSoleckiProperty G) :
    ∃ (M : Type u) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty (G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) :=
  (kwiatkowska_solecki_isometryGroup_iff.{u, u} G).mpr hG

/-- **Kwiatkowska–Solecki metric realization in an arbitrary universe**: every Polish topological
group `G : Type u` satisfying Kwiatkowska–Solecki Property $(*)$ is topologically isomorphic to
`PaperLib.Metric.PointwiseIsometryGroup M` for some locally compact separable metric space
`M : Type v` in any prescribed universe `v`. -/
theorem exists_locallyCompact_separable_isometryGroup_in_universe.{u, v}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hG : HasKwiatkowskaSoleckiProperty G) :
    ∃ (M : Type v) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty (G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) :=
  (kwiatkowska_solecki_isometryGroup_iff.{u, v} G).mpr hG

/-- Although the additive group $(\ell^2(\mathbb{N}, \mathbb{R}), +)$
(`Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)`) is a Polish abelian group, it is not topologically
isomorphic to `PaperLib.Metric.PointwiseIsometryGroup M` for any locally compact separable metric
space $M$ in any universe. -/
theorem not_exists_locallyCompact_separable_isometryGroup_multiplicative_lp_two.{u} :
    ¬ ∃ (M : Type u) (_ : MetricSpace M),
      LocallyCompactSpace M ∧ SeparableSpace M ∧
        Nonempty
          (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2) ≃ₜ*
            PaperLib.Metric.PointwiseIsometryGroup M) := by
  rintro ⟨M, hM, hLC, hSep, ⟨e⟩⟩
  let _ : MetricSpace M := hM
  exact not_hasKwiatkowskaSoleckiProperty_multiplicative_lp_two
    (@hasKwiatkowskaSoleckiProperty_of_continuousMulEquiv_pointwiseIsometryGroup _ M _ _ hM hLC
      hSep e)

/-- Under standard Lean axioms, any topological group `G : Type u` topologically group-isomorphic
to `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact separable metric space
`M : Type v` is a Polish space. -/
theorem polishSpace_of_continuousMulEquiv_pointwiseIsometryGroup.{u, v}
    {G : Type u} {M : Type v} [Group G] [TopologicalSpace G]
    [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M]
    (e : G ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) : PolishSpace G :=
  e.toHomeomorph.isClosedEmbedding.polishSpace

/-- Positive two-element base-case realization under standard Lean axioms: `Multiplicative (ZMod 2)`
is nontrivial, satisfies Kwiatkowska–Solecki Property $(*)$, and is topologically group-isomorphic
to `PaperLib.Metric.PointwiseIsometryGroup M` for a locally compact separable metric space
`M : Type v` in every universe `v`. -/
theorem exists_locallyCompact_separable_isometryGroup_multiplicative_zmod_two.{v} :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      HasKwiatkowskaSoleckiProperty (Multiplicative (ZMod 2)) ∧
      ∃ (M : Type v) (_ : MetricSpace M),
        LocallyCompactSpace M ∧ SeparableSpace M ∧
          Nonempty
            (Multiplicative (ZMod 2) ≃ₜ* PaperLib.Metric.PointwiseIsometryGroup M) := by
  let e : PaperLib.Metric.DiscreteZeroOne (ULift.{v} Bool) ≃ᵢ
      PaperLib.Metric.DiscreteZeroOne Bool :=
    { toFun := fun x ↦ .ofVal x.val.down
      invFun := fun x ↦ .ofVal (ULift.up x.val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; rw [dist_self, dist_self]
        · have hne :
              (PaperLib.Metric.DiscreteZeroOne.ofVal x.val.down :
                PaperLib.Metric.DiscreteZeroOne Bool) ≠ .ofVal y.val.down := fun h ↦
            hxy (PaperLib.Metric.DiscreteZeroOne.ext
              (ULift.ext (congrArg PaperLib.Metric.DiscreteZeroOne.val h)))
          rw [PaperLib.Metric.DiscreteZeroOne.dist_eq_one_of_ne hne,
            PaperLib.Metric.DiscreteZeroOne.dist_eq_one_of_ne hxy] }
  exact ⟨inferInstance, hasKwiatkowskaSoleckiProperty_of_locallyCompactSpace,
    PaperLib.Metric.DiscreteZeroOne (ULift.{v} Bool),
    inferInstance, inferInstance, inferInstance,
    ⟨PaperLib.Metric.pointwiseIsometryGroupDiscreteZeroOneBoolEquiv.symm.trans
      (PaperLib.Metric.PointwiseIsometryGroup.congr e).symm⟩⟩

/-- Uncountable discrete sharpness counterexample under standard Lean axioms:
`PaperLib.Metric.PointwiseIsometryGroup (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool))` satisfies
Property $(*)$, fails `PolishSpace`, and is not topologically group-isomorphic to
`PaperLib.Metric.PointwiseIsometryGroup M` for any locally compact separable metric space
`M : Type v`. -/
theorem not_exists_locallyCompact_separable_isometryGroup_discreteZeroOne.{v} :
    HasKwiatkowskaSoleckiProperty
        (PaperLib.Metric.PointwiseIsometryGroup
          (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool))) ∧
      ¬ PolishSpace
        (PaperLib.Metric.PointwiseIsometryGroup
          (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool))) ∧
      ¬ ∃ (M : Type v) (_ : MetricSpace M),
        LocallyCompactSpace M ∧ SeparableSpace M ∧
          Nonempty
            (PaperLib.Metric.PointwiseIsometryGroup
                (PaperLib.Metric.DiscreteZeroOne (ℝ × Bool)) ≃ₜ*
              PaperLib.Metric.PointwiseIsometryGroup M) :=
  ⟨PaperLib.Metric.PointwiseIsometryGroup.hasKwiatkowskaSoleckiProperty_of_discreteTopology,
    PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_of_uncountable_discrete,
    fun ⟨M, hM, hLC, hSep, ⟨e⟩⟩ ↦
      PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_of_uncountable_discrete
        (@polishSpace_of_continuousMulEquiv_pointwiseIsometryGroup _ M _ _ hM hLC hSep e)⟩

end PaperLib.TopologicalGroup
