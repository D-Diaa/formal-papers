/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LieApproximation

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclideanStructure

/-!
# Structure Theory of Hausdorff Locally Compact Abelian Groups

Canonical assembly module synthesizing the structure theory of Hausdorff locally compact abelian
(LCA) groups, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Locally Euclidean classification and smooth Lie structure**: every locally Euclidean Hausdorff
   LCA group `G` admits a finite-dimensional smooth real Lie group structure, has no small
   subgroups, and splits topologically and multiplicatively as `ℝ^m × 𝕋^n × (G ⧸ G^\circ)` (hence
   as `ℝ^m × 𝕋^n × D` with `D` discrete, and `ℝ^m × 𝕋^n` when `G` is connected).
2. **Compact generation and Pontryagin duality**: compact generation of `G` is characterized by a
   compact generating neighborhood of `1`, is equivalent to local Euclideanity of
   `PontryaginDual G`, is inherited by closed subgroups and continuous quotients, and together with
   local Euclideanity of `G` characterizes elementary abelian Lie groups `ℝ^m × 𝕋^n × ℤ^k × F`.
3. **Annihilator duality and compact-open lattice identities**: double annihilators satisfy
   `H^{⊥⊥} = H` and `Γ^{⊥⊥} = Γ` for closed subgroups, quotient and subgroup duals identify with
   annihilators and dual quotients, character restriction is surjective, compactness and openness
   interchange under duality, and `(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥` / `(U₁ ⊓ U₂)^⊥ = U₁^⊥ ⊔ U₂^⊥`.
4. **Filtered colimit exhaustion and dual-CG inverse limit**: `G` is the directed union and
   final-topology colimit of `CompactlyGeneratedOpenSubgroup G` (`CG(G)`), and is isomorphic to
   the cofiltered inverse limit `InverseLimitDualCG G` of the locally Euclidean Lie duals
   `PontryaginDual H`.
5. **Double projective-inductive Lie approximation**: arbitrarily small compact kernels
   `annihilatorCGSubgroup U` yield elementary abelian Lie quotients `SmallDualQuotient j i`,
   projective limit presentations `j ≃ₜ* SmallDualProjectiveLimit j`, and the filtered colimit
   universal property `equivColimitProjectiveCG G A`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.lca_locallyEuclidean_classification`: Pontryagin--van Kampen
  classification (`G ≃ₜ* ℝ^m × 𝕋^n × (G ⧸ G^\circ)` and `G ≃ₜ* ℝ^m × 𝕋^n × D` with `D` discrete),
  connected specialization, finite-dimensional smooth real Lie group structure, and no small
  subgroups.
* `PaperLib.Analysis.HarmonicAnalysis.lca_compactlyGenerated_duality_and_elementary`: duality
  between compact generation of `G` and local Euclideanity of `PontryaginDual G`, stability under
  closed subgroups and quotients, and elementary abelian Lie classification `ℝ^m × 𝕋^n × ℤ^k × F`.
* `PaperLib.Analysis.HarmonicAnalysis.lca_annihilator_duality_and_lattice`: double annihilators
  `H^{⊥⊥} = H` and `Γ^{⊥⊥} = Γ`, subgroup/quotient dual isomorphisms, compact-open duality, and
  intersection-supremum identities.
* `PaperLib.Analysis.HarmonicAnalysis.lca_cg_colimit_and_dual_inverseLimit`: filtered colimit
  exhaustion of `G` by `CompactlyGeneratedOpenSubgroup G` (including final topology) together with
  the dual-CG inverse limit isomorphism `G ≃ₜ* InverseLimitDualCG G`.
* `PaperLib.Analysis.HarmonicAnalysis.lca_small_compact_lie_approximation`: full
  projective-inductive Lie approximation via `annihilatorCGSubgroup`, `SmallDualIndex`, elementary
  abelian Lie quotients `SmallDualQuotient`, `cgOpenSubgroupEquivProjectiveLimit`, and
  `equivColimitProjectiveCG`.
* `PaperLib.Analysis.HarmonicAnalysis.lca_structure_summary`: unified top-level structural summary
  combining locally Euclidean splitting, compact-generation duality, `CG(G)` colimit exhaustion,
  dual-CG inverse limit, and double projective-inductive Lie approximation.

## References

* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris; Addison-Wesley Publishing Co., Reading, Mass., Ch. III, MR205210.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1--3*][bourbaki1975] (1998), Springer-Verlag,
  Berlin, Ch. III, ISBN 3-540-64242-0, MR1728312.
* [N. Bourbaki, *Théories Spectrales. Chapitres 3 à 5*][bourbaki2023] (2023), Éléments de
  mathématique, Springer Cham, Ch. 3--4, ISBN 978-3-031-19504-4.
* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $\mathfrak{p}$-adiques*, Bull. Soc. Math. France **89** (1961),
  43--75.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis. Vol. I*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften **115**, Springer-Verlag, Berlin (1979), Ch. II & Ch. VI.
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, London
  Mathematical Society Lecture Note Series **29**, Cambridge University Press (1977).
* L. S. Pontryagin, *Topological Groups*, 2nd ed., Gordon and Breach, New York (1966).

## Tags

locally compact abelian group, Pontryagin duality, locally Euclidean, compactly generated, Lie
approximation, annihilator duality
-/

public section

noncomputable section

namespace PaperLib.Analysis.HarmonicAnalysis

open Filter Set TopologicalGroup TopologicalSpace Topology
open _root_.SchwartzBruhat

universe u

section MainAssembledTheorems

/-- **Structure of Locally Euclidean Hausdorff LCA Groups** (Pontryagin--van Kampen): every
locally Euclidean Hausdorff locally compact abelian group `G` admits a finite-dimensional smooth
real Lie group structure, has no small subgroups, and splits topologically and multiplicatively as
`ℝ^m × 𝕋^n × (G ⧸ G^\circ)` (hence as `ℝ^m × 𝕋^n × D` for a discrete abelian group `D`).
Moreover, if `G` is connected, `G ≃ₜ* ℝ^m × 𝕋^n`. -/
theorem lca_locallyEuclidean_classification {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hG : IsLocallyEuclidean G) :
    IsFiniteDimRealLieGroup G ∧
      HasNoSmallSubgroups G ∧
      (∃ (m n : ℕ), Nonempty
        (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) ×
          (G ⧸ Subgroup.connectedComponentOfOne G))) ∧
      (∃ (m n : ℕ) (D : Type u) (_ : CommGroup D) (_ : TopologicalSpace D)
          (_ : IsTopologicalGroup D) (_ : DiscreteTopology D),
        Nonempty (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) × D)) ∧
      (ConnectedSpace G → ∃ (m n : ℕ), Nonempty
        (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)))) :=
  ⟨IsLocallyEuclidean.isFiniteDimRealLieGroup hG,
    IsLocallyEuclidean.hasNoSmallSubgroups hG,
    IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_componentQuotient hG,
    IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete hG,
    fun _ ↦ IsLocallyEuclidean.exists_connected_euclidean_prod_torus hG⟩

/-- **Compact Generation, Pontryagin Duality, and Elementary Abelian Classification**: for any
Hausdorff locally compact abelian group `G`, compact generation of `G` is equivalent to admitting a
compact generating identity neighborhood, is equivalent to local Euclideanity of `PontryaginDual G`,
is inherited by every closed subgroup `H` and continuous quotient `G ⧸ H`, and combined with local
Euclideanity of `G` is equivalent both to isomorphism with a canonical `ElementaryAbelianGroup sig`
and to `ℝ^m × 𝕋^n × ℤ^k × F` with `F` finite discrete. -/
theorem lca_compactlyGenerated_duality_and_elementary (G : Type u) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (IsCompactlyGenerated G ↔
        ∃ U : Set G, IsCompact U ∧ U ∈ 𝓝 (1 : G) ∧ Subgroup.closure U = ⊤) ∧
      (IsCompactlyGenerated G ↔ IsLocallyEuclidean (PontryaginDual G)) ∧
      (IsCompactlyGenerated G →
        ∀ H : Subgroup G, IsClosed (H : Set G) →
          IsCompactlyGenerated H ∧ IsCompactlyGenerated (G ⧸ H)) ∧
      ((IsCompactlyGenerated G ∧ IsLocallyEuclidean G) ↔
        ∃ sig : ElementaryLieSignature,
          Nonempty (G ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) ∧
      ((IsCompactlyGenerated G ∧ IsLocallyEuclidean G) ↔
        ∃ (m n k : ℕ) (F : Type u) (_ : CommGroup F) (_ : TopologicalSpace F)
          (_ : IsTopologicalGroup F) (_ : Finite F) (_ : DiscreteTopology F),
          Nonempty (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
            Multiplicative (UnitAddTorus (Fin n)) × (Fin k → Multiplicative ℤ) × F)) :=
  ⟨isCompactlyGenerated_iff_exists_isCompact_nhds_one,
    isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual,
    fun hG H hH ↦ ⟨IsCompactlyGenerated.of_isClosed hH hG, IsCompactlyGenerated.quotient H hG⟩,
    isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian,
    isCompactlyGenerated_and_isLocallyEuclidean_iff_prod_factors⟩

/-- **Annihilator Duality and Compact-Open Lattice Identities**: for closed subgroups `H ≤ G` and
`Γ ≤ PontryaginDual G`, double annihilators recover `H^{⊥⊥} = H` and `Γ^{⊥⊥} = Γ`;
`H^⊥ ≃ₜ* \widehat{G / H}` and `\widehat{H} ≃ₜ* \widehat{G} / H^⊥`; character restriction is
surjective; compactness and openness interchange under `dualAnnihilator` and `annihilator`; and
intersections dualize to joins for pairs of compact subgroups of `G` and pairs of open subgroups of
`PontryaginDual G`. -/
theorem lca_annihilator_duality_and_lattice (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (∀ H : Subgroup G, IsClosed (H : Set G) →
      PontryaginDual.annihilator (PontryaginDual.dualAnnihilator H) = H ∧
      Nonempty (PontryaginDual.dualAnnihilator H ≃ₜ* PontryaginDual (G ⧸ H)) ∧
      Nonempty (PontryaginDual H ≃ₜ* (PontryaginDual G ⧸ PontryaginDual.dualAnnihilator H)) ∧
      Function.Surjective
        (PontryaginDual.map (⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G)) ∧
      (IsCompact (H : Set G) ↔
        IsOpen (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G))) ∧
      (IsOpen (H : Set G) ↔
        IsCompact (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G)))) ∧
    (∀ Γ : Subgroup (PontryaginDual G), IsClosed (Γ : Set (PontryaginDual G)) →
      PontryaginDual.dualAnnihilator (PontryaginDual.annihilator Γ) = Γ ∧
      (IsCompact (Γ : Set (PontryaginDual G)) ↔
        IsOpen (PontryaginDual.annihilator Γ : Set G)) ∧
      (IsOpen (Γ : Set (PontryaginDual G)) ↔
        IsCompact (PontryaginDual.annihilator Γ : Set G))) ∧
    (∀ K₁ K₂ : Subgroup G, IsCompact (K₁ : Set G) → IsCompact (K₂ : Set G) →
      PontryaginDual.dualAnnihilator (K₁ ⊓ K₂) =
        PontryaginDual.dualAnnihilator K₁ ⊔ PontryaginDual.dualAnnihilator K₂) ∧
    (∀ U₁ U₂ : Subgroup (PontryaginDual G),
      IsOpen (U₁ : Set (PontryaginDual G)) → IsOpen (U₂ : Set (PontryaginDual G)) →
      PontryaginDual.annihilator (U₁ ⊓ U₂) =
        PontryaginDual.annihilator U₁ ⊔ PontryaginDual.annihilator U₂) :=
  ⟨fun _ hH ↦
      ⟨PontryaginDual.annihilator_dualAnnihilator_eq hH,
        ⟨PontryaginDual.dualAnnihilatorEquivQuotientDual hH⟩,
        ⟨PontryaginDual.subgroupDualEquivQuotientDualAnnihilator hH⟩,
        PontryaginDual.surjective_restrict_of_isClosed hH,
        PontryaginDual.isCompact_iff_isOpen_dualAnnihilator hH,
        PontryaginDual.isOpen_iff_isCompact_dualAnnihilator hH⟩,
    fun _ hΓ ↦
      ⟨PontryaginDual.dualAnnihilator_annihilator_eq hΓ,
        PontryaginDual.isCompact_iff_isOpen_annihilator hΓ,
        PontryaginDual.isOpen_iff_isCompact_annihilator hΓ⟩,
    fun _ _ hK₁ hK₂ ↦ PontryaginDual.dualAnnihilator_inf_eq_sup_of_isCompact hK₁ hK₂,
    fun _ _ hU₁ hU₂ ↦ PontryaginDual.annihilator_inf_eq_sup_of_isOpen hU₁ hU₂⟩

/-- **Filtered Colimit Exhaustion and Dual-CG Inverse Limit Presentation**: every Hausdorff LCA
group `G` is the directed union and final-topology filtered colimit of its compactly generated open
subgroups `CompactlyGeneratedOpenSubgroup G`, and simultaneously is topologically isomorphic via
`equivInverseLimitDualCG G` to the cofiltered inverse limit `InverseLimitDualCG G` of the locally
Euclidean Lie groups `PontryaginDual H` for
`H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)`. -/
theorem lca_cg_colimit_and_dual_inverseLimit (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsDirected (CompactlyGeneratedOpenSubgroup G) (· ≤ ·) ∧
      (∀ C : Set G, IsCompact C → ∃ H : CompactlyGeneratedOpenSubgroup G, C ⊆ H) ∧
      (⨆ H : CompactlyGeneratedOpenSubgroup G, (H : Subgroup G)) = ⊤ ∧
      (‹TopologicalSpace G›) =
        ⨆ H : CompactlyGeneratedOpenSubgroup G,
          TopologicalSpace.coinduced ((↑) : H → G) inferInstance ∧
      AdmitsLieApproximation G ∧
      Nonempty (G ≃ₜ* InverseLimitDualCG G) ∧
      (∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
        IsLocallyEuclidean (PontryaginDual H) ∧
          IsFiniteDimRealLieGroup (PontryaginDual H) ∧
          HasNoSmallSubgroups (PontryaginDual H)) :=
  ⟨CompactlyGeneratedOpenSubgroup.isDirected,
    fun _ hC ↦ CompactlyGeneratedOpenSubgroup.exists_isCompact_subset hC,
    CompactlyGeneratedOpenSubgroup.iSup_eq_top,
    CompactlyGeneratedOpenSubgroup.finalTopology_eq,
    admitsLieApproximation_of_lca,
    ⟨equivInverseLimitDualCG G⟩,
    fun H ↦ ⟨isLocallyEuclidean_pontryaginDual_cgOpenSubgroup H,
      isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup H,
      hasNoSmallSubgroups_pontryaginDual_cgOpenSubgroup H⟩⟩

/-- **Double Projective-Inductive Lie Approximation**: packages the arbitrarily small compact
subgroups `annihilatorCGSubgroup U`, the small-dual projective limit isomorphism
`cgOpenSubgroupEquivProjectiveLimit j` for every `j : CompactlyGeneratedOpenSubgroup G`, the
elementary abelian Lie quotients `SmallDualQuotient j i`, and the colimit bijection
`equivColimitProjectiveCG G A` for arbitrary topological groups `A`. -/
theorem lca_small_compact_lie_approximation (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (∀ V ∈ 𝓝 (1 : G), ∃ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      IsCompact (annihilatorCGSubgroup U : Set G) ∧ (annihilatorCGSubgroup U : Set G) ⊆ V) ∧
    (∀ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) =
        (U : Subgroup (PontryaginDual G)) ∧
      IsOpen (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) :
        Set (PontryaginDual G)) ∧
      IsCompactlyGenerated (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U))) ∧
    (∀ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      IsDirected
        {Γ : CompactlyGeneratedOpenSubgroup G // annihilatorCGSubgroup U ≤ (Γ : Subgroup G)}
        (fun Γ₁ Γ₂ ↦ Γ₁.1 ≤ Γ₂.1) ∧
      (⨆ Γ : {Γ : CompactlyGeneratedOpenSubgroup G // annihilatorCGSubgroup U ≤ (Γ : Subgroup G)},
        (Γ.1 : Subgroup G)) = ⊤) ∧
    (∀ (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j),
      (IsCompactlyGenerated (SmallDualQuotient j i) ∧
        IsLocallyEuclidean (SmallDualQuotient j i) ∧
        IsFiniteDimRealLieGroup (SmallDualQuotient j i) ∧
        ∃ sig : ElementaryLieSignature,
          Nonempty (SmallDualQuotient j i ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) ∧
      Nonempty (j ≃ₜ* SmallDualProjectiveLimit j)) ∧
    (∀ (A : Type u) [Group A] [TopologicalSpace A],
      Nonempty ((G →ₜ* A) ≃
        {f : ∀ j : CompactlyGeneratedOpenSubgroup G, SmallDualProjectiveLimit j →ₜ* A //
          ∀ ⦃j₁ j₂ : CompactlyGeneratedOpenSubgroup G⦄ (h : j₁ ≤ j₂),
            (f j₂).comp (smallDualProjectiveTransition h) = f j₁})) :=
  let ⟨h1, h2, h3, h4⟩ := exists_small_compact_tower_and_elementaryAbelian_quotients (G := G)
  ⟨h1, h2, h3, h4, fun A _ _ ↦ ⟨equivColimitProjectiveCG G A⟩⟩

/-- **Unified Structure Summary for Hausdorff LCA Groups**: combines locally Euclidean splitting,
compact-generation Pontryagin duality, `CG(G)` filtered colimit exhaustion, dual-CG inverse limit,
and double projective-inductive Lie approximation into a single top-level theorem. -/
theorem lca_structure_summary (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (IsLocallyEuclidean G →
      IsFiniteDimRealLieGroup G ∧
        HasNoSmallSubgroups G ∧
        ∃ (m n : ℕ) (D : Type u) (_ : CommGroup D) (_ : TopologicalSpace D)
            (_ : IsTopologicalGroup D) (_ : DiscreteTopology D),
          Nonempty (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
            Multiplicative (UnitAddTorus (Fin n)) × D)) ∧
      (IsCompactlyGenerated G ↔ IsLocallyEuclidean (PontryaginDual G)) ∧
      ((IsCompactlyGenerated G ∧ IsLocallyEuclidean G) ↔
        ∃ sig : ElementaryLieSignature,
          Nonempty (G ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) ∧
      (⨆ H : CompactlyGeneratedOpenSubgroup G, (H : Subgroup G)) = ⊤ ∧
      Nonempty (G ≃ₜ* InverseLimitDualCG G) ∧
      (∀ (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j),
        (∃ sig : ElementaryLieSignature,
          Nonempty (SmallDualQuotient j i ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) ∧
        Nonempty (j ≃ₜ* SmallDualProjectiveLimit j)) := by
  refine ⟨fun hEuc ↦ ?_,
    isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual,
    isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian,
    CompactlyGeneratedOpenSubgroup.iSup_eq_top,
    ⟨equivInverseLimitDualCG G⟩,
    fun j i ↦ ⟨exists_elementaryAbelian_smallDualQuotient j i,
      ⟨cgOpenSubgroupEquivProjectiveLimit j⟩⟩⟩
  obtain ⟨hLie, hNSS, _, hDisc, _⟩ := lca_locallyEuclidean_classification hEuc
  exact ⟨hLie, hNSS, hDisc⟩

end MainAssembledTheorems

section ConcreteWitnesses

private theorem isLocallyEuclidean_discrete_rat :
    @IsLocallyEuclidean (Multiplicative ℚ) ⊥ :=
  @isLocallyEuclidean_of_discreteTopology (Multiplicative ℚ) ⊥ (@DiscreteTopology.mk _ ⊥ rfl)

-- Concrete intended-domain positive and sharpness sanity check:
-- 1. `Multiplicative ℝ × Circle × Multiplicative ℤ` and `Circle` are compactly generated, locally
--    Euclidean, finite-dimensional smooth real Lie groups admitting inverse-limit presentations
--    `≃ₜ* InverseLimitDualCG`.
-- 2. `Multiplicative ℝ × Circle` satisfies the full locally Euclidean structure package.
-- 3. `Multiplicative ℤ` is discrete, compactly generated, and locally Euclidean.
-- 4. `CantorGroup` fails local Euclideanity and finite-dimensional Lie structure while remaining
--    canonically isomorphic to `InverseLimitDualCG CantorGroup`.
-- 5. Discrete `(ℚ, +)` (`Multiplicative ℚ` with topology `⊥`) is locally Euclidean of dimension `0`
--    yet not compactly generated (compact generation and local Euclideanity are independent).
example :
    (TopologicalGroup.IsCompactlyGenerated
        (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      IsLocallyEuclidean (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      IsFiniteDimRealLieGroup (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      Nonempty ((Multiplicative ℝ × Circle × Multiplicative ℤ) ≃ₜ*
        InverseLimitDualCG (Multiplicative ℝ × Circle × Multiplicative ℤ))) ∧
    (IsLocallyEuclidean (Multiplicative ℝ × Circle) ∧
      HasNoSmallSubgroups (Multiplicative ℝ × Circle) ∧
      IsFiniteDimRealLieGroup (Multiplicative ℝ × Circle)) ∧
    (TopologicalGroup.IsCompactlyGenerated (Multiplicative ℤ) ∧
      IsLocallyEuclidean (Multiplicative ℤ) ∧
      Nonempty (Multiplicative ℤ ≃ₜ* InverseLimitDualCG (Multiplicative ℤ))) ∧
    (Nonempty (CantorGroup ≃ₜ* InverseLimitDualCG CantorGroup) ∧
      ¬ IsLocallyEuclidean CantorGroup ∧
      ¬ IsFiniteDimRealLieGroup CantorGroup) ∧
    (@IsLocallyEuclidean (Multiplicative ℚ) ⊥ ∧
      ¬ @TopologicalGroup.IsCompactlyGenerated (Multiplicative ℚ) _ ⊥) :=
  ⟨isLocallyEuclidean_compactlyGenerated_witness.2,
    locallyEuclidean_witness_real_prod_circle,
    exists_inverseLimit_locallyEuclidean_witness.1,
    ⟨exists_inverseLimit_locallyEuclidean_witness.2.1,
      not_isLocallyEuclidean_cantorGroup,
      not_isFiniteDimRealLieGroup_cantorGroup⟩,
    ⟨isLocallyEuclidean_discrete_rat, not_isCompactlyGenerated_discrete_rat⟩⟩

end ConcreteWitnesses

end PaperLib.Analysis.HarmonicAnalysis

end
