module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.BarycentricNhds
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SubdivisionBetti
public import PaperLib.AlgebraicTopology.SimplicialComplex.PLSubdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Star

import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Derived-Neighborhood Combinatorial Balls and Barycentric Subdivision Descent

Closed vertex stars as combinatorial balls in combinatorial manifolds, descent and preservation of
combinatorial spheres and balls across first barycentric subdivisions, compatibility of vertex-set
restriction with vertex deletions, vertex links, and singleton barycentric neighborhoods, and
Bagchi--Datta's derived-neighborhood ball theorem (Lemma 2): for any finite combinatorial
`m`-manifold `X` and vertex subset `W` whose induced subcomplex `X.induceOn W` is non-evasive, the
barycentric vertex-set neighborhood `barycentricNhds X W` inside `barycentricSubdivision X` is a
combinatorial `m`-ball.

Note that `PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.of_map` and
`PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff` are publicly re-exported via
`PaperLib.AlgebraicTopology.SimplicialComplex.PLSubdivision` (from
`PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary`), while
`PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_barycentricSubdivision_iff` is
imported from
`PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SubdivisionBetti`.

## Main results

- `IsCombinatorialManifold.isCombinatorialBall_closedStar_singleton` (under
  `PaperLib.PreAbstractSimplicialComplex`): every active vertex star `closedStar K {v}` in a
  combinatorial `n`-manifold is a combinatorial `n`-ball.
- `PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.of_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.of_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_barycentricSubdivision_iff`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_barycentricSubdivision`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_barycentricSubdivision_iff`:
  descent and preservation of combinatorial spheres and balls across `barycentricSubdivision`.
- `PaperLib.PreAbstractSimplicialComplex.deletion_restrict_sdiff_singleton`,
  `PaperLib.PreAbstractSimplicialComplex.link_restrict_singleton`,
  `PaperLib.PreAbstractSimplicialComplex.barycentricNhds_eq_closedStar_of_restrict_eq_point`,
  `PaperLib.PreAbstractSimplicialComplex.NonEvasive.exists_eq_point_of_card_le_one`:
  restriction identities for singleton deletions, links, and point neighborhoods, plus
  zero-dimensional collapse of non-evasive complexes to a single point.
- `PaperLib.PreAbstractSimplicialComplex.inf_le_pseudomanifoldBoundary_of_disjoint_facets`,
  `PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_barycentricNhds_of_nonEvasive`:
  pseudomanifold boundary containment for pure subcomplexes with disjoint top facets and
  Bagchi--Datta's unconditional derived-neighborhood ball theorem.

## References

* B. Bagchi and B. Datta, *Combinatorial triangulations of homology spheres* (2005), Discrete
  Mathematics, doi:10.1016/j.disc.2005.06.026, Zbl 1085.57019.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972),
  Springer-Verlag, Berlin-Heidelberg, doi:10.1007/978-3-642-81735-9, Zbl 0254.57010.
* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds* (1999), Geometry & Topology
  Monographs 2, 299--320, doi:10.2140/gtm.1999.2.299, Zbl 0963.57013.

## Tags

simplicial complex, combinatorial ball, barycentric subdivision, derived neighborhood
-/

public section

open Finset
open TauCeti.SetLike (Face)
open TauCeti.PreAbstractSimplicialComplex
  (barycentricSubdivision subset_or_subset_of_mem_barycentricSubdivision)

universe u

namespace PaperLib

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### 1. Closed vertex stars and barycentric subdivision descent for spheres and balls -/

section ClosedStarAndSubdivisionDescent

/-- In a combinatorial `n`-manifold `K`, the closed star `closedStar K {v}` of every active vertex
`{v} ∈ K` is a combinatorial `n`-ball. -/
theorem IsCombinatorialManifold.isCombinatorialBall_closedStar_singleton {ι : Type*}
    [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsCombinatorialManifold K n) {v : ι} (hv : ({v} : Finset ι) ∈ K) :
    IsCombinatorialBall (closedStar K {v}) n :=
  PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.of_map
    (TauCeti.partitionEmbedding (· ∈ ({v} : Finset ι))).injective
    (h.isCombinatorialBall_map_closedStar hv)

/-- **Descent of `IsCombinatorialSphere` from `barycentricSubdivision`**: if `Δ` has finitely many
faces and `barycentricSubdivision Δ` is a combinatorial `k`-sphere, then `Δ` is a combinatorial
`k`-sphere. -/
theorem IsCombinatorialSphere.of_barycentricSubdivision {ι : Type*}
    {Δ : _root_.PreAbstractSimplicialComplex ι} [DecidableEq ι] {k : ℕ} (hfin : Δ.faces.Finite)
    (hsd : IsCombinatorialSphere
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex k) :
    IsCombinatorialSphere Δ k := by
  let g : Face Δ → ι ⊕ Finset ι := fun σ ↦ Sum.inr σ.1
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)
  have hbiased : IsCombinatorialSphere (biasedDerivedSubdivision ⊥ Δ) k := by
    rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ]
    exact hsd.map g hg
  have hse := (stellarEquivalent_biasedDerivedSubdivision
    (bot_le : ⊥ ≤ Δ) hfin).stellarEquivalentUpToRelabeling
  exact
    (_root_.PreAbstractSimplicialComplex.IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
      hse hbiased).of_map Sum.inl_injective

/-- Barycentric subdivision preserves `IsCombinatorialSphere` on finite-face precomplexes. -/
theorem IsCombinatorialSphere.barycentricSubdivision {ι : Type*}
    {Δ : _root_.PreAbstractSimplicialComplex ι} [DecidableEq ι] {k : ℕ} (hfin : Δ.faces.Finite)
    (hΔ : IsCombinatorialSphere Δ k) :
    IsCombinatorialSphere
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex k :=
  (PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_barycentricSubdivision_iff
    hfin).mpr hΔ

/-- **Descent of `IsCombinatorialBall` from `barycentricSubdivision`**: if `Δ` has finitely many
faces and `barycentricSubdivision Δ` is a combinatorial `k`-ball, then `Δ` is a combinatorial
`k`-ball. -/
theorem IsCombinatorialBall.of_barycentricSubdivision {ι : Type*}
    {Δ : _root_.PreAbstractSimplicialComplex ι} [DecidableEq ι] {k : ℕ} (hfin : Δ.faces.Finite)
    (hsd : IsCombinatorialBall
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex k) :
    IsCombinatorialBall Δ k := by
  let g : Face Δ → ι ⊕ Finset ι := fun σ ↦ Sum.inr σ.1
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)
  have hbiased : IsCombinatorialBall (biasedDerivedSubdivision ⊥ Δ) k := by
    rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ]
    exact hsd.map g hg
  have hse := (stellarEquivalent_biasedDerivedSubdivision
    (bot_le : ⊥ ≤ Δ) hfin).stellarEquivalentUpToRelabeling
  exact PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.of_map Sum.inl_injective
    (_root_.PreAbstractSimplicialComplex.IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
      hse hbiased)

/-- Barycentric subdivision preserves `IsCombinatorialBall` on finite-face precomplexes. -/
theorem IsCombinatorialBall.barycentricSubdivision {ι : Type*}
    {Δ : _root_.PreAbstractSimplicialComplex ι} [DecidableEq ι] {k : ℕ} (hfin : Δ.faces.Finite)
    (hΔ : IsCombinatorialBall Δ k) :
    IsCombinatorialBall
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex k := by
  let g : Face Δ → ι ⊕ Finset ι := fun σ ↦ Sum.inr σ.1
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)
  have hse := (stellarEquivalent_biasedDerivedSubdivision
    (bot_le : ⊥ ≤ Δ) hfin).symm.stellarEquivalentUpToRelabeling
  have hbiased : IsCombinatorialBall (biasedDerivedSubdivision ⊥ Δ) k :=
    _root_.PreAbstractSimplicialComplex.IsCombinatorialBall.of_stellarEquivalentUpToRelabeling hse
      (hΔ.map Sum.inl Sum.inl_injective)
  rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ] at hbiased
  exact PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.of_map hg hbiased

/-- For any finite-face precomplex `Δ`, `barycentricSubdivision Δ` is a combinatorial `k`-ball if
and only if `Δ` is a combinatorial `k`-ball. -/
theorem isCombinatorialBall_barycentricSubdivision_iff {ι : Type*} [DecidableEq ι]
    {Δ : _root_.PreAbstractSimplicialComplex ι} {k : ℕ} (hfin : Δ.faces.Finite) :
    IsCombinatorialBall
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex k ↔
      IsCombinatorialBall Δ k :=
  ⟨IsCombinatorialBall.of_barycentricSubdivision hfin,
    IsCombinatorialBall.barycentricSubdivision hfin⟩

end ClosedStarAndSubdivisionDescent

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Descent of `IsCombinatorialSphere` from `barycentricSubdivision` for an abstract simplicial
complex on a finite vertex type. -/
theorem isCombinatorialSphere_of_barycentricSubdivision {α : Type*} [DecidableEq α] [Finite α]
    {L : _root_.AbstractSimplicialComplex α} {k : ℕ}
    (hsd : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.IsCombinatorialSphere k) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k :=
  PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.of_barycentricSubdivision
    (Set.toFinite _) hsd

/-- Equivalence of `IsCombinatorialSphere` across `barycentricSubdivision` for an abstract
simplicial complex on a finite vertex type. -/
theorem isCombinatorialSphere_barycentricSubdivision_iff {α : Type*} [DecidableEq α] [Finite α]
    {L : _root_.AbstractSimplicialComplex α} {k : ℕ} :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.IsCombinatorialSphere k ↔
      L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k :=
  PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_barycentricSubdivision_iff
    (Set.toFinite _)

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### 2. Restriction compatibility with `deletion`, `link`, and singleton `barycentricNhds` -/

section RestrictAndPointNhds

/-- Deleting a singleton `{v}` from an induced subcomplex `X.induceOn W` equals restricting `X` to
`W \ {v}`. -/
@[simp]
theorem deletion_restrict_sdiff_singleton {ι : Type*} (X : _root_.PreAbstractSimplicialComplex ι)
    (W : Set ι) (v : ι) :
    deletion (X.induceOn W) {v} = X.induceOn (W \ {v}) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_deletion, mem_induceOn_iff, mem_induceOn_iff, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨hρX, hρW⟩, hvρ⟩
    exact ⟨hρX, fun y hy ↦ ⟨hρW hy, fun hyv ↦ hvρ (hyv ▸ hy)⟩⟩
  · rintro ⟨hρX, hρW⟩
    exact ⟨⟨hρX, fun y hy ↦ (hρW hy).1⟩, fun hvρ ↦ (hρW hvρ).2 rfl⟩

/-- Taking the link of `{v}` in `X.induceOn W` when `v ∈ W` equals restricting `link X {v}` to
`W \ {v}`. -/
theorem link_restrict_singleton {ι : Type*} [DecidableEq ι]
    (X : _root_.PreAbstractSimplicialComplex ι) {W : Set ι} {v : ι} (hvW : v ∈ W) :
    link (X.induceOn W) {v} = (link X {v}).induceOn (W \ {v}) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_link_nonempty, mem_induceOn_iff, mem_induceOn_iff, mem_link_nonempty]
  constructor
  · rintro ⟨hρne, hdis, hρvX, hρvW⟩
    refine ⟨⟨hρne, hdis, hρvX⟩, fun y hy ↦ ⟨hρvW (Finset.mem_union_left _ hy), ?_⟩⟩
    exact fun hyv ↦ Finset.disjoint_singleton_right.mp hdis (hyv ▸ hy)
  · rintro ⟨⟨hρne, hdis, hρvX⟩, hρW⟩
    refine ⟨hρne, hdis, hρvX, fun y hy ↦ ?_⟩
    rcases Finset.mem_union.mp hy with hyρ | hyv
    · exact (hρW hyρ).1
    · exact (Finset.mem_singleton.mp hyv) ▸ hvW

/-- When `X.induceOn W = point v`, `{v}` is a face of `X` and `barycentricNhds X W` equals the
closed star of `{⟨{v}, hv⟩}` inside `barycentricSubdivision X`. -/
theorem barycentricNhds_eq_closedStar_of_restrict_eq_point {ι : Type*} [DecidableEq ι]
    {X : _root_.PreAbstractSimplicialComplex ι} {W : Set ι} {v : ι}
    (hpt : X.induceOn W = point v) :
    ∃ hv : ({v} : Finset ι) ∈ X,
      barycentricNhds X W =
        closedStar
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            X).toPreAbstractSimplicialComplex
          {⟨{v}, hv⟩} := by
  have hv_res : ({v} : Finset ι) ∈ X.induceOn W := by
    rw [hpt]
    exact mem_point.mpr rfl
  obtain ⟨hv, hv_sub⟩ := mem_induceOn_iff.mp hv_res
  have hvW : v ∈ W := hv_sub (Finset.mem_singleton_self v)
  refine ⟨hv, ?_⟩
  have hnhds_eq : barycentricNhds X W = barycentricNhds X ({v} : Set ι) := by
    refine SetLike.ext fun ρ ↦ ?_
    rw [mem_barycentricNhds_iff, mem_barycentricNhds_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun σ _ ↦ ?_
    constructor
    · rintro ⟨w, hwσ, hwW⟩
      have hw_res : ({w} : Finset ι) ∈ X.induceOn W :=
        mem_induceOn_iff.mpr
          ⟨singleton_mem_of_mem σ.2 hwσ, fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hwW⟩
      rw [hpt] at hw_res
      have hwv : w = v := Finset.singleton_injective (mem_point.mp hw_res)
      exact ⟨v, hwv ▸ hwσ, Set.mem_singleton v⟩
    · rintro ⟨w, hwσ, hwv⟩
      exact ⟨v, (Set.mem_singleton_iff.mp hwv) ▸ hwσ, hvW⟩
  have hins : ({v} : Set ι) = insert v (∅ : Set ι) := by simp
  rw [hnhds_eq, hins, barycentricNhds_insert X ∅ hv, barycentricNhds_empty, bot_sup_eq]

/-- Every non-evasive precomplex all of whose faces have cardinality at most `1` is a single vertex
`point v`. -/
theorem NonEvasive.exists_eq_point_of_card_le_one {ι : Type*} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} (hNE : K.NonEvasive)
    (hd : ∀ σ ∈ K, σ.card ≤ 1) :
    ∃ v : ι, K = _root_.PreAbstractSimplicialComplex.point v := by
  cases hNE with
  | point v =>
    exact ⟨v, rfl⟩
  | @step M v _ hlink _ =>
    exfalso
    refine hlink.ne_bot (eq_bot_iff.mpr fun τ hτ ↦ ?_)
    obtain ⟨hτne, hdis, hτv⟩ := mem_link_nonempty.mp hτ
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτne
    have hcard : (τ ∪ {v}).card = τ.card + 1 := by
      rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton]
    have hle : (τ ∪ {v}).card ≤ 1 := hd (τ ∪ {v}) hτv
    omega

end RestrictAndPointNhds

/-! ### 3. Derived-neighborhood combinatorial ball theorem (Bagchi--Datta Lemma 2) -/

section DerivedNeighborhoodBall

private lemma exists_card_one_of_mem_barycentricSubdivision_of_card_eq {ι : Type*}
    {X : _root_.PreAbstractSimplicialComplex ι} {m : ℕ} (hd : ∀ σ ∈ X, σ.card ≤ m + 1)
    {η : Finset (Face X)} (hη : η ∈ barycentricSubdivision X) (hηc : η.card = m + 1) :
    ∃ σ₀ ∈ η, σ₀.1.card = 1 := by
  classical
  have hinj : Set.InjOn (fun σ : Face X ↦ σ.1.card) η := by
    intro σ hσ τ hτ hcard
    apply Subtype.ext
    rcases subset_or_subset_of_mem_barycentricSubdivision hη hσ hτ with hle | hge
    · exact Finset.eq_of_subset_of_card_le hle hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hge hcard.le).symm
  let cards := η.image fun σ : Face X ↦ σ.1.card
  have hsub : cards ⊆ Finset.Icc 1 (m + 1) := by
    intro c hc
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (X.isRelLowerSet_faces σ.2).1, hd σ.1 σ.2⟩
  have heq : cards = Finset.Icc 1 (m + 1) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hinj, hηc, Nat.card_Icc]
      omega)
  have h1 : 1 ∈ cards := heq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 m⟩
  exact Finset.mem_image.mp h1

private lemma disjoint_facets_barycentricNhds_closedStar_singleton {ι : Type*} [DecidableEq ι]
    {X : _root_.PreAbstractSimplicialComplex ι} {m : ℕ} (hd : ∀ σ ∈ X, σ.card ≤ m + 1)
    {W' : Set ι} {v : ι} (hvW' : v ∉ W') (hvX : ({v} : Finset ι) ∈ X)
    {η : Finset (Face X)} (hηc : η.card = m + 1) :
    ¬ (η ∈ barycentricNhds X W' ∧
      η ∈ closedStar (barycentricSubdivision X).toPreAbstractSimplicialComplex {⟨{v}, hvX⟩}) := by
  rintro ⟨hη₁, hη₂⟩
  obtain ⟨hηsd, hηW'⟩ := mem_barycentricNhds_iff.mp hη₁
  obtain ⟨σ₀, hσ₀η, hσ₀c⟩ := exists_card_one_of_mem_barycentricSubdivision_of_card_eq hd hηsd hηc
  let bv : Face X := ⟨{v}, hvX⟩
  have hηbv : η ∪ {bv} ∈ barycentricSubdivision X := (mem_closedStar.mp hη₂).2
  have hcmp := subset_or_subset_of_mem_barycentricSubdivision hηbv
    (Finset.mem_union_left _ hσ₀η) (Finset.mem_union_right _ (Finset.mem_singleton_self bv))
  have hσ₀_eq : σ₀ = bv := by
    apply Subtype.ext
    rcases hcmp with hle | hge
    · exact Finset.eq_of_subset_of_card_le hle (by rw [Finset.card_singleton, hσ₀c])
    · exact (Finset.eq_of_subset_of_card_le hge (by rw [Finset.card_singleton, hσ₀c])).symm
  obtain ⟨x, hxbv, hxW'⟩ := hηW' bv (hσ₀_eq ▸ hσ₀η)
  exact hvW' ((Finset.mem_singleton.mp hxbv) ▸ hxW')

/-- **Codimension-zero subcomplex boundary containment**: inside a weak `(d + 1)`-pseudomanifold
`M`, if `B₁ ≤ M` and `B₂ ≤ M` are pure of dimension `d + 1`, share no `(d + 1)`-facets, and meet in
a pure `d`-dimensional complex `B₁ ⊓ B₂`, then `B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary (d + 1)`. -/
theorem inf_le_pseudomanifoldBoundary_of_disjoint_facets {κ : Type*}
    {M B₁ B₂ : _root_.PreAbstractSimplicialComplex κ} {d : ℕ}
    (hM : M.IsWeakPseudomanifold (d + 1))
    (h₁M : B₁ ≤ M) (h₂M : B₂ ≤ M)
    (hB₁ : B₁.IsPure (d + 1)) (hB₂ : B₂.IsPure (d + 1))
    (hB₁₂ : (B₁ ⊓ B₂).IsPure d)
    (hdisj : ∀ η : Finset κ, η.card = d + 2 → ¬ (η ∈ B₁ ∧ η ∈ B₂)) :
    B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary (d + 1) := by
  intro ρ hρ
  have hρne : ρ.Nonempty := ((B₁ ⊓ B₂).isRelLowerSet_faces hρ).1
  obtain ⟨τ, hτ, hρτ, hτc⟩ := hB₁₂.exists_coface hρ
  obtain ⟨hτ₁, hτ₂⟩ := mem_inf.mp hτ
  obtain ⟨η₁, hη₁, hτη₁, hη₁c⟩ := hB₁.exists_coface hτ₁
  obtain ⟨η₂, hη₂, hτη₂, hη₂c⟩ := hB₂.exists_coface hτ₂
  have hη₂_not : η₂ ∉ B₁.incidentFacets (d + 1) τ := fun hm ↦
    hdisj η₂ hη₂c ⟨(mem_incidentFacets_iff.mp hm).1, hη₂⟩
  have hpair_sub : insert η₂ (B₁.incidentFacets (d + 1) τ) ⊆ M.incidentFacets (d + 1) τ :=
    Set.insert_subset (mem_incidentFacets_iff.mpr ⟨h₂M hη₂, hτη₂, hη₂c⟩) fun _ h ↦
      mem_incidentFacets_iff.mpr
        ⟨h₁M (mem_incidentFacets_iff.mp h).1, (mem_incidentFacets_iff.mp h).2⟩
  have henc_le2 : (insert η₂ (B₁.incidentFacets (d + 1) τ)).encard ≤ 2 :=
    (Set.encard_mono hpair_sub).trans
      ((isWeakPseudomanifold_iff.mp hM).2 (isRidge_iff.mpr ⟨h₁M hτ₁, hτc⟩))
  rw [Set.encard_insert_of_notMem hη₂_not] at henc_le2
  have henc_ge1 : 1 ≤ (B₁.incidentFacets (d + 1) τ).encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨η₁, mem_incidentFacets_iff.mpr ⟨hη₁, hτη₁, hη₁c⟩⟩
  have henc1 : (B₁.incidentFacets (d + 1) τ).encard = 1 := by
    by_cases hfin_inc : (B₁.incidentFacets (d + 1) τ).Finite
    · rw [← hfin_inc.cast_ncard_eq] at henc_le2 henc_ge1 ⊢
      have hle_nat : (B₁.incidentFacets (d + 1) τ).ncard + 1 ≤ 2 := by exact_mod_cast henc_le2
      have hge_nat : 1 ≤ (B₁.incidentFacets (d + 1) τ).ncard := by exact_mod_cast henc_ge1
      exact_mod_cast (by omega : (B₁.incidentFacets (d + 1) τ).ncard = 1)
    · rw [Set.Infinite.encard_eq hfin_inc] at henc_le2
      exact absurd henc_le2 (by decide)
  exact mem_pseudomanifoldBoundary_iff.mpr
    ⟨hρne, τ, isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨hτ₁, hτc⟩, henc1⟩, hρτ⟩

/-- **Bagchi--Datta Lemma 2 (Derived-Neighborhood Combinatorial Ball Theorem)**: for every
finite-face combinatorial `m`-manifold `X` and every vertex subset `W` such that `X.induceOn W` is
non-evasive, the barycentric neighborhood `barycentricNhds X W` inside `barycentricSubdivision X`
is a combinatorial `m`-ball. -/
theorem isCombinatorialBall_barycentricNhds_of_nonEvasive
    {ι : Type u} [DecidableEq ι] (m : ℕ)
    {X : _root_.PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    (hXman : X.IsCombinatorialManifold m)
    {W : Set ι} (hNE : (X.induceOn W).NonEvasive) :
    IsCombinatorialBall (barycentricNhds X W) m := by
  induction m generalizing X W with
  | zero =>
    have hd : ∀ σ ∈ X.induceOn W, σ.card ≤ 1 :=
      fun _ hσ ↦ hXman.isPure.card_le (X.induceOn_le W hσ)
    obtain ⟨v, hpt⟩ := NonEvasive.exists_eq_point_of_card_le_one hNE hd
    obtain ⟨hvX, hbEq⟩ := barycentricNhds_eq_closedStar_of_restrict_eq_point hpt
    rw [hbEq]
    exact IsCombinatorialManifold.isCombinatorialBall_closedStar_singleton
      (hXman.barycentricSubdivision hXfin)
      ((barycentricSubdivision X).singleton_mem ⟨{v}, hvX⟩)
  | succ d ih_d =>
    suffices hind : ∀ (K : _root_.PreAbstractSimplicialComplex ι), K.NonEvasive →
        ∀ (S : Set ι), K = X.induceOn S → IsCombinatorialBall (barycentricNhds X S) (d + 1) from
      hind (X.induceOn W) hNE W rfl
    intro K hKNE
    induction hKNE with
    | point v =>
      intro S hKS
      obtain ⟨hvX, hbEq⟩ := barycentricNhds_eq_closedStar_of_restrict_eq_point hKS.symm
      rw [hbEq]
      exact IsCombinatorialManifold.isCombinatorialBall_closedStar_singleton
        (hXman.barycentricSubdivision hXfin)
        ((barycentricSubdivision X).singleton_mem ⟨{v}, hvX⟩)
    | @step M v hv hlink _ _ ih_del =>
      intro S hMS
      have hv_res : ({v} : Finset ι) ∈ X.induceOn S := hMS ▸ hv
      obtain ⟨hvX, hv_sub⟩ := mem_induceOn_iff.mp hv_res
      have hvS : v ∈ S := hv_sub (Finset.mem_singleton_self v)
      let S' : Set ι := S \ {v}
      have hvS' : v ∉ S' := fun h ↦ h.2 rfl
      have hins : insert v S' = S := Set.insert_sdiff_self_of_mem hvS
      have hdel_eq : deletion M {v} = X.induceOn S' := by
        rw [hMS, deletion_restrict_sdiff_singleton]
      have hB₁ : IsCombinatorialBall (barycentricNhds X S') (d + 1) := ih_del S' hdel_eq
      let sdX := (barycentricSubdivision X).toPreAbstractSimplicialComplex
      let bv : Face X := ⟨{v}, hvX⟩
      have hsd_man : sdX.IsCombinatorialManifold (d + 1) := hXman.barycentricSubdivision hXfin
      have hB₂ : IsCombinatorialBall (closedStar sdX {bv}) (d + 1) :=
        IsCombinatorialManifold.isCombinatorialBall_closedStar_singleton hsd_man
          ((barycentricSubdivision X).singleton_mem bv)
      have hlk_ne : ((link X {v}).induceOn S').NonEvasive := by
        rwa [hMS, link_restrict_singleton X hvS] at hlink
      have hlk_fin : (link X {v}).faces.Finite := hXfin.subset link_le
      have hlk_man : (link X {v}).IsCombinatorialManifold d :=
        (isCombinatorialManifold_succ_iff.mp hXman hvX).elim
          _root_.PreAbstractSimplicialComplex.IsCombinatorialSphere.isCombinatorialManifold
          PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold
      have hB_lk : IsCombinatorialBall (barycentricNhds (link X {v}) S') d :=
        ih_d hlk_fin hlk_man hlk_ne
      have hB₁₂ : IsCombinatorialBall (barycentricNhds X S' ⊓ closedStar sdX {bv}) d := by
        rw [← map_insertVertexFace_barycentricNhds_link X hvS' hvX]
        exact hB_lk.map _ (injective_insertVertexFace X v)
      have hdisj : ∀ η : Finset (Face X), η.card = d + 2 →
          ¬ (η ∈ barycentricNhds X S' ∧ η ∈ closedStar sdX {bv}) :=
        fun _ hηc ↦ disjoint_facets_barycentricNhds_closedStar_singleton
          (fun _ hσ ↦ hXman.isPure.card_le hσ) hvS' hvX hηc
      have hsd_wp : sdX.IsWeakPseudomanifold (d + 1) :=
        PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.isWeakPseudomanifold hsd_man
      have hle₁ := inf_le_pseudomanifoldBoundary_of_disjoint_facets
        hsd_wp (barycentricNhds_le X S') closedStar_le
        hB₁.isPure hB₂.isPure hB₁₂.isPure hdisj
      have hle₂ := inf_le_pseudomanifoldBoundary_of_disjoint_facets
        hsd_wp closedStar_le (barycentricNhds_le X S')
        hB₂.isPure hB₁.isPure (inf_comm (barycentricNhds X S') (closedStar sdX {bv}) ▸ hB₁₂.isPure)
        (fun η hηc ⟨h₂, h₁⟩ ↦ hdisj η hηc ⟨h₁, h₂⟩)
      rw [← hins, barycentricNhds_insert X S' hvX]
      exact _root_.PreAbstractSimplicialComplex.IsCombinatorialBall.sup_of_inf_isCombinatorialBall
        hB₁ hB₂ hB₁₂ hle₁ (inf_comm (closedStar sdX {bv}) (barycentricNhds X S') ▸ hle₂)

end DerivedNeighborhoodBall

end PreAbstractSimplicialComplex

end PaperLib
