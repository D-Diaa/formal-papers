module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.PillowShelling
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Manifold

/-!
# Boundary-Edge Pillow Bridges and Newman's Complementary Ball Theorem

Connects `sideCollar_stellarEquivalent` and spherical pillow shelling (`PillowShelling`) to prove:
1. the inverse boundary-edge stellar bridge (`stellarEquivalent_sup_pillow_stellarSubdivision_edge`
   and `sup_boundary_pillow_props`), replacing `M ⊔ stellarSubdivision X {a, b} z` by
   `(M ⊔ P) ⊔ X` where `P = disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))`,
2. stellar-subdivision, singleton-link, intersection, and pseudomanifold-boundary formulas for
   `sdiffFacets`, and
3. Newman's theorem (`isCombinatorialBall_eraseFacets_infinite`) over infinite ambient vertex types:
   the facet complement `sdiffFacets S B k` of any combinatorial `k`-ball `B` (`1 ≤ k`) inside a
   combinatorial `k`-sphere `S` is a combinatorial `k`-ball.

## Main results

- `PreAbstractSimplicialComplex.eraseFacets_self`,
  `PreAbstractSimplicialComplex.eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary`,
  `PreAbstractSimplicialComplex.eraseFacets_eraseFacets`,
  `PreAbstractSimplicialComplex.eraseFacets_stellarSubdivision`,
  `PreAbstractSimplicialComplex.link_eraseFacets_singleton`:
  self-complement vanishing, facet-disjoint union complement recovery, double-complement involution,
  stellar-subdivision commutation, and singleton-link commutation for `sdiffFacets`.
- `PreAbstractSimplicialComplex.stellarEquivalent_sup_pillow_stellarSubdivision_edge`,
  `PreAbstractSimplicialComplex.sup_boundary_pillow_props`:
  side-collar stellar equivalence and manifold/boundary shelling properties for attaching the
  boundary-edge pillow `disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))`.
- `PreAbstractSimplicialComplex.inf_eraseFacets_eq_pseudomanifoldBoundary`,
  `PreAbstractSimplicialComplex.pseudomanifoldBoundary_eraseFacets`,
  `PreAbstractSimplicialComplex.isCombinatorialBall_eraseFacets_infinite`,
  `PreAbstractSimplicialComplex.newmanBall_fin_four_witness`:
  boundary intersection and boundary equality for `sdiffFacets`, Newman's theorem over infinite
  vertex supplies, and a concrete `Fin 4` witness deleting a `2`-ball of two triangles from the
  tetrahedral `2`-sphere.

## References

* J. W. Alexander, *The Combinatorial Theory of Complexes*,
  Ann. of Math. (2) 31 (1930), 292–320, doi:10.2307/1968099.
* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*,
  Geom. Topol. Monogr. 2 (1999), 299–320, doi:10.2140/gtm.1999.2.299.
* M. H. A. Newman, *A Theorem in Combinatory Topology*,
  J. London Math. Soc. s1-6 (1931), 186–192, doi:10.1112/jlms/s1-6.3.186.
-/

public section

open Finset
open PaperLib.PreAbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 1. Structural identities for `sdiffFacets` -/

section EraseFacetsIdentities

private lemma mem_iSup_nb {ι : Type*} {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} :
    σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_biSup_nb {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ x ∈ S, P x ↔ ∃ x ∈ S, σ ∈ P x := by
  simp only [mem_iSup_nb, exists_prop]

private lemma finite_faces_sup_nb {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

private lemma finite_faces_point_nb {κ : Type*} (v : κ) : (point v).faces.Finite := by
  rw [← simplex_singleton]
  exact finite_faces_simplex {v}

private lemma inf_eq_bot_symm_nb {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (h : X ⊓ Y = ⊥) : Y ⊓ X = ⊥ :=
  (inf_comm Y X).trans h

private lemma exists_fresh_nb {κ : Type*} [Infinite κ]
    {K : PreAbstractSimplicialComplex κ} (hK : K.faces.Finite) (avoid : Finset κ) :
    ∃ v : κ, v ∉ avoid ∧ ({v} : Finset κ) ∉ K := by
  classical
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (avoid ∪ hK.toFinset.biUnion id)
  refine ⟨v, fun h ↦ hv (mem_union_left _ h), fun h ↦ hv (mem_union_right _ ?_)⟩
  exact mem_biUnion.mpr ⟨{v}, hK.mem_toFinset.mpr h, mem_singleton_self v⟩

private lemma disjJoin_left_comm_nb {κ : Type*} [DecidableEq κ]
    (A B C : PreAbstractSimplicialComplex κ) :
    disjJoin A (disjJoin B C) = disjJoin B (disjJoin A C) := by
  rw [← disjJoin_assoc, disjJoin_comm A B, disjJoin_assoc]

private lemma pillow_rhs_reassoc_nb {κ : Type*} [DecidableEq κ]
    (M delX sb qD qzL : PreAbstractSimplicialComplex κ)
    (h1 : disjJoin sb (qD ⊔ qzL) = disjJoin sb qD ⊔ disjJoin sb qzL) :
    M ⊔ delX ⊔ disjJoin sb (qD ⊔ qzL) = M ⊔ disjJoin sb qzL ⊔ (delX ⊔ disjJoin sb qD) := by
  rw [h1]
  ac_rfl

/-- Deleting all `m`-facets of `S` from `S` itself yields `⊥`. -/
@[simp]
theorem eraseFacets_self {ι : Type*} (S : PreAbstractSimplicialComplex ι) (m : ℕ) :
    sdiffFacets S S m = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sdiffFacets_iff]
  exact ⟨fun ⟨_, _, hFS, _, hnot, _⟩ ↦ hnot hFS, False.elim⟩

/-- If `A` is pure of dimension `k` (`1 ≤ k`) and `A ⊓ B ≤ B.pseudomanifoldBoundary k`, then
`sdiffFacets (A ⊔ B) B k = A`. -/
theorem eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary {ι : Type*}
    {A B : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k) (hpA : A.IsPure k)
    (hinf : A ⊓ B ≤ B.pseudomanifoldBoundary k) :
    sdiffFacets (A ⊔ B) B k = A := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sdiffFacets_iff]
  constructor
  · rintro ⟨hne, F, hFAB, _, hFB, hσF⟩
    exact (A.isRelLowerSet_faces (hFAB.resolve_right hFB)).2 hσF hne
  · intro hσA
    obtain ⟨F, hFA, hσF, hFc⟩ := hpA.exists_coface hσA
    refine ⟨(A.isRelLowerSet_faces hσA).1, F, Or.inl hFA, hFc, fun hFB ↦ ?_, hσF⟩
    have hle := (isPure_pseudomanifoldBoundary B hk).card_le (hinf (mem_inf.mpr ⟨hFA, hFB⟩))
    omega

/-- Double facet-complement involution: if `S` and `B` are pure of dimension `m` with `B ≤ S`, then
`sdiffFacets S (sdiffFacets S B m) m = B`. -/
theorem eraseFacets_eraseFacets {ι : Type*} {S B : PreAbstractSimplicialComplex ι} {m : ℕ}
    (_hpS : S.IsPure m) (hpB : B.IsPure m) (hBS : B ≤ S) :
    sdiffFacets S (sdiffFacets S B m) m = B := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sdiffFacets_iff]
  constructor
  · rintro ⟨hne, F, hFS, hFc, hFE, hσF⟩
    have hFB : F ∈ B := by
      by_contra hnotB
      exact hFE (mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by omega), F, hFS, hFc, hnotB, Subset.rfl⟩)
    exact (B.isRelLowerSet_faces hFB).2 hσF hne
  · intro hσB
    obtain ⟨F, hFB, hσF, hFc⟩ := hpB.exists_coface hσB
    refine ⟨(B.isRelLowerSet_faces hσB).1, F, hBS hFB, hFc, fun hFE ↦ ?_, hσF⟩
    obtain ⟨-, G, _, hGc, hGB, hFG⟩ := mem_sdiffFacets_iff.mp hFE
    exact hGB (eq_of_subset_of_card_le hFG (by omega) ▸ hFB)

/-- For any pure `m`-complex `S`, subcomplex `B`, nonempty `τ`, and fresh vertex `{z} ∉ S`,
`sdiffFacets` commutes with stellar subdivision at `(τ, z)`. -/
theorem eraseFacets_stellarSubdivision {κ : Type*} [DecidableEq κ]
    {S B : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {m : ℕ}
    (hpS : S.IsPure m) (hBS : B ≤ S) (hτne : τ.Nonempty) (hz : ({z} : Finset κ) ∉ S) :
    sdiffFacets (stellarSubdivision S τ z) (stellarSubdivision B τ z) m =
      stellarSubdivision (sdiffFacets S B m) τ z := by
  let S' := stellarSubdivision S τ z
  let B' := stellarSubdivision B τ z
  let E := sdiffFacets S B m
  let E' := stellarSubdivision E τ z
  have hzB : ({z} : Finset κ) ∉ B := fun h ↦ hz (hBS h)
  have hzE : ({z} : Finset κ) ∉ E := fun h ↦ hz (sdiffFacets_le S B m h)
  have hpE : E.IsPure m := isPure_eraseFacets S B m
  have hpE' : E'.IsPure m := by
    by_cases hτE : τ ∈ E
    · exact (stellarEquivalent_stellarSubdivision hτE hzE).isPure_iff.mp hpE
    · rw [show E' = E from stellarSubdivision_eq_self_of_notMem hzE hτne hτE]
      exact hpE
  have htop_E : ∀ H : Finset κ, H.card = m + 1 → (H ∈ E ↔ H ∈ S ∧ H ∉ B) := fun H hHc ↦ by
    rw [mem_sdiffFacets_iff]
    constructor
    · rintro ⟨-, F, hFS, hFc, hFB, hHF⟩
      have hEq : H = F := eq_of_subset_of_card_le hHF (by omega)
      exact ⟨hEq ▸ hFS, hEq ▸ hFB⟩
    · rintro ⟨hHS, hHB⟩
      exact ⟨card_pos.mp (by omega), H, hHS, hHc, hHB, Subset.rfl⟩
  have hpS' : S'.IsPure m := by
    by_cases hτS : τ ∈ S
    · exact (stellarEquivalent_stellarSubdivision hτS hz).isPure_iff.mp hpS
    · rw [show S' = S from stellarSubdivision_eq_self_of_notMem hz hτne hτS]
      exact hpS
  refine (isPure_eraseFacets S' B' m).eq_of_facets_iff hpE' fun G hGc ↦ ?_
  have htop_S' : G ∈ sdiffFacets S' B' m ↔ G ∈ S' ∧ G ∉ B' := by
    rw [mem_sdiffFacets_iff]
    constructor
    · rintro ⟨-, F, hFS', hFc, hFB', hGF⟩
      have hEq : G = F := eq_of_subset_of_card_le hGF (by omega)
      exact ⟨hEq ▸ hFS', hEq ▸ hFB'⟩
    · rintro ⟨hGS', hGB'⟩
      exact ⟨card_pos.mp (by omega), G, hGS', hGc, hGB', Subset.rfl⟩
  rw [htop_S']
  by_cases hzG : z ∈ G
  · obtain ⟨ρ, rfl, hzρ⟩ : ∃ ρ : Finset κ, G = insert z ρ ∧ z ∉ ρ :=
      ⟨G.erase z, (insert_erase hzG).symm, notMem_erase z G⟩
    have hρc : ρ.card = m := by
      rw [card_insert_of_notMem hzρ] at hGc
      omega
    rw [insert_mem_stellarSubdivision_iff hzρ, insert_mem_stellarSubdivision_iff hzρ,
      insert_mem_stellarSubdivision_iff hzρ]
    constructor
    · rintro ⟨⟨hnotτ, hρτS⟩, hnotB⟩
      obtain ⟨x, hxτ, hxρ⟩ := not_subset.mp hnotτ
      have hle1 : m + 1 ≤ (ρ ∪ τ).card := by
        have hc := card_le_card (insert_subset (mem_union_right ρ hxτ) subset_union_left)
        rw [card_insert_of_notMem hxρ, hρc] at hc
        omega
      have hle2 : (ρ ∪ τ).card ≤ m + 1 := hpS.card_le hρτS
      have hρτc : (ρ ∪ τ).card = m + 1 := le_antisymm hle2 hle1
      exact ⟨hnotτ, (htop_E (ρ ∪ τ) hρτc).mpr ⟨hρτS, fun hρτB ↦ hnotB ⟨hnotτ, hρτB⟩⟩⟩
    · rintro ⟨hnotτ, hρτE⟩
      have hρτS : ρ ∪ τ ∈ S := sdiffFacets_le S B m hρτE
      obtain ⟨x, hxτ, hxρ⟩ := not_subset.mp hnotτ
      have hle1 : m + 1 ≤ (ρ ∪ τ).card := by
        have hc := card_le_card (insert_subset (mem_union_right ρ hxτ) subset_union_left)
        rw [card_insert_of_notMem hxρ, hρc] at hc
        omega
      have hρτc : (ρ ∪ τ).card = m + 1 := le_antisymm (hpS.card_le hρτS) hle1
      obtain ⟨_, hnotB⟩ := (htop_E (ρ ∪ τ) hρτc).mp hρτE
      exact ⟨⟨hnotτ, hρτS⟩, fun ⟨_, hb⟩ ↦ hnotB hb⟩
  · rw [mem_stellarSubdivision_iff_of_notMem hzG, mem_stellarSubdivision_iff_of_notMem hzG,
      mem_stellarSubdivision_iff_of_notMem hzG, htop_E G hGc]
    exact ⟨fun ⟨⟨hGS, hnτ⟩, hnB⟩ ↦ ⟨⟨hGS, fun hGB ↦ hnB ⟨hGB, hnτ⟩⟩, hnτ⟩,
      fun ⟨⟨hGS, hnGB⟩, hnτ⟩ ↦ ⟨⟨hGS, hnτ⟩, fun ⟨hGB, _⟩ ↦ hnGB hGB⟩⟩

/-- Taking the vertex link at `{v}` commutes with `sdiffFacets` across dimensions `d + 1` and
`d`. -/
theorem link_eraseFacets_singleton {κ : Type*} [DecidableEq κ]
    (S B : PreAbstractSimplicialComplex κ) (d : ℕ) (v : κ) :
    link (sdiffFacets S B (d + 1)) {v} = sdiffFacets (link S {v}) (link B {v}) d := by
  refine SetLike.ext fun α ↦ ?_
  rw [mem_link_nonempty, mem_sdiffFacets_iff]
  constructor
  · rintro ⟨hαne, hdis, hαvE⟩
    obtain ⟨-, F, hFS, hFc, hFB, hsub⟩ := mem_sdiffFacets_iff.mp hαvE
    have hvF : v ∈ F := hsub (mem_union_right α (mem_singleton_self v))
    have hGc : (F.erase v).card = d + 1 := by
      rw [card_erase_of_mem hvF, hFc]
      omega
    have hGu : F.erase v ∪ {v} = F := by
      rw [union_singleton, insert_erase hvF]
    have hGlkS : F.erase v ∈ link S {v} := mem_link_nonempty.mpr
      ⟨card_pos.mp (by omega), disjoint_singleton_right.mpr (notMem_erase v F), hGu.symm ▸ hFS⟩
    have hGlkB : F.erase v ∉ link B {v} := fun hb ↦ hFB (hGu ▸ (mem_link_nonempty.mp hb).2.2)
    exact ⟨hαne, F.erase v, hGlkS, hGc, hGlkB,
      subset_erase.mpr ⟨subset_union_left.trans hsub, disjoint_singleton_right.mp hdis⟩⟩
  · rintro ⟨hαne, G, hGlkS, hGc, hGlkB, hαG⟩
    obtain ⟨hGne, hGdis, hGvS⟩ := mem_link_nonempty.mp hGlkS
    have hvG : v ∉ G := disjoint_singleton_right.mp hGdis
    have hvα : v ∉ α := fun h ↦ hvG (hαG h)
    have hFc : (G ∪ {v}).card = d + 2 := by
      rw [union_singleton, card_insert_of_notMem hvG, hGc]
    have hFB : G ∪ {v} ∉ B := fun hb ↦ hGlkB (mem_link_nonempty.mpr ⟨hGne, hGdis, hb⟩)
    exact ⟨hαne, disjoint_singleton_right.mpr hvα, mem_sdiffFacets_iff.mpr
      ⟨hαne.mono subset_union_left, G ∪ {v}, hGvS, hFc, hFB,
        union_subset_union hαG Subset.rfl⟩⟩

end EraseFacetsIdentities

/-! ### 2. Inverse boundary-edge pillow stellar equivalence and boundary shelling -/

section BoundaryEdgePillow

/-- **Boundary-Edge Pillow Stellar Bridge**: when `X` is a combinatorial `k`-ball (`1 ≤ k`),
`{a, b} ∈ X.pseudomanifoldBoundary k` (`a ≠ b`), `{z} ∉ X`, and `M` is a finite-face precomplex
avoiding `{a, b}` with `M ⊓ stellarSubdivision X {a, b} z = (stellarSubdivision X {a, b}
z).pseudomanifoldBoundary k`, gluing `M` to `stellarSubdivision X {a, b} z` is intrinsically
stellar equivalent to gluing `M ⊔ disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b})
(k - 2))` to `X`. -/
theorem stellarEquivalent_sup_pillow_stellarSubdivision_edge {κ : Type*} [DecidableEq κ]
    [Infinite κ] {M X : PreAbstractSimplicialComplex κ} {a b z : κ} {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialBall X k) (hMf : M.faces.Finite)
    (hab : a ≠ b) (hab_bdry : ({a, b} : Finset κ) ∈ X.pseudomanifoldBoundary k)
    (hz : ({z} : Finset κ) ∉ X) (hab_not_M : ({a, b} : Finset κ) ∉ M)
    (hinter : M ⊓ stellarSubdivision X {a, b} z =
      (stellarSubdivision X {a, b} z).pseudomanifoldBoundary k) :
    StellarEquivalent (M ⊔ stellarSubdivision X {a, b} z)
      (M ⊔ disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2)) ⊔ X) := by
  let τ : Finset κ := {a, b}
  have hτne : τ.Nonempty := insert_nonempty a {b}
  have hτX : τ ∈ X := pseudomanifoldBoundary_le X k hab_bdry
  have hab_ball : τ ∈ ballBoundary X k := by
    rwa [ballBoundary_of_ne_zero X (by omega)]
  obtain ⟨_, hD_ball, hL_eq⟩ := link_ballBoundary_pair hX hab hab_ball
  let D := link X τ
  let L := ballBoundary D (k - 2)
  have hL_eq' : L = link (ballBoundary X k) τ := hL_eq
  let Fixed := M ⊔ deletion X τ
  let K₁ := simplexBoundary τ
  let P := disjJoin (simplex {a, b, z}) L
  have hL_le_X : L ≤ X :=
    (ballBoundary_le D (k - 2)).trans ((link_le_deletion_of_nonempty hτne).trans deletion_le)
  have hFixed_fin : Fixed.faces.Finite :=
    finite_faces_sup_nb hMf (hX.finite_faces.subset deletion_le)
  have hK₁_fin : K₁.faces.Finite := finite_faces_simplexBoundary τ
  have hP_fin : P.faces.Finite :=
    finite_faces_disjJoin (finite_faces_simplex {a, b, z}) (hX.finite_faces.subset hL_le_X)
  have htot_fin : (Fixed ⊔ K₁ ⊔ P ⊔ X).faces.Finite :=
    finite_faces_sup_nb (finite_faces_sup_nb (finite_faces_sup_nb hFixed_fin hK₁_fin) hP_fin)
      hX.finite_faces
  obtain ⟨q, hq_av, hq_not⟩ := exists_fresh_nb htot_fin {z, a, b}
  have hzq : z ≠ q := fun e ↦ hq_av (e ▸ mem_insert_self z {a, b})
  have hqM : ({q} : Finset κ) ∉ M := fun h ↦ hq_not (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hqX : ({q} : Finset κ) ∉ X := fun h ↦ hq_not (Or.inr h)
  have hq_MPX : ({q} : Finset κ) ∉ M ⊔ P ⊔ X := by
    rintro ((hM | hP) | hXm)
    · exact hqM hM
    · exact hq_not (Or.inl (Or.inr hP))
    · exact hqX hXm
  have hq_FK₁ : ({q} : Finset κ) ∉ Fixed ⊔ K₁ :=
    fun h ↦ hq_not (Or.inl (Or.inl h))
  have hsub : disjJoin K₁ D ≤ Fixed := by
    rw [show disjJoin K₁ D = closedStar X τ ⊓ deletion X τ from
      (closedStar_inf_deletion_eq_disjJoin hτX).symm]
    exact inf_le_right.trans le_sup_right
  have hK₁D : K₁ ⊓ D = ⊥ := inf_eq_bot_iff_forall_singleton.mpr fun u huK huD ↦
    disjoint_left.mp (mem_link.mp huD).2.1 (mem_singleton_self u)
      ((mem_simplexBoundary.mp huK).2.subset (mem_singleton_self u))
  have hz_K₁D : ({z} : Finset κ) ∉ K₁ ⊔ D := by
    rintro (hK | hD)
    · exact hz (singleton_mem_of_mem hτX
        ((mem_simplexBoundary.mp hK).2.subset (mem_singleton_self z)))
    · exact hz (deletion_le (link_le_deletion_of_nonempty hτne hD))
  have hz_bdry : ∀ σ ∈ D, insert z σ ∈ Fixed → σ ∈ ballBoundary D (k - 2) := fun σ hσD hins ↦ by
    obtain ⟨hσne, hσdis, hστX⟩ := mem_link_nonempty.mp hσD
    have hσX : σ ∈ X := (X.isRelLowerSet_faces hστX).2 subset_union_left hσne
    have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσX
    have hins_M : insert z σ ∈ M := hins.resolve_right fun hdel ↦
      hz (deletion_le (singleton_mem_of_mem hdel (mem_insert_self z σ)))
    have hnot_τ_σ : ¬ τ ⊆ σ := fun hsub ↦ disjoint_left.mp hσdis (hsub (mem_insert_self a {b}))
      (mem_insert_self a {b})
    have hins_sd : insert z σ ∈ stellarSubdivision X τ z :=
      (insert_mem_stellarSubdivision_iff hzσ).mpr ⟨hnot_τ_σ, hστX⟩
    have hins_inter : insert z σ ∈ (stellarSubdivision X τ z).pseudomanifoldBoundary k :=
      hinter ▸ mem_inf.mpr ⟨hins_M, hins_sd⟩
    rw [PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision
      hk hX.isPure hz] at hins_inter
    obtain ⟨_, hστ_bdry⟩ := (insert_mem_stellarSubdivision_iff hzσ).mp hins_inter
    rw [← ballBoundary_of_ne_zero X (by omega)] at hστ_bdry
    exact show σ ∈ L from hL_eq'.symm ▸ mem_link_nonempty.mpr ⟨hσne, hσdis, hστ_bdry⟩
  have hse_sc := sideCollar_stellarEquivalent hD_ball hFixed_fin hK₁_fin hsub hK₁D
    hz_K₁D hq_FK₁ hzq hz_bdry
  have hLHS : Fixed ⊔ disjJoin K₁ (disjJoin (point z) D) =
      M ⊔ stellarSubdivision X τ z := by
    dsimp only [Fixed, K₁, D]
    rw [stellarSubdivision_eq_deletion_sup_disjJoin hτX hz,
      closedStar_inf_deletion_eq_disjJoin hτX, disjJoin_left_comm_nb, sup_assoc]
  have habz_eq : ({a, b, z} : Finset κ) = insert z τ := by
    change insert a (insert b {z}) = insert z {a, b}
    rw [pair_comm b z, insert_comm a z {b}]
  have hP_join : P = disjJoin (simplex τ) (disjJoin (point z) L) := by
    dsimp only [P]
    rw [habz_eq, ← disjJoin_point_simplex, disjJoin_comm (point z) (simplex τ), disjJoin_assoc]
  have hτ_pzL : simplex τ ⊓ disjJoin (point z) L = ⊥ := by
    rw [inf_comm, disjJoin_inf_eq_bot_iff]
    exact ⟨point_inf_eq_bot_iff.mpr fun h ↦
        hz (singleton_mem_of_mem hτX (singleton_mem_simplex.mp h)),
      inf_eq_bot_iff_forall_singleton.mpr fun u huL huτ ↦
        disjoint_left.mp (mem_link.mp (ballBoundary_le D (k - 2) huL)).2.1
          (mem_singleton_self u) (singleton_mem_simplex.mp huτ)⟩
  have hq_pzL : ({q} : Finset κ) ∉ disjJoin (point z) L := by
    rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
    exact fun h ↦ h.elim hzq.symm (fun hL ↦ hqX (hL_le_X hL))
  have hqτ : q ∉ τ := fun h ↦ hqX (singleton_mem_of_mem hτX h)
  have hRHS : Fixed ⊔ disjJoin K₁ (disjJoin (point q) D ⊔ disjJoin (simplex {q, z}) L) =
      stellarSubdivision (M ⊔ P ⊔ X) τ q := by
    rw [stellarSubdivision_sup, stellarSubdivision_sup,
      stellarSubdivision_eq_self_of_notMem hqM hτne hab_not_M,
      hP_join, stellarSubdivision_disjJoin_left hτ_pzL hτne hτ_pzL hq_pzL,
      stellarSubdivision_simplex_self hτne hqτ,
      disjJoin_assoc (simplexBoundary τ) (point q) (disjJoin (point z) L),
      ← disjJoin_assoc (point q) (point z) L, disjJoin_point_point q z,
      stellarSubdivision_eq_deletion_sup_disjJoin hτX hqX,
      closedStar_inf_deletion_eq_disjJoin hτX,
      disjJoin_left_comm_nb (point q) (simplexBoundary τ) D]
    exact pillow_rhs_reassoc_nb M (deletion X τ) K₁ (disjJoin (point q) D)
      (disjJoin (simplex {q, z}) L) (disjJoin_sup_right _ _ _)
  exact (hLHS ▸ hRHS ▸ hse_sc).trans
    (stellarEquivalent_stellarSubdivision (Or.inr hτX) hq_MPX).symm

/-- **Manifold Shelling and Boundary Recovery for the Boundary-Edge Pillow**: under the hypotheses
of `stellarEquivalent_sup_pillow_stellarSubdivision_edge` together with `M.IsCombinatorialManifold
k` and `M.pseudomanifoldBoundary k = (stellarSubdivision X {a, b} z).pseudomanifoldBoundary k`,
attaching `P := disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))` onto `M`
satisfies `StellarEquivalent M (M ⊔ P)`, `(M ⊔ P).pseudomanifoldBoundary k =
X.pseudomanifoldBoundary k`, and `(M ⊔ P) ⊓ X = X.pseudomanifoldBoundary k`. -/
theorem sup_boundary_pillow_props {κ : Type*} [DecidableEq κ] [Infinite κ]
    {M X : PreAbstractSimplicialComplex κ} {a b z : κ} {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialBall X k)
    (hMm : M.IsCombinatorialManifold k) (hMf : M.faces.Finite)
    (hab : a ≠ b) (hab_bdry : ({a, b} : Finset κ) ∈ X.pseudomanifoldBoundary k)
    (hz : ({z} : Finset κ) ∉ X) (hab_not_M : ({a, b} : Finset κ) ∉ M)
    (hM_bdry : M.pseudomanifoldBoundary k =
      (stellarSubdivision X {a, b} z).pseudomanifoldBoundary k)
    (hinter : M ⊓ stellarSubdivision X {a, b} z =
      (stellarSubdivision X {a, b} z).pseudomanifoldBoundary k) :
    let P := disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))
    StellarEquivalent M (M ⊔ P) ∧
      (M ⊔ P).pseudomanifoldBoundary k = X.pseudomanifoldBoundary k ∧
      (M ⊔ P) ⊓ X = X.pseudomanifoldBoundary k := by
  let τ : Finset κ := {a, b}
  let Y := stellarSubdivision X τ z
  let bdryX := X.pseudomanifoldBoundary k
  let D := link X τ
  let L := ballBoundary D (k - 2)
  let W₀ : Finset κ := {a, b, z}
  let P := disjJoin (simplex W₀) L
  have hτne : τ.Nonempty := insert_nonempty a {b}
  have hτX : τ ∈ X := pseudomanifoldBoundary_le X k hab_bdry
  have hab_ball : τ ∈ ballBoundary X k := by
    rwa [ballBoundary_of_ne_zero X (by omega)]
  obtain ⟨hk2, hD_ball, hL_eq⟩ := link_ballBoundary_pair hX hab hab_ball
  have hL_bdryX : L = link bdryX τ := by
    rw [show L = ballBoundary D (k - 2) from rfl, hL_eq, ballBoundary_of_ne_zero X (by omega)]
  have hz_bdryX : ({z} : Finset κ) ∉ bdryX := fun h ↦ hz (pseudomanifoldBoundary_le X k h)
  have hza : z ≠ a := fun e ↦ hz (e ▸ singleton_mem_of_mem hτX (mem_insert_self a {b}))
  have hzb : z ≠ b := fun e ↦
    hz (e ▸ singleton_mem_of_mem hτX (mem_insert_of_mem (mem_singleton_self b)))
  have hbdryY_eq : Y.pseudomanifoldBoundary k =
      deletion bdryX τ ⊔ disjJoin (point z) (disjJoin (simplexBoundary τ) L) := by
    rw [show Y = stellarSubdivision X τ z from rfl,
      PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk hX.isPure
        hz,
      stellarSubdivision_eq_deletion_sup_disjJoin hab_bdry hz_bdryX,
      closedStar_inf_deletion_eq_disjJoin hab_bdry, ← hL_bdryX]
  have her_a : W₀.erase a = {b, z} := by
    dsimp only [W₀]
    rw [erase_insert (by simp [hab, hza.symm])]
  have her_b : W₀.erase b = {a, z} := by
    change (insert a (insert b ({z} : Finset κ))).erase b = {a, z}
    rw [erase_insert_of_ne hab, erase_insert (mem_singleton.not.mpr hzb.symm)]
  have her_z : W₀.erase z = τ := by
    change (insert a (insert b ({z} : Finset κ))).erase z = {a, b}
    rw [erase_insert_of_ne hza.symm, erase_insert_of_ne hzb.symm, erase_singleton,
      insert_empty_eq]
  have hW₀c : W₀.card = 3 := by
    change (insert a (insert b ({z} : Finset κ))).card = 3
    rw [card_insert_of_notMem (by simp [hab, hza.symm]),
      card_insert_of_notMem (mem_singleton.not.mpr hzb.symm), card_singleton]
  have hRW : τ ⊆ W₀ := fun x hx ↦
    (mem_insert.mp hx).elim (fun e ↦ e ▸ mem_insert_self a {b, z})
      (fun e ↦ mem_singleton.mp e ▸ mem_insert_of_mem (mem_insert_self b {z}))
  have hτc : τ.card = 2 := card_pair hab
  have hsdiff_eq : W₀ \ τ = {z} := by
    ext u
    simp only [W₀, τ, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun e ↦ False.elim (h2 (Or.inl e)))
        (fun h3 ↦ h3.elim (fun e ↦ False.elim (h2 (Or.inr e))) id),
      fun e ↦ ⟨Or.inr (Or.inr e), fun h ↦ h.elim (fun ea ↦ hza (e.symm.trans ea))
        (fun eb ↦ hzb (e.symm.trans eb))⟩⟩
  have hbiSup_eq : (⨆ v ∈ τ, simplex (W₀.erase v)) =
      disjJoin (point z) (simplexBoundary τ) := by
    have h1 : (⨆ v ∈ τ, simplex (W₀.erase v)) = simplex {b, z} ⊔ simplex {a, z} := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_biSup_nb, mem_sup]
      constructor
      · rintro ⟨v, hv, hσ⟩
        rcases mem_insert.mp hv with rfl | hvb
        · exact Or.inl (her_a ▸ hσ)
        · exact Or.inr (her_b ▸ (mem_singleton.mp hvb ▸ hσ))
      · rintro (h1 | h2)
        · exact ⟨a, mem_insert_self a {b}, her_a.symm ▸ h1⟩
        · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), her_b.symm ▸ h2⟩
    rw [h1, simplexBoundary_pair_eq_sup_point hab, disjJoin_sup_right,
      disjJoin_point_point z a, disjJoin_point_point z b, pair_comm z a, pair_comm z b, sup_comm]
  have hattach_eq : disjJoin (⨆ v ∈ τ, simplex (W₀.erase v)) L =
      disjJoin (point z) (disjJoin (simplexBoundary τ) L) := by
    rw [hbiSup_eq, disjJoin_assoc]
  have hinter_MP : M ⊓ P = disjJoin (⨆ v ∈ τ, simplex (W₀.erase v)) L := by
    refine le_antisymm (fun σ hσ ↦ ?_) ?_
    · obtain ⟨hσM, hσP⟩ := mem_inf.mp hσ
      have hnot_τ : ¬ τ ⊆ σ := fun hsub ↦ hab_not_M ((M.isRelLowerSet_faces hσM).2 hsub hτne)
      have hα_mem : ∀ α : Finset κ, α ∈ simplex W₀ → ¬ τ ⊆ α →
          α ∈ ⨆ v ∈ τ, simplex (W₀.erase v) := fun α hα hn ↦ by
        obtain ⟨hαne, hαW⟩ := mem_simplex.mp hα
        obtain ⟨v, hvτ, hvα⟩ := not_subset.mp hn
        exact (mem_biSup_nb τ _).mpr ⟨v, hvτ, mem_simplex.mpr ⟨hαne, subset_erase.mpr ⟨hαW, hvα⟩⟩⟩
      rcases mem_disjJoin_iff.mp hσP with hW | hL | ⟨α, hα, β, hβ, rfl⟩
      · exact left_le_disjJoin _ L (hα_mem σ hW hnot_τ)
      · exact right_le_disjJoin _ L hL
      · have hnot_τα : ¬ τ ⊆ α := fun hs ↦ hnot_τ (hs.trans subset_union_left)
        exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, hα_mem α hα hnot_τα, β, hβ, rfl⟩))
    · refine le_inf ?_ (disjJoin_mono (fun σ hσ ↦ ?_) le_rfl)
      · rw [hattach_eq]
        exact le_sup_right.trans (hbdryY_eq ▸ hinter ▸ inf_le_left)
      · obtain ⟨v, _, hv_er⟩ := (mem_biSup_nb τ _).mp hσ
        exact simplex_mono (erase_subset v W₀) hv_er
  have hbdry_MP : M ⊓ P ≤ M.pseudomanifoldBoundary k := by
    rw [hinter_MP, hattach_eq, hM_bdry, hbdryY_eq]
    exact le_sup_right
  have hnotz_P : ∀ σ : Finset κ, z ∉ σ → σ ∈ P → σ ∈ disjJoin (simplex τ) L := fun σ hzσ hσP ↦ by
    have hsub_τ : ∀ α : Finset κ, α ⊆ W₀ → z ∉ α → α ⊆ τ := fun α hαW hzα x hx ↦ by
      rcases mem_insert.mp (hαW hx) with rfl | h1
      · exact mem_insert_self x {b}
      · rcases mem_insert.mp h1 with rfl | h2
        · exact mem_insert_of_mem (mem_singleton_self x)
        · exact False.elim (hzα (mem_singleton.mp h2 ▸ hx))
    rcases mem_disjJoin_iff.mp hσP with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
    · exact left_le_disjJoin _ L (mem_simplex.mpr ⟨(mem_simplex.mp h1).1,
        hsub_τ σ (mem_simplex.mp h1).2 hzσ⟩)
    · exact right_le_disjJoin _ L h2
    · exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, mem_simplex.mpr ⟨(mem_simplex.mp hα).1,
        hsub_τ α (mem_simplex.mp hα).2 (fun h ↦ hzσ (mem_union_left β h))⟩, β, hβ, rfl⟩))
  have hinter_MPX : (M ⊔ P) ⊓ X = bdryX := by
    have hMX : M ⊓ X = deletion bdryX τ := by
      refine le_antisymm (fun σ hσ ↦ ?_) ?_
      · obtain ⟨hσM, hσX⟩ := mem_inf.mp hσ
        have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσX
        have hnot_τ : ¬ τ ⊆ σ := fun hs ↦
          hab_not_M ((M.isRelLowerSet_faces hσM).2 hs hτne)
        have hσY : σ ∈ Y := (mem_stellarSubdivision_iff_of_notMem hzσ).mpr ⟨hσX, hnot_τ⟩
        have hσ_bdryY : σ ∈ stellarSubdivision bdryX τ z := by
          rw [← PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision hk
            hX.isPure hz]
          exact hinter ▸ mem_inf.mpr ⟨hσM, hσY⟩
        exact mem_deletion.mpr ((mem_stellarSubdivision_iff_of_notMem hzσ).mp hσ_bdryY)
      · exact le_inf
          ((le_sup_left.trans hbdryY_eq.symm.le).trans (hinter ▸ inf_le_left))
          (deletion_le.trans (pseudomanifoldBoundary_le X k))
    have hPX : P ⊓ X = closedStar bdryX τ := by
      have hcs_eq : closedStar bdryX τ = disjJoin (simplex τ) L := by
        rw [closedStar_eq_disjJoin_simplex_link hab_bdry, hL_bdryX]
      refine le_antisymm (fun σ hσ ↦ ?_) ?_
      · obtain ⟨hσP, hσX⟩ := mem_inf.mp hσ
        exact hcs_eq ▸ hnotz_P σ (notMem_of_singleton_notMem hz hσX) hσP
      · exact le_inf
          (hcs_eq.le.trans (disjJoin_mono (simplex_mono hRW) le_rfl))
          (closedStar_le.trans (pseudomanifoldBoundary_le X k))
    refine le_antisymm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hMP, hσX⟩ := mem_inf.mp hσ
      rcases mem_sup.mp hMP with hM | hP
      · exact deletion_le (hMX ▸ mem_inf.mpr ⟨hM, hσX⟩)
      · exact closedStar_le (hPX ▸ mem_inf.mpr ⟨hP, hσX⟩)
    · rw [← closedStar_sup_deletion (K := bdryX) (σ := τ)] at hσ
      rcases mem_sup.mp hσ with hcs | hdel
      · have hmem := hPX.symm ▸ hcs
        exact mem_inf.mpr ⟨Or.inr (mem_inf.mp hmem).1, (mem_inf.mp hmem).2⟩
      · have hmem := hMX.symm ▸ hdel
        exact mem_inf.mpr ⟨Or.inl (mem_inf.mp hmem).1, (mem_inf.mp hmem).2⟩
  change StellarEquivalent M (M ⊔ P) ∧
    (M ⊔ P).pseudomanifoldBoundary k = bdryX ∧ (M ⊔ P) ⊓ X = bdryX
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · have hL0 : L = ⊥ := ballBoundary_zero D
    have hP_simp : P = simplex W₀ := by
      dsimp only [P]
      rw [hL0, disjJoin_bot_right]
    have hinter_simp : M ⊓ simplex W₀ = ⨆ v ∈ τ, simplex (W₀.erase v) := by
      rw [← hP_simp, hinter_MP, hL0, disjJoin_bot_right]
    have hbdry_simp : M ⊓ simplex W₀ ≤ M.pseudomanifoldBoundary 2 := hP_simp ▸ hbdry_MP
    have hse := hMm.stellarEquivalent_sup_simplex hMf (by omega) hW₀c hRW (by omega)
      (by omega) hinter_simp hbdry_simp
    refine ⟨hP_simp.symm ▸ hse, ?_, hinter_MPX⟩
    rw [hP_simp]
    refine (isPure_pseudomanifoldBoundary (M ⊔ simplex W₀) (by omega)).eq_of_facets_iff
      (isPure_pseudomanifoldBoundary X (by omega)) fun ρ hρc_sub ↦ ?_
    have hρc : ρ.card = 2 := by omega
    rw [mem_pseudomanifoldBoundary_sup_simplex_iff hMm (by omega) hW₀c hRW (by omega)
      (by omega) hinter_simp hbdry_simp hρc, hsdiff_eq]
    constructor
    · rintro (⟨hρM_b, hnW⟩ | ⟨u, hu, rfl⟩)
      · rw [hM_bdry, hbdryY_eq, hL0, disjJoin_bot_right] at hρM_b
        rcases mem_sup.mp hρM_b with hdel | hzb_mem
        · exact deletion_le hdel
        · rw [← hbiSup_eq] at hzb_mem
          obtain ⟨v, _, hv_er⟩ := (mem_biSup_nb τ _).mp hzb_mem
          exact False.elim (hnW ((mem_simplex.mp hv_er).2.trans (erase_subset v W₀)))
      · rw [mem_singleton.mp hu, her_z]
        exact hab_bdry
    · intro hρ_bx
      by_cases hρ_eq : ρ = τ
      · exact Or.inr ⟨z, mem_singleton_self z, hρ_eq.trans her_z.symm⟩
      · left
        have hnot_sub_τ : ¬ τ ⊆ ρ := fun hs ↦ hρ_eq (eq_of_subset_of_card_le hs (by omega)).symm
        have hzρ : z ∉ ρ := notMem_of_singleton_notMem hz_bdryX hρ_bx
        refine ⟨?_, fun hsubW ↦ hnot_sub_τ ?_⟩
        · rw [hM_bdry, hbdryY_eq]
          exact Or.inl (mem_deletion.mpr ⟨hρ_bx, hnot_sub_τ⟩)
        · have hρ_sub_τ : ρ ⊆ τ := fun x hx ↦ by
            rcases mem_insert.mp (hsubW hx) with rfl | h1
            · exact mem_insert_self x {b}
            · rcases mem_insert.mp h1 with rfl | h2
              · exact mem_insert_of_mem (mem_singleton_self x)
              · exact False.elim (hzρ (mem_singleton.mp h2 ▸ hx))
          exact (eq_of_subset_of_card_le hρ_sub_τ (by omega)) ▸ Subset.rfl
  · have hL_sph : IsCombinatorialSphere L (k - 3) := by
      dsimp only [L]
      rw [ballBoundary_of_ne_zero D (by omega)]
      open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
        (isCombinatorialSphere_pseudomanifoldBoundary) in
      exact isCombinatorialSphere_pseudomanifoldBoundary hD_ball (by omega)
    have hdis_WL : simplex W₀ ⊓ L = ⊥ := inf_eq_bot_iff_forall_singleton.mpr fun u huW huL ↦ by
      have hu_not_τ : u ∉ τ := disjoint_left.mp (mem_link.mp (hL_bdryX ▸ huL)).2.1
        (mem_singleton_self u)
      rcases mem_insert.mp (singleton_mem_simplex.mp huW) with rfl | h1
      · exact hu_not_τ (mem_insert_self u {b})
      · rcases mem_insert.mp h1 with rfl | h2
        · exact hu_not_τ (mem_insert_of_mem (mem_singleton_self u))
        · exact hz_bdryX (deletion_le (link_le_deletion_of_nonempty hτne
            (mem_singleton.mp h2 ▸ (hL_bdryX ▸ huL))))
    have hse := hMm.stellarEquivalent_sup_disjJoin_sphere hMf hL_sph hRW (by omega)
      (by omega) (by omega) hdis_WL hab_not_M hinter_MP hbdry_MP
    refine ⟨hse, ?_, hinter_MPX⟩
    refine (isPure_pseudomanifoldBoundary (M ⊔ P) hk).eq_of_facets_iff
      (isPure_pseudomanifoldBoundary X hk) fun ρ hρc_sub ↦ ?_
    have hρc : ρ.card = k := by omega
    rw [mem_pseudomanifoldBoundary_sup_disjJoin_sphere_iff hL_sph hMm hRW (by omega)
      (by omega) (by omega) hdis_WL hab_not_M hinter_MP hbdry_MP hρc, hsdiff_eq]
    constructor
    · rintro (⟨hρM_b, hnP⟩ | ⟨u, hu, hρu⟩)
      · rw [hM_bdry, hbdryY_eq] at hρM_b
        rcases mem_sup.mp hρM_b with hdel | hzb_mem
        · exact deletion_le hdel
        · rw [← hattach_eq] at hzb_mem
          refine False.elim (hnP (disjJoin_mono (fun σ hσ ↦ ?_) le_rfl hzb_mem))
          obtain ⟨v, _, hv_er⟩ := (mem_biSup_nb τ _).mp hσ
          exact simplex_mono (erase_subset v W₀) hv_er
      · rw [mem_singleton.mp hu, her_z] at hρu
        have hcs_eq : closedStar bdryX τ = disjJoin (simplex τ) L := by
          rw [closedStar_eq_disjJoin_simplex_link hab_bdry, hL_bdryX]
        exact closedStar_le (hcs_eq.symm ▸ hρu)
    · intro hρ_bx
      by_cases hτ_sub : τ ⊆ ρ
      · right
        refine ⟨z, mem_singleton_self z, ?_⟩
        rw [her_z]
        have hcs_eq : closedStar bdryX τ = disjJoin (simplex τ) L := by
          rw [closedStar_eq_disjJoin_simplex_link hab_bdry, hL_bdryX]
        rw [← hcs_eq]
        exact mem_closedStar_nonempty.mpr
          ⟨card_pos.mp (by omega), (union_eq_left.mpr hτ_sub).symm ▸ hρ_bx⟩
      · left
        refine ⟨?_, fun hρP ↦ hτ_sub ?_⟩
        · rw [hM_bdry, hbdryY_eq]
          exact Or.inl (mem_deletion.mpr ⟨hρ_bx, hτ_sub⟩)
        · have hρ_join := hnotz_P ρ (notMem_of_singleton_notMem hz_bdryX hρ_bx) hρP
          have hsum_c : ρ.card = τ.card + (k - 2) := by
            rw [hρc, hτc]
            omega
          exact subset_of_mem_disjJoin_simplex hρ_join hsum_c (fun _ hβ ↦ by
            have hle := hL_sph.isPure.card_le hβ
            omega)

end BoundaryEdgePillow

/-! ### 3. Newman's complementary ball theorem (`Newman(k)`) -/

section NewmanTheorem

/-- For any combinatorial `k`-sphere `S` (`1 ≤ k`) and combinatorial `k`-manifold `B ≤ S`,
`sdiffFacets S B k ⊓ B = B.pseudomanifoldBoundary k`. -/
theorem inf_eraseFacets_eq_pseudomanifoldBoundary {κ : Type*} [DecidableEq κ]
    {S B : PreAbstractSimplicialComplex κ} {k : ℕ} (hk : 1 ≤ k)
    (hS : IsCombinatorialSphere S k) (hB : B.IsCombinatorialManifold k) (hBS : B ≤ S) :
    sdiffFacets S B k ⊓ B = B.pseudomanifoldBoundary k := by
  let E := sdiffFacets S B k
  refine le_antisymm (fun σ hσ ↦ ?_) (le_inf (fun σ hσ ↦ ?_) (pseudomanifoldBoundary_le B k))
  · obtain ⟨hσE, hσB⟩ := mem_inf.mp hσ
    obtain ⟨_, F, hFS, hFc, hFB, hσF⟩ := mem_sdiffFacets_iff.mp hσE
    have hσ_le : σ.card ≤ k := by
      have h1 := hB.isPure.card_le hσB
      have hne : σ.card ≠ k + 1 := fun hc ↦ hFB (eq_of_subset_of_card_le hσF (by omega) ▸ hσB)
      omega
    by_contra hnot_bdry
    have hlkB : IsCombinatorialSphere (link B σ) (k - σ.card) :=
      open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
        (notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link) in
      (notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
        hB hk hσB hσ_le).mp hnot_bdry
    have hlkS : IsCombinatorialSphere (link S σ) (k - σ.card) :=
      hS.link_isCombinatorialSphere (hBS hσB) hσ_le
    have hlk_eq : link B σ = link S σ :=
      eq_of_le_of_isCombinatorialSphere (link_mono hBS) hlkB hlkS
    have hsdiff_ne : (F \ σ).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset hσF, hFc]
      omega)
    have hFlkS : F \ σ ∈ link S σ := mem_link_nonempty.mpr
      ⟨hsdiff_ne, sdiff_disjoint, (sdiff_union_of_subset hσF).symm ▸ hFS⟩
    have hFlkB : F \ σ ∈ link B σ := hlk_eq.symm ▸ hFlkS
    exact hFB (sdiff_union_of_subset hσF ▸ (mem_link_nonempty.mp hFlkB).2.2)
  · obtain ⟨ρ, hρ_bdry, hσρ, hρc_sub⟩ := (isPure_pseudomanifoldBoundary B hk).exists_coface hσ
    have hρc : ρ.card = k := by omega
    have hρB : ρ ∈ B := pseudomanifoldBoundary_le B k hρ_bdry
    have hlkB : IsCombinatorialBall (link B ρ) 0 := by
      open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
        (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link) in
      simpa [hρc] using
        (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
          hB hk hρB (by omega)).mp hρ_bdry
    have hlkS : IsCombinatorialSphere (link S ρ) 0 := by
      simpa [hρc] using hS.link_isCombinatorialSphere (hBS hρB) (by omega)
    have hnot_le : ¬ link S ρ ≤ link B ρ := fun hle ↦ by
      have hEq : link S ρ = link B ρ := le_antisymm hle (link_mono hBS)
      have h1 := PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hlkS
      have h2 :=
        PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.eulerChar_eq_one (hEq ▸ hlkB)
      omega
    obtain ⟨ω, hωS, hωB⟩ : ∃ ω ∈ link S ρ, ω ∉ link B ρ := by
      by_contra h
      exact hnot_le fun ω hω ↦ by_contra fun hn ↦ h ⟨ω, hω, hn⟩
    have hωc : ω.card = 1 := le_antisymm (hlkS.isPure.card_le hωS)
      (card_pos.mpr (mem_link_nonempty.mp hωS).1)
    obtain ⟨_, hdis, hωρS⟩ := mem_link_nonempty.mp hωS
    have hFc : (ω ∪ ρ).card = k + 1 := by
      rw [card_union_of_disjoint hdis, hωc, hρc]
      omega
    have hFB : ω ∪ ρ ∉ B := fun hb ↦ hωB (mem_link_nonempty.mpr ⟨card_pos.mp (by omega), hdis, hb⟩)
    exact mem_sdiffFacets_iff.mpr ⟨((B.pseudomanifoldBoundary k).isRelLowerSet_faces hσ).1,
      ω ∪ ρ, hωρS, hFc, hFB, hσρ.trans subset_union_right⟩

/-- For any combinatorial `k`-sphere `S` (`1 ≤ k`) and subcomplex `B ≤ S`, the `k`-dimensional
pseudomanifold boundary of `sdiffFacets S B k` equals `B.pseudomanifoldBoundary k`. -/
theorem pseudomanifoldBoundary_eraseFacets {κ : Type*} [DecidableEq κ]
    {S B : PreAbstractSimplicialComplex κ} {k : ℕ} (hk : 1 ≤ k)
    (hS : IsCombinatorialSphere S k) (hBS : B ≤ S) :
    (sdiffFacets S B k).pseudomanifoldBoundary k = B.pseudomanifoldBoundary k := by
  let E := sdiffFacets S B k
  have hclosed := hS.isClosedWeakPseudomanifold
  refine (isPure_pseudomanifoldBoundary E hk).eq_of_facets_iff
    (isPure_pseudomanifoldBoundary B hk) fun ρ hρc_sub ↦ ?_
  have hρc : ρ.card = k := by omega
  have hρne : ρ.Nonempty := card_pos.mp (by omega)
  rw [mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc,
    mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc,
    isBoundaryRidge_iff, isBoundaryRidge_iff, isRidge_iff, isRidge_iff]
  by_cases hρS : ρ ∈ S
  · have hnb : ¬ S.IsBoundaryRidge k ρ := fun hb ↦ by
      have hmem_b := (mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc).mpr hb
      rw [(isClosedWeakPseudomanifold_iff.mp hclosed).2] at hmem_b
      exact hmem_b
    have hint : S.IsInteriorRidge k ρ :=
      (isClosedWeakPseudomanifold_iff.mp hclosed).1.isInteriorRidge_iff_not_isBoundaryRidge.mpr
        ⟨isRidge_iff.mpr ⟨hρS, hρc⟩, hnb⟩
    obtain ⟨_, γ₁, γ₂, hγ_ne, hpair_eq⟩ := isInteriorRidge_iff_exists_pair.mp hint
    have hγ₁_inc : γ₁ ∈ S.incidentFacets k ρ := hpair_eq ▸ Set.mem_insert γ₁ {γ₂}
    have hγ₂_inc : γ₂ ∈ S.incidentFacets k ρ :=
      hpair_eq ▸ Set.mem_insert_of_mem γ₁ (Set.mem_singleton γ₂)
    obtain ⟨hγ₁S, hργ₁, hγ₁c⟩ := mem_incidentFacets_iff.mp hγ₁_inc
    obtain ⟨hγ₂S, hργ₂, hγ₂c⟩ := mem_incidentFacets_iff.mp hγ₂_inc
    have hE_inc_iff : ∀ η : Finset κ,
        η ∈ E.incidentFacets k ρ ↔ (η = γ₁ ∨ η = γ₂) ∧ η ∉ B := fun η ↦ by
      rw [mem_incidentFacets_iff]
      constructor
      · rintro ⟨hηE, hρη, hηc⟩
        obtain ⟨-, F, _, hFc, hFB, hηF⟩ := mem_sdiffFacets_iff.mp hηE
        have hEq : η = F := eq_of_subset_of_card_le hηF (by omega)
        have hηS : η ∈ S.incidentFacets k ρ :=
          mem_incidentFacets_iff.mpr ⟨sdiffFacets_le S B k hηE, hρη, hηc⟩
        rw [hpair_eq] at hηS
        exact ⟨hηS, hEq ▸ hFB⟩
      · rintro ⟨hEq | hEq, hnotB⟩
        · rw [hEq] at hnotB ⊢
          exact ⟨mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by omega), γ₁, hγ₁S, hγ₁c, hnotB,
            Subset.rfl⟩, hργ₁, hγ₁c⟩
        · rw [hEq] at hnotB ⊢
          exact ⟨mem_sdiffFacets_iff.mpr ⟨card_pos.mp (by omega), γ₂, hγ₂S, hγ₂c, hnotB,
            Subset.rfl⟩, hργ₂, hγ₂c⟩
    have hB_inc_iff : ∀ η : Finset κ,
        η ∈ B.incidentFacets k ρ ↔ (η = γ₁ ∨ η = γ₂) ∧ η ∈ B := fun η ↦ by
      rw [mem_incidentFacets_iff]
      constructor
      · rintro ⟨hηB, hρη, hηc⟩
        have hηS : η ∈ S.incidentFacets k ρ :=
          mem_incidentFacets_iff.mpr ⟨hBS hηB, hρη, hηc⟩
        rw [hpair_eq] at hηS
        exact ⟨hηS, hηB⟩
      · rintro ⟨hEq | hEq, hmemB⟩
        · rw [hEq] at hmemB ⊢
          exact ⟨hmemB, hργ₁, hγ₁c⟩
        · rw [hEq] at hmemB ⊢
          exact ⟨hmemB, hργ₂, hγ₂c⟩
    by_cases h1 : γ₁ ∈ B
    · by_cases h2 : γ₂ ∈ B
      · have hE_emp : E.incidentFacets k ρ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun η hη ↦
          let ⟨hor, hn⟩ := (hE_inc_iff η).mp hη
          hor.elim (fun e ↦ hn (e ▸ h1)) (fun e ↦ hn (e ▸ h2))
        have hB_pair : B.incidentFacets k ρ = {γ₁, γ₂} := Set.ext fun η ↦ by
          rw [hB_inc_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
        rw [hE_emp, hB_pair, Set.encard_empty, Set.encard_pair hγ_ne]
        exact ⟨fun ⟨_, h0⟩ ↦ absurd h0 (by decide), fun ⟨_, h2'⟩ ↦ absurd h2' (by decide)⟩
      · have hE_s : E.incidentFacets k ρ = {γ₂} := Set.ext fun η ↦ by
          rw [hE_inc_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hor, hn⟩ ↦ hor.resolve_left (fun e ↦ hn (e ▸ h1)),
            fun e ↦ ⟨Or.inr e, e ▸ h2⟩⟩
        have hB_s : B.incidentFacets k ρ = {γ₁} := Set.ext fun η ↦ by
          rw [hB_inc_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hor, hm⟩ ↦ hor.resolve_right (fun e ↦ h2 (e ▸ hm)),
            fun e ↦ ⟨Or.inl e, e ▸ h1⟩⟩
        rw [hE_s, hB_s, Set.encard_singleton, Set.encard_singleton]
        exact ⟨fun _ ↦ ⟨⟨(B.isRelLowerSet_faces h1).2 hργ₁ hρne, hρc⟩, rfl⟩,
          fun _ ↦ ⟨⟨mem_sdiffFacets_iff.mpr ⟨hρne, γ₂, hγ₂S, hγ₂c, h2, hργ₂⟩, hρc⟩, rfl⟩⟩
    · by_cases h2 : γ₂ ∈ B
      · have hE_s : E.incidentFacets k ρ = {γ₁} := Set.ext fun η ↦ by
          rw [hE_inc_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hor, hn⟩ ↦ hor.resolve_right (fun e ↦ hn (e ▸ h2)),
            fun e ↦ ⟨Or.inl e, e ▸ h1⟩⟩
        have hB_s : B.incidentFacets k ρ = {γ₂} := Set.ext fun η ↦ by
          rw [hB_inc_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hor, hm⟩ ↦ hor.resolve_left (fun e ↦ h1 (e ▸ hm)),
            fun e ↦ ⟨Or.inr e, e ▸ h2⟩⟩
        rw [hE_s, hB_s, Set.encard_singleton, Set.encard_singleton]
        exact ⟨fun _ ↦ ⟨⟨(B.isRelLowerSet_faces h2).2 hργ₂ hρne, hρc⟩, rfl⟩,
          fun _ ↦ ⟨⟨mem_sdiffFacets_iff.mpr ⟨hρne, γ₁, hγ₁S, hγ₁c, h1, hργ₁⟩, hρc⟩, rfl⟩⟩
      · have hE_pair : E.incidentFacets k ρ = {γ₁, γ₂} := Set.ext fun η ↦ by
          rw [hE_inc_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
        have hB_emp : B.incidentFacets k ρ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun η hη ↦
          let ⟨hor, hm⟩ := (hB_inc_iff η).mp hη
          hor.elim (fun e ↦ h1 (e ▸ hm)) (fun e ↦ h2 (e ▸ hm))
        rw [hE_pair, hB_emp, Set.encard_pair hγ_ne, Set.encard_empty]
        exact ⟨fun ⟨_, h2'⟩ ↦ absurd h2' (by decide), fun ⟨_, h0⟩ ↦ absurd h0 (by decide)⟩
  · exact ⟨fun ⟨⟨hρE, _⟩, _⟩ ↦ False.elim (hρS (sdiffFacets_le S B k hρE)),
      fun ⟨⟨hρB, _⟩, _⟩ ↦ False.elim (hρS (hBS hρB))⟩

private lemma isCombinatorialBall_zero_eraseFacets {κ : Type*} [DecidableEq κ]
    {S B : PreAbstractSimplicialComplex κ}
    (hS : IsCombinatorialSphere S 0) (hB : IsCombinatorialBall B 0) (hBS : B ≤ S) :
    IsCombinatorialBall (sdiffFacets S B 0) 0 := by
  obtain ⟨u, w, huw, rfl⟩ := isCombinatorialSphere_zero_iff.mp hS
  obtain ⟨x, rfl⟩ := isCombinatorialBall_zero_iff.mp hB
  have hx_mem : ({x} : Finset κ) ∈ simplexBoundary {u, w} :=
    hBS (self_mem_simplex.mpr (singleton_nonempty x))
  have hx_uw : x ∈ ({u, w} : Finset κ) :=
    (mem_simplexBoundary.mp hx_mem).2.subset (mem_singleton_self x)
  let y := if x = u then w else u
  have hyx : y ≠ x := by
    dsimp only [y]
    split_ifs with hxu
    · exact hxu ▸ huw.symm
    · exact Ne.symm hxu
  have hy_uw : y ∈ ({u, w} : Finset κ) := by
    dsimp only [y]
    split_ifs
    · simp
    · simp
  have hEq : sdiffFacets (simplexBoundary {u, w}) (simplex {x}) 0 = simplex {y} := by
    refine SetLike.ext fun α ↦ ?_
    rw [mem_sdiffFacets_iff, mem_simplex]
    constructor
    · rintro ⟨hαne, F, hFsb, hFc, hFx, hαF⟩
      obtain ⟨z, rfl⟩ := card_eq_one.mp hFc
      have hzx : z ≠ x := fun e ↦ hFx (by
        rw [e]
        exact self_mem_simplex.mpr (singleton_nonempty x))
      have hz_uw : z ∈ ({u, w} : Finset κ) :=
        (mem_simplexBoundary.mp hFsb).2.subset (mem_singleton_self z)
      have hzy : z = y := by
        dsimp only [y]
        split_ifs with hxu
        · subst hxu
          exact mem_singleton.mp ((mem_insert.mp hz_uw).resolve_left hzx)
        · have hxw : x = w := mem_singleton.mp ((mem_insert.mp hx_uw).resolve_left hxu)
          exact (mem_insert.mp hz_uw).resolve_right
            (fun hzw ↦ hzx ((mem_singleton.mp hzw).trans hxw.symm))
      exact ⟨hαne, hzy ▸ hαF⟩
    · rintro ⟨hαne, hαy⟩
      have hysb : ({y} : Finset κ) ∈ simplexBoundary {u, w} :=
        singleton_mem_simplexBoundary.mpr ⟨hy_uw, fun e ↦ huw <| by
          have hc := congrArg card e
          simp [card_pair huw] at hc⟩
      have hy_not_x : ({y} : Finset κ) ∉ simplex {x} :=
        fun h ↦ hyx (mem_singleton.mp (singleton_mem_simplex.mp h))
      exact ⟨hαne, {y}, hysb, card_singleton y, hy_not_x, hαy⟩
  rw [hEq]
  exact isCombinatorialBall_simplex (card_singleton y)

private def NewmanProp {κ : Type*} [DecidableEq κ] (k : ℕ)
    (B : PreAbstractSimplicialComplex κ) : Prop :=
  ∀ S : PreAbstractSimplicialComplex κ,
    IsCombinatorialSphere S k → B ≤ S → IsCombinatorialBall (sdiffFacets S B k) k

private lemma newmanProp_map_equiv {κ : Type*} [DecidableEq κ] {k : ℕ}
    {B : PreAbstractSimplicialComplex κ} (e : κ ≃ κ) (h : NewmanProp k B) :
    NewmanProp k (B.map e) := by
  intro S hS hBS
  have hBe : (B.map e).map e.symm = B := by
    rw [map_map, e.symm_comp_self, map_id]
  have hSe : (S.map e.symm).map e = S := by
    rw [map_map, e.self_comp_symm, map_id]
  have hle' : B ≤ S.map e.symm := by
    rw [← hBe]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact mem_map_iff.mpr ⟨σ, hBS hσ, rfl⟩
  have hball := h (S.map e.symm) ((isCombinatorialSphere_map_iff e.symm.injective).mpr hS) hle'
  have hball' : IsCombinatorialBall ((sdiffFacets (S.map e.symm) B k).map e) k :=
    (PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff e.injective).mpr hball
  rwa [map_eraseFacets _ _ k e.injective, hSe] at hball'

private lemma map_eq_of_eqOn_nb {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {f g : α → β}
    (h : ∀ v : α, ({v} : Finset α) ∈ K → f v = g v) : K.map f = K.map g :=
  SetLike.ext fun _ ↦ by
    rw [mem_map_iff, mem_map_iff]
    exact exists_congr fun _ ↦ and_congr_right fun hσ ↦ by
      rw [image_congr fun x hx ↦ h x (singleton_mem_of_mem hσ hx)]

private lemma newmanProp_of_stellarSubdivision {κ : Type*} [DecidableEq κ] [Infinite κ]
    {X : PreAbstractSimplicialComplex κ} {τ : Finset κ} {z : κ} {k : ℕ}
    (hτ : τ ∈ X) (hz : ({z} : Finset κ) ∉ X)
    (hY : NewmanProp k (stellarSubdivision X τ z)) :
    NewmanProp k X := by
  intro S hS hXS
  have hτne : τ.Nonempty := (X.isRelLowerSet_faces hτ).1
  obtain ⟨z', hz'z, hz'S⟩ := exists_fresh_nb hS.finite_faces {z}
  have hz'X : ({z'} : Finset κ) ∉ X := fun h ↦ hz'S (hXS h)
  let e : κ ≃ κ := Equiv.swap z z'
  have hX_fix : X.map e = X :=
    (map_eq_of_eqOn_nb (f := e) (g := id) fun v hv ↦
      Equiv.swap_apply_of_ne_of_ne (fun ev : v = z ↦ hz (ev ▸ hv))
        (fun ev : v = z' ↦ hz'X (ev ▸ hv))).trans map_id
  have hτ_fix : τ.image e = τ := (image_congr (g := id) fun v hv ↦
    Equiv.swap_apply_of_ne_of_ne (fun ev : v = z ↦ hz (ev ▸ singleton_mem_of_mem hτ hv))
      (fun ev : v = z' ↦ hz'X (ev ▸ singleton_mem_of_mem hτ hv))).trans image_id
  have hY_swap : (stellarSubdivision X τ z).map e = stellarSubdivision X τ z' := by
    rw [map_stellarSubdivision e e.injective, hX_fix, hτ_fix, Equiv.swap_apply_left]
  have hY'_prop : NewmanProp k (stellarSubdivision X τ z') :=
    hY_swap ▸ newmanProp_map_equiv e hY
  have hS'_sph : IsCombinatorialSphere (stellarSubdivision S τ z') k :=
    hS.stellarSubdivision (hXS hτ) hz'S
  have hsub' : stellarSubdivision X τ z' ≤ stellarSubdivision S τ z' := fun ω hω ↦ by
    rcases mem_stellarSubdivision_iff.mp hω with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact mem_stellarSubdivision_iff.mpr (Or.inl ⟨h1, hXS h2, h3⟩)
    · exact mem_stellarSubdivision_iff.mpr (Or.inr ⟨h1, h2, hXS h3⟩)
  have hball' := hY'_prop (stellarSubdivision S τ z') hS'_sph hsub'
  rw [eraseFacets_stellarSubdivision hS.isPure hXS hτne hz'S] at hball'
  let E := sdiffFacets S X k
  have hz'E : ({z'} : Finset κ) ∉ E := fun h ↦ hz'S (sdiffFacets_le S X k h)
  by_cases hτE : τ ∈ E
  · exact IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
      (stellarEquivalent_stellarSubdivision hτE hz'E).stellarEquivalentUpToRelabeling hball'
  · rwa [stellarSubdivision_eq_self_of_notMem hz'E hτne hτE] at hball'

private lemma newmanProp_stellarSubdivision_edge {κ : Type*} [DecidableEq κ] [Infinite κ]
    {X : PreAbstractSimplicialComplex κ} {a b z : κ} {k : ℕ}
    (hk : 1 ≤ k) (hX : IsCombinatorialBall X k) (hab : a ≠ b)
    (hτ : ({a, b} : Finset κ) ∈ X) (hz : ({z} : Finset κ) ∉ X)
    (hMan_erase : ∀ {S M : PreAbstractSimplicialComplex κ},
      IsCombinatorialSphere S k → M.IsCombinatorialManifold k → M ≤ S →
      (sdiffFacets S M k).IsCombinatorialManifold k)
    (hX_prop : NewmanProp k X) :
    NewmanProp k (stellarSubdivision X {a, b} z) := by
  intro S hS hYS
  let τ : Finset κ := {a, b}
  let Y := stellarSubdivision X τ z
  let E := sdiffFacets S Y k
  have hτne : τ.Nonempty := insert_nonempty a {b}
  have hY_ball : IsCombinatorialBall Y k :=
    hX.of_stellarEquivalentUpToRelabeling
      (stellarEquivalent_stellarSubdivision hτ hz).symm.stellarEquivalentUpToRelabeling
  have hE_man : E.IsCombinatorialManifold k :=
    hMan_erase hS
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hY_ball)
      hYS
  have hE_fin : E.faces.Finite := hS.finite_faces.subset (sdiffFacets_le S Y k)
  have hEY_inf : E ⊓ Y = Y.pseudomanifoldBoundary k :=
    inf_eraseFacets_eq_pseudomanifoldBoundary hk hS
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hY_ball)
      hYS
  have hE_bdry : E.pseudomanifoldBoundary k = Y.pseudomanifoldBoundary k :=
    pseudomanifoldBoundary_eraseFacets hk hS hYS
  have hEY_sup : E ⊔ Y = S := (sup_comm E Y).trans (sup_eraseFacets_eq_self hS.isPure hYS)
  have hτ_not_Y : τ ∉ Y := by
    rw [show Y = stellarSubdivision X τ z from rfl,
      mem_stellarSubdivision_iff_of_notMem (notMem_of_singleton_notMem hz hτ)]
    exact fun h ↦ h.2 Subset.rfl
  have hex_E₁ : ∃ E₁ : PreAbstractSimplicialComplex κ,
      StellarEquivalent E E₁ ∧ E₁.IsCombinatorialManifold k ∧ E₁.faces.Finite ∧ τ ∉ E₁ ∧
      E₁.pseudomanifoldBoundary k = Y.pseudomanifoldBoundary k ∧
      E₁ ⊓ Y = Y.pseudomanifoldBoundary k ∧ IsCombinatorialSphere (E₁ ⊔ Y) k := by
    by_cases hτE : τ ∈ E
    · obtain ⟨q₀, _, hq₀_not⟩ := exists_fresh_nb
        (finite_faces_sup_nb hS.finite_faces hX.finite_faces) {z, a, b}
      have hq₀S : ({q₀} : Finset κ) ∉ S := fun h ↦ hq₀_not (Or.inl h)
      have hq₀E : ({q₀} : Finset κ) ∉ E := fun h ↦ hq₀S (sdiffFacets_le S Y k h)
      have hq₀Y : ({q₀} : Finset κ) ∉ Y := fun h ↦ hq₀S (hYS h)
      let E₁ := stellarSubdivision E τ q₀
      have hse₁ : StellarEquivalent E E₁ := stellarEquivalent_stellarSubdivision hτE hq₀E
      have hτ_not_bdryY : τ ∉ Y.pseudomanifoldBoundary k :=
        fun h ↦ hτ_not_Y (pseudomanifoldBoundary_le Y k h)
      have hτ_not_bdryE : τ ∉ E.pseudomanifoldBoundary k := hE_bdry ▸ hτ_not_bdryY
      have hE₁_bdry : E₁.pseudomanifoldBoundary k = Y.pseudomanifoldBoundary k :=
        (PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision_of_notMem
          hk hE_man.isPure hτE hq₀E hτ_not_bdryE).trans hE_bdry
      have hY_sd : stellarSubdivision Y τ q₀ = Y :=
        stellarSubdivision_eq_self_of_notMem hq₀Y hτne hτ_not_Y
      have hbdryY_sd : stellarSubdivision (Y.pseudomanifoldBoundary k) τ q₀ =
          Y.pseudomanifoldBoundary k :=
        stellarSubdivision_eq_self_of_notMem (fun h ↦ hq₀Y (pseudomanifoldBoundary_le Y k h))
          hτne hτ_not_bdryY
      have hE₁_inf : E₁ ⊓ Y = Y.pseudomanifoldBoundary k := calc
        E₁ ⊓ Y = stellarSubdivision E τ q₀ ⊓ stellarSubdivision Y τ q₀ := by rw [hY_sd]
        _ = stellarSubdivision (E ⊓ Y) τ q₀ := (stellarSubdivision_inf E Y τ q₀).symm
        _ = Y.pseudomanifoldBoundary k := by rw [hEY_inf, hbdryY_sd]
      have hE₁Y_eq : E₁ ⊔ Y = stellarSubdivision S τ q₀ := calc
        E₁ ⊔ Y = stellarSubdivision E τ q₀ ⊔ stellarSubdivision Y τ q₀ := by rw [hY_sd]
        _ = stellarSubdivision (E ⊔ Y) τ q₀ := (stellarSubdivision_sup E Y τ q₀).symm
        _ = stellarSubdivision S τ q₀ := by rw [hEY_sup]
      have hS₁_sph : IsCombinatorialSphere (E₁ ⊔ Y) k := by
        rw [hE₁Y_eq]
        exact hS.stellarSubdivision (sdiffFacets_le S Y k hτE) hq₀S
      have hq₀_τ : q₀ ∉ τ := fun h ↦ hq₀_not (Or.inr (singleton_mem_of_mem hτ h))
      have hτ_not_E₁ : τ ∉ E₁ := by
        rw [show E₁ = stellarSubdivision E τ q₀ from rfl,
          mem_stellarSubdivision_iff_of_notMem hq₀_τ]
        exact fun h ↦ h.2 Subset.rfl
      exact ⟨E₁, hse₁, hse₁.isCombinatorialManifold_iff.mp hE_man,
        hse₁.finite_faces_iff.mp hE_fin, hτ_not_E₁, hE₁_bdry, hE₁_inf, hS₁_sph⟩
    · exact ⟨E, .refl E, hE_man, hE_fin, hτE, hE_bdry, hEY_inf, hEY_sup ▸ hS⟩
  obtain ⟨E₁, hse₁, hE₁_man, hE₁_fin, hτ_not_E₁, hE₁_bdry, hE₁_inf, hS₁_sph⟩ := hex_E₁
  by_cases hab_bdryX : τ ∈ X.pseudomanifoldBoundary k
  · obtain ⟨hse_pil, _, hinter_pil⟩ := sup_boundary_pillow_props hk hX hE₁_man hE₁_fin hab
      hab_bdryX hz hτ_not_E₁ hE₁_bdry hE₁_inf
    let E₂ := E₁ ⊔ disjJoin (simplex {a, b, z}) (ballBoundary (link X {a, b}) (k - 2))
    have hse_glued := stellarEquivalent_sup_pillow_stellarSubdivision_edge hk hX hE₁_fin hab
      hab_bdryX hz hτ_not_E₁ hE₁_inf
    have hS₂_sph : IsCombinatorialSphere (E₂ ⊔ X) k :=
      hS₁_sph.of_stellarEquivalentUpToRelabeling hse_glued.symm.stellarEquivalentUpToRelabeling
    have hE₂_pure : E₂.IsPure k := hse_pil.isPure_iff.mp hE₁_man.isPure
    have hE₂_ball : IsCombinatorialBall E₂ k := by
      rw [← eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary hk hE₂_pure hinter_pil.le]
      exact hX_prop (E₂ ⊔ X) hS₂_sph le_sup_right
    exact hE₂_ball.of_stellarEquivalentUpToRelabeling
      (hse₁.trans hse_pil).stellarEquivalentUpToRelabeling
  · have hY_bdry_eq : Y.pseudomanifoldBoundary k = X.pseudomanifoldBoundary k :=
      PaperLib.PreAbstractSimplicialComplex.pseudomanifoldBoundary_stellarSubdivision_of_notMem
        hk hX.isPure hτ hz hab_bdryX
    have hz_not_E₁ : ({z} : Finset κ) ∉ E₁ := fun hzE₁ ↦ by
      have hzY : ({z} : Finset κ) ∈ Y := singleton_mem_stellarSubdivision_iff.mpr hτ
      have hz_bx : ({z} : Finset κ) ∈ X.pseudomanifoldBoundary k :=
        hY_bdry_eq ▸ hE₁_inf ▸ mem_inf.mpr ⟨hzE₁, hzY⟩
      exact hz (pseudomanifoldBoundary_le X k hz_bx)
    have hsd_E₁X : stellarSubdivision (E₁ ⊔ X) τ z = E₁ ⊔ Y := by
      rw [stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hz_not_E₁ hτne hτ_not_E₁]
    have hz_not_E₁X : ({z} : Finset κ) ∉ E₁ ⊔ X :=
      fun h ↦ (mem_sup.mp h).elim hz_not_E₁ hz
    have hse_E₁X : StellarEquivalent (E₁ ⊔ X) (E₁ ⊔ Y) :=
      hsd_E₁X ▸ stellarEquivalent_stellarSubdivision (Or.inr hτ) hz_not_E₁X
    have hSX_sph : IsCombinatorialSphere (E₁ ⊔ X) k :=
      IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
        hse_E₁X.stellarEquivalentUpToRelabeling hS₁_sph
    have hE₁X_inf : E₁ ⊓ X ≤ X.pseudomanifoldBoundary k := fun σ hσ ↦ by
      obtain ⟨hσE₁, hσX⟩ := mem_inf.mp hσ
      have hzσ : z ∉ σ := notMem_of_singleton_notMem hz hσX
      have hnot_τ : ¬ τ ⊆ σ := fun hs ↦
        hτ_not_E₁ ((E₁.isRelLowerSet_faces hσE₁).2 hs hτne)
      have hσY : σ ∈ Y := (mem_stellarSubdivision_iff_of_notMem hzσ).mpr ⟨hσX, hnot_τ⟩
      exact hY_bdry_eq ▸ hE₁_inf ▸ mem_inf.mpr ⟨hσE₁, hσY⟩
    have hE₁_ball : IsCombinatorialBall E₁ k := by
      rw [← eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary hk hE₁_man.isPure hE₁X_inf]
      exact hX_prop (E₁ ⊔ X) hSX_sph le_sup_right
    exact hE₁_ball.of_stellarEquivalentUpToRelabeling hse₁.stellarEquivalentUpToRelabeling

/-- **Newman's Theorem over an Infinite Ambient Vertex Type (`Newman(k)`)**: if `1 ≤ k`, `S` is a
combinatorial `k`-sphere, and `B ≤ S` is a combinatorial `k`-ball in an infinite vertex type `κ`,
then `sdiffFacets S B k` is a combinatorial `k`-ball. -/
theorem isCombinatorialBall_eraseFacets_infinite {κ : Type*} [DecidableEq κ] [Infinite κ] :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {S B : PreAbstractSimplicialComplex κ},
      IsCombinatorialSphere S k → IsCombinatorialBall B k → B ≤ S →
      IsCombinatorialBall (sdiffFacets S B k) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k outer_ih =>
    intro hk S B hS hB hBS
    have hMan_erase : ∀ {S' M' : PreAbstractSimplicialComplex κ},
        IsCombinatorialSphere S' k → M'.IsCombinatorialManifold k → M' ≤ S' →
        (sdiffFacets S' M' k).IsCombinatorialManifold k := by
      intro S' M' hS' hM' hM'S'
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
      refine isCombinatorialManifold_succ_iff.mpr fun v hvE ↦ ?_
      have hvS' : ({v} : Finset κ) ∈ S' := sdiffFacets_le S' M' (d + 1) hvE
      have hlkS' : IsCombinatorialSphere (link S' {v}) d := by
        simpa using hS'.link_isCombinatorialSphere hvS' (by simp)
      rw [link_eraseFacets_singleton S' M' d v]
      by_cases hvM' : ({v} : Finset κ) ∈ M'
      · rcases isCombinatorialManifold_succ_iff.mp hM' hvM' with hlk_sph | hlk_ball
        · have hlk_eq : link M' {v} = link S' {v} :=
            eq_of_le_of_isCombinatorialSphere (link_mono hM'S') hlk_sph hlkS'
          obtain ⟨F, hFE, hvF, hFc⟩ := (isPure_eraseFacets S' M' (d + 1)).exists_coface hvE
          have hv_in_F : v ∈ F := hvF (mem_singleton_self v)
          have hF'c : (F.erase v).card = d + 1 := by
            rw [card_erase_of_mem hv_in_F, hFc]
            omega
          have hFu : F.erase v ∪ {v} = F := by
            rw [union_singleton, insert_erase hv_in_F]
          have hFlk : F.erase v ∈ link (sdiffFacets S' M' (d + 1)) {v} := mem_link_nonempty.mpr
            ⟨card_pos.mp (by omega), disjoint_singleton_right.mpr (notMem_erase v F),
              hFu.symm ▸ hFE⟩
          rw [link_eraseFacets_singleton, hlk_eq, eraseFacets_self] at hFlk
          exact False.elim hFlk
        · right
          rcases Nat.eq_zero_or_pos d with rfl | hd1
          · exact isCombinatorialBall_zero_eraseFacets hlkS' hlk_ball (link_mono hM'S')
          · exact outer_ih d (by omega) hd1 hlkS' hlk_ball (link_mono hM'S')
      · left
        have hlk_bot : link M' {v} = ⊥ := SetLike.ext fun α ↦ ⟨fun hα ↦ hvM'
          ((M'.isRelLowerSet_faces (mem_link_nonempty.mp hα).2.2).2 subset_union_right
            (singleton_nonempty v)), False.elim⟩
        have hsup := sup_eraseFacets_eq_self hlkS'.isPure (bot_le : ⊥ ≤ link S' {v})
        rw [bot_sup_eq] at hsup
        rw [hlk_bot, hsup]
        exact hlkS'
    obtain ⟨V₁, hV₁, hse⟩ := hB.exists_simplex_stellarEquivalent
    have heqv := (stellarEquivalent_card_le_two hB.finite_faces).mp hse
    have hchain : ∀ X Y : PreAbstractSimplicialComplex κ,
        Relation.EqvGen IsEdgeOrVertexStellarMove X Y →
        (IsCombinatorialBall X k ↔ IsCombinatorialBall Y k) ∧
        ((IsCombinatorialBall X k → NewmanProp k X) ↔
          (IsCombinatorialBall Y k → NewmanProp k Y)) := by
      intro X Y hXY
      induction hXY with
      | rel X Y hM =>
        obtain ⟨τ, z, hτ, hcard, hz, rfl⟩ := isEdgeOrVertexStellarMove_iff.mp hM
        have hb_iff : IsCombinatorialBall X k ↔
            IsCombinatorialBall (stellarSubdivision X τ z) k :=
          ⟨fun hXb ↦ hXb.of_stellarEquivalentUpToRelabeling
              (stellarEquivalent_stellarSubdivision hτ hz).symm.stellarEquivalentUpToRelabeling,
            IsCombinatorialBall.of_stellarEquivalentUpToRelabeling
              (stellarEquivalent_stellarSubdivision hτ hz).stellarEquivalentUpToRelabeling⟩
        refine ⟨hb_iff, ⟨fun hX hY ↦ ?_, fun hY hX ↦ ?_⟩⟩
        · have hXb := hb_iff.mpr hY
          have hpos : 1 ≤ τ.card := card_pos.mpr (X.isRelLowerSet_faces hτ).1
          rcases eq_or_lt_of_le hpos with hc1 | hc2
          · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1.symm
            rw [stellarSubdivision_singleton_eq_map_swap hτ hz]
            exact newmanProp_map_equiv (Equiv.swap x z) (hX hXb)
          · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (le_antisymm hcard hc2)
            exact newmanProp_stellarSubdivision_edge hk hXb hab hτ hz hMan_erase (hX hXb)
        · exact newmanProp_of_stellarSubdivision hτ hz (hY (hb_iff.mp hX))
      | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
      | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    have hbase : NewmanProp k (simplex V₁) := fun S' hS' hsub ↦
      IsCombinatorialSphere.isCombinatorialBall_eraseFacets_simplex
        hS' hk (hsub (self_mem_simplex.mpr (card_pos.mp (by omega)))) hV₁
    exact (((hchain B (simplex V₁) heqv).2.mpr fun _ ↦ hbase) hB) S hS hBS

/-- Concrete `[Nontrivial]` witness on `Fin 4`: inside the tetrahedral `2`-sphere
`S = simplexBoundary {0, 1, 2, 3}` and the three-triangle `2`-ball
`B = simplex {0, 2, 3} ⊔ disjJoin (simplex {0, 1}) (simplexBoundary {2, 3})`, the facet complement
`sdiffFacets S B 2` has boundary `B.pseudomanifoldBoundary 2` and meets `B` along
`B.pseudomanifoldBoundary 2`. -/
theorem newmanBall_fin_four_witness :
    let S : PreAbstractSimplicialComplex (Fin 4) := simplexBoundary {0, 1, 2, 3}
    let B : PreAbstractSimplicialComplex (Fin 4) :=
      simplex {0, 2, 3} ⊔ disjJoin (simplex {0, 1}) (simplexBoundary {2, 3})
    (sdiffFacets S B 2).pseudomanifoldBoundary 2 = B.pseudomanifoldBoundary 2 ∧
      sdiffFacets S B 2 ⊓ B = B.pseudomanifoldBoundary 2 := by
  intro S B
  have hS : IsCombinatorialSphere S 2 := isCombinatorialSphere_simplexBoundary (by decide)
  have hB : IsCombinatorialBall B 2 := pillowShelling_fin_four_witness
  have hBS : B ≤ S := fun σ hσ ↦ by
    have hle : σ.card ≤ 3 := hB.isPure.card_le hσ
    have hsub : σ ⊆ ({0, 1, 2, 3} : Finset (Fin 4)) := fun x _ ↦ by
      fin_cases x
      · decide
      · decide
      · decide
      · decide
    refine mem_simplexBoundary.mpr ⟨(B.isRelLowerSet_faces hσ).1,
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e ↦ ?_⟩⟩
    have hc : ({0, 1, 2, 3} : Finset (Fin 4)).card ≤ 3 := e ▸ hle
    exact absurd hc (by decide)
  exact ⟨pseudomanifoldBoundary_eraseFacets (by decide) hS hBS,
    inf_eraseFacets_eq_pseudomanifoldBoundary (by decide) hS
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hB) hBS⟩

end NewmanTheorem

end PreAbstractSimplicialComplex
