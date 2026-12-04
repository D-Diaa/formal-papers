module

public import PaperLib.Combinatorics.SimpleGraph.VertexTransitiveClique
public import PaperLib.GroupTheory.Perm.IntersectionDensity.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Coset-Action Intersection Density and the Conjugacy Subconstituent

This module develops the intersection-density framework for transitive group actions on left
cosets `G ⧸ H`, together with the first-subconstituent reduction to the fixable-element graph
`PaperLib.Equiv.Perm.conjSubconstituent`:

1. **Coset permutation group and intersection density**:
   `PaperLib.Equiv.Perm.cosetPermSubgroup G H` is the image of `MulAction.toPermHom G (G ⧸ H)`,
   which acts pretransitively on `G ⧸ H` and is isomorphic to `G` whenever `H.normalCore = ⊥`. Its
   intersection density `PaperLib.Equiv.Perm.cosetIntersectionDensity G H` is invariant under group
   isomorphisms `φ : G ≃* G'` and satisfies `1 ≤ cosetIntersectionDensity G H` for finite `G`.
2. **Derangement graph complement and vertex-transitivity**:
   for every subgroup `P ≤ Equiv.Perm V`, `PaperLib.Equiv.Perm.derangementGraph P` and its
   complement `(derangementGraph P)ᶜ` are vertex-transitive; for nonempty finite `V`, cliques of
   `(derangementGraph P)ᶜ` coincide with intersecting subsets of `P`, giving
   `cosetIntersectionDensity G H = ((derangementGraph (cosetPermSubgroup G H))ᶜ.cliqueNum : ℚ) /
   (Nat.card H : ℚ)`.
3. **Fixable set and the first subconstituent `conjSubconstituent`**:
   `PaperLib.Equiv.Perm.fixableSet G H` consists of non-identity elements of `G` conjugate into `H`,
   corresponding to non-identity elements whose coset action is not a derangement. The induced
   first subconstituent on the neighborhood of `1` in
   `(derangementGraph (cosetPermSubgroup G H))ᶜ` is isomorphic to
   `PaperLib.Equiv.Perm.conjSubconstituent G H`, yielding the clique formula
   `cosetIntersectionDensity G H = ((1 + (conjSubconstituent G H).cliqueNum : ℕ) : ℚ) /
   (Nat.card H : ℚ)`, clique lower bounds, and automorphism transfer via `MulAut G`.
4. **Worked example**:
   `Equiv.Perm (Fin 3)` acting on cosets of the point stabilizer of `0` has trivial normal core,
   stabilizer order `2`, edgeless conjugacy subconstituent (`cliqueNum = 1`), and coset
   intersection density `1`.

## Main declarations

- `PaperLib.Equiv.Perm.cosetPermSubgroup`, `PaperLib.Equiv.Perm.cosetPermSubgroup_def`,
  `PaperLib.Equiv.Perm.mem_cosetPermSubgroup_iff`,
  `PaperLib.Equiv.Perm.instIsPretransitiveCosetPermSubgroup`,
  `PaperLib.Equiv.Perm.cosetPermSubgroupEquiv`,
  `PaperLib.Equiv.Perm.cosetPermSubgroupEquiv_apply`,
  `PaperLib.Equiv.Perm.toPermHom_cosetPermSubgroupEquiv_symm`,
  `PaperLib.Equiv.Perm.toPerm_cosetPermSubgroupEquiv_symm`,
  `PaperLib.Equiv.Perm.cosetIntersectionDensity`,
  `PaperLib.Equiv.Perm.cosetIntersectionDensity_def`,
  `PaperLib.Equiv.Perm.cosetIntersectionDensity_map_mulEquiv`,
  `PaperLib.Equiv.Perm.natCard_cosetPermSubgroup`,
  `PaperLib.Equiv.Perm.maxStabilizerCard_cosetPermSubgroup`,
  `PaperLib.Equiv.Perm.one_le_cosetIntersectionDensity`.
- `PaperLib.Equiv.Perm.isClique_derangementGraph_compl_iff`,
  `PaperLib.Equiv.Perm.maxIntersectingCard_eq_cliqueNum_compl_derangementGraph`,
  `PaperLib.Equiv.Perm.derangementGraph_isVertexTransitive`,
  `PaperLib.Equiv.Perm.derangementGraph_compl_isVertexTransitive`,
  `PaperLib.Equiv.Perm.cosetIntersectionDensity_eq_cliqueNum_div`.
- `PaperLib.Equiv.Perm.fixableSet`, `PaperLib.Equiv.Perm.fixableSet_def`,
  `PaperLib.Equiv.Perm.mem_fixableSet_iff`, `PaperLib.Equiv.Perm.one_notMem_fixableSet`,
  `PaperLib.Equiv.Perm.inv_mem_fixableSet`, `PaperLib.Equiv.Perm.inv_mem_fixableSet_iff`,
  `PaperLib.Equiv.Perm.isConj_mem_fixableSet`, `PaperLib.Equiv.Perm.conj_mem_fixableSet_iff`,
  `PaperLib.Equiv.Perm.toPermHom_quotient_mem_derangements_iff`,
  `PaperLib.Equiv.Perm.toPermHom_quotient_notMem_derangements_iff`,
  `PaperLib.Equiv.Perm.conjSubconstituent`, `PaperLib.Equiv.Perm.conjSubconstituent_def`,
  `PaperLib.Equiv.Perm.conjSubconstituent_adj`, `PaperLib.Equiv.Perm.conjSubconstituent_adj_iff`,
  `PaperLib.Equiv.Perm.conjSubconstituentIsoNeighborSet`,
  `PaperLib.Equiv.Perm.conjSubconstituentIsoNeighborSet_apply`,
  `PaperLib.Equiv.Perm.conjSubconstituentIsoNeighborSet_symm_apply`,
  `PaperLib.Equiv.Perm.cosetIntersectionDensity_eq_one_add_cliqueNum_div`,
  `PaperLib.Equiv.Perm.le_cosetIntersectionDensity_of_isClique`,
  `PaperLib.Equiv.Perm.conjSubconstituentAutOfMulAut`,
  `PaperLib.Equiv.Perm.conjSubconstituentAutOfMulAut_apply`,
  `PaperLib.Equiv.Perm.conjSubconstituentAutOfMulAut_symm_apply`,
  `PaperLib.Equiv.Perm.mem_fixableSet_apply_iff_of_mulAut`,
  `PaperLib.Equiv.Perm.conjSubconstituent_isVertexTransitive_of_mulAut`.
- `PaperLib.Equiv.Perm.cosetIntersectionDensity_perm_fin_three_stab`.
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

/-! ### 1. Coset Permutation Group and Intersection Density -/

section CosetPerm

/-- Permutation subgroup of `Equiv.Perm (G ⧸ H)` induced by left multiplication of `G` on `G ⧸ H`.
-/
@[expose]
def cosetPermSubgroup (G : Type*) [Group G] (H : Subgroup G) :
    Subgroup (Equiv.Perm (G ⧸ H)) :=
  (MulAction.toPermHom G (G ⧸ H)).range

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.cosetPermSubgroup`. -/
theorem cosetPermSubgroup_def (G : Type*) [Group G] (H : Subgroup G) :
    cosetPermSubgroup G H = (MulAction.toPermHom G (G ⧸ H)).range := by
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.cosetPermSubgroup`. -/
@[grind =]
lemma mem_cosetPermSubgroup_iff {G : Type*} [Group G] {H : Subgroup G}
    {σ : Equiv.Perm (G ⧸ H)} :
    σ ∈ cosetPermSubgroup G H ↔ ∃ g : G, MulAction.toPermHom G (G ⧸ H) g = σ :=
  Iff.rfl

/-- `cosetPermSubgroup G H` acts pretransitively on `G ⧸ H`. -/
instance instIsPretransitiveCosetPermSubgroup (G : Type*) [Group G] (H : Subgroup G) :
    MulAction.IsPretransitive (cosetPermSubgroup G H) (G ⧸ H) :=
  ⟨fun x y ↦ let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    ⟨⟨MulAction.toPermHom G (G ⧸ H) g, mem_cosetPermSubgroup_iff.mpr ⟨g, rfl⟩⟩, hg⟩⟩

private lemma toPermHom_quotient_injective {G : Type*} [Group G] {H : Subgroup G}
    (hcore : H.normalCore = ⊥) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]
  exact hcore

/-- When `H.normalCore = ⊥`, `MulAction.toPermHom G (G ⧸ H)` induces a group isomorphism
`G ≃* cosetPermSubgroup G H`. -/
noncomputable def cosetPermSubgroupEquiv {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) : G ≃* cosetPermSubgroup G H :=
  (MonoidHom.ofInjective (toPermHom_quotient_injective hcore)).trans
    (MulEquiv.subgroupCongr (cosetPermSubgroup_def G H).symm)

/-- Coercion of `cosetPermSubgroupEquiv H hcore g` to `Equiv.Perm (G ⧸ H)` equals
`MulAction.toPermHom G (G ⧸ H) g`. -/
@[simp, grind =]
lemma cosetPermSubgroupEquiv_apply {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) (g : G) :
    ((cosetPermSubgroupEquiv H hcore g : cosetPermSubgroup G H) : Equiv.Perm (G ⧸ H)) =
      MulAction.toPermHom G (G ⧸ H) g := by
  rfl

/-- Applying `MulAction.toPermHom G (G ⧸ H)` to `(cosetPermSubgroupEquiv H hcore).symm σ`
recovers `(σ : Equiv.Perm (G ⧸ H))`. -/
theorem toPermHom_cosetPermSubgroupEquiv_symm {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) (σ : cosetPermSubgroup G H) :
    MulAction.toPermHom G (G ⧸ H) ((cosetPermSubgroupEquiv H hcore).symm σ) =
      (σ : Equiv.Perm (G ⧸ H)) := by
  rw [← cosetPermSubgroupEquiv_apply H hcore, MulEquiv.apply_symm_apply]

/-- Applying `MulAction.toPerm` to `(cosetPermSubgroupEquiv H hcore).symm σ` recovers
`(σ : Equiv.Perm (G ⧸ H))`. -/
@[simp]
lemma toPerm_cosetPermSubgroupEquiv_symm {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) (σ : cosetPermSubgroup G H) :
    (MulAction.toPerm ((cosetPermSubgroupEquiv H hcore).symm σ) : Equiv.Perm (G ⧸ H)) =
      (σ : Equiv.Perm (G ⧸ H)) := by
  rw [← MulAction.toPermHom_apply]
  exact toPermHom_cosetPermSubgroupEquiv_symm H hcore σ

/-- Intersection density of the left-coset action of `G` on `G ⧸ H`. -/
noncomputable def cosetIntersectionDensity (G : Type*) [Group G] (H : Subgroup G) : ℚ :=
  intersectionDensity (cosetPermSubgroup G H)

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.cosetIntersectionDensity`. -/
theorem cosetIntersectionDensity_def (G : Type*) [Group G] (H : Subgroup G) :
    cosetIntersectionDensity G H = intersectionDensity (cosetPermSubgroup G H) := by
  rfl

private def cosetEquivOfMulEquiv {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G ≃* G') : G ⧸ H ≃ G' ⧸ H.map φ.toMonoidHom where
  toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (φ g)) fun a b hab ↦
    QuotientGroup.eq.mpr (by
      have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      rw [← map_inv, ← map_mul]
      exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, hab', rfl⟩)
  invFun := Quotient.lift (fun g' ↦ QuotientGroup.mk (φ.symm g')) fun a' b' hab' ↦
    QuotientGroup.eq.mpr (by
      have hab'' : a'⁻¹ * b' ∈ H.map φ.toMonoidHom := QuotientGroup.leftRel_apply.mp hab'
      rcases Subgroup.mem_map.mp hab'' with ⟨h, hh, hφh⟩
      rw [← map_inv, ← map_mul, ← hφh, MulEquiv.coe_toMonoidHom, φ.symm_apply_apply]
      exact hh)
  left_inv q := QuotientGroup.induction_on q fun g ↦ by
    change QuotientGroup.mk (φ.symm (φ g)) = QuotientGroup.mk g
    rw [φ.symm_apply_apply]
  right_inv q' := QuotientGroup.induction_on q' fun g' ↦ by
    change QuotientGroup.mk (φ (φ.symm g')) = QuotientGroup.mk g'
    rw [φ.apply_symm_apply]

private lemma cosetEquivOfMulEquiv_mk {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G ≃* G') (g : G) :
    cosetEquivOfMulEquiv H φ (QuotientGroup.mk g) = QuotientGroup.mk (φ g) := rfl

private lemma cosetEquivOfMulEquiv_symm_mk {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G ≃* G') (g' : G') :
    (cosetEquivOfMulEquiv H φ).symm (QuotientGroup.mk g') = QuotientGroup.mk (φ.symm g') := rfl

private lemma cosetEquivOfMulEquiv_permCongr_toPermHom {G G' : Type*} [Group G] [Group G']
    (H : Subgroup G) (φ : G ≃* G') (g : G) :
    (cosetEquivOfMulEquiv H φ).permCongrHom (MulAction.toPermHom G (G ⧸ H) g) =
      MulAction.toPermHom G' (G' ⧸ H.map φ.toMonoidHom) (φ g) := by
  ext q'
  refine QuotientGroup.induction_on q' fun y' ↦ ?_
  change cosetEquivOfMulEquiv H φ
      (MulAction.toPermHom G (G ⧸ H) g ((cosetEquivOfMulEquiv H φ).symm (QuotientGroup.mk y'))) =
    MulAction.toPermHom G' (G' ⧸ H.map φ.toMonoidHom) (φ g) (QuotientGroup.mk y')
  rw [cosetEquivOfMulEquiv_symm_mk]
  change cosetEquivOfMulEquiv H φ (QuotientGroup.mk (g * φ.symm y')) =
    QuotientGroup.mk (φ g * y')
  rw [cosetEquivOfMulEquiv_mk, map_mul, φ.apply_symm_apply]

/-- Coset intersection density is invariant under group isomorphisms `φ : G ≃* G'`. -/
theorem cosetIntersectionDensity_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (φ : G ≃* G') :
    cosetIntersectionDensity G' (H.map φ.toMonoidHom) = cosetIntersectionDensity G H := by
  let e := cosetEquivOfMulEquiv H φ
  have hsub : cosetPermSubgroup G' (H.map φ.toMonoidHom) =
      (cosetPermSubgroup G H).map
        (e.permCongrHom : Equiv.Perm (G ⧸ H) →* Equiv.Perm (G' ⧸ H.map φ.toMonoidHom)) := by
    ext σ
    rw [mem_cosetPermSubgroup_iff, Subgroup.mem_map]
    constructor
    · rintro ⟨g', rfl⟩
      refine ⟨MulAction.toPermHom G (G ⧸ H) (φ.symm g'),
        mem_cosetPermSubgroup_iff.mpr ⟨φ.symm g', rfl⟩, ?_⟩
      exact (cosetEquivOfMulEquiv_permCongr_toPermHom H φ (φ.symm g')).trans
        (by rw [φ.apply_symm_apply])
    · rintro ⟨τ, hτ, rfl⟩
      rcases mem_cosetPermSubgroup_iff.mp hτ with ⟨g, rfl⟩
      exact ⟨φ g, (cosetEquivOfMulEquiv_permCongr_toPermHom H φ g).symm⟩
  rw [cosetIntersectionDensity_def, cosetIntersectionDensity_def, hsub,
    intersectionDensity_map_permCongrHom]

/-- When `H.normalCore = ⊥`, `cosetPermSubgroup G H` has the same cardinality as `G`. -/
theorem natCard_cosetPermSubgroup {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) :
    Nat.card (cosetPermSubgroup G H) = Nat.card G :=
  (Nat.card_congr (cosetPermSubgroupEquiv H hcore).toEquiv).symm

/-- For finite `G` and `H.normalCore = ⊥`, the maximum point stabilizer cardinality of
`cosetPermSubgroup G H` equals `Nat.card H`. -/
theorem maxStabilizerCard_cosetPermSubgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) :
    maxStabilizerCard (cosetPermSubgroup G H) = Nat.card H := by
  have : Finite (G ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have hmul := maxStabilizerCard_mul_natCard_eq (cosetPermSubgroup G H)
  rw [natCard_cosetPermSubgroup H hcore, ← Subgroup.card_mul_index H,
    Subgroup.index_eq_card] at hmul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul

/-- For every finite group `G` and subgroup `H ≤ G`, `1 ≤ cosetIntersectionDensity G H`. -/
theorem one_le_cosetIntersectionDensity {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    1 ≤ cosetIntersectionDensity G H := by
  have : Finite (G ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  rw [cosetIntersectionDensity_def]
  exact one_le_intersectionDensity (cosetPermSubgroup G H)

end CosetPerm

/-! ### 2. Derangement Graph Complement and Vertex-Transitivity -/

section DerangementCompl

/-- On a nonempty type `V`, cliques of `(derangementGraph P)ᶜ` correspond to intersecting subsets
of `P`. -/
theorem isClique_derangementGraph_compl_iff {V : Type*} [Nonempty V]
    {P : Subgroup (Equiv.Perm V)} {S : Set P} :
    (derangementGraph P)ᶜ.IsClique S ↔ IsIntersectingSet (Subtype.val '' S) := by
  rw [SimpleGraph.isClique_compl, isIndepSet_derangementGraph_iff]

/-- On a finite nonempty type `V`, `maxIntersectingCard P = (derangementGraph P)ᶜ.cliqueNum`. -/
theorem maxIntersectingCard_eq_cliqueNum_compl_derangementGraph {V : Type*} [Finite V]
    [Nonempty V] (P : Subgroup (Equiv.Perm V)) :
    maxIntersectingCard P = (derangementGraph P)ᶜ.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hFP, hF, hcard⟩ := exists_isIntersectingSet_ncard_eq_maxIntersectingCard P
    let S : Set P := Subtype.val ⁻¹' F
    have hSimg : Subtype.val '' S = F := by
      ext g
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, S]
      exact ⟨fun ⟨_, hg⟩ ↦ hg, fun hg ↦ ⟨hFP hg, hg⟩⟩
    let Sfin : Finset P := (Set.toFinite S).toFinset
    have hSfin_clq : (derangementGraph P)ᶜ.IsClique (Sfin : Set P) := by
      rw [(Set.toFinite S).coe_toFinset, isClique_derangementGraph_compl_iff, hSimg]
      exact hF
    have hSfin_card : Sfin.card = maxIntersectingCard P := by
      rw [← Set.ncard_coe_finset, (Set.toFinite S).coe_toFinset,
        ← Set.ncard_image_of_injective S Subtype.val_injective, hSimg, hcard]
    exact hSfin_card ▸ hSfin_clq.card_le_cliqueNum
  · obtain ⟨K, hK⟩ := (derangementGraph P)ᶜ.exists_isNClique_cliqueNum
    have hFK : IsIntersectingSet (Subtype.val '' (K : Set P)) :=
      isClique_derangementGraph_compl_iff.mp hK.isClique
    have hsub : Subtype.val '' (K : Set P) ⊆ P := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    have hcard : (Subtype.val '' (K : Set P)).ncard = (derangementGraph P)ᶜ.cliqueNum := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hK.card_eq]
    exact hcard ▸ ncard_le_maxIntersectingCard hsub hFK

/-- The derangement graph `derangementGraph P` is vertex-transitive for every subgroup
`P ≤ Equiv.Perm V`. -/
theorem derangementGraph_isVertexTransitive {V : Type*} {P : Subgroup (Equiv.Perm V)} :
    (derangementGraph P).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  let c : P := u⁻¹ * v
  refine ⟨⟨Equiv.mulRight c, fun {x y} ↦ ?_⟩, by simp [c]⟩
  simp only [derangementGraph_adj_iff, Equiv.coe_mulRight, Subgroup.coe_mul]
  constructor
  · rintro ⟨hxy, hder⟩
    refine ⟨fun h ↦ hxy (congrArg (· * c) h), ?_⟩
    simpa [mul_assoc] using hder
  · rintro ⟨hxy, hder⟩
    refine ⟨fun h ↦ hxy (mul_left_injective c h), ?_⟩
    simpa [mul_assoc] using hder

/-- The complement graph `(derangementGraph P)ᶜ` is vertex-transitive for every subgroup
`P ≤ Equiv.Perm V`. -/
theorem derangementGraph_compl_isVertexTransitive {V : Type*} {P : Subgroup (Equiv.Perm V)} :
    (derangementGraph P)ᶜ.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  obtain ⟨φ, huv⟩ := SimpleGraph.isVertexTransitive_iff.mp
    (derangementGraph_isVertexTransitive (P := P)) u v
  refine ⟨⟨φ.toEquiv, fun {x y} ↦ ?_⟩, huv⟩
  simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, φ.injective.ne_iff, φ.map_adj_iff]

/-- For finite `G` and `H.normalCore = ⊥`,
`cosetIntersectionDensity G H = ((derangementGraph (cosetPermSubgroup G H))ᶜ.cliqueNum : ℚ) /
(Nat.card H : ℚ)`. -/
theorem cosetIntersectionDensity_eq_cliqueNum_div {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hcore : H.normalCore = ⊥) :
    cosetIntersectionDensity G H =
      ((derangementGraph (cosetPermSubgroup G H))ᶜ.cliqueNum : ℚ) / (Nat.card H : ℚ) := by
  have : Finite (G ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  rw [cosetIntersectionDensity_def, intersectionDensity_def,
    maxIntersectingCard_eq_cliqueNum_compl_derangementGraph,
    maxStabilizerCard_cosetPermSubgroup H hcore]

end DerangementCompl

/-! ### 3. Fixable Set and First Subconstituent `conjSubconstituent` -/

section FixableSubconstituent

/-- The set of non-identity elements of `G` that have a conjugate in `H` (equivalently,
non-identity elements having at least one fixed coset in `G ⧸ H`). -/
def fixableSet (G : Type*) [Group G] (H : Subgroup G) : Set G :=
  {g : G | g ≠ 1 ∧ ∃ x : G, x * g * x⁻¹ ∈ H}

/-- Definitional equality unfolding `PaperLib.Equiv.Perm.fixableSet`. -/
theorem fixableSet_def (G : Type*) [Group G] (H : Subgroup G) :
    fixableSet G H = {g : G | g ≠ 1 ∧ ∃ x : G, x * g * x⁻¹ ∈ H} := by
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.fixableSet`. -/
@[grind =]
lemma mem_fixableSet_iff {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    g ∈ fixableSet G H ↔ g ≠ 1 ∧ ∃ x : G, x * g * x⁻¹ ∈ H := Iff.rfl

/-- The identity element `1 : G` does not lie in `fixableSet G H`. -/
theorem one_notMem_fixableSet {G : Type*} [Group G] (H : Subgroup G) :
    (1 : G) ∉ fixableSet G H :=
  fun h ↦ h.1 rfl

/-- `fixableSet G H` is closed under inversion. -/
theorem inv_mem_fixableSet {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ fixableSet G H) : g⁻¹ ∈ fixableSet G H := by
  rcases mem_fixableSet_iff.mp hg with ⟨hg1, x, hxH⟩
  refine mem_fixableSet_iff.mpr ⟨inv_ne_one.mpr hg1, x, ?_⟩
  have hinv : x * g⁻¹ * x⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_assoc]
  rw [hinv]
  exact H.inv_mem hxH

/-- Inversion invariance equivalence for `fixableSet G H`. -/
theorem inv_mem_fixableSet_iff {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    g⁻¹ ∈ fixableSet G H ↔ g ∈ fixableSet G H :=
  ⟨fun h ↦ inv_inv g ▸ inv_mem_fixableSet h, inv_mem_fixableSet⟩

/-- `fixableSet G H` is closed under conjugacy in `G`. -/
theorem isConj_mem_fixableSet {G : Type*} [Group G] {H : Subgroup G} {g h : G}
    (hconj : IsConj g h) (hg : g ∈ fixableSet G H) : h ∈ fixableSet G H := by
  rcases isConj_iff.mp hconj with ⟨c, rfl⟩
  rcases mem_fixableSet_iff.mp hg with ⟨hg1, x, hxH⟩
  refine mem_fixableSet_iff.mpr ⟨fun h1 ↦ hg1 ?_, x * c⁻¹, ?_⟩
  · have h' : c⁻¹ * (c * g * c⁻¹) * c = c⁻¹ * 1 * c := by rw [h1]
    simpa [mul_assoc] using h'
  · have heq : x * c⁻¹ * (c * g * c⁻¹) * (x * c⁻¹)⁻¹ = x * g * x⁻¹ := by simp [mul_assoc]
    rwa [heq]

/-- Conjugation by any `y : G` preserves membership in `fixableSet G H`. -/
theorem conj_mem_fixableSet_iff {G : Type*} [Group G] {H : Subgroup G} (y g : G) :
    y * g * y⁻¹ ∈ fixableSet G H ↔ g ∈ fixableSet G H :=
  ⟨fun h ↦ isConj_mem_fixableSet (isConj_iff.mpr ⟨y⁻¹, by simp [mul_assoc]⟩) h,
    fun h ↦ isConj_mem_fixableSet (isConj_iff.mpr ⟨y, rfl⟩) h⟩

/-- `MulAction.toPermHom G (G ⧸ H) g` is a derangement on `G ⧸ H` if and only if no conjugate of
`g` lies in `H`. -/
theorem toPermHom_quotient_mem_derangements_iff {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    MulAction.toPermHom G (G ⧸ H) g ∈ derangements (G ⧸ H) ↔
      ¬ ∃ x : G, x * g * x⁻¹ ∈ H := by
  simp only [derangements, Set.mem_ofPred_eq, MulAction.toPermHom_apply, MulAction.toPerm_apply]
  constructor
  · rintro hder ⟨x, hxH⟩
    refine hder (QuotientGroup.mk x⁻¹) ?_
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have heq : (g * x⁻¹)⁻¹ * x⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_assoc]
    rw [heq]
    exact H.inv_mem hxH
  · intro hnot q hq
    refine QuotientGroup.induction_on q (fun y hy ↦ hnot ⟨y⁻¹, ?_⟩) hq
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hy
    have heq : y⁻¹ * g * (y⁻¹)⁻¹ = ((g * y)⁻¹ * y)⁻¹ := by simp [mul_assoc]
    rw [heq]
    exact H.inv_mem hy

/-- A non-identity element `g ≠ 1` induces a non-derangement on `G ⧸ H` if and only if
`g ∈ fixableSet G H`. -/
theorem toPermHom_quotient_notMem_derangements_iff {G : Type*} [Group G] {H : Subgroup G}
    {g : G} (hg : g ≠ 1) :
    MulAction.toPermHom G (G ⧸ H) g ∉ derangements (G ⧸ H) ↔ g ∈ fixableSet G H := by
  rw [toPermHom_quotient_mem_derangements_iff, not_not, mem_fixableSet_iff]
  exact ⟨fun h ↦ ⟨hg, h⟩, And.right⟩

/-- The conjugacy first-subconstituent graph on `fixableSet G H`: two distinct fixable elements
`u ≠ v` are adjacent iff `u * v⁻¹ ∈ fixableSet G H`. -/
def conjSubconstituent (G : Type*) [Group G] (H : Subgroup G) : SimpleGraph (fixableSet G H) where
  Adj u v := u ≠ v ∧ (u : G) * (v : G)⁻¹ ∈ fixableSet G H
  symm := ⟨fun u v ⟨hne, huv⟩ ↦
    ⟨hne.symm, by simpa [mul_inv_rev] using inv_mem_fixableSet huv⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality unfolding adjacency of `PaperLib.Equiv.Perm.conjSubconstituent`. -/
theorem conjSubconstituent_def (G : Type*) [Group G] (H : Subgroup G) :
    (conjSubconstituent G H).Adj =
      fun u v : fixableSet G H ↦ u ≠ v ∧ (u : G) * (v : G)⁻¹ ∈ fixableSet G H := by
  rfl

/-- Adjacency characterization for `PaperLib.Equiv.Perm.conjSubconstituent`. -/
@[grind =]
lemma conjSubconstituent_adj {G : Type*} [Group G] {H : Subgroup G} {u v : fixableSet G H} :
    (conjSubconstituent G H).Adj u v ↔ u ≠ v ∧ (u : G) * (v : G)⁻¹ ∈ fixableSet G H := Iff.rfl

/-- Simplified adjacency characterization of `conjSubconstituent G H` without explicit `u ≠ v`. -/
@[simp]
theorem conjSubconstituent_adj_iff {G : Type*} [Group G] {H : Subgroup G}
    {u v : fixableSet G H} :
    (conjSubconstituent G H).Adj u v ↔ (u : G) * (v : G)⁻¹ ∈ fixableSet G H := by
  rw [conjSubconstituent_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact (mem_fixableSet_iff.mp h).1 (mul_inv_cancel (u : G))

private lemma inv_mem_derangements_iff {V : Type*} {f : Equiv.Perm V} :
    f⁻¹ ∈ derangements V ↔ f ∈ derangements V := by
  have himp : ∀ {g : Equiv.Perm V}, g ∈ derangements V → g⁻¹ ∈ derangements V :=
    fun {g} hg v hv ↦ hg v (by simpa using congrArg g hv.symm)
  exact ⟨fun h ↦ inv_inv f ▸ himp h, himp⟩

private lemma mem_neighborSet_compl_derangementGraph_one_iff {G : Type*} [Group G]
    (H : Subgroup G) (hcore : H.normalCore = ⊥) (σ : cosetPermSubgroup G H) :
    σ ∈ (derangementGraph (cosetPermSubgroup G H))ᶜ.neighborSet 1 ↔
      (cosetPermSubgroupEquiv H hcore).symm σ ∈ fixableSet G H := by
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj, ne_comm, derangementGraph_adj,
    OneMemClass.coe_one, one_mul, inv_mem_derangements_iff,
    ← toPermHom_cosetPermSubgroupEquiv_symm H hcore σ]
  have hne_iff : σ ≠ 1 ↔ (cosetPermSubgroupEquiv H hcore).symm σ ≠ 1 := by
    rw [← (cosetPermSubgroupEquiv H hcore).symm.injective.ne_iff, map_one]
  rw [hne_iff]
  constructor
  · rintro ⟨hg1, hnot⟩
    exact (toPermHom_quotient_notMem_derangements_iff hg1).mp hnot
  · intro hg
    have hg1 : (cosetPermSubgroupEquiv H hcore).symm σ ≠ 1 := (mem_fixableSet_iff.mp hg).1
    exact ⟨hg1, (toPermHom_quotient_notMem_derangements_iff hg1).mpr hg⟩

/-- When `H.normalCore = ⊥`, `conjSubconstituent G H` is graph-isomorphic to the first
subconstituent of `(derangementGraph (cosetPermSubgroup G H))ᶜ` at the identity `1`. -/
noncomputable def conjSubconstituentIsoNeighborSet {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) :
    conjSubconstituent G H ≃g
      (derangementGraph (cosetPermSubgroup G H))ᶜ.induce
        ((derangementGraph (cosetPermSubgroup G H))ᶜ.neighborSet 1) where
  toFun u := ⟨cosetPermSubgroupEquiv H hcore (u : G), by
    rw [mem_neighborSet_compl_derangementGraph_one_iff H hcore, MulEquiv.symm_apply_apply]
    exact u.2⟩
  invFun σ := ⟨(cosetPermSubgroupEquiv H hcore).symm σ.1,
    (mem_neighborSet_compl_derangementGraph_one_iff H hcore σ.1).mp σ.2⟩
  left_inv u := Subtype.ext (MulEquiv.symm_apply_apply _ (u : G))
  right_inv σ := Subtype.ext (MulEquiv.apply_symm_apply _ σ.1)
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.induce_adj, SimpleGraph.compl_adj, derangementGraph_adj,
      conjSubconstituent_adj]
    simp only [Equiv.coe_fn_mk]
    have hmul :
        ((cosetPermSubgroupEquiv H hcore (u : G) : cosetPermSubgroup G H) :
            Equiv.Perm (G ⧸ H)) *
          ((cosetPermSubgroupEquiv H hcore (v : G) : cosetPermSubgroup G H) :
            Equiv.Perm (G ⧸ H))⁻¹ =
          MulAction.toPermHom G (G ⧸ H) ((u : G) * (v : G)⁻¹) := by
      simp only [cosetPermSubgroupEquiv_apply, map_mul, map_inv]
    rw [hmul]
    constructor
    · rintro ⟨hne, hnot⟩
      have huv : u ≠ v := fun h ↦ hne (by simp [h])
      have huv1 : (u : G) * (v : G)⁻¹ ≠ 1 := fun h ↦
        huv (Subtype.ext (mul_inv_eq_one.mp h))
      exact ⟨huv, (toPermHom_quotient_notMem_derangements_iff huv1).mp hnot⟩
    · rintro ⟨huv, huv_fix⟩
      have hne : cosetPermSubgroupEquiv H hcore (u : G) ≠
          cosetPermSubgroupEquiv H hcore (v : G) := fun h ↦
        huv (Subtype.ext ((cosetPermSubgroupEquiv H hcore).injective h))
      have huv1 : (u : G) * (v : G)⁻¹ ≠ 1 := (mem_fixableSet_iff.mp huv_fix).1
      exact ⟨hne, (toPermHom_quotient_notMem_derangements_iff huv1).mpr huv_fix⟩

/-- Coercion of `conjSubconstituentIsoNeighborSet H hcore u` to `cosetPermSubgroup G H` equals
`cosetPermSubgroupEquiv H hcore (u : G)`. -/
@[simp]
lemma conjSubconstituentIsoNeighborSet_apply {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥) (u : fixableSet G H) :
    (conjSubconstituentIsoNeighborSet H hcore u : cosetPermSubgroup G H) =
      cosetPermSubgroupEquiv H hcore (u : G) := by
  rfl

/-- Coercion of `(conjSubconstituentIsoNeighborSet H hcore).symm σ` to `G` equals
`(cosetPermSubgroupEquiv H hcore).symm (σ : cosetPermSubgroup G H)`. -/
@[simp]
lemma conjSubconstituentIsoNeighborSet_symm_apply {G : Type*} [Group G] (H : Subgroup G)
    (hcore : H.normalCore = ⊥)
    (σ : (derangementGraph (cosetPermSubgroup G H))ᶜ.neighborSet 1) :
    ((conjSubconstituentIsoNeighborSet H hcore).symm σ : G) =
      (cosetPermSubgroupEquiv H hcore).symm (σ : cosetPermSubgroup G H) := by
  rfl

/-- **First-subconstituent coset density formula**: for finite `G` and `H.normalCore = ⊥`,
`cosetIntersectionDensity G H = ((1 + (conjSubconstituent G H).cliqueNum : ℕ) : ℚ) /
(Nat.card H : ℚ)`. -/
theorem cosetIntersectionDensity_eq_one_add_cliqueNum_div {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hcore : H.normalCore = ⊥) :
    cosetIntersectionDensity G H =
      ((1 + (conjSubconstituent G H).cliqueNum : ℕ) : ℚ) / (Nat.card H : ℚ) := by
  have : Finite (G ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have hclq : (derangementGraph (cosetPermSubgroup G H))ᶜ.cliqueNum =
      1 + (conjSubconstituent G H).cliqueNum := by
    rw [derangementGraph_compl_isVertexTransitive.cliqueNum_eq_one_add_cliqueNum_neighborSet 1,
      SimpleGraph.cliqueNum_eq_of_iso (conjSubconstituentIsoNeighborSet H hcore)]
  rw [cosetIntersectionDensity_eq_cliqueNum_div H hcore, hclq]

/-- **Subconstituent clique lower bound**: any finite clique `S ⊆ fixableSet G H` in
`conjSubconstituent G H` certifies
`((1 + S.card : ℕ) : ℚ) / (Nat.card H : ℚ) ≤ cosetIntersectionDensity G H`. -/
theorem le_cosetIntersectionDensity_of_isClique {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hcore : H.normalCore = ⊥) {S : Finset G}
    (hS : (S : Set G) ⊆ fixableSet G H)
    (hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u * v⁻¹ ∈ fixableSet G H) :
    ((1 + S.card : ℕ) : ℚ) / (Nat.card H : ℚ) ≤ cosetIntersectionDensity G H := by
  classical
  rw [cosetIntersectionDensity_eq_one_add_cliqueNum_div H hcore]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let S' : Finset (fixableSet G H) := S.subtype (· ∈ fixableSet G H)
  have hS'_clq : (conjSubconstituent G H).IsClique (S' : Set (fixableSet G H)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
    rw [conjSubconstituent_adj]
    exact ⟨hab, hclq a.1 ha b.1 hb fun h ↦ hab (Subtype.ext h)⟩
  have hS'_card : S'.card = S.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx ↦ hS hx]
  exact_mod_cast Nat.add_le_add_left (hS'_card ▸ hS'_clq.card_le_cliqueNum) 1

/-- Any group automorphism `φ : MulAut G` preserving `fixableSet G H` induces a graph
automorphism of `conjSubconstituent G H`. -/
def conjSubconstituentAutOfMulAut {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G)
    (hφ : ∀ g : G, φ g ∈ fixableSet G H ↔ g ∈ fixableSet G H) :
    conjSubconstituent G H ≃g conjSubconstituent G H where
  toFun u := ⟨φ (u : G), (hφ (u : G)).mpr u.2⟩
  invFun v := ⟨φ.symm (v : G), (hφ (φ.symm (v : G))).mp (by simp)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply (u : G))
  right_inv v := Subtype.ext (φ.apply_symm_apply (v : G))
  map_rel_iff' := by
    intro u v
    change (⟨φ (u : G), _⟩ : fixableSet G H) ≠ ⟨φ (v : G), _⟩ ∧
        φ (u : G) * (φ (v : G))⁻¹ ∈ fixableSet G H ↔
      u ≠ v ∧ (u : G) * (v : G)⁻¹ ∈ fixableSet G H
    have hmul : φ (u : G) * (φ (v : G))⁻¹ = φ ((u : G) * (v : G)⁻¹) := by
      rw [map_mul, map_inv]
    have hne : (⟨φ (u : G), (hφ (u : G)).mpr u.2⟩ : fixableSet G H) ≠
        ⟨φ (v : G), (hφ (v : G)).mpr v.2⟩ ↔ u ≠ v := by
      simp [Subtype.ext_iff, φ.injective.eq_iff]
    rw [hne, hmul, hφ]

/-- Coercion of `conjSubconstituentAutOfMulAut H φ hφ u` to `G` equals `φ (u : G)`. -/
@[simp]
lemma conjSubconstituentAutOfMulAut_apply {G : Type*} [Group G] (H : Subgroup G)
    (φ : MulAut G) (hφ : ∀ g : G, φ g ∈ fixableSet G H ↔ g ∈ fixableSet G H)
    (u : fixableSet G H) :
    ((conjSubconstituentAutOfMulAut H φ hφ u : fixableSet G H) : G) = φ (u : G) := by
  rfl

/-- Coercion of `(conjSubconstituentAutOfMulAut H φ hφ).symm v` to `G` equals `φ.symm (v : G)`.
-/
@[simp]
lemma conjSubconstituentAutOfMulAut_symm_apply {G : Type*} [Group G] (H : Subgroup G)
    (φ : MulAut G) (hφ : ∀ g : G, φ g ∈ fixableSet G H ↔ g ∈ fixableSet G H)
    (v : fixableSet G H) :
    (((conjSubconstituentAutOfMulAut H φ hφ).symm v : fixableSet G H) : G) = φ.symm (v : G) := by
  rfl

/-- Any `φ : MulAut G` stabilizing `H` setwise preserves `fixableSet G H`. -/
theorem mem_fixableSet_apply_iff_of_mulAut {G : Type*} [Group G] {H : Subgroup G}
    (φ : MulAut G) (hH : ∀ h : G, φ h ∈ H ↔ h ∈ H) (g : G) :
    φ g ∈ fixableSet G H ↔ g ∈ fixableSet G H := by
  simp only [mem_fixableSet_iff, ne_eq]
  rw [φ.map_eq_one_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨x, hxH⟩
    refine ⟨φ.symm x, ?_⟩
    rw [← hH, map_mul, map_mul, map_inv, φ.apply_symm_apply]
    exact hxH
  · rintro ⟨y, hyH⟩
    refine ⟨φ y, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hH]
    exact hyH

/-- If the group of `fixableSet G H`-preserving automorphisms in `MulAut G` acts transitively on
`fixableSet G H`, then `conjSubconstituent G H` is vertex-transitive. -/
theorem conjSubconstituent_isVertexTransitive_of_mulAut {G : Type*} [Group G] (H : Subgroup G)
    (haut : ∀ u v : G, u ∈ fixableSet G H → v ∈ fixableSet G H →
      ∃ φ : MulAut G, (∀ g : G, φ g ∈ fixableSet G H ↔ g ∈ fixableSet G H) ∧ φ u = v) :
    (conjSubconstituent G H).IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  obtain ⟨φ, hφ, huv⟩ := haut (u : G) (v : G) u.2 v.2
  exact ⟨conjSubconstituentAutOfMulAut H φ hφ, Subtype.ext huv⟩

end FixableSubconstituent

/-! ### 4. Worked Example on `Sym(3)` -/

section Example

private lemma stabilizer_fin_three_eq_swap_or_one {h : Equiv.Perm (Fin 3)}
    (hh : h ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) :
    h = 1 ∨ h = Equiv.swap (1 : Fin 3) 2 := by
  have h0 : h 0 = 0 := hh
  have hne1 : h 1 ≠ 0 := fun heq ↦ absurd (h.injective (heq.trans h0.symm)) (by decide)
  have hne2 : h 2 ≠ 0 := fun heq ↦ absurd (h.injective (heq.trans h0.symm)) (by decide)
  match h1v : h 1 with
  | 0 => exact absurd h1v hne1
  | 1 =>
    left
    have h21 : h 2 ≠ 1 := fun heq ↦ absurd (h.injective (heq.trans h1v.symm)) (by decide)
    match h2v : h 2 with
    | 0 => exact absurd h2v hne2
    | 1 => exact absurd h2v h21
    | 2 =>
      refine Equiv.ext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1v
        · exact h2v
  | 2 =>
    right
    have h22 : h 2 ≠ 2 := fun heq ↦ absurd (h.injective (heq.trans h1v.symm)) (by decide)
    match h2v : h 2 with
    | 0 => exact absurd h2v hne2
    | 1 =>
      refine Equiv.ext fun i ↦ by
        fin_cases i
        · exact h0.trans (by decide)
        · exact h1v.trans (by decide)
        · exact h2v.trans (by decide)
    | 2 => exact absurd h2v h22

private lemma sign_eq_neg_one_of_mem_fixableSet_fin_three {g : Equiv.Perm (Fin 3)}
    (hg : g ∈ fixableSet (Equiv.Perm (Fin 3))
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))) :
    Equiv.Perm.sign g = -1 := by
  rcases mem_fixableSet_iff.mp hg with ⟨hg1, x, hx⟩
  have hne : x * g * x⁻¹ ≠ 1 := fun h ↦ by
    apply hg1
    have h' : x⁻¹ * (x * g * x⁻¹) * x = x⁻¹ * 1 * x := by rw [h]
    simpa [mul_assoc] using h'
  rcases stabilizer_fin_three_eq_swap_or_one hx with h1 | hswap
  · exact False.elim (hne h1)
  · have hsign : Equiv.Perm.sign (x * g * x⁻¹) = Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) :=
      congrArg Equiv.Perm.sign hswap
    simp only [map_mul, map_inv, mul_inv_cancel_comm,
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at hsign
    exact hsign

/-- Worked example on `Equiv.Perm (Fin 3)` acting on cosets of the stabilizer of `0`:
the point stabilizer has trivial normal core and cardinality `2`, the conjugacy subconstituent has
clique number `1`, and `cosetIntersectionDensity` equals `1`. -/
theorem cosetIntersectionDensity_perm_fin_three_stab :
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).normalCore = ⊥ ∧
      Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 2 ∧
      (conjSubconstituent (Equiv.Perm (Fin 3))
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))).cliqueNum = 1 ∧
      cosetIntersectionDensity (Equiv.Perm (Fin 3))
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 1 := by
  let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have hcore : H.normalCore = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    change g = 1
    ext i
    have hnorm : H.normalCore.Normal := inferInstance
    have hmem : Equiv.swap (0 : Fin 3) i * g * (Equiv.swap (0 : Fin 3) i)⁻¹ ∈ H :=
      Subgroup.normalCore_le H (hnorm.conj_mem g hg (Equiv.swap (0 : Fin 3) i))
    change (Equiv.swap (0 : Fin 3) i * g * (Equiv.swap (0 : Fin 3) i)⁻¹) 0 = 0 at hmem
    have happly := congrArg (Equiv.swap (0 : Fin 3) i) hmem
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_self] at happly
    exact congrArg Fin.val happly
  have hHcard : Nat.card H = 2 := by
    have hpre : MulAction.IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) :=
      ⟨fun x y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
    have hmul : Nat.card H * Nat.card (Fin 3) = Nat.card (Equiv.Perm (Fin 3)) := by
      rw [← MulAction.index_stabilizer_of_transitive (Equiv.Perm (Fin 3)) (0 : Fin 3),
        Subgroup.card_mul_index]
    have h3 : Nat.card (Fin 3) = 3 := by simp
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [h3, h6] at hmul
    omega
  have hclq : (conjSubconstituent (Equiv.Perm (Fin 3)) H).cliqueNum = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨K, hK⟩ := (conjSubconstituent (Equiv.Perm (Fin 3)) H).exists_isNClique_cliqueNum
      rw [← hK.card_eq, Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      have hadj : (conjSubconstituent (Equiv.Perm (Fin 3)) H).Adj u v := hK.isClique hu hv hne
      rw [conjSubconstituent_adj] at hadj
      have hsign_u := sign_eq_neg_one_of_mem_fixableSet_fin_three u.2
      have hsign_v := sign_eq_neg_one_of_mem_fixableSet_fin_three v.2
      have hsign_uv := sign_eq_neg_one_of_mem_fixableSet_fin_three hadj.2
      simp only [map_mul, map_inv, hsign_u, hsign_v] at hsign_uv
      revert hsign_uv
      decide
    · have hswap_mem : Equiv.swap (1 : Fin 3) 2 ∈ fixableSet (Equiv.Perm (Fin 3)) H := by
        refine mem_fixableSet_iff.mpr ⟨?_, 1, ?_⟩
        · intro h
          have h12 : (1 : Fin 3) = 2 := by
            simpa using congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 1) h
          revert h12; decide
        · change (1 * Equiv.swap (1 : Fin 3) 2 * 1⁻¹) 0 = 0
          rw [one_mul, inv_one, mul_one]
          exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hsing : (conjSubconstituent (Equiv.Perm (Fin 3)) H).IsClique
          (({⟨Equiv.swap (1 : Fin 3) 2, hswap_mem⟩} :
              Finset (fixableSet (Equiv.Perm (Fin 3)) H)) :
            Set (fixableSet (Equiv.Perm (Fin 3)) H)) := by
        rw [Finset.coe_singleton]
        exact SimpleGraph.isClique_singleton _
      simpa using hsing.card_le_cliqueNum
  have hdens : cosetIntersectionDensity (Equiv.Perm (Fin 3)) H = 1 := by
    rw [cosetIntersectionDensity_eq_one_add_cliqueNum_div H hcore, hclq, hHcard]
    norm_num
  exact ⟨hcore, hHcard, hclq, hdens⟩

end Example

end PaperLib.Equiv.Perm
