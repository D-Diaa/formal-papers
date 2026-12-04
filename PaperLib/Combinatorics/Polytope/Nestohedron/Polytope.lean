module

public import PaperLib.Combinatorics.Polytope.Nestohedron.NestedSet
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Minkowski-Sum Nestohedra, Halfspace Presentations, and Residual Vertices

This module develops the geometric theory of Minkowski-sum nestohedra `nestohedron B` associated
with finite building sets `B`, including coordinate simplices, graph-associahedra and
associahedra, the exact halfspace and hyperplane presentation, strict supermodularity of restricted
building-set cardinalities, interior barycenters, residual vertices `nestohedronVertex B N`, and
the nested-set facet intersection criterion.

## Main definitions

- `PaperLib.Nestohedron.coordSimplex`, `PaperLib.Nestohedron.nestohedron`,
  `PaperLib.Nestohedron.graphAssociahedron`, `PaperLib.Nestohedron.associahedron`: coordinate
  simplices, Minkowski-sum nestohedra, graph-associahedra, and Stasheff associahedra.
- `PaperLib.Nestohedron.nestohedronHyperplane`, `PaperLib.Nestohedron.nestohedronHalfspace`,
  `PaperLib.Nestohedron.nestohedronFacet`, `PaperLib.Nestohedron.nestohedronBarycenter`,
  `PaperLib.Nestohedron.nestohedronVertex`: affine hull hyperplanes, facet halfspaces and slices,
  interior barycenters, and residual vertices.

## Main results

- `PaperLib.Nestohedron.convex_nestohedron`, `PaperLib.Nestohedron.isCompact_nestohedron`,
  `PaperLib.Nestohedron.associahedron_eq_graphAssociahedron_pathGraph`: convexity, compactness,
  and path-graph realization of associahedra.
- `PaperLib.Nestohedron.card_restrictBuildingSet_add_le_union_add_inter`,
  `PaperLib.Nestohedron.card_restrictBuildingSet_add_lt_union_add_inter`,
  `PaperLib.Nestohedron.nestohedron_eq_hyperplane_inter_halfspaces`: strict supermodularity and
  exact halfspace presentation of nestohedra.
- `PaperLib.Nestohedron.iInter_nestohedronFacet_eq_singleton_nestohedronVertex`,
  `PaperLib.Nestohedron.nonempty_iInter_nestohedronFacet_iff_isNestedSet`: residual vertex
  uniqueness and the nested-set facet intersection criterion.

## References

- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
- M. Carr and S. L. Devadoss, *Coxeter complexes and graph-associahedra*, Topology Appl. 153
  (2006), no. 12, 2155–2168. DOI: 10.1016/j.topol.2005.08.010.
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Mathematical Surveys and Monographs,
  vol. 204, AMS, 2015. DOI: 10.1090/surv/204.
-/

public section

namespace PaperLib.Nestohedron

/-! ### 1. Coordinate simplices and Minkowski-sum nestohedra -/

section CoordSimplexAndNestohedron

variable {V : Type*}

/-- The standard coordinate simplex `Δ^S = conv {e_v | v ∈ S}` in `V → ℝ`. -/
def coordSimplex [DecidableEq V] (S : Finset V) : Set (V → ℝ) :=
  convexHull ℝ (Set.image (Pi.single · (1 : ℝ)) (S : Set V))

/-- Definitional unfolding of `coordSimplex`. -/
lemma coordSimplex_def [DecidableEq V] (S : Finset V) :
    coordSimplex S = convexHull ℝ (Set.image (Pi.single · (1 : ℝ)) (S : Set V)) := by rfl

/-- Standard coordinate description of `coordSimplex S`. -/
lemma mem_coordSimplex_iff [DecidableEq V] {S : Finset V} {x : V → ℝ} :
    x ∈ coordSimplex S ↔ (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ S → x v = 0) ∧ ∑ v ∈ S, x v = 1 := by
  rw [coordSimplex_def]
  refine ⟨fun hx ↦ ?_, fun ⟨hnonneg, hzero, hsum⟩ ↦ ?_⟩
  · let T : Set (V → ℝ) := {y | (∀ v, 0 ≤ y v) ∧ (∀ v, v ∉ S → y v = 0) ∧ ∑ v ∈ S, y v = 1}
    have hTconv : Convex ℝ T := by
      rintro y ⟨hy0, hyz, hys⟩ z ⟨hz0, hzz, hzs⟩ a b ha hb hab
      refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hy0 v)) (mul_nonneg hb (hz0 v)),
        fun v hv ↦ by simp [hyz v hv, hzz v hv], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hys, hzs, mul_one, hab]
    have hsub : Set.image (Pi.single · (1 : ℝ)) (S : Set V) ⊆ T := by
      rintro _ ⟨v, hvS, rfl⟩
      refine ⟨fun w ↦ by by_cases h : w = v <;> simp [h],
        fun w hw ↦ by simp [show w ≠ v from fun heq ↦ hw (heq ▸ hvS)], ?_⟩
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne]
      · intro hnot; exact (hnot hvS).elim
    exact convexHull_min hsub hTconv hx
  · have hx_eq : x = S.centerMass x (fun v ↦ Pi.single v (1 : ℝ)) := by
      rw [Finset.centerMass_eq_of_sum_1 (t := S) (w := x) (z := fun v ↦ Pi.single v (1 : ℝ)) hsum]
      ext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hw : w ∈ S
      · rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hw).elim
      · rw [hzero w hw, Finset.sum_eq_zero]
        intro v hv
        simp [show w ≠ v from fun heq ↦ hw (heq ▸ hv)]
    rw [hx_eq]
    exact S.centerMass_mem_convexHull (fun v _ ↦ hnonneg v) (hsum.symm ▸ zero_lt_one)
      (fun v hv ↦ ⟨v, hv, rfl⟩)

lemma pi_single_mem_coordSimplex [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    (Pi.single v (1 : ℝ) : V → ℝ) ∈ coordSimplex S :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- `coordSimplex S` is convex. -/
theorem convex_coordSimplex [DecidableEq V] (S : Finset V) : Convex ℝ (coordSimplex S) :=
  convex_convexHull ℝ _

/-- `coordSimplex S` is compact. -/
theorem isCompact_coordSimplex [DecidableEq V] (S : Finset V) :
    IsCompact (coordSimplex S) :=
  (S.finite_toSet.image _).isCompact_convexHull ℝ

lemma coordSimplex_nonempty [DecidableEq V] {S : Finset V} (hS : S.Nonempty) :
    (coordSimplex S).Nonempty := by
  obtain ⟨v, hv⟩ := hS
  exact ⟨Pi.single v (1 : ℝ), pi_single_mem_coordSimplex hv⟩

/-- The Minkowski-sum nestohedron `P_B = ∑ S ∈ B, Δ^S` in `V → ℝ`. -/
def nestohedron [DecidableEq V] (B : Finset (Finset V)) : Set (V → ℝ) :=
  {x | ∃ f : Finset V → (V → ℝ), (∀ S ∈ B, f S ∈ coordSimplex S) ∧ x = ∑ S ∈ B, f S}

/-- Definitional unfolding of `nestohedron`. -/
lemma nestohedron_def [DecidableEq V] (B : Finset (Finset V)) :
    nestohedron B =
      {x | ∃ f : Finset V → (V → ℝ), (∀ S ∈ B, f S ∈ coordSimplex S) ∧ x = ∑ S ∈ B, f S} := by
  rfl

/-- Membership characterization of `nestohedron B`. -/
@[grind =]
lemma mem_nestohedron_iff [DecidableEq V] {B : Finset (Finset V)} {x : V → ℝ} :
    x ∈ nestohedron B ↔
      ∃ f : Finset V → (V → ℝ), (∀ S ∈ B, f S ∈ coordSimplex S) ∧ x = ∑ S ∈ B, f S :=
  Iff.rfl

/-- Every nestohedron is convex. -/
theorem convex_nestohedron [DecidableEq V] (B : Finset (Finset V)) : Convex ℝ (nestohedron B) := by
  rintro x ⟨f, hf, rfl⟩ y ⟨g, hg, rfl⟩ a b ha hb hab
  refine ⟨fun S ↦ a • f S + b • g S, fun S hS ↦
    convex_coordSimplex S (hf S hS) (hg S hS) ha hb hab, ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Every nestohedron is compact. -/
theorem isCompact_nestohedron [DecidableEq V] (B : Finset (Finset V)) :
    IsCompact (nestohedron B) := by
  let K : Set (∀ _ : {S // S ∈ B}, V → ℝ) := Set.univ.pi fun S ↦ coordSimplex S.1
  have hK : IsCompact K := isCompact_univ_pi fun S ↦ isCompact_coordSimplex S.1
  let φ : (∀ _ : {S // S ∈ B}, V → ℝ) → (V → ℝ) := fun f ↦ ∑ S : {S // S ∈ B}, f S
  have hcont : Continuous φ := by fun_prop
  have hrange : φ '' K = nestohedron B := by
    ext x
    simp only [Set.mem_image, Set.mem_univ_pi, mem_nestohedron_iff, K, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun S ↦ if hS : S ∈ B then g ⟨S, hS⟩ else 0, fun S hS ↦ by simp [hS, hg ⟨S, hS⟩], ?_⟩
      rw [← Finset.sum_attach (s := B)]
      refine Finset.sum_congr rfl fun S _ ↦ by simp [S.2]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun S ↦ f S.1, fun S ↦ hf S.1 S.2, ?_⟩
      exact Finset.sum_attach B f
  rw [← hrange]
  exact hK.image hcont

/-- The nestohedron of any family of nonempty subsets is nonempty. -/
theorem nestohedron_nonempty [DecidableEq V] {B : Finset (Finset V)} (hB : ∀ S ∈ B, S.Nonempty) :
    (nestohedron B).Nonempty := by
  classical
  refine ⟨∑ S ∈ B, if hS : S ∈ B then Pi.single (hB S hS).choose (1 : ℝ) else 0,
    fun S ↦ if hS : S ∈ B then Pi.single (hB S hS).choose (1 : ℝ) else 0,
    fun S hS ↦ ?_, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  exact pi_single_mem_coordSimplex (hB S hS).choose_spec

lemma nestohedron_nonempty_of_isBuildingSet [DecidableEq V] {B : Finset (Finset V)}
    (hB : IsBuildingSet B) : (nestohedron B).Nonempty :=
  nestohedron_nonempty fun _ hS ↦ hB.nonempty_of_mem hS

/-- The graph-associahedron `P_{B(G)}` of a finite simple graph `G`. -/
noncomputable def graphAssociahedron [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Set (V → ℝ) :=
  nestohedron (graphicalBuildingSet G)

/-- Definitional unfolding of `graphAssociahedron`. -/
lemma graphAssociahedron_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    graphAssociahedron G = nestohedron (graphicalBuildingSet G) := by rfl

/-- The Stasheff associahedron `P_{B_{As^n}}` on `Fin n`. -/
def associahedron (n : ℕ) : Set (Fin n → ℝ) :=
  nestohedron (associahedronBuildingSet n)

/-- Definitional unfolding of `associahedron`. -/
lemma associahedron_def (n : ℕ) : associahedron n = nestohedron (associahedronBuildingSet n) := by
  rfl

/-- The associahedron on `Fin n` equals the graph-associahedron of `SimpleGraph.pathGraph n`. -/
theorem associahedron_eq_graphAssociahedron_pathGraph (n : ℕ) :
    associahedron n = graphAssociahedron (SimpleGraph.pathGraph n) := by
  rw [associahedron_def, graphAssociahedron_def,
    associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph]

end CoordSimplexAndNestohedron

/-! ### 2. Halfspace presentation, supermodularity, and interior barycenter -/

section HalfspacePresentation

section NoFintype

variable {V : Type*} [DecidableEq V]

/-- The supporting halfspace `H_S = {x | ∑ v ∈ S, x v ≥ |B|_S|}`. -/
def nestohedronHalfspace (B : Finset (Finset V)) (S : Finset V) : Set (V → ℝ) :=
  {x | ((restrictBuildingSet B S).card : ℝ) ≤ ∑ v ∈ S, x v}

/-- Definitional unfolding of `nestohedronHalfspace`. -/
lemma nestohedronHalfspace_def (B : Finset (Finset V)) (S : Finset V) :
    nestohedronHalfspace B S = {x | ((restrictBuildingSet B S).card : ℝ) ≤ ∑ v ∈ S, x v} := by
  rfl

@[simp, grind =]
lemma mem_nestohedronHalfspace_iff {B : Finset (Finset V)} {S : Finset V} {x : V → ℝ} :
    x ∈ nestohedronHalfspace B S ↔ ((restrictBuildingSet B S).card : ℝ) ≤ ∑ v ∈ S, x v :=
  Iff.rfl

/-- The facet slice `F_S = {x ∈ P_B | ∑ v ∈ S, x v = |B|_S|}`. -/
def nestohedronFacet (B : Finset (Finset V)) (S : Finset V) : Set (V → ℝ) :=
  {x ∈ nestohedron B | ∑ v ∈ S, x v = ((restrictBuildingSet B S).card : ℝ)}

/-- Definitional unfolding of `nestohedronFacet`. -/
lemma nestohedronFacet_def (B : Finset (Finset V)) (S : Finset V) :
    nestohedronFacet B S =
      {x ∈ nestohedron B | ∑ v ∈ S, x v = ((restrictBuildingSet B S).card : ℝ)} := by rfl

@[simp, grind =]
lemma mem_nestohedronFacet_iff {B : Finset (Finset V)} {S : Finset V} {x : V → ℝ} :
    x ∈ nestohedronFacet B S ↔
      x ∈ nestohedron B ∧ ∑ v ∈ S, x v = ((restrictBuildingSet B S).card : ℝ) :=
  Iff.rfl

/-- Supermodularity of `S ↦ (restrictBuildingSet B S).card`:
`|B|_{S₁}| + |B|_{S₂}| ≤ |B|_{S₁ ∪ S₂}| + |B|_{S₁ ∩ S₂}|`. -/
theorem card_restrictBuildingSet_add_le_union_add_inter (B : Finset (Finset V))
    (S₁ S₂ : Finset V) :
    (restrictBuildingSet B S₁).card + (restrictBuildingSet B S₂).card ≤
      (restrictBuildingSet B (S₁ ∪ S₂)).card + (restrictBuildingSet B (S₁ ∩ S₂)).card := by
  have hinter : restrictBuildingSet B S₁ ∩ restrictBuildingSet B S₂ =
      restrictBuildingSet B (S₁ ∩ S₂) := by
    ext T; simp [Finset.subset_inter_iff]; tauto
  have hunion : restrictBuildingSet B S₁ ∪ restrictBuildingSet B S₂ ⊆
      restrictBuildingSet B (S₁ ∪ S₂) := by
    intro T hT
    rw [Finset.mem_union, mem_restrictBuildingSet_iff, mem_restrictBuildingSet_iff] at hT
    rw [mem_restrictBuildingSet_iff]
    rcases hT with ⟨hTB, hT1⟩ | ⟨hTB, hT2⟩
    · exact ⟨hTB, hT1.trans Finset.subset_union_left⟩
    · exact ⟨hTB, hT2.trans Finset.subset_union_right⟩
  calc
    (restrictBuildingSet B S₁).card + (restrictBuildingSet B S₂).card
      = (restrictBuildingSet B S₁ ∪ restrictBuildingSet B S₂).card +
          (restrictBuildingSet B S₁ ∩ restrictBuildingSet B S₂).card :=
        (Finset.card_union_add_card_inter _ _).symm
    _ ≤ (restrictBuildingSet B (S₁ ∪ S₂)).card + (restrictBuildingSet B (S₁ ∩ S₂)).card := by
        rw [hinter]
        exact Nat.add_le_add_right (Finset.card_le_card hunion) _

/-- Strict supermodularity when `S₁, S₂ ∈ B` overlap without containment. -/
theorem card_restrictBuildingSet_add_lt_union_add_inter {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {S₁ S₂ : Finset V} (hS₁ : S₁ ∈ B) (hS₂ : S₂ ∈ B)
    (hnd : ¬ Disjoint S₁ S₂) (h12 : ¬ S₁ ⊆ S₂) (h21 : ¬ S₂ ⊆ S₁) :
    (restrictBuildingSet B S₁).card + (restrictBuildingSet B S₂).card <
      (restrictBuildingSet B (S₁ ∪ S₂)).card + (restrictBuildingSet B (S₁ ∩ S₂)).card := by
  have hinter : restrictBuildingSet B S₁ ∩ restrictBuildingSet B S₂ =
      restrictBuildingSet B (S₁ ∩ S₂) := by
    ext T; simp [Finset.subset_inter_iff]; tauto
  have hunion : restrictBuildingSet B S₁ ∪ restrictBuildingSet B S₂ ⊂
      restrictBuildingSet B (S₁ ∪ S₂) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨S₁ ∪ S₂, mem_restrictBuildingSet_iff.mpr ⟨hB.union_mem hS₁ hS₂ hnd,
        Finset.Subset.rfl⟩, ?_⟩
      rw [Finset.mem_union, mem_restrictBuildingSet_iff, mem_restrictBuildingSet_iff]
      rintro (⟨_, hsub⟩ | ⟨_, hsub⟩)
      · exact h21 (Finset.subset_union_right.trans hsub)
      · exact h12 (Finset.subset_union_left.trans hsub)
    · intro T hT
      rw [Finset.mem_union, mem_restrictBuildingSet_iff, mem_restrictBuildingSet_iff] at hT
      rw [mem_restrictBuildingSet_iff]
      rcases hT with ⟨hTB, hT1⟩ | ⟨hTB, hT2⟩
      · exact ⟨hTB, hT1.trans Finset.subset_union_left⟩
      · exact ⟨hTB, hT2.trans Finset.subset_union_right⟩
  calc
    (restrictBuildingSet B S₁).card + (restrictBuildingSet B S₂).card
      = (restrictBuildingSet B S₁ ∪ restrictBuildingSet B S₂).card +
          (restrictBuildingSet B S₁ ∩ restrictBuildingSet B S₂).card :=
        (Finset.card_union_add_card_inter _ _).symm
    _ < (restrictBuildingSet B (S₁ ∪ S₂)).card + (restrictBuildingSet B (S₁ ∩ S₂)).card := by
        rw [hinter]
        exact Nat.add_lt_add_right (Finset.card_lt_card hunion) _

/-- Every point of `nestohedron B` satisfies `∑ v ∈ S, x v ≥ |B|_S|` for every subset `S`. -/
theorem sum_ge_card_restrictBuildingSet_of_mem_nestohedron {B : Finset (Finset V)} {x : V → ℝ}
    (hx : x ∈ nestohedron B) (S : Finset V) :
    ((restrictBuildingSet B S).card : ℝ) ≤ ∑ v ∈ S, x v := by
  obtain ⟨f, hf, rfl⟩ := mem_nestohedron_iff.mp hx
  have hswap : ∑ v ∈ S, (∑ T ∈ B, f T) v = ∑ T ∈ B, ∑ v ∈ S, f T v := by
    simp only [Finset.sum_apply]
    exact Finset.sum_comm
  rw [hswap]
  have h1 : ∀ T ∈ B, (if T ⊆ S then (1 : ℝ) else 0) ≤ ∑ v ∈ S, f T v := by
    intro T hTB
    rcases mem_coordSimplex_iff.mp (hf T hTB) with ⟨hnonneg, _, hsum⟩
    split_ifs with hTS
    · have hle : ∑ v ∈ T, f T v ≤ ∑ v ∈ S, f T v :=
        Finset.sum_le_sum_of_subset_of_nonneg hTS fun v _ _ ↦ hnonneg v
      linarith
    · exact Finset.sum_nonneg fun v _ ↦ hnonneg v
  calc
    ((restrictBuildingSet B S).card : ℝ)
      = ∑ T ∈ B, (if T ⊆ S then (1 : ℝ) else 0) := by
          rw [restrictBuildingSet_def, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
    _ ≤ ∑ T ∈ B, ∑ v ∈ S, f T v := Finset.sum_le_sum h1

/-- Canonical interior barycenter `∑ S ∈ B, (1 / |S|) • 1_S` of `nestohedron B`. -/
noncomputable def nestohedronBarycenter (B : Finset (Finset V)) : V → ℝ :=
  fun v ↦ ∑ S ∈ B, if v ∈ S then (1 : ℝ) / (S.card : ℝ) else 0

/-- Definitional unfolding of `nestohedronBarycenter`. -/
lemma nestohedronBarycenter_def (B : Finset (Finset V)) :
    nestohedronBarycenter B =
      fun v ↦ ∑ S ∈ B, if v ∈ S then (1 : ℝ) / (S.card : ℝ) else 0 := by rfl

@[simp, grind =]
lemma nestohedronBarycenter_apply (B : Finset (Finset V)) (v : V) :
    nestohedronBarycenter B v = ∑ S ∈ B, if v ∈ S then (1 : ℝ) / (S.card : ℝ) else 0 := by rfl

/-- The barycenter belongs to `nestohedron B`. -/
theorem nestohedronBarycenter_mem {B : Finset (Finset V)} (hB : IsBuildingSet B) :
    nestohedronBarycenter B ∈ nestohedron B := by
  refine mem_nestohedron_iff.mpr
    ⟨fun S v ↦ if v ∈ S then (1 : ℝ) / (S.card : ℝ) else 0, fun S hS ↦ ?_, ?_⟩
  · rw [mem_coordSimplex_iff]
    have hpos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hB.nonempty_of_mem hS))
    refine ⟨fun v ↦ by dsimp only; split_ifs <;> positivity, fun v hv ↦ by simp [hv], ?_⟩
    calc
      ∑ v ∈ S, (if v ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)
        = ∑ _v ∈ S, ((1 : ℝ) / (S.card : ℝ)) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      _ = (S.card : ℝ) * ((1 : ℝ) / (S.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hpos.ne'
  · ext v
    simp [nestohedronBarycenter_apply]

end NoFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The component affine space `H_B = {x | ∀ C ∈ maxSubsetsOf B univ, ∑ v ∈ C, x v = |B|_C|}`. -/
def nestohedronHyperplane (B : Finset (Finset V)) : Set (V → ℝ) :=
  {x | ∀ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, x v = ((restrictBuildingSet B C).card : ℝ)}

/-- Definitional unfolding of `nestohedronHyperplane`. -/
lemma nestohedronHyperplane_def (B : Finset (Finset V)) :
    nestohedronHyperplane B =
      {x | ∀ C ∈ maxSubsetsOf B Finset.univ,
        ∑ v ∈ C, x v = ((restrictBuildingSet B C).card : ℝ)} := by rfl

@[grind =]
lemma mem_nestohedronHyperplane_iff {B : Finset (Finset V)} {x : V → ℝ} :
    x ∈ nestohedronHyperplane B ↔
      ∀ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, x v = ((restrictBuildingSet B C).card : ℝ) :=
  Iff.rfl

/-- For a connected building set `B`, `nestohedronHyperplane B` is `{x | ∑ v, x v = B.card}`. -/
theorem mem_nestohedronHyperplane_iff_of_isConnected {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) {x : V → ℝ} :
    x ∈ nestohedronHyperplane B ↔ ∑ v : V, x v = (B.card : ℝ) := by
  rw [mem_nestohedronHyperplane_iff, maxSubsetsOf_univ_of_isConnected hB]
  simp

/-- Every point of `nestohedron B` lies in `nestohedronHyperplane B`. -/
theorem mem_nestohedronHyperplane_of_mem_nestohedron {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {x : V → ℝ} (hx : x ∈ nestohedron B) :
    x ∈ nestohedronHyperplane B := by
  obtain ⟨f, hf, rfl⟩ := mem_nestohedron_iff.mp hx
  intro C hC
  have hswap : ∑ v ∈ C, (∑ T ∈ B, f T) v = ∑ T ∈ B, ∑ v ∈ C, f T v := by
    simp only [Finset.sum_apply]
    exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ T ∈ B, ∑ v ∈ C, f T v = if T ⊆ C then (1 : ℝ) else 0 := by
    intro T hTB
    rcases mem_coordSimplex_iff.mp (hf T hTB) with ⟨_, hzero, hsum⟩
    split_ifs with hTC
    · rw [← hsum]
      exact (Finset.sum_subset hTC fun v _ hvT ↦ hzero v hvT).symm
    · obtain ⟨M, hM, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset hTB (Finset.subset_univ T)
      have hne : M ≠ C := fun heq ↦ hTC (heq ▸ hM.2)
      have hdisj : Disjoint T C :=
        Disjoint.mono_left hM.2 (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hM.1 hC hne)
      exact Finset.sum_eq_zero fun v hvC ↦ hzero v (Finset.disjoint_right.mp hdisj hvC)
  calc
    ∑ T ∈ B, ∑ v ∈ C, f T v = ∑ T ∈ B, (if T ⊆ C then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl hterm
    _ = ((restrictBuildingSet B C).card : ℝ) := by
      rw [restrictBuildingSet_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp

private lemma sum_ge_card_restrictBuildingSet_of_mem_halfspaces {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {x : V → ℝ} (hxH : x ∈ nestohedronHyperplane B)
    (hxF : ∀ S ∈ B \ maxSubsetsOf B Finset.univ, x ∈ nestohedronHalfspace B S) (T : Finset V) :
    ((restrictBuildingSet B T).card : ℝ) ≤ ∑ v ∈ T, x v := by
  have hT_eq : ∑ v ∈ T, x v = ∑ M ∈ maxSubsetsOf B T, ∑ v ∈ M, x v := by
    conv_lhs => rw [← hB.biUnion_maxSubsetsOf T]
    rw [Finset.sum_biUnion (hB.pairwiseDisjoint_maxSubsetsOf T)]
    rfl
  rw [hT_eq, hB.card_restrictBuildingSet_eq_sum_maxSubsetsOf T, Nat.cast_sum]
  refine Finset.sum_le_sum fun M hM ↦ ?_
  by_cases hMmax : M ∈ maxSubsetsOf B Finset.univ
  · exact (hxH M hMmax).ge
  · exact hxF M (Finset.mem_sdiff.mpr ⟨maxSubsetsOf_subset B T hM, hMmax⟩)

/-- The barycenter satisfies strict facet inequality on every `S ∈ B \ maxSubsetsOf B univ`. -/
theorem card_restrictBuildingSet_lt_sum_nestohedronBarycenter {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {S : Finset V} (hS : S ∈ B \ maxSubsetsOf B Finset.univ) :
    ((restrictBuildingSet B S).card : ℝ) < ∑ v ∈ S, nestohedronBarycenter B v := by
  rcases Finset.mem_sdiff.mp hS with ⟨hSB, hSnotmax⟩
  obtain ⟨C, hC, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset hSB (Finset.subset_univ S)
  have hSC : S ⊆ C := hC.2
  have hCnotSub : ¬ C ⊆ S := fun hCS ↦ hSnotmax ((Finset.Subset.antisymm hSC hCS) ▸ hC.1)
  have hCB : C ∈ B := maxSubsetsOf_subset B Finset.univ hC.1
  have hswap : ∑ v ∈ S, nestohedronBarycenter B v =
      ∑ T ∈ B, ((T ∩ S).card : ℝ) / (T.card : ℝ) := by
    simp only [nestohedronBarycenter_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    calc
      ∑ v ∈ S, (if v ∈ T then (1 : ℝ) / (T.card : ℝ) else 0)
        = ∑ v ∈ S with v ∈ T, ((1 : ℝ) / (T.card : ℝ)) := by rw [Finset.sum_filter]
      _ = ((S.filter (· ∈ T)).card : ℝ) * ((1 : ℝ) / (T.card : ℝ)) := by simp
      _ = ((T ∩ S).card : ℝ) / (T.card : ℝ) := by
          have heq : S.filter (· ∈ T) = T ∩ S := by ext v; simp [and_comm]
          rw [heq, mul_one_div]
  rw [hswap]
  have hterm_ge : ∀ T ∈ B,
      (if T ⊆ S then (1 : ℝ) else 0) ≤ ((T ∩ S).card : ℝ) / (T.card : ℝ) := by
    intro T hTB
    split_ifs with hTS
    · have hpos : (0 : ℝ) < (T.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hB.nonempty_of_mem hTB))
      rw [Finset.inter_eq_left.mpr hTS, div_self hpos.ne']
    · positivity
  have hC_strict : (if C ⊆ S then (1 : ℝ) else 0) < ((C ∩ S).card : ℝ) / (C.card : ℝ) := by
    simp only [hCnotSub, ↓reduceIte]
    have hCS_eq : C ∩ S = S := Finset.inter_eq_right.mpr hSC
    rw [hCS_eq]
    have hSpos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hB.nonempty_of_mem hSB))
    have hCpos : (0 : ℝ) < (C.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hB.nonempty_of_mem hCB))
    exact div_pos hSpos hCpos
  calc
    ((restrictBuildingSet B S).card : ℝ)
      = ∑ T ∈ B, (if T ⊆ S then (1 : ℝ) else 0) := by
          rw [restrictBuildingSet_def, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
    _ < ∑ T ∈ B, ((T ∩ S).card : ℝ) / (T.card : ℝ) :=
      Finset.sum_lt_sum hterm_ge ⟨C, hCB, hC_strict⟩

omit [DecidableEq V] in
private lemma dot_eq_max_sub_levelSets [Nonempty V] (w x : V → ℝ) :
    let vals := Finset.univ.image w
    let m := vals.card
    let c : Fin m → ℝ := fun k ↦ vals.orderEmbOfFin rfl k
    let L : Fin m → Finset V := fun k ↦ Finset.univ.filter fun v ↦ w v ≤ c k
    let hm : 0 < m := Finset.card_pos.mpr (Finset.univ_nonempty.image w)
    ∑ v : V, w v * x v =
      c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * ∑ v : V, x v -
        ∑ k : Fin (m - 1),
          (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) * ∑ v ∈ L ⟨k.1, by omega⟩, x v := by
  intro vals m c L hm
  classical
  have hw_decomp : ∀ v : V,
      w v = c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ -
        ∑ k : Fin (m - 1),
          if v ∈ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0 := by
    intro v
    have hv_mem : w v ∈ vals := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin m, c j = w v := by
      have hrange := Finset.range_orderEmbOfFin vals (rfl : vals.card = m)
      have hv_range : w v ∈ Set.range (vals.orderEmbOfFin rfl) := hrange.symm ▸ hv_mem
      exact hv_range
    have htele : ∀ t : ℕ, (ht : t < m) →
        ∑ k : Fin (m - 1), (if j.1 ≤ k.1 ∧ k.1 < t then
          c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) =
          if j.1 ≤ t then c ⟨t, ht⟩ - c j else 0 := by
      intro t
      induction t with
      | zero =>
        intro ht
        simp only [Nat.not_lt_zero, and_false, ↓reduceIte, Finset.sum_const_zero]
        split_ifs with hj0
        · have hjz : j = ⟨0, ht⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
          simp [hjz]
        · rfl
      | succ t ih =>
        intro ht
        have ht_lt : t < m := by omega
        by_cases hj_le : j.1 ≤ t
        · have hsplit : ∀ k : Fin (m - 1),
              (if j.1 ≤ k.1 ∧ k.1 < t + 1 then
                c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) =
              (if j.1 ≤ k.1 ∧ k.1 < t then
                c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) +
              (if k = ⟨t, by omega⟩ then
                c ⟨t + 1, ht⟩ - c ⟨t, ht_lt⟩ else 0) := by
            intro k
            by_cases hkt : k.1 = t
            · have hk_eq : k = ⟨t, by omega⟩ := Fin.ext hkt
              simp [hk_eq, hj_le]
            · have hk_ne : k ≠ ⟨t, by omega⟩ := fun h ↦ hkt (congrArg Fin.val h)
              have hiff : (j.1 ≤ k.1 ∧ k.1 < t + 1) ↔ (j.1 ≤ k.1 ∧ k.1 < t) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hk_ne), add_zero]
              by_cases hcond : j.1 ≤ k.1 ∧ k.1 < t
              · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hcond)),
                  ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hcond (hiff.mp h)),
                  ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          simp_rw [hsplit, Finset.sum_add_distrib, ih ht_lt, Finset.sum_ite_eq', Finset.mem_univ]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hj_le),
            ite_eq_left_of_eq_true _ _ (eq_true trivial),
            ite_eq_left_of_eq_true _ _ (eq_true (show j.1 ≤ t + 1 by omega))]
          ring
        · have hne : ¬ j.1 ≤ t + 1 ∨ j.1 = t + 1 := by omega
          have hsum0 : ∑ k : Fin (m - 1),
              (if j.1 ≤ k.1 ∧ k.1 < t + 1 then
                c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hfalse : ¬ (j.1 ≤ k.1 ∧ k.1 < t + 1) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
          rw [hsum0]
          rcases hne with hnot | heq
          · simp [hnot]
          · have hjeq : j = ⟨t + 1, ht⟩ := Fin.ext heq
            simp [hjeq]
    have hL_iff : ∀ k : Fin (m - 1), v ∈ L ⟨k.1, by omega⟩ ↔ j.1 ≤ k.1 := by
      intro k
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, ← hj, c]
      exact (vals.orderEmbOfFin rfl).le_iff_le
    have hsum : ∑ k : Fin (m - 1),
        (if v ∈ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) =
        c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - c j := by
      have hcongr : ∑ k : Fin (m - 1),
          (if v ∈ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) =
          ∑ k : Fin (m - 1), (if j.1 ≤ k.1 ∧ k.1 < m - 1 then
            c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hklt : k.1 < m - 1 := k.2
          simp [hL_iff k, hklt]
      rw [hcongr, htele (m - 1) (Nat.sub_lt hm zero_lt_one)]
      have hjle : j.1 ≤ m - 1 := by omega
      simp [hjle]
    rw [hsum, hj]
    ring
  calc
    ∑ v : V, w v * x v
      = ∑ v : V, (c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ -
          ∑ k : Fin (m - 1),
            if v ∈ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) *
            x v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hw_decomp v]
    _ = ∑ v : V, c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * x v -
          ∑ v : V, (∑ k : Fin (m - 1),
            if v ∈ L ⟨k.1, by omega⟩ then
              (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) * x v else 0) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, zero_mul]
    _ = c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * ∑ v : V, x v -
          ∑ k : Fin (m - 1),
            (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) * ∑ v ∈ L ⟨k.1, by omega⟩, x v := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp

private lemma max_eq_max_sub_levelSets [Nonempty V] (w : V → ℝ) {S : Finset V} (hS : S.Nonempty) :
    let vals := Finset.univ.image w
    let m := vals.card
    let c : Fin m → ℝ := fun k ↦ vals.orderEmbOfFin rfl k
    let L : Fin m → Finset V := fun k ↦ Finset.univ.filter fun v ↦ w v ≤ c k
    let hm : 0 < m := Finset.card_pos.mpr (Finset.univ_nonempty.image w)
    (S.image w).max' (hS.image w) =
      c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ -
        ∑ k : Fin (m - 1),
          if S ⊆ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0 := by
  intro vals m c L hm
  obtain ⟨v₀, hv₀S, hv₀max⟩ := Finset.exists_max_image S w hS
  have hmax_eq : (S.image w).max' (hS.image w) = w v₀ := by
    refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem w hv₀S))
    rw [Finset.max'_le_iff]
    rintro y hy
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hy
    exact hv₀max v hvS
  rw [hmax_eq]
  have hsub_iff : ∀ k : Fin (m - 1), S ⊆ L ⟨k.1, by omega⟩ ↔ v₀ ∈ L ⟨k.1, by omega⟩ := by
    intro k
    refine ⟨fun h ↦ h hv₀S, fun hv₀L v hvS ↦ ?_⟩
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀L ⊢
    exact (hv₀max v hvS).trans hv₀L
  have hcongr : ∑ k : Fin (m - 1),
      (if S ⊆ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) =
      ∑ k : Fin (m - 1),
        (if v₀ ∈ L ⟨k.1, by omega⟩ then c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [hsub_iff k]
  rw [hcongr]
  have hdot := dot_eq_max_sub_levelSets w (Pi.single v₀ (1 : ℝ))
  dsimp only at hdot
  have hL : ∑ v : V, w v * (Pi.single v₀ (1 : ℝ) : V → ℝ) v = w v₀ := by
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ v₀)).elim
  have hsum1 : ∑ v : V, (Pi.single v₀ (1 : ℝ) : V → ℝ) v = 1 := by
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ v₀)).elim
  have hsumL : ∀ k : Fin (m - 1),
      ∑ v ∈ L ⟨k.1, by omega⟩, (Pi.single v₀ (1 : ℝ) : V → ℝ) v =
        if v₀ ∈ L ⟨k.1, by omega⟩ then 1 else 0 := by
    intro k
    by_cases hv₀ : v₀ ∈ L ⟨k.1, by omega⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv₀), Finset.sum_eq_single v₀]
      · simp
      · intro v _ hne; simp [hne]
      · intro hnot; exact (hnot hv₀).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv₀), Finset.sum_eq_zero]
      intro v hv
      simp [show v ≠ v₀ from fun h ↦ hv₀ (h ▸ hv)]
  change w v₀ = _
  rw [← hL, hdot, hsum1, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsumL k]
  split_ifs <;> ring

/-- Exact halfspace presentation of a nestohedron: for any building set `B`, `nestohedron B`
equals the intersection of `nestohedronHyperplane B` with all supporting halfspaces
`nestohedronHalfspace B S` for `S ∈ B \ maxSubsetsOf B Finset.univ`. -/
theorem nestohedron_eq_hyperplane_inter_halfspaces {B : Finset (Finset V)} (hB : IsBuildingSet B) :
    nestohedron B =
      nestohedronHyperplane B ∩
        ⋂ S ∈ B \ maxSubsetsOf B Finset.univ, nestohedronHalfspace B S := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun hx ↦ ⟨mem_nestohedronHyperplane_of_mem_nestohedron hB hx,
    fun S _ ↦ sum_ge_card_restrictBuildingSet_of_mem_nestohedron hx S⟩,
    fun ⟨hxH, hxF⟩ ↦ ?_⟩
  by_cases hV : Nonempty V
  · by_contra hxnot
    have hcomp : IsCompact (nestohedron B) := isCompact_nestohedron B
    have hconv : Convex ℝ (nestohedron B) := convex_nestohedron B
    obtain ⟨φ, u, hφ_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hconv hcomp.isClosed hxnot
    let w : V → ℝ := fun v ↦ φ (Pi.single v (1 : ℝ))
    have hφ_eq : ∀ y : V → ℝ, φ y = ∑ v : V, w v * y v := by
      intro y
      have hy : y = ∑ v : V, y v • (Pi.single v (1 : ℝ) : V → ℝ) := by
        ext v; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [map_smul, smul_eq_mul, mul_comm]
    let vals := Finset.univ.image w
    let m := vals.card
    let c : Fin m → ℝ := fun k ↦ vals.orderEmbOfFin rfl k
    let L : Fin m → Finset V := fun k ↦ Finset.univ.filter fun v ↦ w v ≤ c k
    have hm : 0 < m := Finset.card_pos.mpr (Finset.univ_nonempty.image w)
    have hx_univ : ∑ v : V, x v = (B.card : ℝ) := by
      have huniv : ∑ v : V, x v = ∑ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, x v := by
        conv_lhs => rw [← hB.biUnion_maxSubsetsOf Finset.univ]
        rw [Finset.sum_biUnion (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ)]
        rfl
      rw [huniv]
      calc
        ∑ C ∈ maxSubsetsOf B Finset.univ, ∑ v ∈ C, x v
          = ∑ C ∈ maxSubsetsOf B Finset.univ, ((restrictBuildingSet B C).card : ℝ) :=
            Finset.sum_congr rfl fun C hC ↦ hxH C hC
        _ = ((restrictBuildingSet B Finset.univ).card : ℝ) := by
            rw [hB.card_restrictBuildingSet_eq_sum_maxSubsetsOf Finset.univ, Nat.cast_sum]
        _ = (B.card : ℝ) := by rw [restrictBuildingSet_univ]
    have hstep_pos : ∀ k : Fin (m - 1),
        0 ≤ c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := fun k ↦ by
      have hlt : (⟨k.1, by omega⟩ : Fin m) < ⟨k.1 + 1, by omega⟩ := by simp [Fin.lt_def]
      exact sub_nonneg.mpr ((vals.orderEmbOfFin rfl).strictMono hlt).le
    have hchoose : ∀ S : Finset V, S ∈ B → ∃ v ∈ S, ∀ v' ∈ S, w v' ≤ w v :=
      fun S hS ↦ Finset.exists_max_image S w (hB.nonempty_of_mem hS)
    let f : Finset V → (V → ℝ) := fun S ↦
      if hS : S ∈ B then Pi.single (hchoose S hS).choose (1 : ℝ) else 0
    have hy_mem : (∑ S ∈ B, f S) ∈ nestohedron B := by
      refine mem_nestohedron_iff.mpr ⟨f, fun S hS ↦ ?_, rfl⟩
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hS)]
      exact pi_single_mem_coordSimplex (hchoose S hS).choose_spec.1
    have hφy : φ (∑ S ∈ B, f S) =
        ∑ S ∈ B.attach, (S.1.image w).max' ((hB.nonempty_of_mem S.2).image w) := by
      rw [map_sum, ← Finset.sum_attach (s := B)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true S.2)]
      change w (hchoose S.1 S.2).choose = _
      refine le_antisymm
        (Finset.le_max' _ _ (Finset.mem_image_of_mem w (hchoose S.1 S.2).choose_spec.1)) ?_
      rw [Finset.max'_le_iff]
      rintro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (hchoose S.1 S.2).choose_spec.2 v hv
    have hφy_lt : φ (∑ S ∈ B, f S) < u := hφ_lt _ hy_mem
    have hφx_le : φ x ≤ φ (∑ S ∈ B, f S) := by
      rw [hφy, hφ_eq x, dot_eq_max_sub_levelSets w x, hx_univ]
      have hsum_L : ∑ k : Fin (m - 1),
            (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
              ((restrictBuildingSet B (L ⟨k.1, by omega⟩)).card : ℝ) ≤
          ∑ k : Fin (m - 1),
            (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
              ∑ v ∈ L ⟨k.1, by omega⟩, x v :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (sum_ge_card_restrictBuildingSet_of_mem_halfspaces hB hxH hxF _) (hstep_pos k)
      have hrhs : c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * (B.card : ℝ) -
            ∑ k : Fin (m - 1),
              (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
                ((restrictBuildingSet B (L ⟨k.1, by omega⟩)).card : ℝ) =
          ∑ S ∈ B.attach, (S.1.image w).max' ((hB.nonempty_of_mem S.2).image w) := by
        have h1 : c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * (B.card : ℝ) -
              ∑ k : Fin (m - 1),
                (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
                  ((restrictBuildingSet B (L ⟨k.1, by omega⟩)).card : ℝ) =
            ∑ S ∈ B, (c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ -
              ∑ k : Fin (m - 1),
                if S ⊆ L ⟨k.1, by omega⟩ then
                  c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩
                else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [restrictBuildingSet_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
        rw [h1, ← Finset.sum_attach (s := B)]
        refine Finset.sum_congr rfl fun S _ ↦
          (max_eq_max_sub_levelSets w (hB.nonempty_of_mem S.2)).symm
      linarith
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hBemp : B = ∅ := by
      ext S
      simp only [Finset.notMem_empty, iff_false]
      intro hS
      obtain ⟨v, _⟩ := hB.nonempty_of_mem hS
      exact isEmptyElim v
    subst hBemp
    refine mem_nestohedron_iff.mpr ⟨fun _ ↦ 0, by simp, ?_⟩
    ext v; exact isEmptyElim v

/-- Connected specialization of the halfspace presentation: for a connected building set `B`,
`nestohedron B` is the intersection of `{x | ∑ v, x v = B.card}` with `{x | ∑ v ∈ S, x v ≥ |B|_S|}`
for `S ∈ B.erase Finset.univ`. -/
theorem nestohedron_eq_hyperplane_inter_halfspaces_of_isConnected {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) :
    nestohedron B =
      {x : V → ℝ | ∑ v : V, x v = (B.card : ℝ)} ∩
        ⋂ S ∈ B.erase Finset.univ, nestohedronHalfspace B S := by
  rw [nestohedron_eq_hyperplane_inter_halfspaces hB.isBuildingSet,
    sdiff_maxSubsetsOf_univ_of_isConnected hB]
  ext x
  simp [mem_nestohedronHyperplane_iff_of_isConnected hB]

end HalfspacePresentation

/-! ### 3. Residual vertices and nested-set facet intersection criterion -/

section ResidualVerticesAndCriteria

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def minSupersetInNested (B N : Finset (Finset V)) (S : Finset V) :
    Finset V := by
  classical
  let C := (N ∪ maxSubsetsOf B Finset.univ).filter (S ⊆ ·)
  exact if hC : C.Nonempty then (Finset.exists_min_image C Finset.card hC).choose else S

private lemma minSupersetInNested_spec {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hN : IsNestedSet B N) {S : Finset V} (hS : S ∈ B) :
    minSupersetInNested B N S ∈ N ∪ maxSubsetsOf B Finset.univ ∧
      S ⊆ minSupersetInNested B N S ∧
      ∀ T ∈ N ∪ maxSubsetsOf B Finset.univ, S ⊆ T → minSupersetInNested B N S ⊆ T := by
  classical
  let C := (N ∪ maxSubsetsOf B Finset.univ).filter (S ⊆ ·)
  obtain ⟨M₀, hM₀, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset hS (Finset.subset_univ S)
  have hCne : C.Nonempty := ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hM₀.1, hM₀.2⟩⟩
  have hdef : minSupersetInNested B N S = (Finset.exists_min_image C Finset.card hCne).choose := by
    simp [minSupersetInNested, C, hCne]
  rw [hdef]
  set M := (Finset.exists_min_image C Finset.card hCne).choose
  have hMspec := (Finset.exists_min_image C Finset.card hCne).choose_spec
  rcases Finset.mem_filter.mp hMspec.1 with ⟨hMU, hSM⟩
  refine ⟨hMU, hSM, fun T hTU hST ↦ ?_⟩
  have hcard_le : M.card ≤ T.card := hMspec.2 T (Finset.mem_filter.mpr ⟨hTU, hST⟩)
  obtain ⟨x, hxS⟩ := hB.nonempty_of_mem hS
  have hxM : x ∈ M := hSM hxS
  have hxT : x ∈ T := hST hxS
  rcases Finset.mem_union.mp hMU with hMN | hMmax <;>
    rcases Finset.mem_union.mp hTU with hTN | hTmax
  · rcases areCompatible_iff.mp (isPairwiseCompatible_iff.mp hN.pairwiseCompatible hMN hTN) with
      hMT | hTM | hdisj
    · exact hMT
    · exact (Finset.eq_of_subset_of_card_le hTM hcard_le) ▸ Finset.Subset.rfl
    · exact (Finset.disjoint_left.mp hdisj hxM hxT).elim
  · obtain ⟨M', hM', _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
      (hN.subset_buildingSet hMN) (Finset.subset_univ M)
    have hM'T : M' = T := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hM'.1 hTmax hne) (hM'.2 hxM) hxT
    exact hM'T ▸ hM'.2
  · obtain ⟨M', hM', _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
      (hN.subset_buildingSet hTN) (Finset.subset_univ T)
    have hM'M : M' = M := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hM'.1 hMmax hne) (hM'.2 hxT) hxM
    have hTM : T ⊆ M := hM'M ▸ hM'.2
    exact (Finset.eq_of_subset_of_card_le hTM hcard_le) ▸ Finset.Subset.rfl
  · by_contra hnot
    have hne : M ≠ T := fun heq ↦ hnot (heq ▸ Finset.Subset.rfl)
    exact Finset.disjoint_left.mp
      (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hMmax hTmax hne) hxM hxT

private noncomputable def residualVertex (N : Finset (Finset V)) (T : Finset V) : Option V := by
  classical
  exact if h : (nestedResidual N T).Nonempty then some h.choose else none

private lemma residual_mem_of_minSupersetInNested {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hmax : IsMaximalNestedSet B N) {S : Finset V} (hS : S ∈ B) {v : V}
    (hv : v ∈ nestedResidual N (minSupersetInNested B N S)) : v ∈ S := by
  set M := minSupersetInNested B N S
  have hMspec := minSupersetInNested_spec hB hmax.isNestedSet hS
  have hcard1 : (nestedResidual N M).card = 1 := hmax.card_nestedResidual_eq_one hB hMspec.1
  have hres_eq : nestedResidual N M = {v} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv)
    exact hvw ▸ hw
  by_contra hvS
  have hS_in_ch : S ⊆ (maxProperSubsetsIn N M).biUnion id := by
    intro w hwS
    have hwM : w ∈ M := hMspec.2.1 hwS
    have hw_not_res : w ∉ nestedResidual N M := by
      rw [hres_eq, Finset.mem_singleton]
      exact fun heq ↦ hvS (heq ▸ hwS)
    rw [nestedResidual_def, Finset.mem_sdiff] at hw_not_res
    push Not at hw_not_res
    rw [biUnion_maxProperSubsetsIn]
    exact hw_not_res hwM
  let A := (maxProperSubsetsIn N M).filter fun T ↦ ¬ Disjoint T S
  have hAN : A ⊆ N := fun T hT ↦ (mem_maxProperSubsetsIn_iff.mp (Finset.mem_filter.mp hT).1).1
  have hApd : (A : Set (Finset V)).PairwiseDisjoint id :=
    (hmax.isNestedSet.pairwiseCompatible.pairwiseDisjoint_maxProperSubsetsIn M).subset
      (Finset.filter_subset _ _)
  have hS_sub_A : S ⊆ A.biUnion id := by
    intro w hwS
    obtain ⟨T, hTch, hwT⟩ := Finset.mem_biUnion.mp (hS_in_ch hwS)
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr
      ⟨hTch, Finset.not_disjoint_iff.mpr ⟨w, hwT, hwS⟩⟩, hwT⟩
  have hAcard : 2 ≤ A.card := by
    by_contra! hlt
    have hAne : A.Nonempty := by
      obtain ⟨w, hwS⟩ := hB.nonempty_of_mem hS
      obtain ⟨T, hTA, _⟩ := Finset.mem_biUnion.mp (hS_sub_A hwS)
      exact ⟨T, hTA⟩
    have hA1 : A.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hAne)
    obtain ⟨T, hT⟩ := Finset.card_eq_one.mp hA1
    have hTA : T ∈ A := hT ▸ Finset.mem_singleton_self T
    have hTch := mem_maxProperSubsetsIn_iff.mp (Finset.mem_filter.mp hTA).1
    have hST : S ⊆ T := by simpa [hT] using hS_sub_A
    have hMT := hMspec.2.2 T (Finset.mem_union_left _ hTch.1) hST
    exact hTch.2.1.ne (Finset.Subset.antisymm hTch.2.1.subset hMT)
  have hU_mem : A.biUnion id ∈ B := by
    rw [← Finset.union_eq_right.mpr hS_sub_A]
    exact hB.union_biUnion_mem hS (hAN.trans hmax.isNestedSet.subset_buildingSet)
      fun T hT ↦ (Finset.mem_filter.mp hT).2
  exact hasNoDisjointUnionIn_iff.mp hmax.isNestedSet.hasNoDisjointUnionIn hAN hAcard hApd hU_mem

/-- The residual vertex `x_N = ∑ S ∈ B, e_{r_N(M_N(S))}` associated with a maximal nested set
`N`. -/
noncomputable def nestohedronVertex (B N : Finset (Finset V)) : V → ℝ := by
  classical
  exact ∑ S ∈ B,
    match residualVertex N (minSupersetInNested B N S) with
    | some v => Pi.single v (1 : ℝ)
    | none => 0

private lemma nestohedronVertex_eq_sum (B N : Finset (Finset V)) :
    nestohedronVertex B N =
      ∑ S ∈ B,
        match residualVertex N (minSupersetInNested B N S) with
        | some v => Pi.single v (1 : ℝ)
        | none => 0 := by rfl

private lemma residualVertex_minSuperset_spec {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hmax : IsMaximalNestedSet B N) {S : Finset V} (hS : S ∈ B) :
    ∃ v, residualVertex N (minSupersetInNested B N S) = some v ∧
      v ∈ nestedResidual N (minSupersetInNested B N S) ∧ v ∈ S := by
  classical
  have hMspec := minSupersetInNested_spec hB hmax.isNestedSet hS
  have hMB : minSupersetInNested B N S ∈ B := by
    rcases Finset.mem_union.mp hMspec.1 with hMN | hMmax
    · exact hmax.isNestedSet.subset_buildingSet hMN
    · exact maxSubsetsOf_subset B Finset.univ hMmax
  have hne : (nestedResidual N (minSupersetInNested B N S)).Nonempty :=
    hmax.isNestedSet.nonempty_nestedResidual hB hMB
  refine ⟨hne.choose, ?_, hne.choose_spec,
    residual_mem_of_minSupersetInNested hB hmax hS hne.choose_spec⟩
  simp [residualVertex, hne]

/-- The residual vertex `nestohedronVertex B N` lies in `nestohedron B`. -/
theorem nestohedronVertex_mem {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hmax : IsMaximalNestedSet B N) : nestohedronVertex B N ∈ nestohedron B := by
  refine mem_nestohedron_iff.mpr
    ⟨fun S ↦ match residualVertex N (minSupersetInNested B N S) with
      | some v => Pi.single v (1 : ℝ)
      | none => 0, fun S hS ↦ ?_, nestohedronVertex_eq_sum B N⟩
  dsimp only
  obtain ⟨v, hv_eq, _, hvS⟩ := residualVertex_minSuperset_spec hB hmax hS
  rw [hv_eq]
  exact pi_single_mem_coordSimplex hvS

private lemma sum_nestohedronVertex_eq_sum_indicator (B N : Finset (Finset V))
    (T' : Finset V) :
    ∑ v ∈ T', nestohedronVertex B N v =
      ∑ S ∈ B,
        match residualVertex N (minSupersetInNested B N S) with
        | some w => if w ∈ T' then (1 : ℝ) else 0
        | none => 0 := by
  rw [nestohedronVertex_eq_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  cases residualVertex N (minSupersetInNested B N S) with
  | none => simp
  | some w =>
    dsimp only
    by_cases hw : w ∈ T'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), Finset.sum_eq_single w]
      · simp
      · intro v _ hne; simp [hne]
      · intro hnot'; exact (hnot' hw).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw), Finset.sum_eq_zero]
      intro v hv
      simp [show v ≠ w from fun h ↦ hw (h ▸ hv)]

/-- Integral slack bound: for any `T ∈ B` outside `N ∪ maxSubsetsOf B univ`, the residual vertex
`nestohedronVertex B N` exceeds `|B|_T|` by at least `1` on `T`. -/
theorem sum_nestohedronVertex_ge_add_one_of_notMem {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N) {T : Finset V} (hT : T ∈ B)
    (hnot : T ∉ N ∪ maxSubsetsOf B Finset.univ) :
    ((restrictBuildingSet B T).card : ℝ) + 1 ≤ ∑ v ∈ T, nestohedronVertex B N v := by
  rw [sum_nestohedronVertex_eq_sum_indicator B N T]
  set M := minSupersetInNested B N T
  have hMspec := minSupersetInNested_spec hB hmax.isNestedSet hT
  have hMB : M ∈ B := by
    rcases Finset.mem_union.mp hMspec.1 with hMN | hMmax
    · exact hmax.isNestedSet.subset_buildingSet hMN
    · exact maxSubsetsOf_subset B Finset.univ hMmax
  have hMnotSub : ¬ M ⊆ T := fun hMT ↦ hnot ((Finset.Subset.antisymm hMspec.2.1 hMT) ▸ hMspec.1)
  have hMM : minSupersetInNested B N M = M := by
    have hspec := minSupersetInNested_spec hB hmax.isNestedSet hMB
    exact Finset.Subset.antisymm (hspec.2.2 M hMspec.1 Finset.Subset.rfl) hspec.2.1
  obtain ⟨w, hw_eq, hwres, _⟩ := residualVertex_minSuperset_spec hB hmax hMB
  have hwresM : w ∈ nestedResidual N (minSupersetInNested B N T) := by
    change w ∈ nestedResidual N M
    rwa [hMM] at hwres
  have hwT : w ∈ T := residual_mem_of_minSupersetInNested hB hmax hT hwresM
  have hge : ∀ S ∈ B, (if S ⊆ T ∨ S = M then (1 : ℝ) else 0) ≤
      match residualVertex N (minSupersetInNested B N S) with
      | some u => if u ∈ T then (1 : ℝ) else 0
      | none => 0 := by
    intro S hS
    split_ifs with hSM
    · rcases hSM with hST | rfl
      · obtain ⟨u, hu_eq, _, huS⟩ := residualVertex_minSuperset_spec hB hmax hS
        rw [hu_eq]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hST huS))]
      · rw [hw_eq]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hwT)]
    · cases residualVertex N (minSupersetInNested B N S) with
      | none => rfl
      | some u =>
        dsimp only
        split_ifs <;> norm_num
  have hcard : ((restrictBuildingSet B T).card : ℝ) + 1 =
      ∑ S ∈ B, (if S ⊆ T ∨ S = M then (1 : ℝ) else 0) := by
    have hfilt : B.filter (fun S ↦ S ⊆ T ∨ S = M) = insert M (restrictBuildingSet B T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_insert, mem_restrictBuildingSet_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hSB, hST | rfl⟩
        · exact Or.inr ⟨hSB, hST⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hSB, hST⟩)
        · exact ⟨hMB, Or.inr rfl⟩
        · exact ⟨hSB, Or.inl hST⟩
    have hMnotMem : M ∉ restrictBuildingSet B T := fun h ↦
      hMnotSub (mem_restrictBuildingSet_iff.mp h).2
    have hcard_nat : (B.filter (fun S ↦ S ⊆ T ∨ S = M)).card =
        (restrictBuildingSet B T).card + 1 := by
      rw [hfilt, Finset.card_insert_of_notMem hMnotMem]
    rw [← Nat.cast_one, ← Nat.cast_add, ← hcard_nat, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [hcard]
  exact Finset.sum_le_sum hge

/-- Exact facet-tightness characterization for `nestohedronVertex B N`: for any `T ∈ B`,
`∑ v ∈ T, nestohedronVertex B N v = |B|_T|` if and only if `T ∈ N ∪ maxSubsetsOf B Finset.univ`. -/
theorem sum_nestohedronVertex_eq_iff {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hmax : IsMaximalNestedSet B N) {T : Finset V} (hT : T ∈ B) :
    ∑ v ∈ T, nestohedronVertex B N v = ((restrictBuildingSet B T).card : ℝ) ↔
      T ∈ N ∪ maxSubsetsOf B Finset.univ := by
  refine ⟨fun heq ↦ ?_, fun hTU ↦ ?_⟩
  · by_contra hnot
    have hge := sum_nestohedronVertex_ge_add_one_of_notMem hB hmax hT hnot
    linarith
  · rw [sum_nestohedronVertex_eq_sum_indicator B N T]
    have hterm : ∀ S ∈ B,
        (match residualVertex N (minSupersetInNested B N S) with
          | some w => if w ∈ T then (1 : ℝ) else 0
          | none => 0) = if S ⊆ T then (1 : ℝ) else 0 := by
      intro S hS
      obtain ⟨w, hw_eq, hwres, hwS⟩ := residualVertex_minSuperset_spec hB hmax hS
      rw [hw_eq]
      dsimp only
      have hiff : w ∈ T ↔ S ⊆ T := by
        refine ⟨fun hwT ↦ ?_, fun hST ↦ hST hwS⟩
        set M := minSupersetInNested B N S
        have hMspec := minSupersetInNested_spec hB hmax.isNestedSet hS
        have hwM : w ∈ M := nestedResidual_subset N M hwres
        have hMT : M ⊆ T := by
          rcases Finset.mem_union.mp hMspec.1 with hMN | hMmax <;>
            rcases Finset.mem_union.mp hTU with hTN | hTmax
          · rcases areCompatible_iff.mp
              (isPairwiseCompatible_iff.mp hmax.isNestedSet.pairwiseCompatible hMN hTN) with
              hMT | hTM | hdisj
            · exact hMT
            · by_cases heq : T = M
              · exact heq ▸ Finset.Subset.rfl
              · exact ((mem_nestedResidual_iff.mp hwres).2 T hTN (lt_of_le_of_ne hTM heq) hwT).elim
            · exact (Finset.disjoint_left.mp hdisj hwM hwT).elim
          · obtain ⟨C, hC, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
              (hmax.isNestedSet.subset_buildingSet hMN) (Finset.subset_univ M)
            have hCT : C = T := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hC.1 hTmax hne) (hC.2 hwM) hwT
            exact hCT ▸ hC.2
          · obtain ⟨C, hC, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
              (hmax.isNestedSet.subset_buildingSet hTN) (Finset.subset_univ T)
            have hCM : C = M := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hC.1 hMmax hne) (hC.2 hwT) hwM
            have hTM : T ⊂ M := lt_of_le_of_ne (hCM ▸ hC.2)
              fun heq ↦ hmax.isNestedSet.notMem_maxSubsetsOf_univ hTN (heq ▸ hMmax)
            exact ((mem_nestedResidual_iff.mp hwres).2 T hTN hTM hwT).elim
          · have hMT : M = T := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hMmax hTmax hne) hwM hwT
            exact hMT ▸ Finset.Subset.rfl
        exact hMspec.2.1.trans hMT
      by_cases hST : S ⊆ T
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hST)),
          ite_eq_left_of_eq_true _ _ (eq_true hST)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hwT ↦ hST (hiff.mp hwT)),
          ite_eq_right_of_eq_false _ _ (eq_false hST)]
    calc
      ∑ S ∈ B,
          (match residualVertex N (minSupersetInNested B N S) with
            | some w => if w ∈ T then (1 : ℝ) else 0
            | none => 0)
        = ∑ S ∈ B, (if S ⊆ T then (1 : ℝ) else 0) := Finset.sum_congr rfl hterm
      _ = ((restrictBuildingSet B T).card : ℝ) := by
          rw [restrictBuildingSet_def, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp

/-- For any maximal nested set `N`, intersecting `nestohedron B` with all facets indexed by `N`
yields the singleton `{nestohedronVertex B N}` (valid even in dimension `0` when `N = ∅`). -/
theorem nestohedron_inter_iInter_nestohedronFacet_eq_singleton_nestohedronVertex
    {B N : Finset (Finset V)} (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N) :
    nestohedron B ∩ (⋂ S ∈ N, nestohedronFacet B S) = {nestohedronVertex B N} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_nestohedronFacet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxP, hxF⟩ ↦ ?_, ?_⟩
  · have hxH := mem_nestohedronHyperplane_of_mem_nestohedron hB hxP
    have hvH := mem_nestohedronHyperplane_of_mem_nestohedron hB (nestohedronVertex_mem hB hmax)
    refine hmax.eq_of_sum_eq hB fun S hS ↦ ?_
    rcases Finset.mem_union.mp hS with hSN | hSM
    · rw [(hxF S hSN).2,
        (sum_nestohedronVertex_eq_iff hB hmax (hmax.isNestedSet.subset_buildingSet hSN)).mpr
          (Finset.mem_union_left _ hSN)]
    · rw [hxH S hSM, hvH S hSM]
  · rintro rfl
    refine ⟨nestohedronVertex_mem hB hmax, fun S hSN ↦ ⟨nestohedronVertex_mem hB hmax, ?_⟩⟩
    exact (sum_nestohedronVertex_eq_iff hB hmax (hmax.isNestedSet.subset_buildingSet hSN)).mpr
      (Finset.mem_union_left _ hSN)

/-- For any nonempty maximal nested set `N`,
`⋂ S ∈ N, nestohedronFacet B S = {nestohedronVertex B N}`. -/
theorem iInter_nestohedronFacet_eq_singleton_nestohedronVertex {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N) (hN : N.Nonempty) :
    (⋂ S ∈ N, nestohedronFacet B S) = {nestohedronVertex B N} := by
  rw [← nestohedron_inter_iInter_nestohedronFacet_eq_singleton_nestohedronVertex hB hmax]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_nestohedronFacet_iff]
  obtain ⟨S₀, hS₀⟩ := hN
  exact ⟨fun hx ↦ ⟨(hx S₀ hS₀).1, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- Connected specialization: when `V` is nontrivial, every maximal nested set `N` of a connected
building set `B` satisfies `⋂ S ∈ N, nestohedronFacet B S = {nestohedronVertex B N}`. -/
theorem iInter_nestohedronFacet_eq_singleton_nestohedronVertex_of_isConnected [Nontrivial V]
    {B N : Finset (Finset V)} (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) :
    (⋂ S ∈ N, nestohedronFacet B S) = {nestohedronVertex B N} := by
  refine iInter_nestohedronFacet_eq_singleton_nestohedronVertex hB.isBuildingSet hmax ?_
  rw [← Finset.card_pos, hmax.card_eq_of_isConnected hB]
  have h1 : 1 < Fintype.card V := Fintype.one_lt_card
  omega

/-- Necessity of nestedness for nonempty facet intersections. -/
theorem isNestedSet_of_nonempty_iInter_nestohedronFacet {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hNsub : N ⊆ B \ maxSubsetsOf B Finset.univ)
    (hne : (⋂ S ∈ N, nestohedronFacet B S).Nonempty) : IsNestedSet B N := by
  by_cases hNemp : N = ∅
  · subst hNemp; exact isNestedSet_empty B
  · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hNemp
    obtain ⟨x, hx⟩ := hne
    simp only [Set.mem_iInter, mem_nestohedronFacet_iff] at hx
    have hxP : x ∈ nestohedron B := (hx S₀ hS₀).1
    refine isNestedSet_iff.mpr ⟨hNsub, isPairwiseCompatible_iff.mpr ?_,
      hasNoDisjointUnionIn_iff.mpr ?_⟩
    · intro S₁ S₂ h₁ h₂
      by_contra hnot
      simp only [areCompatible_iff, not_or] at hnot
      rcases hnot with ⟨h12, h21, hnd⟩
      have hlt_nat := card_restrictBuildingSet_add_lt_union_add_inter hB
        (Finset.mem_sdiff.mp (hNsub h₁)).1 (Finset.mem_sdiff.mp (hNsub h₂)).1 hnd h12 h21
      have hlt : ((restrictBuildingSet B S₁).card : ℝ) + ((restrictBuildingSet B S₂).card : ℝ) <
          ((restrictBuildingSet B (S₁ ∪ S₂)).card : ℝ) +
            ((restrictBuildingSet B (S₁ ∩ S₂)).card : ℝ) := by exact_mod_cast hlt_nat
      have hu := sum_ge_card_restrictBuildingSet_of_mem_nestohedron hxP (S₁ ∪ S₂)
      have hi := sum_ge_card_restrictBuildingSet_of_mem_nestohedron hxP (S₁ ∩ S₂)
      have hadd : ∑ v ∈ S₁ ∪ S₂, x v + ∑ v ∈ S₁ ∩ S₂, x v = ∑ v ∈ S₁, x v + ∑ v ∈ S₂, x v :=
        Finset.sum_union_inter
      rw [(hx S₁ h₁).2, (hx S₂ h₂).2] at hadd
      linarith
    · intro A hAN hAcard hApd hU
      have hpd_rest : (A : Set (Finset V)).PairwiseDisjoint (restrictBuildingSet B) := by
        intro S₁ h₁ S₂ h₂ hne'
        rw [Function.onFun, Finset.disjoint_left]
        intro T hT₁ hT₂
        rcases mem_restrictBuildingSet_iff.mp hT₁ with ⟨hTB, hTS₁⟩
        rcases mem_restrictBuildingSet_iff.mp hT₂ with ⟨_, hTS₂⟩
        obtain ⟨v, hv⟩ := hB.nonempty_of_mem hTB
        exact Finset.disjoint_left.mp (hApd h₁ h₂ hne') (hTS₁ hv) (hTS₂ hv)
      have hsub_rest :
          A.biUnion (restrictBuildingSet B) ⊂ restrictBuildingSet B (A.biUnion id) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨A.biUnion id, mem_restrictBuildingSet_iff.mpr ⟨hU, Finset.Subset.rfl⟩, ?_⟩
          rw [Finset.mem_biUnion]
          rintro ⟨S, hSA, hUS⟩
          obtain ⟨T₁, T₂, h₁, h₂, hne12⟩ := Finset.one_lt_card_iff.mp hAcard
          have hother : ∃ T ∈ A, T ≠ S :=
            if h : T₁ = S then ⟨T₂, h₂, h ▸ hne12.symm⟩ else ⟨T₁, h₁, h⟩
          obtain ⟨T, hTA, hTS⟩ := hother
          obtain ⟨v, hvT⟩ := hB.nonempty_of_mem (Finset.mem_sdiff.mp (hNsub (hAN hTA))).1
          have hvU : v ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨T, hTA, hvT⟩
          exact Finset.disjoint_left.mp (hApd hTA hSA hTS) hvT
            ((mem_restrictBuildingSet_iff.mp hUS).2 hvU)
        · rw [Finset.biUnion_subset]
          intro S hSA T hTS
          rcases mem_restrictBuildingSet_iff.mp hTS with ⟨hTB, hTS'⟩
          exact mem_restrictBuildingSet_iff.mpr
            ⟨hTB, hTS'.trans (Finset.subset_biUnion_of_mem id hSA)⟩
      have hlt_nat : ∑ S ∈ A, (restrictBuildingSet B S).card <
          (restrictBuildingSet B (A.biUnion id)).card := by
        rw [← Finset.card_biUnion hpd_rest]
        exact Finset.card_lt_card hsub_rest
      have hlt : ∑ S ∈ A, ((restrictBuildingSet B S).card : ℝ) <
          ((restrictBuildingSet B (A.biUnion id)).card : ℝ) := by exact_mod_cast hlt_nat
      have hle := sum_ge_card_restrictBuildingSet_of_mem_nestohedron hxP (A.biUnion id)
      have hsum_eq : ∑ v ∈ A.biUnion id, x v = ∑ S ∈ A, ((restrictBuildingSet B S).card : ℝ) := by
        rw [Finset.sum_biUnion hApd]
        exact Finset.sum_congr rfl fun S hSA ↦ (hx S (hAN hSA)).2
      linarith

/-- Nested-set facet intersection criterion: for any building set `B` and
`N ⊆ B \ maxSubsetsOf B Finset.univ`, the facets `{F_S | S ∈ N}` have nonempty intersection if and
only if `N` is a nested set in `B`. -/
theorem nonempty_iInter_nestohedronFacet_iff_isNestedSet {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hNsub : N ⊆ B \ maxSubsetsOf B Finset.univ) :
    (⋂ S ∈ N, nestohedronFacet B S).Nonempty ↔ IsNestedSet B N := by
  refine ⟨isNestedSet_of_nonempty_iInter_nestohedronFacet hB hNsub, fun hN ↦ ?_⟩
  obtain ⟨Nmax, hmax, hsub⟩ := exists_isMaximalNestedSet_superset hN
  refine ⟨nestohedronVertex B Nmax, ?_⟩
  simp only [Set.mem_iInter, mem_nestohedronFacet_iff]
  intro S hSN
  exact ⟨nestohedronVertex_mem hB hmax,
    (sum_nestohedronVertex_eq_iff hB hmax (hN.subset_buildingSet hSN)).mpr
      (Finset.mem_union_left _ (hsub hSN))⟩

/-- Every facet `nestohedronFacet B S` for `S ∈ B \ maxSubsetsOf B Finset.univ` is nonempty. -/
theorem nestohedronFacet_nonempty {B : Finset (Finset V)} (hB : IsBuildingSet B)
    {S : Finset V} (hS : S ∈ B \ maxSubsetsOf B Finset.univ) :
    (nestohedronFacet B S).Nonempty := by
  have hne := (nonempty_iInter_nestohedronFacet_iff_isNestedSet hB
    (Finset.singleton_subset_iff.mpr hS)).mpr (isNestedSet_singleton_iff.mpr hS)
  simpa using hne

end ResidualVerticesAndCriteria

end PaperLib.Nestohedron
