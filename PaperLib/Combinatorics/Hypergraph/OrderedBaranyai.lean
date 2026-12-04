module

public import PaperLib.Combinatorics.Hypergraph.Baranyai
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Baranyai's 1-Factorization Theorem for Ordered Uniform Hypergraphs

This module establishes the ordered counterpart of Baranyai's (1975) 1-factorization theorem for
complete `r`-uniform hypergraphs on a finite vertex type `V`, modeling ordered `r`-edges as
injective sequences `Fin r ↪ V`.

## Main declarations

- `Hypergraph.orderedEdgeRange`, `Hypergraph.orderedEdgeRange_def`,
  `Hypergraph.mem_orderedEdgeRange_iff`, `Hypergraph.orderedEdgeRange_finite`,
  `Hypergraph.orderedEdgeRange_ncard`, `Hypergraph.orderedEdgeRange_mem_completeUniform`,
  `Hypergraph.orderedEdgeRange_nonempty`: underlying vertex support of an ordered `r`-edge
  `Fin r ↪ V` and membership in `E(completeUniform V r)`.
- `Hypergraph.orderedEdgeAction`, `Hypergraph.orderedEdgeAction_def`,
  `Hypergraph.orderedEdgeAction_apply`, `Hypergraph.orderedEdgeAction_one`,
  `Hypergraph.orderedEdgeAction_mul`, `Hypergraph.orderedEdgeRange_orderedEdgeAction`,
  `Hypergraph.orderedEdgeAction_injective_perm`,
  `Hypergraph.orderedEdgeAction_injective_edge`, `Hypergraph.exists_orderedEdge_range_eq`,
  `Hypergraph.existsUnique_perm_orderedEdgeAction`,
  `Hypergraph.orderedEdgeEquivPermOfBase`, `Hypergraph.orderedEdgeEquivPermOfBase_apply_eq_iff`,
  `Hypergraph.orderedEdgeEquivPermOfBase_orderedEdgeAction`,
  `Hypergraph.orderedEdgeEquivPermOfBase_action_right`, `Hypergraph.orderedEdgeEquivPerm`,
  `Hypergraph.orderedEdgeEquivPerm_def`, `Hypergraph.orderedEdgeEquivPerm_symm_apply_mul`,
  `Hypergraph.orderedEdgeEquivPerm_orderedEdgeAction`, `Hypergraph.natCard_orderedEdgeFiber`:
  symmetric-group action of `Equiv.Perm (Fin r)` on `Fin r ↪ V` and canonical equivariant
  bijections on fibers of fixed `r`-subsets.
- `Hypergraph.IsOrderedOneFactor`, `Hypergraph.isOrderedOneFactor_def`,
  `Hypergraph.isOrderedOneFactor_iff`, `Hypergraph.IsOrderedOneFactor.pairwise_disjoint`,
  `Hypergraph.IsOrderedOneFactor.iUnion_range_eq_univ`,
  `Hypergraph.IsOrderedOneFactor.existsUnique_mem_range`,
  `Hypergraph.IsOrderedOneFactor.card_mul_eq_card`,
  `Hypergraph.IsOrderedOneFactor.dvd_card`, `Hypergraph.IsOrderedOneFactor.card_eq_div`,
  `Hypergraph.IsOrderedOneFactor.map_orderedEdgeAction`: ordered `1`-factors and their
  vertex-counting and divisibility invariants.
- `Hypergraph.IsOrderedOneFactorization`, `Hypergraph.isOrderedOneFactorization_def`,
  `Hypergraph.isOrderedOneFactorization_iff`, `Hypergraph.isOrderedOneFactorization_iff_iUnion`,
  `Hypergraph.IsOrderedOneFactorization.iUnion_eq_univ`,
  `Hypergraph.IsOrderedOneFactorization.existsUnique_mem`,
  `Hypergraph.IsOrderedOneFactorization.comp_equiv`,
  `Hypergraph.IsOrderedOneFactorization.sum_card_eq_descFactorial`,
  `Hypergraph.IsOrderedOneFactorization.card_mul_eq_descFactorial`,
  `Hypergraph.IsOrderedOneFactorization.card_eq_mul_descFactorial_sub_one`: ordered
  `1`-factorizations and descending-factorial counting formulas.
- `Hypergraph.exists_ordered_oneFactorization_of_unordered`,
  `Hypergraph.exists_ordered_oneFactorization`: lifting unordered `1`-factorizations of
  `completeUniform V r` to ordered `1`-factorizations of `Fin r ↪ V`.
- `Hypergraph.exists_ordered_oneFactorization_fin_four`,
  `Hypergraph.not_exists_ordered_oneFactor_fin_three`: concrete witness on `Fin 4` and
  divisibility sharpness witness on `Fin 3`.
-/

public section

open scoped Finset Function Hypergraph

namespace Hypergraph

/-! ### 1. Ordered Hyperedges and Symmetric-Group Action -/

section OrderedEdges

variable {V : Type*} {r : ℕ}

/-- The underlying unordered vertex subset `Set.range e` of an ordered `r`-edge
`e : Fin r ↪ V`. -/
def orderedEdgeRange (e : Fin r ↪ V) : Set V :=
  Set.range e

/-- Definitional unfolding of `Hypergraph.orderedEdgeRange`. -/
theorem orderedEdgeRange_def (e : Fin r ↪ V) :
    orderedEdgeRange e = Set.range e := by rfl

/-- Membership characterization for `Hypergraph.orderedEdgeRange`. -/
theorem mem_orderedEdgeRange_iff {e : Fin r ↪ V} {v : V} :
    v ∈ orderedEdgeRange e ↔ ∃ i : Fin r, e i = v := by rfl

/-- The underlying vertex set of an ordered `r`-edge is finite. -/
theorem orderedEdgeRange_finite (e : Fin r ↪ V) : (orderedEdgeRange e).Finite :=
  Set.finite_range e

/-- The underlying vertex set of an ordered `r`-edge has cardinality `r`. -/
@[simp]
theorem orderedEdgeRange_ncard (e : Fin r ↪ V) : (orderedEdgeRange e).ncard = r := by
  rw [orderedEdgeRange_def, ← Set.image_univ, e.injective.injOn.ncard_image, Set.ncard_univ,
    Nat.card_fin]

/-- The underlying vertex set of any ordered `r`-edge `e : Fin r ↪ V` is a hyperedge of the
complete `r`-uniform hypergraph `completeUniform V r`. -/
theorem orderedEdgeRange_mem_completeUniform (e : Fin r ↪ V) :
    orderedEdgeRange e ∈ E(completeUniform V r) :=
  ⟨orderedEdgeRange_finite e, orderedEdgeRange_ncard e⟩

/-- When `1 ≤ r`, the underlying vertex set of an ordered `r`-edge is nonempty. -/
theorem orderedEdgeRange_nonempty (hr : 1 ≤ r) (e : Fin r ↪ V) :
    (orderedEdgeRange e).Nonempty :=
  ⟨e ⟨0, hr⟩, Set.mem_range_self _⟩

/-- Permutation action of `σ : Equiv.Perm (Fin r)` on ordered `r`-edges `e : Fin r ↪ V` by
reindexing coordinates: `orderedEdgeAction σ e i = e (σ i)`. -/
def orderedEdgeAction (σ : Equiv.Perm (Fin r)) (e : Fin r ↪ V) : Fin r ↪ V :=
  σ.toEmbedding.trans e

/-- Definitional unfolding of `Hypergraph.orderedEdgeAction`. -/
theorem orderedEdgeAction_def (σ : Equiv.Perm (Fin r)) (e : Fin r ↪ V) :
    orderedEdgeAction σ e = σ.toEmbedding.trans e := by rfl

/-- Pointwise evaluation of `Hypergraph.orderedEdgeAction`. -/
@[simp, grind =]
theorem orderedEdgeAction_apply (σ : Equiv.Perm (Fin r)) (e : Fin r ↪ V) (i : Fin r) :
    orderedEdgeAction σ e i = e (σ i) := by rfl

/-- The identity permutation acts trivially under `Hypergraph.orderedEdgeAction`. -/
@[simp]
theorem orderedEdgeAction_one (e : Fin r ↪ V) : orderedEdgeAction 1 e = e := by
  ext i; simp

/-- Composition law for `Hypergraph.orderedEdgeAction`. -/
@[simp]
theorem orderedEdgeAction_mul (σ τ : Equiv.Perm (Fin r)) (e : Fin r ↪ V) :
    orderedEdgeAction σ (orderedEdgeAction τ e) = orderedEdgeAction (τ * σ) e := by
  ext i; simp

/-- Permuting coordinates preserves the underlying unordered vertex set of an ordered `r`-edge. -/
@[simp]
theorem orderedEdgeRange_orderedEdgeAction (σ : Equiv.Perm (Fin r)) (e : Fin r ↪ V) :
    orderedEdgeRange (orderedEdgeAction σ e) = orderedEdgeRange e := by
  ext v
  simp only [mem_orderedEdgeRange_iff, orderedEdgeAction_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simp [hj]⟩⟩

/-- For a fixed ordered `r`-edge `e`, the map `σ ↦ orderedEdgeAction σ e` is injective. -/
theorem orderedEdgeAction_injective_perm (e : Fin r ↪ V) :
    Function.Injective (fun σ : Equiv.Perm (Fin r) ↦ orderedEdgeAction σ e) := by
  intro σ₁ σ₂ hEq
  ext i
  exact congrArg Fin.val (e.injective (by
    simpa only [orderedEdgeAction_apply] using DFunLike.congr_fun hEq i))

/-- For a fixed permutation `σ`, the map `e ↦ orderedEdgeAction σ e` is injective. -/
theorem orderedEdgeAction_injective_edge (σ : Equiv.Perm (Fin r)) :
    Function.Injective (orderedEdgeAction (V := V) σ) := by
  intro e₁ e₂ hEq
  ext i
  simpa using DFunLike.congr_fun hEq (σ.symm i)

/-- Every hyperedge `S ∈ E(completeUniform V r)` is the underlying vertex set of some ordered
`r`-edge `Fin r ↪ V`. -/
theorem exists_orderedEdge_range_eq {S : Set V} (hS : S ∈ E(completeUniform V r)) :
    ∃ e : Fin r ↪ V, orderedEdgeRange e = S := by
  obtain ⟨hSfin, hScard⟩ := mem_completeUniform_edgeSet_iff.mp hS
  have : Fintype S := hSfin.fintype
  have hcard : Fintype.card S = r := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let φ : Fin r ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)), ?_⟩
  ext v
  simp only [mem_orderedEdgeRange_iff, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.coe_subtype]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩

/-- Two ordered `r`-edges with the same underlying vertex set differ by a unique coordinate
permutation. -/
theorem existsUnique_perm_orderedEdgeAction {e₀ e : Fin r ↪ V}
    (he : orderedEdgeRange e = orderedEdgeRange e₀) :
    ∃! σ : Equiv.Perm (Fin r), orderedEdgeAction σ e₀ = e := by
  classical
  have hmem : ∀ i : Fin r, ∃ j : Fin r, e₀ j = e i := fun i ↦
    (mem_orderedEdgeRange_iff.mp (he ▸ mem_orderedEdgeRange_iff.mpr ⟨i, rfl⟩))
  let f : Fin r → Fin r := fun i ↦ (hmem i).choose
  have hf : ∀ i, e₀ (f i) = e i := fun i ↦ (hmem i).choose_spec
  have hinj : Function.Injective f := fun i₁ i₂ hEq ↦ by
    apply e.injective
    rw [← hf i₁, ← hf i₂, hEq]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective f hbij, ?_, fun τ hτ ↦ ?_⟩
  · ext i
    simp [Equiv.ofBijective_apply, hf]
  · refine orderedEdgeAction_injective_perm e₀ (hτ.trans ?_)
    ext i
    simp [Equiv.ofBijective_apply, hf]

/-- Canonical bijection between the fiber of ordered `r`-edges sharing the underlying set of `e₀`
and `Equiv.Perm (Fin r)`. -/
noncomputable def orderedEdgeEquivPermOfBase (e₀ : Fin r ↪ V) :
    {e : Fin r ↪ V // orderedEdgeRange e = orderedEdgeRange e₀} ≃ Equiv.Perm (Fin r) where
  toFun e := (existsUnique_perm_orderedEdgeAction e.2).choose
  invFun σ := ⟨orderedEdgeAction σ e₀, orderedEdgeRange_orderedEdgeAction σ e₀⟩
  left_inv e := Subtype.ext ((existsUnique_perm_orderedEdgeAction e.2).choose_spec.1)
  right_inv σ :=
    ((existsUnique_perm_orderedEdgeAction (orderedEdgeRange_orderedEdgeAction σ e₀)).choose_spec.2
      σ rfl).symm

/-- Definitional unfolding of `Hypergraph.orderedEdgeEquivPermOfBase`. -/
theorem orderedEdgeEquivPermOfBase_def (e₀ : Fin r ↪ V) :
    orderedEdgeEquivPermOfBase e₀ =
      { toFun := fun e ↦ (existsUnique_perm_orderedEdgeAction e.2).choose
        invFun := fun σ ↦ ⟨orderedEdgeAction σ e₀, orderedEdgeRange_orderedEdgeAction σ e₀⟩
        left_inv := fun e ↦ Subtype.ext ((existsUnique_perm_orderedEdgeAction e.2).choose_spec.1)
        right_inv := fun σ ↦
          ((existsUnique_perm_orderedEdgeAction
            (orderedEdgeRange_orderedEdgeAction σ e₀)).choose_spec.2 σ rfl).symm } := by
  rfl

/-- Evaluation of the inverse of `Hypergraph.orderedEdgeEquivPermOfBase`. -/
@[simp]
theorem orderedEdgeEquivPermOfBase_symm_apply (e₀ : Fin r ↪ V) (σ : Equiv.Perm (Fin r)) :
    ((orderedEdgeEquivPermOfBase e₀).symm σ).1 = orderedEdgeAction σ e₀ := by rfl

/-- Characterization of `Hypergraph.orderedEdgeEquivPermOfBase` in terms of `orderedEdgeAction`. -/
@[simp]
theorem orderedEdgeAction_orderedEdgeEquivPermOfBase (e₀ : Fin r ↪ V)
    (e : {e : Fin r ↪ V // orderedEdgeRange e = orderedEdgeRange e₀}) :
    orderedEdgeAction (orderedEdgeEquivPermOfBase e₀ e) e₀ = e.1 :=
  (existsUnique_perm_orderedEdgeAction e.2).choose_spec.1

/-- Equivalence characterization for `Hypergraph.orderedEdgeEquivPermOfBase`. -/
theorem orderedEdgeEquivPermOfBase_apply_eq_iff (e₀ : Fin r ↪ V)
    (e : {e : Fin r ↪ V // orderedEdgeRange e = orderedEdgeRange e₀})
    (σ : Equiv.Perm (Fin r)) :
    orderedEdgeEquivPermOfBase e₀ e = σ ↔ orderedEdgeAction σ e₀ = e.1 := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, orderedEdgeEquivPermOfBase_symm_apply, eq_comm]

/-- Applying `Hypergraph.orderedEdgeEquivPermOfBase` to `orderedEdgeAction σ e₀` recovers `σ`. -/
@[simp]
theorem orderedEdgeEquivPermOfBase_orderedEdgeAction (e₀ : Fin r ↪ V) (σ : Equiv.Perm (Fin r))
    (h : orderedEdgeRange (orderedEdgeAction σ e₀) = orderedEdgeRange e₀) :
    orderedEdgeEquivPermOfBase e₀ ⟨orderedEdgeAction σ e₀, h⟩ = σ :=
  (orderedEdgeEquivPermOfBase_apply_eq_iff e₀ _ σ).mpr rfl

/-- Right `Equiv.Perm (Fin r)`-equivariance of `Hypergraph.orderedEdgeEquivPermOfBase`. -/
theorem orderedEdgeEquivPermOfBase_action_right (e₀ : Fin r ↪ V)
    (e : {e : Fin r ↪ V // orderedEdgeRange e = orderedEdgeRange e₀}) (σ : Equiv.Perm (Fin r))
    (h : orderedEdgeRange (orderedEdgeAction σ e.1) = orderedEdgeRange e₀) :
    orderedEdgeEquivPermOfBase e₀ ⟨orderedEdgeAction σ e.1, h⟩ =
      orderedEdgeEquivPermOfBase e₀ e * σ := by
  refine (orderedEdgeEquivPermOfBase_apply_eq_iff e₀ _ _).mpr ?_
  rw [← orderedEdgeAction_mul, orderedEdgeAction_orderedEdgeEquivPermOfBase]

/-- Canonical bijection between `{e : Fin r ↪ V // orderedEdgeRange e = S}` and
`Equiv.Perm (Fin r)` for any hyperedge `S ∈ E(completeUniform V r)`. -/
noncomputable def orderedEdgeEquivPerm {S : Set V} (hS : S ∈ E(completeUniform V r)) :
    {e : Fin r ↪ V // orderedEdgeRange e = S} ≃ Equiv.Perm (Fin r) :=
  let e₀ := (exists_orderedEdge_range_eq hS).choose
  let he₀ : orderedEdgeRange e₀ = S := (exists_orderedEdge_range_eq hS).choose_spec
  (Equiv.subtypeEquivRight fun _ ↦ by rw [he₀]).trans (orderedEdgeEquivPermOfBase e₀)

/-- Definitional unfolding of `Hypergraph.orderedEdgeEquivPerm`. -/
theorem orderedEdgeEquivPerm_def {S : Set V} (hS : S ∈ E(completeUniform V r)) :
    orderedEdgeEquivPerm hS =
      (Equiv.subtypeEquivRight fun _ ↦
        by rw [(exists_orderedEdge_range_eq hS).choose_spec]).trans
        (orderedEdgeEquivPermOfBase (exists_orderedEdge_range_eq hS).choose) := by
  rfl

/-- Right-multiplication compatibility for `(Hypergraph.orderedEdgeEquivPerm hS).symm`. -/
theorem orderedEdgeEquivPerm_symm_apply_mul {S : Set V} (hS : S ∈ E(completeUniform V r))
    (τ σ : Equiv.Perm (Fin r)) :
    ((orderedEdgeEquivPerm hS).symm (τ * σ)).1 =
      orderedEdgeAction σ ((orderedEdgeEquivPerm hS).symm τ).1 := by
  rw [orderedEdgeEquivPerm_def]
  change ((orderedEdgeEquivPermOfBase (exists_orderedEdge_range_eq hS).choose).symm (τ * σ)).1 =
    orderedEdgeAction σ
      ((orderedEdgeEquivPermOfBase (exists_orderedEdge_range_eq hS).choose).symm τ).1
  simp only [orderedEdgeEquivPermOfBase_symm_apply, orderedEdgeAction_mul]

/-- Right `Equiv.Perm (Fin r)`-equivariance of `Hypergraph.orderedEdgeEquivPerm`. -/
theorem orderedEdgeEquivPerm_orderedEdgeAction {S : Set V} (hS : S ∈ E(completeUniform V r))
    (e : {e : Fin r ↪ V // orderedEdgeRange e = S}) (σ : Equiv.Perm (Fin r))
    (h : orderedEdgeRange (orderedEdgeAction σ e.1) = S) :
    orderedEdgeEquivPerm hS ⟨orderedEdgeAction σ e.1, h⟩ = orderedEdgeEquivPerm hS e * σ := by
  apply (orderedEdgeEquivPerm hS).symm.injective
  ext1
  rw [Equiv.symm_apply_apply, orderedEdgeEquivPerm_symm_apply_mul, Equiv.symm_apply_apply]

/-- Every hyperedge `S ∈ E(completeUniform V r)` has `r!` ordered realizations in `Fin r ↪ V`. -/
theorem natCard_orderedEdgeFiber {S : Set V} (hS : S ∈ E(completeUniform V r)) :
    Nat.card {e : Fin r ↪ V // orderedEdgeRange e = S} = Nat.factorial r := by
  rw [Nat.card_congr (orderedEdgeEquivPerm hS), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

end OrderedEdges

/-! ### 2. Ordered 1-Factors and Ordered 1-Factorizations -/

section OrderedFactors

variable {V : Type*} {r M : ℕ}

/-- An *ordered `1`-factor* on `V` of uniformity `r` is a finite set `F : Finset (Fin r ↪ V)`
whose members have pairwise disjoint vertex ranges covering `Set.univ`. -/
def IsOrderedOneFactor (F : Finset (Fin r ↪ V)) : Prop :=
  (F : Set (Fin r ↪ V)).Pairwise (fun e₁ e₂ ↦
    Disjoint (orderedEdgeRange e₁) (orderedEdgeRange e₂)) ∧
  (⋃ e ∈ F, orderedEdgeRange e) = Set.univ

/-- Definitional unfolding of `Hypergraph.IsOrderedOneFactor`. -/
theorem isOrderedOneFactor_def (F : Finset (Fin r ↪ V)) :
    IsOrderedOneFactor F =
      ((F : Set (Fin r ↪ V)).Pairwise (fun e₁ e₂ ↦
        Disjoint (orderedEdgeRange e₁) (orderedEdgeRange e₂)) ∧
      (⋃ e ∈ F, orderedEdgeRange e) = Set.univ) := by rfl

/-- Logical characterization of `Hypergraph.IsOrderedOneFactor`. -/
theorem isOrderedOneFactor_iff {F : Finset (Fin r ↪ V)} :
    IsOrderedOneFactor F ↔
      (F : Set (Fin r ↪ V)).Pairwise (fun e₁ e₂ ↦
        Disjoint (orderedEdgeRange e₁) (orderedEdgeRange e₂)) ∧
      (⋃ e ∈ F, orderedEdgeRange e) = Set.univ := by rfl

/-- Members of an ordered `1`-factor have pairwise disjoint underlying vertex sets. -/
theorem IsOrderedOneFactor.pairwise_disjoint {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) :
    (F : Set (Fin r ↪ V)).Pairwise (fun e₁ e₂ ↦
      Disjoint (orderedEdgeRange e₁) (orderedEdgeRange e₂)) :=
  (isOrderedOneFactor_iff.mp hF).1

/-- The underlying vertex sets of an ordered `1`-factor cover `Set.univ`. -/
theorem IsOrderedOneFactor.iUnion_range_eq_univ {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) :
    (⋃ e ∈ F, orderedEdgeRange e) = Set.univ :=
  (isOrderedOneFactor_iff.mp hF).2

/-- Every vertex belongs to the underlying vertex set of a unique ordered edge in an ordered
`1`-factor. -/
theorem IsOrderedOneFactor.existsUnique_mem_range {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) (v : V) :
    ∃! e : Fin r ↪ V, e ∈ F ∧ v ∈ orderedEdgeRange e := by
  have hv : v ∈ ⋃ e ∈ F, orderedEdgeRange e := hF.iUnion_range_eq_univ.symm ▸ Set.mem_univ v
  simp only [Set.mem_iUnion, exists_prop] at hv
  obtain ⟨e, heF, hve⟩ := hv
  refine ⟨e, ⟨heF, hve⟩, fun e' ⟨he'F, hve'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hF.pairwise_disjoint he'F heF hne) hve' hve

/-- An ordered `1`-factor `F` on finite `V` satisfies `F.card * r = Fintype.card V`. -/
theorem IsOrderedOneFactor.card_mul_eq_card [Fintype V] {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) : F.card * r = Fintype.card V := by
  classical
  let toFinset : (Fin r ↪ V) → Finset V := fun e ↦ Finset.univ.image e
  have hmem : ∀ e (v : V), v ∈ toFinset e ↔ v ∈ orderedEdgeRange e := fun e v ↦ by
    simp [toFinset, mem_orderedEdgeRange_iff]
  have huniv : F.biUnion toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨e, ⟨heF, hve⟩, _⟩ := hF.existsUnique_mem_range v
    exact ⟨e, heF, (hmem e v).mpr hve⟩
  have hdisj : (F : Set (Fin r ↪ V)).PairwiseDisjoint toFinset := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp (hF.pairwise_disjoint he₁ he₂ hne)
        ((hmem e₁ v).mp hv₁) ((hmem e₂ v).mp hv₂)
  have hcard_e : ∀ e ∈ F, (toFinset e).card = r := fun e _ ↦ by
    simp [toFinset, Finset.card_image_of_injective _ e.injective]
  have hsum := congrArg Finset.card huniv
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Finset.sum_congr rfl hcard_e,
    Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- Existence of an ordered `1`-factor of uniformity `r` implies `r ∣ Fintype.card V`. -/
theorem IsOrderedOneFactor.dvd_card [Fintype V] {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) : r ∣ Fintype.card V :=
  ⟨F.card, by rw [← hF.card_mul_eq_card, mul_comm]⟩

/-- Every ordered `1`-factor of positive uniformity `1 ≤ r` has cardinality
`Fintype.card V / r`. -/
theorem IsOrderedOneFactor.card_eq_div [Fintype V] {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) (hr : 1 ≤ r) : F.card = Fintype.card V / r :=
  Nat.eq_div_of_mul_eq_left (Nat.pos_iff_ne_zero.mp hr) hF.card_mul_eq_card

/-- Reindexing all ordered edges of an ordered `1`-factor by a permutation `σ : Equiv.Perm (Fin r)`
preserves the ordered `1`-factor property. -/
theorem IsOrderedOneFactor.map_orderedEdgeAction [DecidableEq V] {F : Finset (Fin r ↪ V)}
    (hF : IsOrderedOneFactor F) (σ : Equiv.Perm (Fin r)) :
    IsOrderedOneFactor (F.image (orderedEdgeAction σ)) := by
  classical
  refine isOrderedOneFactor_iff.mpr ⟨fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at he₁ he₂
    obtain ⟨f₁, hf₁, rfl⟩ := he₁
    obtain ⟨f₂, hf₂, rfl⟩ := he₂
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (h ▸ rfl)
    simpa only [orderedEdgeRange_orderedEdgeAction] using hF.pairwise_disjoint hf₁ hf₂ hfne
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨f, ⟨hfF, hvf⟩, _⟩ := hF.existsUnique_mem_range v
    exact ⟨orderedEdgeAction σ f, ⟨f, hfF, rfl⟩, by simpa using hvf⟩

/-- An *ordered `1`-factorization* of `Fin r ↪ V` indexed by `Fin M` is a family `P` of pairwise
disjoint ordered `1`-factors partitioning the entire set `Fin r ↪ V`. -/
def IsOrderedOneFactorization (P : Fin M → Finset (Fin r ↪ V)) : Prop :=
  (∀ j : Fin M, IsOrderedOneFactor (P j)) ∧
  Pairwise (Disjoint on P) ∧
  (∀ e : Fin r ↪ V, ∃ j : Fin M, e ∈ P j)

/-- Definitional unfolding of `Hypergraph.IsOrderedOneFactorization`. -/
theorem isOrderedOneFactorization_def (P : Fin M → Finset (Fin r ↪ V)) :
    IsOrderedOneFactorization P =
      ((∀ j : Fin M, IsOrderedOneFactor (P j)) ∧
      Pairwise (Disjoint on P) ∧
      (∀ e : Fin r ↪ V, ∃ j : Fin M, e ∈ P j)) := by rfl

/-- Logical characterization of `Hypergraph.IsOrderedOneFactorization`. -/
theorem isOrderedOneFactorization_iff {P : Fin M → Finset (Fin r ↪ V)} :
    IsOrderedOneFactorization P ↔
      (∀ j : Fin M, IsOrderedOneFactor (P j)) ∧
      Pairwise (Disjoint on P) ∧
      (∀ e : Fin r ↪ V, ∃ j : Fin M, e ∈ P j) := by rfl

/-- Every part `P j` of an ordered `1`-factorization is an ordered `1`-factor. -/
theorem IsOrderedOneFactorization.isOrderedOneFactor {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) (j : Fin M) : IsOrderedOneFactor (P j) :=
  (isOrderedOneFactorization_iff.mp hP).1 j

/-- Distinct parts of an ordered `1`-factorization are disjoint. -/
theorem IsOrderedOneFactorization.pairwise_disjoint {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) : Pairwise (Disjoint on P) :=
  (isOrderedOneFactorization_iff.mp hP).2.1

/-- Every ordered `r`-edge belongs to some factor of an ordered `1`-factorization. -/
theorem IsOrderedOneFactorization.exists_mem {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) (e : Fin r ↪ V) : ∃ j : Fin M, e ∈ P j :=
  (isOrderedOneFactorization_iff.mp hP).2.2 e

/-- Every ordered `r`-edge belongs to a unique factor of an ordered `1`-factorization. -/
theorem IsOrderedOneFactorization.existsUnique_mem {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) (e : Fin r ↪ V) : ∃! j : Fin M, e ∈ P j := by
  obtain ⟨j, hj⟩ := hP.exists_mem e
  exact ⟨j, hj, fun j' hj' ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hP.pairwise_disjoint hne) hj' hj⟩

/-- Union characterization of `Hypergraph.IsOrderedOneFactorization`. -/
theorem isOrderedOneFactorization_iff_iUnion {P : Fin M → Finset (Fin r ↪ V)} :
    IsOrderedOneFactorization P ↔
      (∀ j : Fin M, IsOrderedOneFactor (P j)) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ j : Fin M, (P j : Set (Fin r ↪ V))) = Set.univ := by
  simp [isOrderedOneFactorization_iff, Set.eq_univ_iff_forall]

/-- The union of all factors in an ordered `1`-factorization equals `Set.univ`. -/
theorem IsOrderedOneFactorization.iUnion_eq_univ {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) :
    (⋃ j : Fin M, (P j : Set (Fin r ↪ V))) = Set.univ :=
  (isOrderedOneFactorization_iff_iUnion.mp hP).2.2

/-- Reindexing an ordered `1`-factorization along an equivalence `Fin M' ≃ Fin M` yields an
ordered `1`-factorization. -/
theorem IsOrderedOneFactorization.comp_equiv {M' : ℕ} {P : Fin M → Finset (Fin r ↪ V)}
    (hP : IsOrderedOneFactorization P) (e : Fin M' ≃ Fin M) :
    IsOrderedOneFactorization (P ∘ e) :=
  isOrderedOneFactorization_iff.mpr
    ⟨fun j ↦ hP.isOrderedOneFactor (e j),
     fun j₁ j₂ hne ↦ hP.pairwise_disjoint (e.injective.ne hne),
     fun x ↦ let ⟨j, hj⟩ := hP.exists_mem x; ⟨e.symm j, by simpa using hj⟩⟩

/-- The sum of factor sizes in any ordered `1`-factorization equals
`(Fintype.card V).descFactorial r`. -/
theorem IsOrderedOneFactorization.sum_card_eq_descFactorial [Fintype V]
    {P : Fin M → Finset (Fin r ↪ V)} (hP : IsOrderedOneFactorization P) :
    ∑ j : Fin M, (P j).card = (Fintype.card V).descFactorial r := by
  classical
  have huniv : Finset.univ.biUnion P = (Finset.univ : Finset (Fin r ↪ V)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hP.exists_mem e
  have hsum := congrArg Finset.card huniv
  rw [Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hP.pairwise_disjoint hne, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin] at hsum
  exact hsum

/-- Any ordered `1`-factorization of positive uniformity `1 ≤ r` satisfies
`M * (Fintype.card V / r) = (Fintype.card V).descFactorial r`. -/
theorem IsOrderedOneFactorization.card_mul_eq_descFactorial [Fintype V]
    {P : Fin M → Finset (Fin r ↪ V)} (hP : IsOrderedOneFactorization P) (hr : 1 ≤ r) :
    M * (Fintype.card V / r) = (Fintype.card V).descFactorial r := by
  have hsum := hP.sum_card_eq_descFactorial
  rw [Finset.sum_congr rfl fun j _ ↦ (hP.isOrderedOneFactor j).card_eq_div hr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

/-- On a nonempty finite vertex type `V`, any ordered `1`-factorization of uniformity `1 ≤ r` has
exactly `r * (Fintype.card V - 1).descFactorial (r - 1)` factors. -/
theorem IsOrderedOneFactorization.card_eq_mul_descFactorial_sub_one [Fintype V]
    {P : Fin M → Finset (Fin r ↪ V)} (hP : IsOrderedOneFactorization P)
    (hr : 1 ≤ r) (hV : 0 < Fintype.card V) :
    M = r * (Fintype.card V - 1).descFactorial (r - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hemp : IsEmpty (Fin r ↪ V) := ⟨fun e ↦ Fin.elim0 (hP.exists_mem e).choose⟩
    have hzero : (Fintype.card V).descFactorial r = 0 := by
      rw [← Fintype.card_fin r, ← Fintype.card_embedding_eq, Fintype.card_eq_zero]
    have hlt : Fintype.card V < r := Nat.descFactorial_eq_zero_iff_lt.mp hzero
    have hsub : (Fintype.card V - 1).descFactorial (r - 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hsub, mul_zero]
  · have hdvd : r ∣ Fintype.card V := (hP.isOrderedOneFactor ⟨0, hM⟩).dvd_card
    have hdiv_pos : 0 < Fintype.card V / r := Nat.div_pos (Nat.le_of_dvd hV hdvd) hr
    have hmul := hP.card_mul_eq_descFactorial hr
    have hdesc : (Fintype.card V).descFactorial r =
        Fintype.card V * (Fintype.card V - 1).descFactorial (r - 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
      have hV1 : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hV
      have hchoose := Nat.add_one_mul_choose_eq (Fintype.card V - 1) (r - 1)
      rw [hV1, hr1] at hchoose
      calc
        Nat.factorial r * (Fintype.card V).choose r
            = Nat.factorial (r - 1 + 1) * (Fintype.card V).choose r := by rw [hr1]
        _ = Nat.factorial (r - 1) * ((Fintype.card V).choose r * r) := by
          rw [Nat.factorial_succ, hr1]; ring
        _ = Nat.factorial (r - 1) * (Fintype.card V * (Fintype.card V - 1).choose (r - 1)) := by
          rw [← hchoose]
        _ = Fintype.card V * (Nat.factorial (r - 1) * (Fintype.card V - 1).choose (r - 1)) := by
          ring
    have hdiv_eq : Fintype.card V = (Fintype.card V / r) * r := (Nat.div_mul_cancel hdvd).symm
    exact Nat.mul_right_cancel hdiv_pos (by
      calc
        M * (Fintype.card V / r) = (Fintype.card V).descFactorial r := hmul
        _ = Fintype.card V * (Fintype.card V - 1).descFactorial (r - 1) := hdesc
        _ = r * (Fintype.card V - 1).descFactorial (r - 1) * (Fintype.card V / r) := by
          nth_rw 1 [hdiv_eq]; ring)

end OrderedFactors

/-! ### 3. Ordered Baranyai 1-Factorization Theorem -/

section OrderedBaranyaiTheorem

/-- Lifting an unordered `1`-factorization `(M, P)` of `completeUniform V r` to an ordered
`1`-factorization of `Fin r ↪ V` with `M * r!` factors by acting with `Equiv.Perm (Fin r)` on a
fixed representative ordering of each `r`-subset. -/
theorem exists_ordered_oneFactorization_of_unordered {V : Type*} {r M : ℕ}
    (P : Fin M → Finset (Set V))
    (hsub : ∀ j, (P j : Set (Set V)) ⊆ E(completeUniform V r))
    (hdisj : ∀ j, (P j : Set (Set V)).PairwiseDisjoint id)
    (hcov : ∀ j, ⋃₀ (P j : Set (Set V)) = Set.univ)
    (hpair : Pairwise (Disjoint on P))
    (hunion : (⋃ j : Fin M, (P j : Set (Set V))) = E(completeUniform V r)) :
    ∃ P' : Fin (M * Nat.factorial r) → Finset (Fin r ↪ V), IsOrderedOneFactorization P' := by
  classical
  let rep : ∀ S : Set V, S ∈ E(completeUniform V r) → Fin r ↪ V := fun S hS ↦
    (exists_orderedEdge_range_eq hS).choose
  have hrep : ∀ S (hS : S ∈ E(completeUniform V r)), orderedEdgeRange (rep S hS) = S := fun S hS ↦
    (exists_orderedEdge_range_eq hS).choose_spec
  let Q : Fin M × Equiv.Perm (Fin r) → Finset (Fin r ↪ V) := fun p ↦
    (P p.1).attach.image fun S ↦ orderedEdgeAction p.2 (rep S.1 (hsub p.1 S.2))
  have hQ_range : ∀ {p : Fin M × Equiv.Perm (Fin r)} {e : Fin r ↪ V}, e ∈ Q p →
      ∃ (S : Set V) (hSP : S ∈ P p.1),
        orderedEdgeRange e = S ∧ e = orderedEdgeAction p.2 (rep S (hsub p.1 hSP)) := by
    intro p e he
    obtain ⟨⟨S, hSP⟩, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨S, hSP, by rw [orderedEdgeRange_orderedEdgeAction, hrep S (hsub p.1 hSP)], rfl⟩
  have hQ : ∀ p, IsOrderedOneFactor (Q p) := fun p ↦ by
    refine isOrderedOneFactor_iff.mpr ⟨fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
    · obtain ⟨⟨S₁, hS₁⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨⟨S₂, hS₂⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have hSne : S₁ ≠ S₂ := by
        intro hEq
        subst hEq
        exact hne rfl
      rw [orderedEdgeRange_orderedEdgeAction, orderedEdgeRange_orderedEdgeAction,
        hrep S₁ (hsub p.1 hS₁), hrep S₂ (hsub p.1 hS₂)]
      exact hdisj p.1 hS₁ hS₂ hSne
    · ext v
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      have hv : v ∈ ⋃₀ (P p.1 : Set (Set V)) := (hcov p.1).symm ▸ Set.mem_univ v
      obtain ⟨S, hSP, hvS⟩ := Set.mem_sUnion.mp hv
      refine ⟨orderedEdgeAction p.2 (rep S (hsub p.1 hSP)),
        Finset.mem_image.mpr ⟨⟨S, hSP⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rwa [orderedEdgeRange_orderedEdgeAction, hrep S (hsub p.1 hSP)]
  have hQ_disj : Pairwise (Disjoint on Q) := fun p₁ p₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨S₁, hS₁, hR₁, hEq₁⟩ := hQ_range he₁
    obtain ⟨S₂, hS₂, hR₂, hEq₂⟩ := hQ_range he₂
    have hSe : S₁ = S₂ := hR₁.symm.trans hR₂
    subst hSe
    have hj : p₁.1 = p₂.1 := by
      by_contra hjne
      exact Finset.disjoint_left.mp (hpair hjne) hS₁ hS₂
    have hσ : p₁.2 = p₂.2 :=
      orderedEdgeAction_injective_perm (rep S₁ (hsub p₁.1 hS₁)) (hEq₁.symm.trans hEq₂)
    exact hne (Prod.ext hj hσ)
  have hQ_cov : ∀ e : Fin r ↪ V, ∃ p, e ∈ Q p := fun e ↦ by
    have heE : orderedEdgeRange e ∈ ⋃ j : Fin M, (P j : Set (Set V)) :=
      hunion.symm ▸ orderedEdgeRange_mem_completeUniform e
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp heE
    have hj' : orderedEdgeRange e ∈ P j := Finset.mem_coe.mp hj
    have heq : orderedEdgeRange e = orderedEdgeRange (rep (orderedEdgeRange e) (hsub j hj')) :=
      (hrep (orderedEdgeRange e) (hsub j hj')).symm
    obtain ⟨σ, hσ, _⟩ := existsUnique_perm_orderedEdgeAction heq
    exact ⟨(j, σ), Finset.mem_image.mpr
      ⟨⟨orderedEdgeRange e, hj'⟩, Finset.mem_attach _ _, hσ⟩⟩
  have hcard : Fintype.card (Fin M × Equiv.Perm (Fin r)) = M * Nat.factorial r := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  let φ : Fin (M * Nat.factorial r) ≃ Fin M × Equiv.Perm (Fin r) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Q ∘ φ, isOrderedOneFactorization_iff.mpr
    ⟨fun k ↦ hQ (φ k), fun k₁ k₂ hne ↦ hQ_disj (φ.injective.ne hne),
     fun e ↦ let ⟨p, hp⟩ := hQ_cov e; ⟨φ.symm p, by simpa using hp⟩⟩⟩

/-- **Ordered Baranyai 1-factorization theorem.** Whenever `1 ≤ r` and `r ∣ Fintype.card V`, the
set of all ordered `r`-edges `Fin r ↪ V` partitions into `M` ordered `1`-factors, each of size
`Fintype.card V / r`, with `M * (Fintype.card V / r) = (Fintype.card V).descFactorial r`; when
`0 < Fintype.card V`, `M = r * (Fintype.card V - 1).descFactorial (r - 1)`. -/
theorem exists_ordered_oneFactorization {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hdvd : r ∣ Fintype.card V) :
    ∃ (M : ℕ) (P : Fin M → Finset (Fin r ↪ V)),
      IsOrderedOneFactorization P ∧
      M * (Fintype.card V / r) = (Fintype.card V).descFactorial r ∧
      (0 < Fintype.card V → M = r * (Fintype.card V - 1).descFactorial (r - 1)) := by
  obtain ⟨M₀, P₀, _, hsub, _, hdisj, hcov, hpair, hunion⟩ :=
    exists_oneFactorization_completeUniform hr hdvd
  obtain ⟨P, hP⟩ := exists_ordered_oneFactorization_of_unordered P₀ hsub hdisj hcov hpair hunion
  exact ⟨M₀ * Nat.factorial r, P, hP, hP.card_mul_eq_descFactorial hr,
    fun hV ↦ hP.card_eq_mul_descFactorial_sub_one hr hV⟩

end OrderedBaranyaiTheorem

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete witness of ordered Baranyai factorization on `Fin 4` with `r = 2`: all `12` ordered
pairs of distinct vertices in `Fin 4` partition into `6` ordered `1`-factors, each consisting of
`2` disjoint ordered pairs. -/
theorem exists_ordered_oneFactorization_fin_four :
    ∃ P : Fin 6 → Finset (Fin 2 ↪ Fin 4),
      IsOrderedOneFactorization P ∧
      (∀ j : Fin 6, (P j).card = 2) ∧
      Fintype.card (Fin 2 ↪ Fin 4) = 12 := by
  obtain ⟨M, P, hP, _, hM⟩ :=
    exists_ordered_oneFactorization (V := Fin 4) (r := 2) (by decide) (by decide)
  have h6 : 2 * (Fintype.card (Fin 4) - 1).descFactorial (2 - 1) = 6 := by decide
  have hM6 : M = 6 := (hM (by decide)).trans h6
  subst hM6
  refine ⟨P, hP, fun j ↦ ?_, ?_⟩
  · simpa using (hP.isOrderedOneFactor j).card_eq_div (by decide)
  · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    decide

/-- Sharpness witness for the divisibility condition `r ∣ Fintype.card V`: there is no ordered
`1`-factor of uniformity `r = 2` on `Fin 3`. -/
theorem not_exists_ordered_oneFactor_fin_three :
    ¬ ∃ F : Finset (Fin 2 ↪ Fin 3), IsOrderedOneFactor F := by
  rintro ⟨F, hF⟩
  have hdvd : 2 ∣ Fintype.card (Fin 3) := hF.dvd_card
  rw [Fintype.card_fin] at hdvd
  omega

end ConcreteWitnesses

end Hypergraph
