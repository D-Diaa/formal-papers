/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import PaperLib.Combinatorics.HypergraphMatching.FractionalDuality

/-!
# Induced-Deletion Degree Retention and Link-Switch Absorber Counting

This module develops two general-purpose combinatorial tools for finite `k`-uniform hypergraphs:
1. Codegree and minimum `d`-degree binomial upper bounds (`codegree_le_choose_of_card_eq`,
   `minDDegree_le_choose`) together with induced-deletion `d`-degree retention
   (`minDDegree_restrict_compl_ge`).
2. Link-switch `k × k` absorber grids (`absVerts`, `IsAbsGrid`, `AbsorbsSet`, `unabsMatch`,
   `unabsMatch_props`, `exists_absMatch`, `mem_absVerts_iff`) and the polynomial
   `(3 ^ k / 2) * γ ^ k * n ^ (k ^ 2)` absorber-grid counting lower bound
   (`card_absorbers_for_set_ge`).

## Main definitions

* `PaperLib.UniformHypergraph.absVerts`: vertex support of a `k × k` absorber grid.
* `PaperLib.UniformHypergraph.IsAbsGrid`: valid `k × k` link-switch absorber grid in `H`.
* `PaperLib.UniformHypergraph.AbsorbsSet`: predicate that grid `a` absorbs a `k`-set `S`.
* `PaperLib.UniformHypergraph.unabsMatch`: unabsorbed `k`-edge row matching of an absorber grid.

## Main results

* `PaperLib.UniformHypergraph.codegree_le_choose_of_card_eq`,
  `PaperLib.UniformHypergraph.minDDegree_le_choose`
* `PaperLib.UniformHypergraph.minDDegree_restrict_compl_ge`
* `PaperLib.UniformHypergraph.unabsMatch_props`, `PaperLib.UniformHypergraph.exists_absMatch`
* `PaperLib.UniformHypergraph.card_absorbers_for_set_ge`

## References

* H. Hàn, Y. Person, and M. Schacht, *On Perfect Matchings in Uniform Hypergraphs with Large
  Minimum Vertex Degree*, SIAM J. Discrete Math. 23(2), 732–748 (2009),
  DOI: `10.1137/080729657`.
* V. Rödl, A. Ruciński, and E. Szemerédi, *Perfect matchings in large uniform hypergraphs with
  large minimum collective degree*, J. Combin. Theory Ser. A 116(3), 613–636 (2009),
  DOI: `10.1016/j.jcta.2008.10.002`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Part 1: Induced-Deletion `d`-Degree Retention and Upper Bounds -/

namespace PaperLib.UniformHypergraph

section DegreeBounds

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `d`-subset `T` (`d ≤ k`) has `H.codegree T ≤ (|V| - d).choose (k - d)`. -/
theorem codegree_le_choose_of_card_eq (H : UniformHypergraph k V) {d : ℕ}
    {T : Finset V} (hT : #T = d) :
    H.codegree T ≤ (Fintype.card V - d).choose (k - d) := by
  have hle : #(H.edges.filter (T ⊆ ·)) ≤ #(((univ : Finset V) \ T).powersetCard (k - d)) := by
    refine card_le_card_of_injOn (fun e ↦ e \ T) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · rcases mem_filter.mp he with ⟨heH, hTe⟩
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, by
        rw [card_sdiff_of_subset hTe, H.edge_card e heH, hT]⟩
    · dsimp only at hEq
      rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
        ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq]
  rw [codegree_def]
  exact hle.trans_eq
    (by rw [card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, hT])

/-- `H.minDDegree d ≤ (|V| - d).choose (k - d)` whenever `d ≤ k ≤ |V|`. -/
theorem minDDegree_le_choose (H : UniformHypergraph k V) {d : ℕ} (hdk : d ≤ k)
    (hkV : k ≤ Fintype.card V) :
    H.minDDegree d ≤ (Fintype.card V - d).choose (k - d) := by
  rcases H.exists_card_eq_and_codegree_eq_minDDegree (hdk.trans hkV) with ⟨T, hT, hEq⟩
  rw [← hEq]
  exact codegree_le_choose_of_card_eq H hT

/-- Deleting any vertex subset `U : Finset V` reduces every `d`-degree (`d < k`) by at most
`#U * (|V| - d - 1).choose (k - d - 1)` when `k ≤ |V| - #U`. -/
theorem minDDegree_restrict_compl_ge (H : UniformHypergraph k V) {d : ℕ} (hdk : d < k)
    (U : Finset V) (hkU : k ≤ Fintype.card V - #U) :
    H.minDDegree d - #U * (Fintype.card V - d - 1).choose (k - d - 1) ≤
      (H.restrict (Uᶜ : Finset V)).minDDegree d := by
  have hcU : Fintype.card ↥(Uᶜ : Finset V) = Fintype.card V - #U := by
    rw [Fintype.card_coe, card_compl]
  refine ((H.restrict (Uᶜ : Finset V)).le_minDDegree_iff (by omega)).mpr fun T hT ↦ ?_
  let T₀ : Finset V := T.map (Function.Embedding.subtype _)
  have hT₀_card : #T₀ = d := by rw [card_map]; exact hT
  have hT₀_disj : Disjoint T₀ U := by
    rw [disjoint_left]
    intro v hv
    rcases mem_map.mp hv with ⟨⟨x, hx⟩, _, rfl⟩
    exact mem_compl.mp hx
  have hmin : H.minDDegree d ≤ H.codegree T₀ := H.minDDegree_le_codegree hT₀_card
  -- Partition edges `e ∈ H.edges` containing `T₀` into those disjoint from `U` vs meeting `U`:
  have hpart : #(H.edges.filter (T₀ ⊆ ·)) ≤
      (H.restrict (Uᶜ : Finset V)).codegree T +
        #(H.edges.filter fun e ↦ T₀ ⊆ e ∧ (e ∩ U).Nonempty) := by
    have hsub : H.edges.filter (T₀ ⊆ ·) ⊆
        (H.edges.filter fun e ↦ T₀ ⊆ e ∧ Disjoint e U) ∪
          (H.edges.filter fun e ↦ T₀ ⊆ e ∧ (e ∩ U).Nonempty) := fun e he ↦ by
      have hTe := (mem_filter.mp he).2
      have heH := (mem_filter.mp he).1
      by_cases hd : Disjoint e U
      · exact mem_union_left _ (mem_filter.mpr ⟨heH, hTe, hd⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨heH, hTe, not_disjoint_iff_nonempty_inter.mp hd⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    rw [codegree_def]
    refine card_le_card_of_injOn (fun e ↦ e.subtype (· ∈ (Uᶜ : Finset V)))
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · rcases mem_filter.mp he with ⟨heH, hTe, hd⟩
      have he_sub : e ⊆ (Uᶜ : Finset V) := fun x hx ↦ mem_compl.mpr (disjoint_left.mp hd hx)
      rw [TauCeti.UniformHypergraph.restrict_def]
      refine mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_induce_edges_iff.mpr ⟨heH, he_sub⟩, rfl⟩, ?_⟩
      intro x hx
      exact mem_subtype.mpr (hTe (mem_map.mpr ⟨x, hx, rfl⟩))
    · rcases mem_filter.mp he₁ with ⟨_, _, hd₁⟩
      rcases mem_filter.mp he₂ with ⟨_, _, hd₂⟩
      dsimp only at hEq; ext x; constructor <;> intro hx
      · have hxU : x ∈ (Uᶜ : Finset V) := mem_compl.mpr (disjoint_left.mp hd₁ hx)
        have hm : (⟨x, hxU⟩ : ↥(Uᶜ : Finset V)) ∈ e₁.subtype (· ∈ (Uᶜ : Finset V)) :=
          mem_subtype.mpr hx
        rw [hEq] at hm; exact mem_subtype.mp hm
      · have hxU : x ∈ (Uᶜ : Finset V) := mem_compl.mpr (disjoint_left.mp hd₂ hx)
        have hm : (⟨x, hxU⟩ : ↥(Uᶜ : Finset V)) ∈ e₂.subtype (· ∈ (Uᶜ : Finset V)) :=
          mem_subtype.mpr hx
        rw [← hEq] at hm; exact mem_subtype.mp hm
  -- Bound `#(H.edges.filter (T₀ ⊆ e ∧ (e ∩ U).Nonempty)) ≤ #U * choose`:
  have hbad : #(H.edges.filter fun e ↦ T₀ ⊆ e ∧ (e ∩ U).Nonempty) ≤
      #U * (Fintype.card V - d - 1).choose (k - d - 1) := by
    have hbiU : H.edges.filter (fun e ↦ T₀ ⊆ e ∧ (e ∩ U).Nonempty) ⊆
        U.biUnion (fun u ↦ H.edges.filter fun e ↦ insert u T₀ ⊆ e) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hTe, x, hx⟩
      rcases mem_inter.mp hx with ⟨hxe, hxU⟩
      exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨heH, insert_subset_iff.mpr ⟨hxe, hTe⟩⟩⟩
    refine (card_le_card hbiU).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun u hu ↦ ?_).trans (by rw [sum_const, smul_eq_mul])
    have hu_not : u ∉ T₀ := disjoint_right.mp hT₀_disj hu
    have hcard_ins : #(insert u T₀) = d + 1 := by rw [card_insert_of_notMem hu_not, hT₀_card]
    have hle_c := codegree_le_choose_of_card_eq H hcard_ins
    have hsub1 : Fintype.card V - (d + 1) = Fintype.card V - d - 1 := by omega
    have hsub2 : k - (d + 1) = k - d - 1 := by omega
    rw [codegree_def] at hle_c
    rwa [hsub1, hsub2] at hle_c
  rw [← codegree_def] at hpart
  omega

end DegreeBounds

/-! ### Part 2: Link-Switch Absorber Grids and Absorber Counting -/

section StrongAbsorbing

/-- Vertex support `{a i j | i, j ∈ Fin k}` of a `k × k` absorber grid `a`. -/
def absVerts {k : ℕ} {V : Type*} [DecidableEq V] (a : Fin k → Fin k → V) : Finset V :=
  (univ : Finset (Fin k × Fin k)).image fun p ↦ a p.1 p.2

private def absRowEdge {k : ℕ} {V : Type*} [DecidableEq V] (a : Fin k → Fin k → V)
    (i : Fin k) : Finset V :=
  univ.image fun j : Fin k ↦ a i j

private def absTailSet {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (a : Fin k → Fin k → V) (i : Fin k) : Finset V :=
  (univ.erase (0 : Fin k)).image fun j : Fin k ↦ a i j

/-- A `k × k` grid `a` is a valid absorber in `H` if its `k ^ 2` entries are distinct and
column `0` and all `k` rows belong to `H.edges`. -/
def IsAbsGrid {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) : Prop :=
  Function.Injective (fun p : Fin k × Fin k ↦ a p.1 p.2) ∧
    (univ.image fun i : Fin k ↦ a i (0 : Fin k)) ∈ H.edges ∧
    ∀ i : Fin k, absRowEdge a i ∈ H.edges

/-- Grid `a` absorbs `k`-set `S` if `a` is a valid absorber disjoint from `S` whose `(k - 1)`-row
tails extend a bijection `Fin k ↪ S` into `k` edges of `H`. -/
def AbsorbsSet {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) (S : Finset V) : Prop :=
  IsAbsGrid H a ∧ Disjoint S (absVerts a) ∧ #S = k ∧
    ∃ x : Fin k → ↥S, Function.Injective x ∧
      ∀ i : Fin k, insert (x i).1 (absTailSet a i) ∈ H.edges

/-- Explicit unfolding of `IsAbsGrid`. -/
theorem isAbsGrid_def {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) :
    IsAbsGrid H a ↔
      Function.Injective (fun p : Fin k × Fin k ↦ a p.1 p.2) ∧
        (univ.image fun i : Fin k ↦ a i (0 : Fin k)) ∈ H.edges ∧
        ∀ i : Fin k, (univ.image fun j : Fin k ↦ a i j) ∈ H.edges := Iff.rfl

/-- Explicit unfolding of `AbsorbsSet`. -/
theorem absorbsSet_def {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) (S : Finset V) :
    AbsorbsSet H a S ↔
      IsAbsGrid H a ∧ Disjoint S (absVerts a) ∧ #S = k ∧
        ∃ x : Fin k → ↥S, Function.Injective x ∧
          ∀ i : Fin k,
            insert (x i).1 ((univ.erase (0 : Fin k)).image fun j ↦ a i j) ∈ H.edges :=
  Iff.rfl

/-- Decidability of `IsAbsGrid H a` over a finite grid `Fin k × Fin k`. -/
instance instDecidableIsAbsGrid {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) : Decidable (IsAbsGrid H a) :=
  let _ : Decidable (Function.Injective fun p : Fin k × Fin k ↦ a p.1 p.2) :=
    Fintype.decidableInjectiveFintype _
  decidable_of_iff' _ (isAbsGrid_def H a)

/-- Decidability of `AbsorbsSet H a S` for a finite vertex subset `S`. -/
instance instDecidableAbsorbsSet {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (a : Fin k → Fin k → V) (S : Finset V) :
    Decidable (AbsorbsSet H a S) :=
  let _ : DecidablePred (Function.Injective (α := Fin k) (β := ↥S)) :=
    Fintype.decidableInjectiveFintype
  decidable_of_iff' _ (absorbsSet_def H a S)

/-- Explicit unfolding of `absVerts`. -/
theorem absVerts_def {k : ℕ} {V : Type*} [DecidableEq V] (a : Fin k → Fin k → V) :
    absVerts a = (univ : Finset (Fin k × Fin k)).image fun p ↦ a p.1 p.2 := by
  rfl

/-- Every absorber for `S` is a valid absorber grid. -/
theorem AbsorbsSet.isAbsGrid {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {a : Fin k → Fin k → V} {S : Finset V}
    (h : AbsorbsSet H a S) : IsAbsGrid H a :=
  h.1

/-- Unabsorbed `k`-edge row matching covering `absVerts a`. -/
def unabsMatch {k : ℕ} {V : Type*} [DecidableEq V] (a : Fin k → Fin k → V) :
    Finset (Finset V) :=
  univ.image (absRowEdge a)

/-- `unabsMatch a` is a `k`-edge matching in `H` with vertex set `absVerts a`. -/
theorem unabsMatch_props {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {a : Fin k → Fin k → V} (ha : IsAbsGrid H a) :
    H.IsMatching (unabsMatch a) ∧ #(unabsMatch a) = k ∧
      matchingVerts (unabsMatch a) = absVerts a := by
  rcases ha with ⟨hinj, _, hrows⟩
  have hrow_inj : Function.Injective (absRowEdge a) := fun i₁ i₂ hEq ↦ by
    have hm : a i₁ (0 : Fin k) ∈ absRowEdge a i₂ := by
      rw [← hEq]; exact mem_image_of_mem _ (mem_univ _)
    rcases mem_image.mp hm with ⟨j, _, hj⟩
    exact (Prod.mk.inj (hinj hj)).1.symm
  refine ⟨(H.isMatching_def _).mpr
      ⟨fun e he ↦ by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hrows i, ?_⟩,
    by rw [unabsMatch, card_image_of_injective _ hrow_inj, card_fin], ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    rcases mem_image.mp (mem_coe.mp he₁) with ⟨i₁, _, rfl⟩
    rcases mem_image.mp (mem_coe.mp he₂) with ⟨i₂, _, rfl⟩
    change Disjoint (absRowEdge a i₁) (absRowEdge a i₂)
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
    exact hne (congrArg (absRowEdge a) (Prod.mk.inj (hinj hEq.symm)).1)
  · ext v
    rw [mem_matchingVerts_iff, absVerts_def]
    constructor
    · rintro ⟨e, he, hv⟩
      rcases mem_image.mp he with ⟨i, _, rfl⟩
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
    · intro hv
      rcases mem_image.mp hv with ⟨⟨i, j⟩, _, rfl⟩
      exact ⟨absRowEdge a i, mem_image_of_mem _ (mem_univ i), mem_image_of_mem _ (mem_univ j)⟩

/-- Absorbed `(k + 1)`-edge matching in `H` with vertex set `absVerts a ∪ S`. -/
theorem exists_absMatch {k : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {a : Fin k → Fin k → V} {S : Finset V}
    (habs : AbsorbsSet H a S) :
    ∃ M_a : Finset (Finset V),
      H.IsMatching M_a ∧ matchingVerts M_a = absVerts a ∪ S := by
  rcases habs with ⟨⟨hinj, hbase, _⟩, hdisj, hSk, x₀, hx₀_inj, hsw⟩
  let x : Fin k ↪ V := ⟨fun i ↦ (x₀ i).1, fun i₁ i₂ h ↦ hx₀_inj (Subtype.ext h)⟩
  have hxS : univ.image x = S := by
    have hbij : Function.Bijective x₀ :=
      (Fintype.bijective_iff_injective_and_card x₀).mpr
        ⟨hx₀_inj, by rw [Fintype.card_fin, Fintype.card_coe, hSk]⟩
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (x₀ i).2,
      fun hv ↦ let ⟨i, hi⟩ := hbij.2 ⟨v, hv⟩; ⟨i, congrArg Subtype.val hi⟩⟩
  let f : Fin k → Finset V := fun i ↦ insert (x i) (absTailSet a i)
  let b : Finset V := univ.image fun i : Fin k ↦ a i (0 : Fin k)
  refine ⟨insert b (univ.image f), (H.isMatching_def _).mpr
      ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
  · rcases mem_insert.mp he with rfl | hf
    · exact hbase
    · rcases mem_image.mp hf with ⟨i, _, rfl⟩; exact hsw i
  · have hb_disj : ∀ i : Fin k, Disjoint b (f i) := fun i ↦ by
      rw [disjoint_left]
      intro v hvb hvf
      rcases mem_image.mp hvb with ⟨i₀, _, rfl⟩
      rcases mem_insert.mp hvf with hvx | hvt
      · exact disjoint_left.mp hdisj (hxS ▸ mem_image_of_mem _ (mem_univ i))
          (hvx ▸ mem_image.mpr ⟨(i₀, (0 : Fin k)), mem_univ _, rfl⟩)
      · rcases mem_image.mp hvt with ⟨j, hj0, hEq⟩
        have hpair : (i, j) = (i₀, (0 : Fin k)) := hinj hEq
        exact (mem_erase.mp hj0).1 (Prod.mk.inj hpair).2
    have hf_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂) := fun i₁ i₂ hij ↦ by
      rw [disjoint_left]
      intro v hv₁ hv₂
      rcases mem_insert.mp hv₁ with rfl | ht₁
      · rcases mem_insert.mp hv₂ with hxx | ht₂
        · exact hij (x.injective hxx)
        · rcases mem_image.mp ht₂ with ⟨j₂, _, hEq⟩
          exact disjoint_left.mp hdisj (hxS ▸ mem_image_of_mem _ (mem_univ i₁))
            (hEq ▸ mem_image.mpr ⟨(i₂, j₂), mem_univ _, rfl⟩)
      · rcases mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
        rcases mem_insert.mp hv₂ with hxx | ht₂
        · exact disjoint_left.mp hdisj (hxS ▸ mem_image_of_mem _ (mem_univ i₂))
            (hxx ▸ mem_image.mpr ⟨(i₁, j₁), mem_univ _, rfl⟩)
        · rcases mem_image.mp ht₂ with ⟨j₂, _, hEq⟩
          exact hij (Prod.mk.inj (hinj hEq.symm)).1
    change Disjoint e₁ e₂
    rcases mem_insert.mp (mem_coe.mp he₁) with rfl | hf₁ <;>
      rcases mem_insert.mp (mem_coe.mp he₂) with rfl | hf₂
    · exact absurd rfl hne
    · rcases mem_image.mp hf₂ with ⟨i₂, _, rfl⟩; exact hb_disj i₂
    · rcases mem_image.mp hf₁ with ⟨i₁, _, rfl⟩; exact (hb_disj i₁).symm
    · rcases mem_image.mp hf₁ with ⟨i₁, _, rfl⟩
      rcases mem_image.mp hf₂ with ⟨i₂, _, rfl⟩
      exact hf_disj i₁ i₂ (fun h ↦ hne (congrArg f h))
  · ext v
    simp only [mem_matchingVerts_iff, mem_insert, mem_image, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨e, rfl | ⟨i, rfl⟩, hve⟩
      · rcases mem_image.mp hve with ⟨i, _, rfl⟩
        exact Or.inl (mem_image.mpr ⟨(i, (0 : Fin k)), mem_univ _, rfl⟩)
      · rcases mem_insert.mp hve with rfl | ht
        · exact Or.inr (hxS ▸ mem_image_of_mem _ (mem_univ i))
        · rcases mem_image.mp ht with ⟨j, _, rfl⟩
          exact Or.inl (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩)
    · rintro (hva | hvS)
      · rcases mem_image.mp hva with ⟨⟨i, j⟩, _, rfl⟩
        by_cases hj0 : j = (0 : Fin k)
        · subst hj0; exact ⟨b, Or.inl rfl, mem_image_of_mem _ (mem_univ i)⟩
        · exact ⟨f i, Or.inr ⟨i, rfl⟩, mem_insert_of_mem
            (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj0, mem_univ j⟩, rfl⟩)⟩
      · rw [← hxS] at hvS
        rcases mem_image.mp hvS with ⟨i, _, rfl⟩
        exact ⟨f i, Or.inr ⟨i, rfl⟩, mem_insert_self _ _⟩

/-- Every `k`-subset `e` has `k!` injective labellings `Fin k → V` with image `e`. -/
private lemma card_inj_image_eq_factorial {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {e : Finset V} (he : #e = m) :
    #(univ.filter fun y : Fin m → V ↦ Function.Injective y ∧ univ.image y = e) = m.factorial := by
  let eEquiv : Fin m ≃ ↥e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he])).symm
  have hperm : m.factorial = #(univ : Finset (Equiv.Perm (Fin m))) := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hperm]; symm
  refine card_bij (fun (σ : Equiv.Perm (Fin m)) _ i ↦ (eEquiv (σ i)).1)
    (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ hEq ↦ ?_) (fun y hy ↦ ?_)
  · refine mem_filter.mpr ⟨mem_univ _, fun i₁ i₂ h ↦ σ.injective (eEquiv.injective (Subtype.ext h)),
      ?_⟩
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (eEquiv (σ i)).2,
      fun hv ↦ ⟨σ.symm (eEquiv.symm ⟨v, hv⟩), by simp⟩⟩
  · exact Equiv.ext fun i ↦ eEquiv.injective (Subtype.ext (congrFun hEq i))
  · rcases mem_filter.mp hy with ⟨_, hinj, himg⟩
    have hy_mem : ∀ i, y i ∈ e := fun i ↦ himg ▸ mem_image_of_mem _ (mem_univ i)
    let f : Fin m → Fin m := fun i ↦ eEquiv.symm ⟨y i, hy_mem i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hsub := eEquiv.symm.injective h
      exact hinj (congrArg Subtype.val hsub)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    exact ⟨σ, mem_univ _, funext fun i ↦ by simp [σ, f]⟩

/-- Polynomial lower bound `(n - m) ^ m ≤ n.descFactorial m` on `ℕ`. -/
private lemma pow_sub_le_descFactorial (n m : ℕ) : (n - m) ^ m ≤ n.descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range]
  have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, i < m) → ∏ _i ∈ s, (n - m) ≤ ∏ i ∈ s, (n - i) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have ha_lt := hs a (mem_insert_self a s)
      exact Nat.mul_le_mul (by omega) (ih fun i hi ↦ hs i (mem_insert_of_mem hi))
  simpa [prod_const, card_range] using hgen (range m) fun i hi ↦ mem_range.mp hi

/-- Upper bound on `(m + 1)`-tuples `Fin m → V` hitting a forbidden set `F` (`1 ≤ m`). -/
private lemma card_hitting_tuples_le {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) :
    #(univ.filter fun w : Fin m → V ↦ ∃ j : Fin m, w j ∈ F) ≤
      m * #F * (Fintype.card V) ^ (m - 1) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hsub : (univ.filter fun w : Fin m → V ↦ ∃ j : Fin m, w j ∈ F) ⊆
        (univ : Finset (Fin m)).biUnion
          (fun j ↦ univ.filter fun w : Fin m → V ↦ w j ∈ F) := fun w hw ↦ by
      rcases (mem_filter.mp hw).2 with ⟨j, hj⟩
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ w, hj⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans_eq ?_)
    have hcoord : ∀ j : Fin m,
        #(univ.filter fun w : Fin m → V ↦ w j ∈ F) = #F * (Fintype.card V) ^ (m - 1) := fun j ↦ by
      let restEquiv : (Fin m → V) ≃ V × ({j' : Fin m // j' ≠ j} → V) :=
        { toFun := fun w ↦ (w j, fun j' ↦ w j'.1)
          invFun := fun p i ↦ if h : i = j then p.1 else p.2 ⟨i, h⟩
          left_inv := fun w ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h]
          right_inv := fun p ↦ Prod.ext (by simp) (funext fun j' ↦ by simp [j'.2]) }
      have hcard_rest : Fintype.card ({j' : Fin m // j' ≠ j} → V) =
          (Fintype.card V) ^ (m - 1) := by
        have hsub_card : Fintype.card {j' : Fin m // j' ≠ j} = m - 1 := by
          rw [← card_univ]
          have heq : (univ : Finset {j' : Fin m // j' ≠ j}).map (Function.Embedding.subtype _) =
              univ.erase j := by ext x; simp
          rw [← card_map (Function.Embedding.subtype _), heq, card_erase_of_mem (mem_univ j),
            card_fin]
        rw [Fintype.card_fun, hsub_card]
      rw [← hcard_rest, ← card_univ (α := {j' : Fin m // j' ≠ j} → V), ← card_product]
      refine card_bij (fun w _ ↦ restEquiv w) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ restEquiv.injective h) (fun p hp ↦ ?_)
      · exact mem_product.mpr ⟨(mem_filter.mp hw).2, mem_univ _⟩
      · exact ⟨restEquiv.symm p, mem_filter.mpr ⟨mem_univ _, by
          simpa [restEquiv] using (mem_product.mp hp).1⟩, restEquiv.apply_symm_apply p⟩
    calc ∑ j : Fin m, #(univ.filter fun w : Fin m → V ↦ w j ∈ F)
        = ∑ _j : Fin m, #F * (Fintype.card V) ^ (m - 1) := sum_congr rfl fun j _ ↦ hcoord j
      _ = m * (#F * (Fintype.card V) ^ (m - 1)) := by rw [sum_const, card_fin, smul_eq_mul]
      _ = m * #F * (Fintype.card V) ^ (m - 1) := (Nat.mul_assoc _ _ _).symm

private lemma descFactorial_pred_and_gamma_bound {n k : ℕ} {γ : ℝ} (hk : 2 ≤ k) (hn_k : 2 * k ≤ n)
    (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4) :
    (n : ℝ) ^ (k - 1) - (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) ≤ ((n - 1).descFactorial (k - 1) : ℝ) ∧
      ((k - 1 : ℕ) : ℝ) * γ ^ k ≤ (3 / 4 : ℝ) * γ := by
  constructor
  · have hp : (((n - 1) - (k - 1) : ℕ) : ℝ) ^ (k - 1) ≤ ((n - 1).descFactorial (k - 1) : ℝ) := by
      exact_mod_cast pow_sub_le_descFactorial (n - 1) (k - 1)
    have hsub_eq : (((n - 1) - (k - 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      have h1 : (n - 1) - (k - 1) = n - k := by omega
      rw [h1, Nat.cast_sub (by omega)]
    rw [hsub_eq] at hp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hkn : (k : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ -((k : ℝ) / (n : ℝ))) (k - 1)
    have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg hn_pos.le (k - 1))
    have hrw1 : (1 + -((k : ℝ) / (n : ℝ))) ^ (k - 1) * (n : ℝ) ^ (k - 1) =
        ((n : ℝ) - (k : ℝ)) ^ (k - 1) := by
      rw [← mul_pow]; congr 1; have := hn_pos.ne'; field_simp; ring
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    have hm2 : k - 2 = m := by omega
    have hrw2 : (1 + ↑(k - 1) * -((k : ℝ) / (n : ℝ))) * (n : ℝ) ^ (k - 1) =
        (n : ℝ) ^ (k - 1) - ((k - 1 : ℕ) : ℝ) * (k : ℝ) * (n : ℝ) ^ (k - 2) := by
      rw [hm, hm2, pow_succ']; have := hn_pos.ne'; field_simp; ring
    rw [hrw1, hrw2] at hmul
    have hk_le : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      nlinarith
    have hpow_nn : 0 ≤ (n : ℝ) ^ (k - 2) := pow_nonneg hn_pos.le _
    nlinarith [mul_le_mul_of_nonneg_right hk_le hpow_nn]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    have hpow : γ ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (m + 1) := pow_le_pow_left₀ hγ0.le hγ4 _
    have h4_all : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (j + 1) ≤ 3 / 4 := fun j ↦ by
      induction j with
      | zero => norm_num
      | succ r ih =>
        calc ((r + 1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (r + 1 + 1)
            ≤ (2 * ((r + 1 : ℕ) : ℝ)) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (r + 1)) := by
              refine mul_le_mul ?_ (by ring_nf; exact le_rfl) (by positivity) (by positivity)
              have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; push_cast; linarith
          _ = (1 / 2 : ℝ) * (((r + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (r + 1)) := by ring
          _ ≤ 3 / 4 := by linarith
    have h4m : ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 1) ≤ 3 / 4 := h4_all m
    have hbd : ((m + 1 : ℕ) : ℝ) * γ ^ (m + 1) ≤ 3 / 4 :=
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h4m
    have hmul := mul_le_mul_of_nonneg_right hbd hγ0.le
    have h1 : ((m + 1 : ℕ) : ℝ) * γ ^ (m + 2) = (((m + 1 : ℕ) : ℝ) * γ ^ (m + 1)) * γ := by
      push_cast; ring
    linarith

private lemma row_switch_err_le {n k : ℕ} {γ : ℝ} (hk : 2 ≤ k) (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (hn_big : 8 * (k : ℝ) ^ 3 / γ ≤ (n : ℝ)) :
    4 * γ * (k : ℝ) ^ 2 + 2 * (k : ℝ) + (k : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * γ * (n : ℝ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3_ge : 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hk2 (by linarith : (0 : ℝ) ≤ (k : ℝ))
    linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
  have hγk2 : 4 * γ * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hγ4 (sq_nonneg (k : ℝ)); linarith
  have hk2_le3 : (k : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hk_r (sq_nonneg (k : ℝ))
    linarith [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
  have hb := (div_le_iff₀ hγ0).mp hn_big
  linarith [show (n : ℝ) * γ = γ * (n : ℝ) by ring]

private lemma card_common_links_ge {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (hn_k : 2 * k ≤ Fintype.card V) (H : UniformHypergraph k V)
    {x₀ y₀ : V} (hxy : x₀ ≠ y₀) :
    let P := ((univ : Finset V) \ {x₀, y₀}).powersetCard (k - 1)
    let Lx := P.filter fun T ↦ insert x₀ T ∈ H.edges
    let Ly := P.filter fun T ↦ insert y₀ T ∈ H.edges
    H.codegree {x₀} - (Fintype.card V - 2).choose (k - 2) ≤ #Lx ∧
      H.codegree {y₀} - (Fintype.card V - 2).choose (k - 2) ≤ #Ly ∧
      #P ≤ (Fintype.card V - 1).choose (k - 1) ∧
      #Lx + #Ly - #P ≤ #(Lx ∩ Ly) := by
  intro P Lx Ly
  let n := Fintype.card V
  have hLx_ge : H.codegree {x₀} - (n - 2).choose (k - 2) ≤ #Lx := by
    have hsub : H.edges.filter ({x₀} ⊆ ·) ⊆
        Lx.image (insert x₀) ∪ ((H.edges.filter ({x₀, y₀} ⊆ ·))) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hxe⟩
      have hx_mem : x₀ ∈ e := singleton_subset_iff.mp hxe
      by_cases hy_mem : y₀ ∈ e
      · refine mem_union_right _ (mem_filter.mpr ⟨heH, ?_⟩)
        intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · exact hx_mem
        · exact (mem_singleton.mp hu') ▸ hy_mem
      · refine mem_union_left _ (mem_image.mpr ⟨e.erase x₀, mem_filter.mpr ⟨?_, ?_⟩,
          insert_erase hx_mem⟩)
        · refine mem_powersetCard.mpr ⟨fun u hu ↦ mem_sdiff.mpr ⟨mem_univ u, ?_⟩, ?_⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨(mem_erase.mp hu).1, fun h ↦ hy_mem (h ▸ (mem_erase.mp hu).2)⟩
          · rw [card_erase_of_mem hx_mem, H.edge_card e heH]
        · rwa [insert_erase hx_mem]
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : #(Lx.image (insert x₀)) ≤ #Lx := card_image_le
    have hc3 := codegree_le_choose_of_card_eq H (card_pair hxy)
    repeat rw [← codegree_def] at hc1
    dsimp only [n] at hc1 hc3 ⊢; omega
  have hLy_ge : H.codegree {y₀} - (n - 2).choose (k - 2) ≤ #Ly := by
    have hsub : H.edges.filter ({y₀} ⊆ ·) ⊆
        Ly.image (insert y₀) ∪ ((H.edges.filter ({x₀, y₀} ⊆ ·))) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hye⟩
      have hy_mem : y₀ ∈ e := singleton_subset_iff.mp hye
      by_cases hx_mem : x₀ ∈ e
      · refine mem_union_right _ (mem_filter.mpr ⟨heH, ?_⟩)
        intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · exact hx_mem
        · exact (mem_singleton.mp hu') ▸ hy_mem
      · refine mem_union_left _ (mem_image.mpr ⟨e.erase y₀, mem_filter.mpr ⟨?_, ?_⟩,
          insert_erase hy_mem⟩)
        · refine mem_powersetCard.mpr ⟨fun u hu ↦ mem_sdiff.mpr ⟨mem_univ u, ?_⟩, ?_⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ hx_mem (h ▸ (mem_erase.mp hu).2), (mem_erase.mp hu).1⟩
          · rw [card_erase_of_mem hy_mem, H.edge_card e heH]
        · rwa [insert_erase hy_mem]
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : #(Ly.image (insert y₀)) ≤ #Ly := card_image_le
    have hc3 := codegree_le_choose_of_card_eq H (card_pair hxy)
    repeat rw [← codegree_def] at hc1
    dsimp only [n] at hc1 hc3 ⊢; omega
  have hP_card : #P = (n - 2).choose (k - 1) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]
  have hP_le : (n - 2).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hinter : #Lx + #Ly - #P ≤ #(Lx ∩ Ly) := by
    have hu : #(Lx ∪ Ly) ≤ #P :=
      card_le_card (union_subset (filter_subset _ P) (filter_subset _ P))
    have hiu := card_union_add_card_inter Lx Ly
    omega
  exact ⟨hLx_ge, hLy_ge, hP_card ▸ hP_le, hinter⟩

/-- Switching `(k - 1)`-tuple count for a single row `(x_i, y_i)` outside a forbidden set `F`
of size `#F ≤ γ ^ k * n + k ^ 2` when `δ_1(H) ≥ (1 / 2 + 2 γ) \binom{n - 1}{k - 1}`. -/
private lemma card_row_switches_ge {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V}
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big : (8 * (k : ℝ) ^ 3 / γ) ≤ (Fintype.card V : ℝ))
    {x₀ y₀ : V} (hxy : x₀ ≠ y₀) {F : Finset V}
    (hF : (#F : ℝ) ≤ γ ^ k * (Fintype.card V : ℝ) + (k : ℝ) ^ 2) :
    3 * γ * (Fintype.card V : ℝ) ^ (k - 1) ≤
      (#(univ.filter fun z : Fin (k - 1) → V ↦
          Function.Injective z ∧ Disjoint (univ.image z) (insert x₀ (insert y₀ F)) ∧
            insert x₀ (univ.image z) ∈ H.edges ∧ insert y₀ (univ.image z) ∈ H.edges) : ℝ) := by
  let n := Fintype.card V
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_k : 2 * k ≤ n := by
    have : (2 * (k : ℝ)) ≤ 8 * (k : ℝ) ^ 3 / γ := by
      rw [le_div_iff₀ hγ0]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk3 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hk2 (by linarith : (0 : ℝ) ≤ (k : ℝ))
        linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
      have h2γ := mul_le_mul_of_nonneg_left hγ4 (by linarith : 0 ≤ 2 * (k : ℝ))
      linarith
    exact_mod_cast this.trans hn_big
  let P := ((univ : Finset V) \ {x₀, y₀}).powersetCard (k - 1)
  let Lx := P.filter fun T ↦ insert x₀ T ∈ H.edges
  let Ly := P.filter fun T ↦ insert y₀ T ∈ H.edges
  rcases card_common_links_ge hk hn_k H hxy with ⟨hLx_ge, hLy_ge, hP_le_direct, hinter⟩
  -- Multiply `#(Lx ∩ Ly)` by `(k - 1)!` and subtract tuples hitting `F`:
  let Good_all := univ.filter fun z : Fin (k - 1) → V ↦
    Function.Injective z ∧ univ.image z ∈ Lx ∩ Ly
  have hGood_all : #(Good_all) = (k - 1).factorial * #(Lx ∩ Ly) := by
    have hpart : Good_all = (Lx ∩ Ly).biUnion (fun T ↦
        univ.filter fun z : Fin (k - 1) → V ↦ Function.Injective z ∧ univ.image z = T) := by
      ext z; simp only [Good_all, mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun ⟨hi, hm⟩ ↦ ⟨univ.image z, hm, hi, rfl⟩,
        by rintro ⟨T, hm, hi, rfl⟩; exact ⟨hi, hm⟩⟩
    rw [hpart, card_biUnion (fun T₁ _ T₂ _ hne ↦ disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((mem_filter.mp hz₁).2.2.symm.trans (mem_filter.mp hz₂).2.2))]
    have hch : ∀ T ∈ Lx ∩ Ly,
        #(univ.filter fun z : Fin (k - 1) → V ↦ Function.Injective z ∧ univ.image z = T) =
          (k - 1).factorial := fun T hT ↦
      card_inj_image_eq_factorial (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hT).1).1).2
    rw [sum_congr rfl hch, sum_const, smul_eq_mul, Nat.mul_comm]
  let Target := univ.filter fun z : Fin (k - 1) → V ↦
    Function.Injective z ∧ Disjoint (univ.image z) (insert x₀ (insert y₀ F)) ∧
      insert x₀ (univ.image z) ∈ H.edges ∧ insert y₀ (univ.image z) ∈ H.edges
  have hTarget_ge : #Good_all - (k - 1) * #F * n ^ (k - 2) ≤ #Target := by
    have hsub : Good_all ⊆ Target ∪ (univ.filter fun z : Fin (k - 1) → V ↦
        ∃ j : Fin (k - 1), z j ∈ F) := fun z hz ↦ by
      rcases mem_filter.mp hz with ⟨_, hinj, hzL⟩
      rcases mem_inter.mp hzL with ⟨hzx, hzy⟩
      have hzP := (mem_filter.mp hzx).1
      have hno_xy : ∀ j, z j ≠ x₀ ∧ z j ≠ y₀ := fun j ↦ by
        have hm := (mem_powersetCard.mp hzP).1 (mem_image_of_mem z (mem_univ j))
        simpa [mem_sdiff, mem_insert, mem_singleton, not_or] using hm
      by_cases hhit : ∃ j : Fin (k - 1), z j ∈ F
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, hhit⟩)
      · push Not at hhit
        refine mem_union_left _ (mem_filter.mpr ⟨mem_univ z, hinj, ?_,
          (mem_filter.mp hzx).2, (mem_filter.mp hzy).2⟩)
        rw [disjoint_left]
        intro v hv hbad
        rcases mem_image.mp hv with ⟨j, _, rfl⟩
        rcases mem_insert.mp hbad with h1 | h2
        · exact (hno_xy j).1 h1
        · rcases mem_insert.mp h2 with h2' | h3
          · exact (hno_xy j).2 h2'
          · exact hhit j h3
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 := card_hitting_tuples_le (m := k - 1) F
    have hk2' : k - 1 - 1 = k - 2 := by omega
    rw [hk2'] at hc2; dsimp only [n] at *; omega
  -- Real arithmetic lower bound on `#Good_all - (k - 1) * #F * n ^ (k - 2)`:
  have hdx : (1 / 2 + 2 * γ) * ((n - 1).choose (k - 1) : ℝ) ≤ (H.codegree {x₀} : ℝ) :=
    hdeg1.trans (by exact_mod_cast H.minDDegree_le_codegree (card_singleton x₀))
  have hdy : (1 / 2 + 2 * γ) * ((n - 1).choose (k - 1) : ℝ) ≤ (H.codegree {y₀} : ℝ) :=
    hdeg1.trans (by exact_mod_cast H.minDDegree_le_codegree (card_singleton y₀))
  have hfac_ch : ((k - 1).factorial : ℝ) * ((n - 1).choose (k - 1) : ℝ) =
      ((n - 1).descFactorial (k - 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n - 1) (k - 1)).symm
  have hfac_ch2 : ((k - 1).factorial : ℝ) * ((n - 2).choose (k - 2) : ℝ) ≤
      (k : ℝ) * (n : ℝ) ^ (k - 2) := by
    have h1 : (k - 1).factorial * (n - 2).choose (k - 2) =
        (k - 1) * ((k - 2).factorial * (n - 2).choose (k - 2)) := by
      obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
      have hm2 : k - 2 = m := by omega
      rw [hm, hm2, Nat.factorial_succ]; ring
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
    have h2 : (n - 2).descFactorial (k - 2) ≤ n ^ (k - 2) :=
      (Nat.descFactorial_le_pow (n - 2) (k - 2)).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 : (k - 1) * (n - 2).descFactorial (k - 2) ≤ k * n ^ (k - 2) :=
      Nat.mul_le_mul (by omega) h2
    exact_mod_cast h1.trans_le h3
  rcases descFactorial_pred_and_gamma_bound hk hn_k hγ0 hγ4 with ⟨hdesc_ge, hγk_bound⟩
  -- Assemble the lower bound in `ℝ`:
  have hGood_r : 4 * γ * ((n - 1).descFactorial (k - 1) : ℝ) -
      2 * (k : ℝ) * (n : ℝ) ^ (k - 2) ≤ (#Good_all : ℝ) := by
    have hLx_r : (H.codegree {x₀} : ℝ) - ((n - 2).choose (k - 2) : ℝ) ≤ (#Lx : ℝ) := by
      have := Nat.le_add_of_sub_le hLx_ge
      have hcast : (H.codegree {x₀} : ℝ) ≤ (#Lx : ℝ) + ((n - 2).choose (k - 2) : ℝ) := by
        exact_mod_cast this
      linarith
    have hLy_r : (H.codegree {y₀} : ℝ) - ((n - 2).choose (k - 2) : ℝ) ≤ (#Ly : ℝ) := by
      have := Nat.le_add_of_sub_le hLy_ge
      have hcast : (H.codegree {y₀} : ℝ) ≤ (#Ly : ℝ) + ((n - 2).choose (k - 2) : ℝ) := by
        exact_mod_cast this
      linarith
    have hint_r : (#Lx : ℝ) + (#Ly : ℝ) - ((n - 1).choose (k - 1) : ℝ) ≤ (#(Lx ∩ Ly) : ℝ) := by
      have h1 : (#Lx : ℝ) + (#Ly : ℝ) ≤ (#(Lx ∩ Ly) : ℝ) + (#P : ℝ) := by
        exact_mod_cast Nat.le_add_of_sub_le hinter
      have h2 : (#P : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast hP_le_direct
      linarith
    have h4γ : 4 * γ * ((n - 1).choose (k - 1) : ℝ) - 2 * ((n - 2).choose (k - 2) : ℝ) ≤
        (#(Lx ∩ Ly) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h4γ (Nat.cast_nonneg (k - 1).factorial)
    have hGA : (#Good_all : ℝ) = ((k - 1).factorial : ℝ) * (#(Lx ∩ Ly) : ℝ) := by
      exact_mod_cast hGood_all
    rw [← hGA] at hmul
    nlinarith [hfac_ch, hfac_ch2]
  have hT_r : (#Good_all : ℝ) - ((k - 1 : ℕ) : ℝ) * (#F : ℝ) * (n : ℝ) ^ (k - 2) ≤
      (#Target : ℝ) := by
    have := Nat.le_add_of_sub_le hTarget_ge
    have hcast : (#Good_all : ℝ) ≤
        (#Target : ℝ) + ((k - 1 : ℕ) : ℝ) * (#F : ℝ) * (n : ℝ) ^ (k - 2) := by
      exact_mod_cast this
    linarith
  have hn_pow : (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ (k - 2) := by
    have hk_eq : k = (k - 2) + 2 := by omega
    have hk1_eq : k - 1 = (k - 2) + 1 := by omega
    rw [hk1_eq, pow_succ']
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hloss : ((k - 1 : ℕ) : ℝ) * (#F : ℝ) ≤
      (3 / 4 : ℝ) * γ * (n : ℝ) + (k : ℝ) ^ 3 := by
    have h1 : ((k - 1 : ℕ) : ℝ) * (#F : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (γ ^ k * (n : ℝ) + (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)
    have h2 : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith [hγk_bound]
  have herr_small := row_switch_err_le hk hγ0 hγ4 hn_big
  have hpow_nn : 0 ≤ (n : ℝ) ^ (k - 2) := pow_nonneg (Nat.cast_nonneg n) _
  have hmain : 3 * γ * (n : ℝ) * (n : ℝ) ^ (k - 2) ≤ (#Target : ℝ) := by
    have hstep : (3 * γ * (n : ℝ)) * (n : ℝ) ^ (k - 2) ≤
        (4 * γ * ((n : ℝ) - (k : ℝ) ^ 2) - 2 * (k : ℝ) -
          ((3 / 4 : ℝ) * γ * (n : ℝ) + (k : ℝ) ^ 3)) * (n : ℝ) ^ (k - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    have hd4 := mul_le_mul_of_nonneg_left hdesc_ge (by positivity : 0 ≤ 4 * γ)
    have hl2 := mul_le_mul_of_nonneg_right hloss hpow_nn
    have hrw_rhs : (4 * γ * ((n : ℝ) - (k : ℝ) ^ 2) - 2 * (k : ℝ) -
          ((3 / 4 : ℝ) * γ * (n : ℝ) + (k : ℝ) ^ 3)) * (n : ℝ) ^ (k - 2) =
        4 * γ * ((n : ℝ) * (n : ℝ) ^ (k - 2) - (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) -
          2 * (k : ℝ) * (n : ℝ) ^ (k - 2) -
          ((3 / 4 : ℝ) * γ * (n : ℝ) + (k : ℝ) ^ 3) * (n : ℝ) ^ (k - 2) := by ring
    rw [hrw_rhs, ← hn_pow] at hstep
    have hrw_l : (((k - 1 : ℕ) : ℝ) * (#F : ℝ)) * (n : ℝ) ^ (k - 2) =
        ((k - 1 : ℕ) : ℝ) * (#F : ℝ) * (n : ℝ) ^ (k - 2) := by ring
    rw [hrw_l] at hl2
    linarith [hGood_r, hd4, hT_r, hl2, hstep]
  rw [mul_assoc (3 * γ), ← hn_pow] at hmain; exact hmain

/-- Base-edge `(y_0, ..., y_{k - 1})` count outside `U ∪ S` (`#U ≤ γ ^ k * n`). -/
private lemma card_base_tuples_ge {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V}
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big : (8 * (k : ℝ) ^ 3 / γ) ≤ (Fintype.card V : ℝ))
    {U S : Finset V} (hS : #S = k) (hU : (#U : ℝ) ≤ γ ^ k * (Fintype.card V : ℝ)) :
    (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ k ≤
      (#(univ.filter fun y : Fin k → V ↦
          Function.Injective y ∧ Disjoint (univ.image y) (U ∪ S) ∧
            univ.image y ∈ H.edges) : ℝ) := by
  let n := Fintype.card V
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_k : 2 * k ≤ n := by
    have : (2 * (k : ℝ)) ≤ 8 * (k : ℝ) ^ 3 / γ := by
      rw [le_div_iff₀ hγ0]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk3 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hk2 (by linarith : (0 : ℝ) ≤ (k : ℝ))
        linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
      have h2γ := mul_le_mul_of_nonneg_left hγ4 (by linarith : 0 ≤ 2 * (k : ℝ))
      linarith
    exact_mod_cast this.trans hn_big
  have hedges : (1 / 2 + 2 * γ) * (n.choose k : ℝ) ≤ (#H.edges : ℝ) := by
    have h0 := H.minDDegree_ge_mul_choose_of_ge (Nat.zero_le 1) (by omega) (by omega) hdeg1
    simpa [H.minDDegree_zero] using h0
  let AllE := univ.filter fun y : Fin k → V ↦ Function.Injective y ∧ univ.image y ∈ H.edges
  have hAllE : #AllE = k.factorial * #H.edges := by
    have hpart : AllE = H.edges.biUnion (fun e ↦
        univ.filter fun y : Fin k → V ↦ Function.Injective y ∧ univ.image y = e) := by
      ext y; simp only [AllE, mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun ⟨hi, hm⟩ ↦ ⟨univ.image y, hm, hi, rfl⟩,
        by rintro ⟨e, hm, hi, rfl⟩; exact ⟨hi, hm⟩⟩
    rw [hpart, card_biUnion (fun e₁ _ e₂ _ hne ↦ disjoint_left.mpr fun y hy₁ hy₂ ↦
      hne ((mem_filter.mp hy₁).2.2.symm.trans (mem_filter.mp hy₂).2.2))]
    have hch : ∀ e ∈ H.edges,
        #(univ.filter fun y : Fin k → V ↦ Function.Injective y ∧ univ.image y = e) =
          k.factorial := fun e he ↦ card_inj_image_eq_factorial (H.edge_card e he)
    rw [sum_congr rfl hch, sum_const, smul_eq_mul, Nat.mul_comm]
  let Target := univ.filter fun y : Fin k → V ↦
    Function.Injective y ∧ Disjoint (univ.image y) (U ∪ S) ∧ univ.image y ∈ H.edges
  have hTarget_ge : #AllE - k * #(U ∪ S) * n ^ (k - 1) ≤ #Target := by
    have hsub : AllE ⊆ Target ∪ (univ.filter fun y : Fin k → V ↦
        ∃ i : Fin k, y i ∈ U ∪ S) := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨_, hinj, hyH⟩
      by_cases hhit : ∃ i : Fin k, y i ∈ U ∪ S
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ y, hhit⟩)
      · push Not at hhit
        refine mem_union_left _ (mem_filter.mpr ⟨mem_univ y, hinj, ?_, hyH⟩)
        rw [disjoint_left]; intro v hv hUS
        rcases mem_image.mp hv with ⟨i, _, rfl⟩
        exact hhit i hUS
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 := card_hitting_tuples_le (m := k) (U ∪ S)
    dsimp only [n] at *; omega
  have hfac_ch : (k.factorial : ℝ) * (n.choose k : ℝ) = (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hdesc_ge : (n : ℝ) ^ k - (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) ≤ (n.descFactorial k : ℝ) := by
    have hp := pow_sub_le_descFactorial n k
    have hcast : ((n - k : ℕ) : ℝ) ^ k ≤ (n.descFactorial k : ℝ) := by exact_mod_cast hp
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hnk] at hcast
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hb := one_add_mul_le_pow
      (by have : (k : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))
          linarith : -2 ≤ -((k : ℝ) / (n : ℝ))) k
    have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg hn_pos.le k)
    have hrw1 : (1 + -((k : ℝ) / (n : ℝ))) ^ k * (n : ℝ) ^ k = ((n : ℝ) - (k : ℝ)) ^ k := by
      rw [← mul_pow]; congr 1; have := hn_pos.ne'; field_simp; ring
    have hk1_pow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ']
    have hrw2 : (1 + (k : ℝ) * -((k : ℝ) / (n : ℝ))) * (n : ℝ) ^ k =
        (n : ℝ) ^ k - (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
      rw [hk1_pow]; have := hn_pos.ne'; field_simp; ring
    rw [hrw1, hrw2] at hmul
    exact hmul.trans hcast
  have hkγ : (k : ℝ) * γ ^ k ≤ γ := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    subst hm
    have hpow : γ ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (m + 1) := pow_le_pow_left₀ hγ0.le hγ4 _
    have h4_all : ∀ j : ℕ, ((j + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := fun j ↦ by
      induction j with
      | zero => norm_num
      | succ r ih =>
        calc ((r + 1 + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (r + 1 + 1)
            ≤ (2 * ((r + 2 : ℕ) : ℝ)) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (r + 1)) := by
              refine mul_le_mul ?_ (by ring_nf; exact le_rfl) (by positivity) (by positivity)
              have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; push_cast; linarith
          _ = (1 / 2 : ℝ) * (((r + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (r + 1)) := by ring
          _ ≤ 1 := by linarith
    have h4m : ((m + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := h4_all m
    have hbd : ((m + 2 : ℕ) : ℝ) * γ ^ (m + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h4m
    have hmul := mul_le_mul_of_nonneg_right hbd hγ0.le
    have h1 : ((m + 2 : ℕ) : ℝ) * γ ^ (m + 2) = (((m + 2 : ℕ) : ℝ) * γ ^ (m + 1)) * γ := by
      push_cast; ring
    linarith
  have hUS_le : (#(U ∪ S) : ℝ) ≤ γ ^ k * (n : ℝ) + (k : ℝ) := by
    have hc : #(U ∪ S) ≤ #U + #S := card_union_le U S
    have hcr : (#(U ∪ S) : ℝ) ≤ (#U : ℝ) + (#S : ℝ) := by exact_mod_cast hc
    rw [hS] at hcr; linarith
  have hn_pow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ']
  have hAll_r : (1 / 2 + 2 * γ) * (n.descFactorial k : ℝ) ≤ (#AllE : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hedges (Nat.cast_nonneg k.factorial)
    have hAE : (#AllE : ℝ) = (k.factorial : ℝ) * (#H.edges : ℝ) := by exact_mod_cast hAllE
    rw [← hAE] at hmul; nlinarith [hfac_ch]
  have hT_r : (#AllE : ℝ) - (k : ℝ) * (#(U ∪ S) : ℝ) * (n : ℝ) ^ (k - 1) ≤ (#Target : ℝ) := by
    have := Nat.le_add_of_sub_le hTarget_ge
    have hcast : (#AllE : ℝ) ≤ (#Target : ℝ) + (k : ℝ) * (#(U ∪ S) : ℝ) * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast this
    linarith
  have herr : ((1 / 2 + 2 * γ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 2) ≤ γ * (n : ℝ) := by
    have hγk2 : (1 / 2 + 2 * γ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hγ4 (sq_nonneg (k : ℝ)); linarith
    have hk2_le3 : 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hk_r (sq_nonneg (k : ℝ))
      linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
    have h2 : 8 * (k : ℝ) ^ 3 ≤ γ * (n : ℝ) := by
      have hb := (div_le_iff₀ hγ0).mp hn_big
      dsimp only [n]; linarith [show (Fintype.card V : ℝ) * γ = γ * (Fintype.card V : ℝ) by ring]
    linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 3 by positivity]
  have hpow_nn : 0 ≤ (n : ℝ) ^ (k - 1) := pow_nonneg (Nat.cast_nonneg n) _
  have hloss : (k : ℝ) * (#(U ∪ S) : ℝ) ≤ γ * (n : ℝ) + (k : ℝ) ^ 2 := by
    have h1 : (k : ℝ) * (#(U ∪ S) : ℝ) ≤ (k : ℝ) * (γ ^ k * (n : ℝ) + (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hUS_le (Nat.cast_nonneg k)
    have h2 := mul_le_mul_of_nonneg_right hkγ (Nat.cast_nonneg n)
    linarith [show (k : ℝ) * (γ ^ k * (n : ℝ) + (k : ℝ)) =
      ((k : ℝ) * γ ^ k) * (n : ℝ) + (k : ℝ) ^ 2 by ring]
  have hstep : (1 / 2 : ℝ) * (n : ℝ) ^ k ≤
      ((1 / 2 + 2 * γ) * ((n : ℝ) - (k : ℝ) ^ 2) - (γ * (n : ℝ) + (k : ℝ) ^ 2)) *
        (n : ℝ) ^ (k - 1) := by
    rw [hn_pow]
    exact (mul_assoc (1 / 2 : ℝ) (n : ℝ) _).symm.trans_le
      (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)
  have hd_mul := mul_le_mul_of_nonneg_left hdesc_ge (by positivity : 0 ≤ 1 / 2 + 2 * γ)
  have hl_mul := mul_le_mul_of_nonneg_right hloss hpow_nn
  have hrw_rhs : ((1 / 2 + 2 * γ) * ((n : ℝ) - (k : ℝ) ^ 2) - (γ * (n : ℝ) + (k : ℝ) ^ 2)) *
        (n : ℝ) ^ (k - 1) =
      (1 / 2 + 2 * γ) * ((n : ℝ) * (n : ℝ) ^ (k - 1) - (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) -
        (γ * (n : ℝ) + (k : ℝ) ^ 2) * (n : ℝ) ^ (k - 1) := by ring
  rw [hrw_rhs, ← hn_pow] at hstep
  have hrw_l : ((k : ℝ) * (#(U ∪ S) : ℝ)) * (n : ℝ) ^ (k - 1) =
      (k : ℝ) * (#(U ∪ S) : ℝ) * (n : ℝ) ^ (k - 1) := by ring
  rw [hrw_l] at hl_mul
  linarith [hAll_r, hd_mul, hT_r, hl_mul, hstep]

private lemma card_row_extensions_ge {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V}
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big : (8 * (k : ℝ) ^ 3 / γ) ≤ (Fintype.card V : ℝ))
    {U S : Finset V} (hS : #S = k) (hU : (#U : ℝ) ≤ γ ^ k * (Fintype.card V : ℝ))
    (x : Fin k ↪ V) (hxS : univ.image x = S)
    (y : Fin k → V) (hy_disj : Disjoint (univ.image y) (U ∪ S))
    (r : ℕ) (hr : r ≤ k) :
    (3 * γ * (Fintype.card V : ℝ) ^ (k - 1)) ^ r ≤
      (#(univ.filter fun z : Fin r → Fin (k - 1) → V ↦
        (∀ i : Fin r, Function.Injective (z i)) ∧
        (∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → Disjoint (univ.image (z i₁)) (univ.image (z i₂))) ∧
        (∀ i : Fin r, Disjoint (univ.image (z i)) (U ∪ S ∪ univ.image y)) ∧
        (∀ i : Fin r,
          insert (x ⟨i.1, i.2.trans_le hr⟩) (univ.image (z i)) ∈ H.edges ∧
          insert (y ⟨i.1, i.2.trans_le hr⟩) (univ.image (z i)) ∈ H.edges)) : ℝ) := by
  let n := Fintype.card V
  revert hr
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    let Prev := univ.filter fun z₀ : Fin r → Fin (k - 1) → V ↦
      (∀ i : Fin r, Function.Injective (z₀ i)) ∧
      (∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → Disjoint (univ.image (z₀ i₁)) (univ.image (z₀ i₂))) ∧
      (∀ i : Fin r, Disjoint (univ.image (z₀ i)) (U ∪ S ∪ univ.image y)) ∧
      (∀ i : Fin r,
        insert (x ⟨i.1, by omega⟩) (univ.image (z₀ i)) ∈ H.edges ∧
        insert (y ⟨i.1, by omega⟩) (univ.image (z₀ i)) ∈ H.edges)
    let Next (z₀ : Fin r → Fin (k - 1) → V) := univ.filter fun w : Fin (k - 1) → V ↦
      Function.Injective w ∧
      Disjoint (univ.image w)
        (insert (x ⟨r, hr⟩) (insert (y ⟨r, hr⟩)
          (U ∪ S ∪ univ.image y ∪ univ.biUnion (fun i : Fin r ↦ univ.image (z₀ i))))) ∧
      insert (x ⟨r, hr⟩) (univ.image w) ∈ H.edges ∧
      insert (y ⟨r, hr⟩) (univ.image w) ∈ H.edges
    have hNext_ge : ∀ z₀ ∈ Prev, 3 * γ * (n : ℝ) ^ (k - 1) ≤ (#(Next z₀) : ℝ) := fun z₀ _ ↦ by
      let xr := x ⟨r, hr⟩; let yr := y ⟨r, hr⟩
      let F₀ := U ∪ S.erase xr ∪ (univ.image y).erase yr ∪
        univ.biUnion (fun i : Fin r ↦ univ.image (z₀ i))
      have hxy_ne : xr ≠ yr := fun hEq ↦ by
        have hm1 : xr ∈ U ∪ S := mem_union_right _ (hxS ▸ mem_image_of_mem _ (mem_univ _))
        have hm2 : xr ∈ univ.image y := by rw [hEq]; exact mem_image_of_mem y (mem_univ _)
        exact disjoint_right.mp hy_disj hm1 hm2
      have hxrS : xr ∈ S := hxS ▸ mem_image_of_mem _ (mem_univ _)
      have hyrY : yr ∈ univ.image y := mem_image_of_mem y (mem_univ _)
      have hF₀_eq : insert xr (insert yr F₀) =
          insert xr (insert yr (U ∪ S ∪ univ.image y ∪
            univ.biUnion (fun i : Fin r ↦ univ.image (z₀ i)))) := by
        ext v; simp only [F₀, mem_insert, mem_union, mem_erase]
        tauto
      have hF₀_le : (#F₀ : ℝ) ≤ γ ^ k * (n : ℝ) + (k : ℝ) ^ 2 := by
        have hc1 : #F₀ ≤ #U + #(S.erase xr) + #((univ.image y).erase yr) +
            ∑ i : Fin r, #(univ.image (z₀ i)) := by
          refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le)
          exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        have hcS : #(S.erase xr) = k - 1 := by rw [card_erase_of_mem hxrS, hS]
        have hcY : #((univ.image y).erase yr) ≤ k - 1 := by
          rw [card_erase_of_mem hyrY]
          have := card_image_le (f := y) (s := univ); rw [card_fin] at this; omega
        have hc3 : ∑ i : Fin r, #(univ.image (z₀ i)) ≤ r * (k - 1) :=
          (sum_le_sum fun i _ ↦ card_image_le.trans (by rw [card_fin])).trans
            (by rw [sum_const, card_fin, smul_eq_mul])
        have htot : #(S.erase xr) + #((univ.image y).erase yr) +
            ∑ i : Fin r, #(univ.image (z₀ i)) ≤ k * k := by
          have hr_mul : r * (k - 1) ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
          have hle1 : #(S.erase xr) + #((univ.image y).erase yr) +
              ∑ i : Fin r, #(univ.image (z₀ i)) ≤
              (k - 1) + (k - 1) + (k - 1) * (k - 1) := by omega
          refine hle1.trans ?_
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          have hsq : (m + 1) + (m + 1) + (m + 1) * (m + 1) ≤ (m + 2) * (m + 2) := by ring_nf; omega
          simpa using hsq
        have hcr : (#F₀ : ℝ) ≤ (#U : ℝ) + ((k * k : ℕ) : ℝ) := by
          exact_mod_cast hc1.trans (by omega)
        have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
        linarith
      have hsw := card_row_switches_ge hk hγ0 hγ4 hdeg1 hn_big hxy_ne hF₀_le
      simpa only [Next, xr, yr, hF₀_eq] using hsw
    -- Inject `Sigma Next` into `Fin (r + 1) → Fin (k - 1) → V`:
    let Cur := univ.filter fun z : Fin (r + 1) → Fin (k - 1) → V ↦
      (∀ i : Fin (r + 1), Function.Injective (z i)) ∧
      (∀ i₁ i₂ : Fin (r + 1), i₁ ≠ i₂ → Disjoint (univ.image (z i₁)) (univ.image (z i₂))) ∧
      (∀ i : Fin (r + 1), Disjoint (univ.image (z i)) (U ∪ S ∪ univ.image y)) ∧
      (∀ i : Fin (r + 1),
        insert (x ⟨i.1, i.2.trans_le hr⟩) (univ.image (z i)) ∈ H.edges ∧
        insert (y ⟨i.1, i.2.trans_le hr⟩) (univ.image (z i)) ∈ H.edges)
    have hCur_ge : ∑ z₀ ∈ Prev, #(Next z₀) ≤ #Cur := by
      rw [← card_sigma]
      refine card_le_card_of_injOn
        (fun p ↦ Fin.snoc (α := fun _ ↦ Fin (k - 1) → V) p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_)
      · rcases mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases mem_filter.mp hp1 with ⟨_, hinj0, hpw0, hdis0, hed0⟩
        rcases mem_filter.mp hp2 with ⟨_, hinjw, hdisw, hedw⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · simpa using hinjw
          · simpa using hinj0 i₀
        · intro i₁ i₂ hne
          refine Fin.lastCases (fun hne' ↦ ?_) (fun s₁ hne' ↦ ?_) i₁ hne
          · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun s₂ _ ↦ ?_) i₂ hne'
            simpa using disjoint_of_subset_right
              ((subset_biUnion_of_mem (fun i : Fin r ↦ univ.image (p.1 i)) (mem_univ s₂)).trans
                (subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _)))) hdisw
          · refine Fin.lastCases (fun _ ↦ ?_) (fun s₂ hne'' ↦ ?_) i₂ hne'
            · simpa using (disjoint_of_subset_right
                ((subset_biUnion_of_mem (fun i : Fin r ↦ univ.image (p.1 i)) (mem_univ s₁)).trans
                  (subset_union_right.trans
                    ((subset_insert _ _).trans (subset_insert _ _)))) hdisw).symm
            · simpa using hpw0 s₁ s₂ (fun h ↦ hne'' (congrArg Fin.castSucc h))
        · intro i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · simpa using disjoint_of_subset_right
              (subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))) hdisw
          · simpa using hdis0 i₀
        · intro i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · simpa using hedw
          · simpa using hed0 i₀
      · rcases p₁ with ⟨z₁, w₁⟩; rcases p₂ with ⟨z₂, w₂⟩
        have h1 : z₁ = z₂ := funext fun i₀ ↦ by
          have := congrFun hEq i₀.castSucc; simpa using this
        subst h1
        have h2 : w₁ = w₂ := by have := congrFun hEq (Fin.last r); simpa using this
        exact Sigma.ext rfl (heq_of_eq h2)
    have hCur_r : ∑ z₀ ∈ Prev, (3 * γ * (n : ℝ) ^ (k - 1)) ≤ (#Cur : ℝ) := by
      refine (sum_le_sum fun z₀ hz₀ ↦ hNext_ge z₀ hz₀).trans ?_
      exact_mod_cast hCur_ge
    rw [sum_const, nsmul_eq_mul] at hCur_r
    have hPrev_ge := ih (Nat.le_of_succ_le hr)
    calc (3 * γ * (n : ℝ) ^ (k - 1)) ^ (r + 1)
        = (3 * γ * (n : ℝ) ^ (k - 1)) ^ r * (3 * γ * (n : ℝ) ^ (k - 1)) := pow_succ _ _
      _ ≤ (#Prev : ℝ) * (3 * γ * (n : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hPrev_ge (by positivity)
      _ ≤ (#Cur : ℝ) := hCur_r

/-- Total absorber grid count `(3 ^ k / 2) * γ ^ k * n ^ (k ^ 2)` for any `k`-set `S` outside `U`
(`#U ≤ γ ^ k * n`). -/
theorem card_absorbers_for_set_ge {k : ℕ} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V}
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big : (8 * (k : ℝ) ^ 3 / γ) ≤ (Fintype.card V : ℝ))
    {U S : Finset V} (hS : #S = k) (hU : (#U : ℝ) ≤ γ ^ k * (Fintype.card V : ℝ)) :
    (3 ^ k / 2 : ℝ) * γ ^ k * (Fintype.card V : ℝ) ^ (k * k) ≤
      (#(univ.filter fun a : Fin k → Fin k → V ↦
          Disjoint (absVerts a) U ∧ AbsorbsSet H a S) : ℝ) := by
  let n := Fintype.card V
  let xEquiv : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let x : Fin k ↪ V := ⟨fun i ↦ (xEquiv i).1, fun i₁ i₂ h ↦ xEquiv.injective (Subtype.ext h)⟩
  have hxS : univ.image x = S := by
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (xEquiv i).2,
      fun hv ↦ ⟨xEquiv.symm ⟨v, hv⟩, congrArg Subtype.val (xEquiv.apply_symm_apply ⟨v, hv⟩)⟩⟩
  let _ : DecidablePred (Function.Injective (α := Fin k) (β := V)) :=
    Fintype.decidableInjectiveFintype
  let _ : DecidablePred (Function.Injective (α := Fin (k - 1)) (β := V)) :=
    Fintype.decidableInjectiveFintype
  let Base := univ.filter fun y : Fin k → V ↦
    Function.Injective y ∧ Disjoint (univ.image y) (U ∪ S) ∧ univ.image y ∈ H.edges
  have hBase_ge : (1 / 2 : ℝ) * (n : ℝ) ^ k ≤ (#Base : ℝ) := by
    dsimp only [n, Base]
    exact card_base_tuples_ge hk hγ0 hγ4 hdeg1 hn_big hS hU
  have hrows_ind : ∀ (y : Fin k → V), y ∈ Base →
      (3 * γ * (n : ℝ) ^ (k - 1)) ^ k ≤
        (#(univ.filter fun z : Fin k → Fin (k - 1) → V ↦
          (∀ i : Fin k, Function.Injective (z i)) ∧
          (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (univ.image (z i₁)) (univ.image (z i₂))) ∧
          (∀ i : Fin k, Disjoint (univ.image (z i)) (U ∪ S ∪ univ.image y)) ∧
          (∀ i : Fin k,
            insert (x ⟨i.1, i.2⟩) (univ.image (z i)) ∈ H.edges ∧
            insert (y ⟨i.1, i.2⟩) (univ.image (z i)) ∈ H.edges)) : ℝ) := fun y hy ↦ by
    dsimp only [n]
    exact card_row_extensions_ge hk hγ0 hγ4 hdeg1 hn_big hS hU x hxS y
      (mem_filter.mp hy).2.2.1 k le_rfl
  -- Combine `y ∈ Base` and `z : Fin k → Fin (k - 1) → V` into `a : Fin k → Fin k → V`:
  let RowValid (y : Fin k → V) := univ.filter fun z : Fin k → Fin (k - 1) → V ↦
    (∀ i : Fin k, Function.Injective (z i)) ∧
    (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (univ.image (z i₁)) (univ.image (z i₂))) ∧
    (∀ i : Fin k, Disjoint (univ.image (z i)) (U ∪ S ∪ univ.image y)) ∧
    (∀ i : Fin k,
      insert (x ⟨i.1, i.2⟩) (univ.image (z i)) ∈ H.edges ∧
      insert (y ⟨i.1, i.2⟩) (univ.image (z i)) ∈ H.edges)
  let mkGrid (y : Fin k → V) (z : Fin k → Fin (k - 1) → V) (i j : Fin k) : V :=
    if hj : j.1 = 0 then y i else z i ⟨j.1 - 1, by omega⟩
  have hmk_inj : Function.Injective (fun p : Σ y : Fin k → V, Fin k → Fin (k - 1) → V ↦
      mkGrid p.1 p.2) := by
    rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ hEq
    have hy : y₁ = y₂ := funext fun i ↦ by
      have := congrFun (congrFun hEq i) (0 : Fin k); simpa [mkGrid] using this
    subst hy
    have hz : z₁ = z₂ := funext fun i ↦ funext fun j ↦ by
      have := congrFun (congrFun hEq i) ⟨j.1 + 1, by omega⟩; simpa [mkGrid] using this
    exact Sigma.ext rfl (heq_of_eq hz)
  let GridTarget := univ.filter fun a : Fin k → Fin k → V ↦
    Disjoint (absVerts a) U ∧ AbsorbsSet H a S
  have hGrid_ge : ∑ y ∈ Base, #(RowValid y) ≤ #GridTarget := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p ↦ mkGrid p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ hmk_inj h)
    rcases mem_sigma.mp hp with ⟨hyB, hzR⟩
    rcases mem_filter.mp hyB with ⟨_, hy_inj, hy_disj, hy_edge⟩
    rcases mem_filter.mp hzR with ⟨_, hz_inj, hz_pw, hz_disj, hz_edges⟩
    let a := mkGrid p.1 p.2
    have htail_eq : ∀ i : Fin k, absTailSet a i = univ.image (p.2 i) := fun i ↦ by
      ext v; simp only [absTailSet, mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨j, hj0, rfl⟩
        have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        exact ⟨⟨j.1 - 1, by omega⟩, by simp [a, mkGrid, hj0]⟩
      · rintro ⟨j', hj'v⟩
        exact ⟨⟨j'.1 + 1, by omega⟩,
          fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega,
          by simp [a, mkGrid, hj'v]⟩
    have hrow_eq : ∀ i : Fin k, absRowEdge a i = insert (p.1 i) (univ.image (p.2 i)) := fun i ↦ by
      ext v; simp only [absRowEdge, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = 0
        · exact Or.inl (by simp [a, mkGrid, hj])
        · have hj_ne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          exact Or.inr ⟨⟨j.1 - 1, by omega⟩, by simp [a, mkGrid, hj]⟩
      · rintro (rfl | ⟨j', rfl⟩)
        · exact ⟨(0 : Fin k), by simp [a, mkGrid]⟩
        · exact ⟨⟨j'.1 + 1, by omega⟩, by simp [a, mkGrid]⟩
    have hbase_eq : (univ.image fun i : Fin k ↦ a i (0 : Fin k)) = univ.image p.1 := by
      ext v; simp [a, mkGrid]
    have ha_verts : absVerts a = univ.image p.1 ∪ univ.biUnion (fun i ↦ univ.image (p.2 i)) := by
      ext v; simp only [absVerts, mem_image, mem_univ, true_and, Prod.exists,
        mem_union, mem_biUnion]
      constructor
      · rintro ⟨i, j, rfl⟩
        by_cases hj : j = 0
        · exact Or.inl ⟨i, by simp [a, mkGrid, hj]⟩
        · have hj_ne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          exact Or.inr ⟨i, ⟨j.1 - 1, by omega⟩, by simp [a, mkGrid, hj]⟩
      · rintro (⟨i, rfl⟩ | ⟨i, j', rfl⟩)
        · exact ⟨i, (0 : Fin k), by simp [a, mkGrid]⟩
        · exact ⟨i, ⟨j'.1 + 1, by omega⟩, by simp [a, mkGrid]⟩
    have ha_inj : Function.Injective (fun q : Fin k × Fin k ↦ a q.1 q.2) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
      · simp only [a, mkGrid, h1, h2, ↓reduceDIte] at hEq
        exact Prod.ext (hy_inj hEq) (Fin.ext (h1.trans h2.symm))
      · simp only [a, mkGrid, h1, h2, ↓reduceDIte] at hEq
        exfalso; exact disjoint_right.mp (hz_disj i₂)
          (mem_union_right _ (mem_image_of_mem _ (mem_univ i₁)))
          (hEq ▸ mem_image_of_mem _ (mem_univ _))
      · simp only [a, mkGrid, h1, h2, ↓reduceDIte] at hEq
        exfalso; exact disjoint_right.mp (hz_disj i₁)
          (mem_union_right _ (mem_image_of_mem _ (mem_univ i₂)))
          (hEq.symm ▸ mem_image_of_mem _ (mem_univ _))
      · simp only [a, mkGrid, h1, h2, ↓reduceDIte] at hEq
        by_cases hi : i₁ = i₂
        · subst hi
          have hj' := hz_inj i₁ hEq
          have hv : j₁.1 - 1 = j₂.1 - 1 := by simpa using congrArg Fin.val hj'
          have hj1_pos : 0 < j₁.1 := Nat.pos_of_ne_zero h1
          have hj2_pos : 0 < j₂.1 := Nat.pos_of_ne_zero h2
          have hj_val : j₁.1 = j₂.1 := by omega
          exact Prod.ext rfl (Fin.ext hj_val)
        · exfalso
          have hm1 : p.2 i₁ ⟨j₁.1 - 1, by omega⟩ ∈ univ.image (p.2 i₁) :=
            mem_image_of_mem _ (mem_univ _)
          have hm2 : p.2 i₁ ⟨j₁.1 - 1, by omega⟩ ∈ univ.image (p.2 i₂) := by
            rw [hEq]; exact mem_image_of_mem _ (mem_univ _)
          exact disjoint_left.mp (hz_pw i₁ i₂ hi) hm1 hm2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ⟨ha_inj, hbase_eq ▸ hy_edge, fun i ↦ ?_⟩, ?_,
      hS, ⟨xEquiv, xEquiv.injective, fun i ↦ ?_⟩⟩
    · rw [ha_verts, disjoint_union_left]
      refine ⟨disjoint_of_subset_right subset_union_left hy_disj,
        disjoint_left.mpr fun v hv hU' ↦ ?_⟩
      rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact disjoint_left.mp (hz_disj i) hvi (mem_union_left _ (mem_union_left _ hU'))
    · rw [hrow_eq i]; exact (hz_edges i).2
    · rw [ha_verts, disjoint_union_right]
      refine ⟨(disjoint_of_subset_right subset_union_right hy_disj).symm,
        disjoint_right.mpr fun v hv hS' ↦ ?_⟩
      rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact disjoint_left.mp (hz_disj i) hvi (mem_union_left _ (mem_union_right _ hS'))
    · rw [htail_eq i]; exact (hz_edges i).1
  have hsum_r : ∑ y ∈ Base, (3 * γ * (n : ℝ) ^ (k - 1)) ^ k ≤ (#GridTarget : ℝ) :=
    (sum_le_sum fun y hy ↦ hrows_ind y hy).trans (by exact_mod_cast hGrid_ge)
  rw [sum_const, nsmul_eq_mul] at hsum_r
  calc (3 ^ k / 2 : ℝ) * γ ^ k * (n : ℝ) ^ (k * k)
      = ((1 / 2 : ℝ) * (n : ℝ) ^ k) * (3 * γ * (n : ℝ) ^ (k - 1)) ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul]
          have hk_mul : k + (k - 1) * k = k * k := by
            obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [hm, Nat.add_sub_cancel]; ring
          rw [← hk_mul, pow_add]; ring
    _ ≤ (#Base : ℝ) * (3 * γ * (n : ℝ) ^ (k - 1)) ^ k :=
        mul_le_mul_of_nonneg_right (by exact hBase_ge) (by positivity)
    _ ≤ (#GridTarget : ℝ) := hsum_r

end StrongAbsorbing

/-- Membership in `absVerts a` corresponds to occurring as some grid entry `a i j`. -/
theorem mem_absVerts_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {a : Fin k → Fin k → V} {v : V} :
    v ∈ absVerts a ↔ ∃ i j : Fin k, a i j = v := by
  simp [absVerts, Prod.exists]

/-- Every grid entry `a i j` belongs to `absVerts a`. -/
@[simp]
theorem mem_absVerts_self {k : ℕ} {V : Type*} [DecidableEq V]
    (a : Fin k → Fin k → V) (i j : Fin k) :
    a i j ∈ absVerts a :=
  mem_absVerts_iff.mpr ⟨i, j, rfl⟩

end PaperLib.UniformHypergraph
