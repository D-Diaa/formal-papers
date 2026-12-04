module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Combinatorics.ErdosJacksonMauldin

import Mathlib.Analysis.Real.Cardinality

/-!
# Sierpiński–Kuratowski Rectangular Grid Decompositions and Two-Way Mesh Characterizations

This module formalizes the Sierpiński–Kuratowski rectangular product decomposition theorem for
infinite aleph cardinals `ℵ_δ`, Kuratowski's `(n + 2)`-dimensional coordinate-box bound, and the
two-way Erdős–Jackson–Mauldin mesh characterization of `#X ≤ ℵ_{δ + n}`, with concrete
instantiations on `ℕ × ℕ`, `ℝ × ℝ`, `Fin (n + 2) → ℝ`, and `Fin 3 → ℝ`:

1. **Rectangular product bounds and square equivalences (`PaperLib.Set`)**:
   covering `α × β` (`ℵ_δ ≤ #α`) by `A₁ ∪ A₂` with vertical fibers in `A₁` and horizontal fibers
   in `A₂` of size `< ℵ_δ` forces `#β ≤ ℵ_δ` (`PaperLib.Set.card_le_aleph_of_prod_cover_lt_aleph`,
   subset forms `PaperLib.Set.card_le_aleph_of_prod_subset_cover_inter_lt_aleph`,
   `PaperLib.Set.card_le_aleph_of_prod_subset_cover_lt_aleph`, and
   `PaperLib.Set.exists_mem_prod_notMem_union_of_aleph_lt`). Combined with
   `PaperLib.Set.exists_prod_cover_lt_aleph_of_card_le_aleph`, this yields
   `PaperLib.Set.card_le_aleph_iff_exists_prod_cover_lt_aleph` and
   `PaperLib.Set.card_eq_aleph_iff_exists_prod_cover_lt_aleph`.
2. **Concrete `ℕ × ℕ` and `ℝ × ℝ` decompositions (`PaperLib.Set`, `PaperLib.Cardinal`)**:
   explicit finite-fiber diagonal partition on `ℕ × ℕ`
   (`PaperLib.Set.prod_nat_partition_finite_fibers`), single-piece impossibility
   (`PaperLib.Set.not_forall_finite_verticalFiber_univ_nat`,
   `PaperLib.Set.not_forall_finite_horizontalFiber_univ_nat`), Sierpiński's `CH` equivalence on
   `ℝ × ℝ` (`PaperLib.Cardinal.continuumHypothesis_iff_exists_prod_real_countable_fibers`,
   `PaperLib.Cardinal.ContinuumHypothesis.exists_disjoint_prod_real_countable_fibers`), and
   impossibility of two-piece finite-fiber covers
   (`PaperLib.Set.not_exists_prod_cover_finite_fibers`,
   `PaperLib.Set.not_exists_prod_real_finite_fibers`).
3. **Kuratowski coordinate-box bound and two-way mesh characterizations (`PaperLib.Set`,
   `PaperLib.Cardinal`)**:
   `PaperLib.Set.kuratowskiLineFamily X m` on `Fin m → X` is `1`-degree-bounded, locally finite, of
   mesh `2`, and pairwise disjoint under `[Nontrivial X]`. Induction on `n` yields Kuratowski's box
   bound `PaperLib.Set.card_le_aleph_add_of_pi_cover_lt_aleph`, the coordinate-line equivalence
   `PaperLib.Set.card_le_aleph_add_iff_exists_pi_cover_lt_aleph`, the two-way
   Erdős–Jackson–Mauldin characterizations
   `PaperLib.Set.card_le_aleph_add_iff_forall_hasMesh_exists_cover` and
   `PaperLib.Set.card_le_aleph_add_iff_forall_hasMesh_exists_cover_of_isLocallyFiniteHypergraph`,
   and the Euclidean corollaries
   `PaperLib.Cardinal.continuum_le_aleph_iff_exists_pi_real_finite_fibers` and
   `PaperLib.Cardinal.continuumHypothesis_iff_exists_fin_three_real_finite_fibers`.

## Main definitions

- `PaperLib.Set.kuratowskiLineFamily`, `PaperLib.Set.kuratowskiLineFamily_def`,
  `PaperLib.Set.kuratowskiLineFamily_apply`.

## Main results

- `PaperLib.Set.card_le_aleph_of_prod_cover_lt_aleph`,
  `PaperLib.Set.card_le_aleph_of_prod_subset_cover_inter_lt_aleph`,
  `PaperLib.Set.card_le_aleph_of_prod_subset_cover_lt_aleph`,
  `PaperLib.Set.exists_mem_prod_notMem_union_of_aleph_lt`,
  `PaperLib.Set.exists_prod_cover_lt_aleph_of_card_le_aleph`,
  `PaperLib.Set.card_le_aleph_iff_exists_prod_cover_lt_aleph`,
  `PaperLib.Set.card_eq_aleph_iff_exists_prod_cover_lt_aleph`.
- `PaperLib.Set.prod_nat_partition_finite_fibers`,
  `PaperLib.Set.not_forall_finite_verticalFiber_univ_nat`,
  `PaperLib.Set.not_forall_finite_horizontalFiber_univ_nat`,
  `PaperLib.Cardinal.continuumHypothesis_iff_exists_prod_real_countable_fibers`,
  `PaperLib.Cardinal.ContinuumHypothesis.exists_disjoint_prod_real_countable_fibers`,
  `PaperLib.Set.not_exists_prod_cover_finite_fibers`,
  `PaperLib.Set.not_exists_prod_real_finite_fibers`.
- `PaperLib.Set.isDegreeBoundedFamily_one_kuratowskiLineFamily`,
  `PaperLib.Set.isLocallyFiniteHypergraph_kuratowskiLineFamily`,
  `PaperLib.Set.hasMesh_two_kuratowskiLineFamily`,
  `PaperLib.Set.pairwise_disjoint_kuratowskiLineFamily`.
- `PaperLib.Set.card_le_aleph_add_of_pi_cover_lt_aleph`,
  `PaperLib.Set.card_le_aleph_add_iff_exists_pi_cover_lt_aleph`,
  `PaperLib.Set.card_le_aleph_add_iff_forall_hasMesh_exists_cover`,
  `PaperLib.Set.card_le_aleph_add_iff_forall_hasMesh_exists_cover_of_isLocallyFiniteHypergraph`,
  `PaperLib.Cardinal.continuum_le_aleph_iff_exists_pi_real_finite_fibers`,
  `PaperLib.Cardinal.continuumHypothesis_iff_exists_fin_three_real_finite_fibers`.

## References

- P. Komjáth and V. Totik, *Problems and Theorems in Classical Set Theory*, Problem Books in
  Mathematics, Springer, New York, 2006. DOI: 10.1007/0-387-36219-3.
- W. Sierpiński, *Sur quelques propositions concernant la puissance du continu*, Fundamenta
  Mathematicae 38 (1951), no. 1, 1–13. DOI: 10.4064/fm-38-1-1-13.
- C. Kuratowski, *Sur une caractérisation des alephs*, Fundamenta Mathematicae 38 (1951), no. 1,
  14–17. DOI: 10.4064/fm-38-1-14-17.
- P. Erdős, S. Jackson, and R. D. Mauldin, *On infinite partitions of lines and space*, Fundamenta
  Mathematicae 152 (1997), no. 1, 75–95.
-/

public section

open Function
open scoped Cardinal Ordinal

universe u

namespace PaperLib.Set

section RectangularBound

/-- **Sierpiński–Kuratowski Rectangular Grid Bound**: if `α` and `β` are types in the same
universe with `ℵ_δ ≤ #α` and `A₁, A₂ : Set (α × β)` cover `α × β` such that every vertical fiber
`{y : β | (x, y) ∈ A₁}` and every horizontal fiber `{x : α | (x, y) ∈ A₂}` has cardinality
strictly less than `ℵ_δ`, then `#β ≤ ℵ_δ`. -/
theorem card_le_aleph_of_prod_cover_lt_aleph {α β : Type u} (δ : Ordinal.{u})
    (hα : Cardinal.aleph δ ≤ #α) {A₁ A₂ : Set (α × β)} (hcov : A₁ ∪ A₂ = Set.univ)
    (h₁ : ∀ x : α, #{y : β | (x, y) ∈ A₁} < Cardinal.aleph δ)
    (h₂ : ∀ y : β, #{x : α | (x, y) ∈ A₂} < Cardinal.aleph δ) :
    #β ≤ Cardinal.aleph δ := by
  by_contra! hβ
  obtain ⟨U, hU⟩ := Cardinal.le_mk_iff_exists_set.mp hα
  let W : Set β := ⋃ x : U, {y : β | (x.1, y) ∈ A₁}
  have hW_le : #W ≤ Cardinal.aleph δ := by
    calc
      #W ≤ Cardinal.sum (fun x : U ↦ #{y : β | (x.1, y) ∈ A₁}) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : U ↦ Cardinal.aleph δ) :=
        Cardinal.sum_le_sum _ _ fun x ↦ (h₁ x.1).le
      _ = #U * Cardinal.aleph δ := by simp
      _ = Cardinal.aleph δ * Cardinal.aleph δ := by rw [hU]
      _ = Cardinal.aleph δ := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph δ)
  have hW_ne : W ≠ Set.univ := by
    intro hWu
    have hlt : #(Set.univ : Set β) < #(Set.univ : Set β) := by
      calc
        #(Set.univ : Set β) = #W := by rw [hWu]
        _ ≤ Cardinal.aleph δ := hW_le
        _ < #β := hβ
        _ = #(Set.univ : Set β) := Cardinal.mk_univ.symm
    exact lt_irrefl _ hlt
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : β, y₀ ∉ W := by
    by_contra! hall
    exact hW_ne (Set.eq_univ_of_forall hall)
  have hU_sub : U ⊆ {x : α | (x, y₀) ∈ A₂} := by
    intro x hxU
    have hx_not_A₁ : (x, y₀) ∉ A₁ := fun hxA₁ ↦
      hy₀ (Set.mem_iUnion.mpr ⟨⟨x, hxU⟩, hxA₁⟩)
    have hx_mem : (x, y₀) ∈ A₁ ∪ A₂ := hcov.symm ▸ Set.mem_univ (x, y₀)
    exact hx_mem.resolve_left hx_not_A₁
  have hlt : Cardinal.aleph δ < Cardinal.aleph δ := by
    calc
      Cardinal.aleph δ = #U := hU.symm
      _ ≤ #{x : α | (x, y₀) ∈ A₂} := Cardinal.mk_le_mk_of_subset hU_sub
      _ < Cardinal.aleph δ := h₂ y₀
  exact lt_irrefl _ hlt

/-- Subset-restricted rectangular product bound: if `U : Set α` satisfies `ℵ_δ ≤ #U` and
`U ×ˢ V ⊆ A₁ ∪ A₂` such that every restricted vertical fiber `{y : β | y ∈ V ∧ (x, y) ∈ A₁}` for
`x ∈ U` and every restricted horizontal fiber `{x : α | x ∈ U ∧ (x, y) ∈ A₂}` for `y ∈ V` has
cardinality strictly less than `ℵ_δ`, then `#V ≤ ℵ_δ`. -/
theorem card_le_aleph_of_prod_subset_cover_inter_lt_aleph {α β : Type u} (δ : Ordinal.{u})
    {U : Set α} {V : Set β} (hU : Cardinal.aleph δ ≤ #U) {A₁ A₂ : Set (α × β)}
    (hcov : U ×ˢ V ⊆ A₁ ∪ A₂)
    (h₁ : ∀ x ∈ U, #{y : β | y ∈ V ∧ (x, y) ∈ A₁} < Cardinal.aleph δ)
    (h₂ : ∀ y ∈ V, #{x : α | x ∈ U ∧ (x, y) ∈ A₂} < Cardinal.aleph δ) :
    #V ≤ Cardinal.aleph δ := by
  let A₁' : Set (U × V) := {p : U × V | (p.1.1, p.2.1) ∈ A₁}
  let A₂' : Set (U × V) := {p : U × V | (p.1.1, p.2.1) ∈ A₂}
  have hcov' : A₁' ∪ A₂' = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_
    exact hcov ⟨hx, hy⟩
  refine card_le_aleph_of_prod_cover_lt_aleph δ hU hcov' (fun ⟨x, hx⟩ ↦ ?_) (fun ⟨y, hy⟩ ↦ ?_)
  · have hinj : Function.Injective
        (fun z : {y : V | (⟨x, hx⟩, y) ∈ A₁'} ↦
          (⟨z.1.1, z.1.2, z.2⟩ : {y : β | y ∈ V ∧ (x, y) ∈ A₁})) := by
      rintro ⟨⟨z₁, _⟩, _⟩ ⟨⟨z₂, _⟩, _⟩ h
      cases h
      rfl
    exact (Cardinal.mk_le_of_injective hinj).trans_lt (h₁ x hx)
  · have hinj : Function.Injective
        (fun z : {x : U | (x, ⟨y, hy⟩) ∈ A₂'} ↦
          (⟨z.1.1, z.1.2, z.2⟩ : {x : α | x ∈ U ∧ (x, y) ∈ A₂})) := by
      rintro ⟨⟨z₁, _⟩, _⟩ ⟨⟨z₂, _⟩, _⟩ h
      cases h
      rfl
    exact (Cardinal.mk_le_of_injective hinj).trans_lt (h₂ y hy)

/-- Subset rectangular product bound: if `U : Set α` satisfies `ℵ_δ ≤ #U` and `U ×ˢ V ⊆ A₁ ∪ A₂`
such that every vertical fiber `{y : β | (x, y) ∈ A₁}` for `x ∈ U` and every horizontal fiber
`{x : α | (x, y) ∈ A₂}` for `y ∈ V` has cardinality strictly less than `ℵ_δ`, then `#V ≤ ℵ_δ`. -/
theorem card_le_aleph_of_prod_subset_cover_lt_aleph {α β : Type u} (δ : Ordinal.{u})
    {U : Set α} {V : Set β} (hU : Cardinal.aleph δ ≤ #U) {A₁ A₂ : Set (α × β)}
    (hcov : U ×ˢ V ⊆ A₁ ∪ A₂)
    (h₁ : ∀ x ∈ U, #{y : β | (x, y) ∈ A₁} < Cardinal.aleph δ)
    (h₂ : ∀ y ∈ V, #{x : α | (x, y) ∈ A₂} < Cardinal.aleph δ) :
    #V ≤ Cardinal.aleph δ := by
  refine card_le_aleph_of_prod_subset_cover_inter_lt_aleph δ hU hcov
    (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · have hsub : {y : β | y ∈ V ∧ (x, y) ∈ A₁} ⊆ {y : β | (x, y) ∈ A₁} := fun _ h ↦ h.2
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (h₁ x hx)
  · have hsub : {x : α | x ∈ U ∧ (x, y) ∈ A₂} ⊆ {x : α | (x, y) ∈ A₂} := fun _ h ↦ h.2
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (h₂ y hy)

/-- Uncovered-point form of the rectangular product bound: if `ℵ_δ ≤ #U` and `ℵ_δ < #V`, while
every vertical fiber of `A₁` over `U` and every horizontal fiber of `A₂` over `V` has cardinality
strictly less than `ℵ_δ`, then `U ×ˢ V` contains a point `(x, y)` outside `A₁ ∪ A₂`. -/
theorem exists_mem_prod_notMem_union_of_aleph_lt {α β : Type u} (δ : Ordinal.{u})
    {U : Set α} {V : Set β} (hU : Cardinal.aleph δ ≤ #U) (hV : Cardinal.aleph δ < #V)
    {A₁ A₂ : Set (α × β)}
    (h₁ : ∀ x ∈ U, #{y : β | (x, y) ∈ A₁} < Cardinal.aleph δ)
    (h₂ : ∀ y ∈ V, #{x : α | (x, y) ∈ A₂} < Cardinal.aleph δ) :
    ∃ x ∈ U, ∃ y ∈ V, (x, y) ∉ A₁ ∪ A₂ := by
  by_contra! hcov
  have hsub : U ×ˢ V ⊆ A₁ ∪ A₂ := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hcov x hx y hy
  exact hV.not_ge (card_le_aleph_of_prod_subset_cover_lt_aleph δ hU hsub h₁ h₂)

end RectangularBound

section SquareEquivalence

/-- **Sierpiński–Kuratowski Forward Construction**: for every type `X` with `#X ≤ ℵ_δ`, there
exist disjoint sets `A₁, A₂ : Set (X × X)` covering `X × X` such that every vertical fiber
`{y : X | (x, y) ∈ A₁}` and every horizontal fiber `{x : X | (x, y) ∈ A₂}` has cardinality
strictly less than `ℵ_δ`. -/
theorem exists_prod_cover_lt_aleph_of_card_le_aleph {X : Type u} (δ : Ordinal.{u})
    (hX : #X ≤ Cardinal.aleph δ) :
    ∃ A₁ A₂ : Set (X × X), Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = Set.univ ∧
      (∀ x : X, #{y : X | (x, y) ∈ A₁} < Cardinal.aleph δ) ∧
      (∀ y : X, #{x : X | (x, y) ∈ A₂} < Cardinal.aleph δ) := by
  let T : Type u := (Cardinal.aleph δ).ord.ToType
  have hT_mk : #T = Cardinal.aleph δ := Cardinal.mk_ord_toType (Cardinal.aleph δ)
  have hT_ord : Cardinal.ord #T = typeLT T := by
    rw [hT_mk, Ordinal.type_toType]
  obtain ⟨e⟩ := (Cardinal.le_def X T).mp (hX.trans_eq hT_mk.symm)
  refine ⟨{p : X × X | e p.2 ≤ e p.1}, {p : X × X | e p.1 < e p.2}, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun p (hle : e p.2 ≤ e p.1) (hlt : e p.1 < e p.2) ↦
      not_lt_of_ge hle hlt
  · exact Set.eq_univ_of_forall fun p ↦ le_or_gt (e p.2) (e p.1)
  · intro x
    have hpre : {y : X | (x, y) ∈ {p : X × X | e p.2 ≤ e p.1}} = e ⁻¹' Set.Iic (e x) := rfl
    rw [hpre]
    calc
      #(e ⁻¹' Set.Iic (e x)) ≤ #(Set.Iic (e x)) :=
        Cardinal.mk_preimage_of_injective e (Set.Iic (e x)) e.injective
      _ < #T := Cardinal.mk_Iic_lt (e x) hT_ord (hT_mk ▸ Cardinal.aleph0_le_aleph δ)
      _ = Cardinal.aleph δ := hT_mk
  · intro y
    have hpre : {x : X | (x, y) ∈ {p : X × X | e p.1 < e p.2}} = e ⁻¹' Set.Iio (e y) := rfl
    rw [hpre]
    calc
      #(e ⁻¹' Set.Iio (e y)) ≤ #(Set.Iio (e y)) :=
        Cardinal.mk_preimage_of_injective e (Set.Iio (e y)) e.injective
      _ < #T := Cardinal.mk_Iio_lt (e y) hT_ord
      _ = Cardinal.aleph δ := hT_mk

/-- **Sierpiński–Kuratowski Equivalence (`≤ ℵ_δ` Form)**: for any type `X` satisfying `ℵ_δ ≤ #X`,
one has `#X ≤ ℵ_δ` if and only if `X × X` is covered by two sets `A₁, A₂` whose vertical fibers in
`A₁` and horizontal fibers in `A₂` have cardinality strictly less than `ℵ_δ`. -/
theorem card_le_aleph_iff_exists_prod_cover_lt_aleph {X : Type u} (δ : Ordinal.{u})
    (hX : Cardinal.aleph δ ≤ #X) :
    #X ≤ Cardinal.aleph δ ↔
      ∃ A₁ A₂ : Set (X × X), A₁ ∪ A₂ = Set.univ ∧
        (∀ x : X, #{y : X | (x, y) ∈ A₁} < Cardinal.aleph δ) ∧
        (∀ y : X, #{x : X | (x, y) ∈ A₂} < Cardinal.aleph δ) := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨A₁, A₂, -, hcov, h₁, h₂⟩ := exists_prod_cover_lt_aleph_of_card_le_aleph δ hle
    exact ⟨A₁, A₂, hcov, h₁, h₂⟩
  · rintro ⟨A₁, A₂, hcov, h₁, h₂⟩
    exact card_le_aleph_of_prod_cover_lt_aleph δ hX hcov h₁ h₂

/-- **Sierpiński–Kuratowski Equivalence (`= ℵ_δ` Form)**: for any type `X` satisfying `ℵ_δ ≤ #X`,
one has `#X = ℵ_δ` if and only if `X × X` is covered by two sets `A₁, A₂` whose vertical fibers in
`A₁` and horizontal fibers in `A₂` have cardinality strictly less than `ℵ_δ`. -/
theorem card_eq_aleph_iff_exists_prod_cover_lt_aleph {X : Type u} (δ : Ordinal.{u})
    (hX : Cardinal.aleph δ ≤ #X) :
    #X = Cardinal.aleph δ ↔
      ∃ A₁ A₂ : Set (X × X), A₁ ∪ A₂ = Set.univ ∧
        (∀ x : X, #{y : X | (x, y) ∈ A₁} < Cardinal.aleph δ) ∧
        (∀ y : X, #{x : X | (x, y) ∈ A₂} < Cardinal.aleph δ) := by
  rw [← card_le_aleph_iff_exists_prod_cover_lt_aleph δ hX]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle hX⟩

end SquareEquivalence

section ConcreteNatAndFiniteObstructions

/-- Explicit `δ = 0` Sierpiński–Kuratowski partition on `ℕ × ℕ`: the sets
`A₁ = {p : ℕ × ℕ | p.2 ≤ p.1}` and `A₂ = {p : ℕ × ℕ | p.1 < p.2}` are disjoint, cover `ℕ × ℕ`,
and have finite vertical fibers on `A₁` and finite horizontal fibers on `A₂`. -/
theorem prod_nat_partition_finite_fibers :
    Disjoint {p : ℕ × ℕ | p.2 ≤ p.1} {p : ℕ × ℕ | p.1 < p.2} ∧
      {p : ℕ × ℕ | p.2 ≤ p.1} ∪ {p : ℕ × ℕ | p.1 < p.2} = Set.univ ∧
      (∀ a : ℕ, {b : ℕ | (a, b) ∈ {p : ℕ × ℕ | p.2 ≤ p.1}}.Finite) ∧
      (∀ b : ℕ, {a : ℕ | (a, b) ∈ {p : ℕ × ℕ | p.1 < p.2}}.Finite) :=
  ⟨Set.disjoint_left.mpr fun p (hle : p.2 ≤ p.1) (hlt : p.1 < p.2) ↦ not_lt_of_ge hle hlt,
    Set.eq_univ_of_forall fun p ↦ le_or_gt p.2 p.1,
    fun a ↦ Set.finite_Iic a, fun b ↦ Set.finite_Iio b⟩

/-- On `ℕ × ℕ`, the single full-grid piece `Set.univ` does not have finite vertical fibers. -/
theorem not_forall_finite_verticalFiber_univ_nat :
    ¬ ∀ a : ℕ, {b : ℕ | (a, b) ∈ (Set.univ : Set (ℕ × ℕ))}.Finite := by
  intro hfin
  exact Set.infinite_univ (hfin 0)

/-- On `ℕ × ℕ`, the single full-grid piece `Set.univ` does not have finite horizontal fibers. -/
theorem not_forall_finite_horizontalFiber_univ_nat :
    ¬ ∀ b : ℕ, {a : ℕ | (a, b) ∈ (Set.univ : Set (ℕ × ℕ))}.Finite := by
  intro hfin
  exact Set.infinite_univ (hfin 0)

/-- For any infinite type `α` and uncountable type `β` in the same universe, there exist no two
subsets `A₁, A₂ : Set (α × β)` covering `α × β` such that every vertical fiber of `A₁` is finite
and every horizontal fiber of `A₂` is finite. -/
theorem not_exists_prod_cover_finite_fibers {α β : Type u} [Infinite α] [Uncountable β] :
    ¬ ∃ A₁ A₂ : Set (α × β), A₁ ∪ A₂ = Set.univ ∧
      (∀ x : α, {y : β | (x, y) ∈ A₁}.Finite) ∧
      (∀ y : β, {x : α | (x, y) ∈ A₂}.Finite) := by
  rintro ⟨A₁, A₂, hcov, h₁, h₂⟩
  have hα : Cardinal.aleph 0 ≤ #α := by
    rw [Cardinal.aleph_zero]
    exact Cardinal.aleph0_le_mk α
  have hβ_le : #β ≤ Cardinal.aleph 0 :=
    card_le_aleph_of_prod_cover_lt_aleph 0 hα hcov
      (fun x ↦ by
        rw [Cardinal.aleph_zero]
        exact Cardinal.lt_aleph0_iff_set_finite.mpr (h₁ x))
      (fun y ↦ by
        rw [Cardinal.aleph_zero]
        exact Cardinal.lt_aleph0_iff_set_finite.mpr (h₂ y))
  rw [Cardinal.aleph_zero] at hβ_le
  exact (Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable β›).not_ge hβ_le

/-- On `ℝ × ℝ`, there exist no two subsets `A₁, A₂ : Set (ℝ × ℝ)` covering `ℝ × ℝ` such that every
vertical fiber of `A₁` is finite and every horizontal fiber of `A₂` is finite. -/
theorem not_exists_prod_real_finite_fibers :
    ¬ ∃ A₁ A₂ : Set (ℝ × ℝ), A₁ ∪ A₂ = Set.univ ∧
      (∀ x : ℝ, {y : ℝ | (x, y) ∈ A₁}.Finite) ∧
      (∀ y : ℝ, {x : ℝ | (x, y) ∈ A₂}.Finite) :=
  not_exists_prod_cover_finite_fibers

end ConcreteNatAndFiniteObstructions

section KuratowskiBoxAndMeshEquivalence

/-- The `m`-indexed family of axis-parallel coordinate lines on `Fin m → X`, where the `i`-th
collection consists of all lines `{x : Fin m → X | ∀ j, j ≠ i → x j = c j}` obtained by fixing
every coordinate outside `i`. -/
def kuratowskiLineFamily (X : Type u) (m : ℕ) : Fin m → Set (Set (Fin m → X)) :=
  fun i ↦ Set.range fun c : Fin m → X ↦ {x : Fin m → X | ∀ j, j ≠ i → x j = c j}

/-- Definitional equality unfolding `PaperLib.Set.kuratowskiLineFamily`. -/
theorem kuratowskiLineFamily_def (X : Type u) (m : ℕ) :
    kuratowskiLineFamily X m =
      fun i ↦ Set.range fun c : Fin m → X ↦ {x : Fin m → X | ∀ j, j ≠ i → x j = c j} := by
  rfl

/-- Evaluation of `PaperLib.Set.kuratowskiLineFamily` at a coordinate index `i`. -/
@[simp, grind =]
theorem kuratowskiLineFamily_apply (X : Type u) (m : ℕ) (i : Fin m) :
    kuratowskiLineFamily X m i =
      Set.range fun c : Fin m → X ↦ {x : Fin m → X | ∀ j, j ≠ i → x j = c j} := by
  rfl

/-- The axis-parallel coordinate-line family `PaperLib.Set.kuratowskiLineFamily X m` is
`1`-degree-bounded: every point `x₀ : Fin m → X` lies on at most one coordinate line in each
direction `i : Fin m`. -/
theorem isDegreeBoundedFamily_one_kuratowskiLineFamily (X : Type u) (m : ℕ) :
    IsDegreeBoundedFamily 1 (kuratowskiLineFamily X m) := by
  rw [isDegreeBoundedFamily_iff]
  refine ⟨le_rfl, fun F hF ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hF
  refine (Set.finite_range (fun i : Fin m ↦
      (i, {x : Fin m → X | ∀ j, j ≠ i → x j = x₀ j}))).subset ?_
  rintro ⟨i, H⟩ ⟨⟨c, hc⟩, hsub⟩
  dsimp only at hc hsub; subst hc
  have hx₀ : ∀ j, j ≠ i → x₀ j = c j := hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self x₀))
  exact ⟨i, Prod.ext rfl (Set.ext fun x ↦
    forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hx₀ j hj])⟩

/-- The axis-parallel coordinate-line family `PaperLib.Set.kuratowskiLineFamily X m` is locally
finite. -/
theorem isLocallyFiniteHypergraph_kuratowskiLineFamily (X : Type u) (m : ℕ) :
    IsLocallyFiniteHypergraph (kuratowskiLineFamily X m) :=
  (isDegreeBoundedFamily_one_kuratowskiLineFamily X m).isLocallyFiniteHypergraph

/-- The axis-parallel coordinate-line family `PaperLib.Set.kuratowskiLineFamily X m` has mesh `2`:
any two lines in distinct coordinate directions intersect in at most a single point. -/
theorem hasMesh_two_kuratowskiLineFamily (X : Type u) (m : ℕ) :
    HasMesh 2 (kuratowskiLineFamily X m) := by
  rw [hasMesh_two_iff, hasFiniteTupleIntersections_iff]
  refine ⟨by omega, fun σ hσ H hH ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := hH 0
  obtain ⟨c₁, hc₁⟩ := hH 1
  refine (Set.finite_singleton (Function.update c₀ (σ 0) (c₁ (σ 0)))).subset fun x hx ↦ ?_
  have hx0 : x ∈ H 0 := Set.mem_iInter.mp hx 0
  have hx1 : x ∈ H 1 := Set.mem_iInter.mp hx 1
  rw [← hc₀] at hx0; rw [← hc₁] at hx1
  refine Set.mem_singleton_iff.mpr (funext fun j ↦ ?_)
  by_cases hj : j = σ 0
  · subst hj; rw [Function.update_self]; exact hx1 (σ 0) (hσ.ne (by decide))
  · rw [Function.update_of_ne hj]; exact hx0 j hj

/-- When `X` has at least two distinct elements, the coordinate-line collections
`PaperLib.Set.kuratowskiLineFamily X m i` for distinct directions `i : Fin m` are pairwise
disjoint. -/
theorem pairwise_disjoint_kuratowskiLineFamily (X : Type u) [Nontrivial X] (m : ℕ) :
    Pairwise (Disjoint on kuratowskiLineFamily X m) := by
  intro i₁ i₂ hne
  refine Set.disjoint_left.mpr fun H ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_
  dsimp only at hc₁ hc₂
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have hu_mem : Function.update c₁ i₁ u ∈ H := hc₁ ▸ fun j hj ↦ Function.update_of_ne hj u c₁
  have hv_mem : Function.update c₁ i₁ v ∈ H := hc₁ ▸ fun j hj ↦ Function.update_of_ne hj v c₁
  rw [← hc₂] at hu_mem hv_mem
  have hu_eq : u = c₂ i₁ := by simpa only [Function.update_self] using hu_mem i₁ hne
  have hv_eq : v = c₂ i₁ := by simpa only [Function.update_self] using hv_mem i₁ hne
  exact huv (hu_eq.trans hv_eq.symm)

private lemma mk_pi_fin_le_of_le :
    ∀ (m : ℕ) {β : Fin m → Type u} {μ : Cardinal.{u}},
      ℵ₀ ≤ μ → (∀ k, #(β k) ≤ μ) → #(∀ k, β k) ≤ μ
  | 0, β, _, hμ, _ =>
      (Cardinal.mk_eq_one (∀ k : Fin 0, β k)).trans_le (Cardinal.one_le_aleph0.trans hμ)
  | m + 1, β, _, hμ, hβ => by
      let e : (∀ k : Fin (m + 1), β k) ≃ β 0 × (∀ k : Fin m, β k.succ) :=
        ⟨fun f ↦ (f 0, fun k ↦ f k.succ), fun p ↦ Fin.cases p.1 p.2,
          fun f ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k, fun _ ↦ rfl⟩
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        ← Cardinal.mul_eq_self hμ]
      exact mul_le_mul' (hβ 0) (mk_pi_fin_le_of_le m hμ fun k ↦ hβ k.succ)

/-- **Kuratowski's `(n + 2)`-Dimensional Rectangular Box Bound**: for every ordinal `δ`, integer
`n ≥ 0`, and family `Y : Fin (n + 2) → Type u` satisfying `ℵ_{δ + i} ≤ #(Y i.castSucc)` for all
`i : Fin (n + 1)`, if `A : Fin (n + 2) → Set (∀ i, Y i)` covers `∀ i, Y i` and every axis-parallel
coordinate fiber `{t : Y i | Function.update x i t ∈ A i}` has cardinality strictly less than
`ℵ_δ`, then `#(Y (Fin.last (n + 1))) ≤ ℵ_{δ + n}`. -/
theorem card_le_aleph_add_of_pi_cover_lt_aleph (δ : Ordinal.{u}) (n : ℕ)
    {Y : Fin (n + 2) → Type u}
    (hY : ∀ i : Fin (n + 1), Cardinal.aleph (δ + (i : ℕ)) ≤ #(Y i.castSucc))
    {A : Fin (n + 2) → Set (∀ i, Y i)} (hcov : (⋃ i, A i) = Set.univ)
    (hfib : ∀ (i : Fin (n + 2)) (x : ∀ j, Y j),
      #{t : Y i | Function.update x i t ∈ A i} < Cardinal.aleph δ) :
    #(Y (Fin.last (n + 1))) ≤ Cardinal.aleph (δ + n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    change #(Y 1) ≤ Cardinal.aleph δ
    rcases isEmpty_or_nonempty (Y 1) with hemp | hne1
    · simp
    · obtain ⟨y₀⟩ := hne1
      have hY0 : Cardinal.aleph δ ≤ #(Y 0) := by
        simpa only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.castSucc_zero] using hY 0
      obtain ⟨x₀⟩ : Nonempty (Y 0) :=
        Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph_pos δ).trans_le hY0).ne'
      let pairVec : Y 0 → Y 1 → (∀ i : Fin 2, Y i) := fun u v ↦ fun | ⟨0, _⟩ => u | ⟨1, _⟩ => v
      let A₁ : Set (Y 0 × Y 1) := {p | pairVec p.1 p.2 ∈ A 1}
      let A₂ : Set (Y 0 × Y 1) := {p | pairVec p.1 p.2 ∈ A 0}
      have hcov' : A₁ ∪ A₂ = Set.univ := Set.eq_univ_of_forall fun ⟨u, v⟩ ↦ by
        obtain ⟨⟨_ | _ | k, hk⟩, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (pairVec u v))
        · exact Or.inr hi
        · exact Or.inl hi
        · omega
      refine card_le_aleph_of_prod_cover_lt_aleph δ hY0 hcov' (fun u ↦ ?_) (fun v ↦ ?_)
      · have heq : {y : Y 1 | (u, y) ∈ A₁} =
            {t : Y 1 | Function.update (pairVec u y₀) 1 t ∈ A 1} := Set.ext fun y ↦ by
          have hup : Function.update (pairVec u y₀) 1 y = pairVec u y := by
            funext i; rcases i with ⟨_ | _ | k, hk⟩
            · exact Function.update_of_ne (fun h ↦ absurd (congrArg Fin.val h) (by simp)) y _
            · exact Function.update_self 1 y (pairVec u y₀)
            · omega
          exact Iff.of_eq (congrArg (· ∈ A 1) hup.symm)
        simpa only [heq] using hfib 1 (pairVec u y₀)
      · have heq : {x : Y 0 | (x, v) ∈ A₂} =
            {t : Y 0 | Function.update (pairVec x₀ v) 0 t ∈ A 0} := Set.ext fun x ↦ by
          have hup : Function.update (pairVec x₀ v) 0 x = pairVec x v := by
            funext i; rcases i with ⟨_ | _ | k, hk⟩
            · exact Function.update_self 0 x (pairVec x₀ v)
            · exact Function.update_of_ne (fun h ↦ absurd (congrArg Fin.val h) (by simp)) x _
            · omega
          exact Iff.of_eq (congrArg (· ∈ A 0) hup.symm)
        simpa only [heq] using hfib 0 (pairVec x₀ v)
  | succ n ih =>
    by_contra! hgt
    let μ : Cardinal.{u} := Cardinal.aleph (δ + (n + 1 : ℕ))
    have hμ_inf : ℵ₀ ≤ μ := Cardinal.aleph0_le_aleph _
    have hδ_le_μ : Cardinal.aleph δ ≤ μ := Cardinal.aleph_le_aleph.mpr le_self_add
    obtain ⟨z_def⟩ : Nonempty (Y (Fin.last (n + 2))) :=
      Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans_le hμ_inf).trans hgt).ne'
    choose S hS using fun i : Fin (n + 2) ↦ Cardinal.le_mk_iff_exists_set.mp (hY i)
    let P : Type u := ∀ i : Fin (n + 2), S i
    have hP_le : #P ≤ μ := mk_pi_fin_le_of_le (n + 2) hμ_inf fun i ↦ (hS i).trans_le
      (Cardinal.aleph_le_aleph.mpr (add_le_add_right (Nat.cast_le.mpr (by omega)) δ))
    let extVec : P → Y (Fin.last (n + 2)) → (∀ j : Fin (n + 3), Y j) :=
      fun q z ↦ Fin.lastCases z (fun i ↦ (q i).1)
    let W : Set (Y (Fin.last (n + 2))) :=
      ⋃ q : P, {t : Y (Fin.last (n + 2)) |
        Function.update (extVec q z_def) (Fin.last (n + 2)) t ∈ A (Fin.last (n + 2))}
    have hW_le : #W ≤ μ := by
      calc
        #W ≤ Cardinal.sum (fun q : P ↦ #{t : Y (Fin.last (n + 2)) |
              Function.update (extVec q z_def) (Fin.last (n + 2)) t ∈ A (Fin.last (n + 2))}) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : P ↦ μ) := Cardinal.sum_le_sum _ _ fun q ↦
            (hfib (Fin.last (n + 2)) (extVec q z_def)).le.trans hδ_le_μ
        _ = #P * μ := by simp
        _ ≤ μ * μ := mul_le_mul' hP_le le_rfl
        _ = μ := Cardinal.mul_eq_self hμ_inf
    have hW_lt : #W < #(Set.univ : Set (Y (Fin.last (n + 2)))) :=
      hW_le.trans_lt (hgt.trans_eq Cardinal.mk_univ.symm)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Y (Fin.last (n + 2)), z₀ ∉ W := by
      by_contra! hall
      exact (Set.eq_univ_of_forall hall ▸ hW_lt).false
    have hz₀_notMem : ∀ q : P, extVec q z₀ ∉ A (Fin.last (n + 2)) := fun q hmem ↦ by
      refine hz₀ (Set.mem_iUnion.mpr ⟨q, ?_⟩)
      have hup : Function.update (extVec q z_def) (Fin.last (n + 2)) z₀ = extVec q z₀ := by
        funext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [extVec]
        · rw [Function.update_of_ne (Fin.castSucc_ne_last i)]; simp [extVec]
      change Function.update (extVec q z_def) (Fin.last (n + 2)) z₀ ∈ A (Fin.last (n + 2))
      rwa [hup]
    let B : Fin (n + 2) → Set P := fun i ↦ {q : P | extVec q z₀ ∈ A i.castSucc}
    have hB_cov : (⋃ i : Fin (n + 2), B i) = Set.univ := Set.eq_univ_of_forall fun q ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (extVec q z₀))
      exact Fin.lastCases (fun hlast ↦ (hz₀_notMem q hlast).elim)
        (fun i hi ↦ Set.mem_iUnion.mpr ⟨i, hi⟩) k hk
    have hS_ih : ∀ i : Fin (n + 1), Cardinal.aleph (δ + (i : ℕ)) ≤ #(S i.castSucc) := fun i ↦ by
      rw [hS i.castSucc, Fin.val_castSucc]
    have hB_fib : ∀ (i : Fin (n + 2)) (q : P),
        #{t : S i | Function.update q i t ∈ B i} < Cardinal.aleph δ := fun i q ↦ by
      have hmem_map : ∀ t : S i, Function.update q i t ∈ B i →
          Function.update (extVec q z₀) i.castSucc t.1 ∈ A i.castSucc := fun t ht ↦ by
        have ht' : extVec (Function.update q i t) z₀ ∈ A i.castSucc := ht
        have hup : extVec (Function.update q i t) z₀ =
            Function.update (extVec q z₀) i.castSucc t.1 := by
          funext k
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]; simp [extVec]
          · by_cases hji : j = i
            · subst hji; simp [extVec]
            · rw [Function.update_of_ne (Fin.castSucc_inj.not.mpr hji)]
              simp [extVec, Function.update_of_ne hji]
        rwa [hup] at ht'
      have hinj : Injective
          (fun w : {t : S i | Function.update q i t ∈ B i} ↦
            (⟨w.1.1, hmem_map w.1 w.2⟩ :
              {u : Y i.castSucc | Function.update (extVec q z₀) i.castSucc u ∈ A i.castSucc})) := by
        rintro ⟨⟨t₁, _⟩, _⟩ ⟨⟨t₂, _⟩, _⟩ h; cases h; rfl
      exact (Cardinal.mk_le_of_injective hinj).trans_lt (hfib i.castSucc (extVec q z₀))
    have hle_last := ih hS_ih hB_cov hB_fib
    rw [hS (Fin.last (n + 1)), Fin.val_last] at hle_last
    have hlt_ord : δ + (n : Ordinal.{u}) < δ + ((n + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add_one, ← add_assoc]
      exact Order.lt_succ (δ + n)
    exact (Cardinal.aleph_lt_aleph.mpr hlt_ord).not_ge hle_last

/-- **Coordinate-Line Characterization on `Fin (n + 2) → X`**: for every type `X`, ordinal `δ`, and
integer `n ≥ 0`, `#X ≤ ℵ_{δ + n}` holds if and only if `Fin (n + 2) → X` admits an `(n + 2)`-piece
covering whose axis-parallel coordinate-line fibers have cardinality strictly less than `ℵ_δ`. -/
theorem card_le_aleph_add_iff_exists_pi_cover_lt_aleph {X : Type u} (δ : Ordinal.{u}) (n : ℕ) :
    #X ≤ Cardinal.aleph (δ + n) ↔
      ∃ A : Fin (n + 2) → Set (Fin (n + 2) → X),
        (⋃ i, A i) = Set.univ ∧
        ∀ (i : Fin (n + 2)) (x : Fin (n + 2) → X),
          #{t : X | Function.update x i t ∈ A i} < Cardinal.aleph δ := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hpi : #(Fin (n + 2) → X) ≤ Cardinal.aleph (δ + n) :=
      mk_pi_fin_le_of_le (n + 2) (Cardinal.aleph0_le_aleph _) fun _ ↦ hX
    have hN : (n + 1) * (2 - 1) + 1 = n + 2 := by omega
    let ℋ' : Fin ((n + 1) * (2 - 1) + 1) → Set (Set (Fin (n + 2) → X)) :=
      kuratowskiLineFamily X (n + 2) ∘ Fin.cast hN
    have hloc' : IsLocallyFiniteHypergraph ℋ' :=
      (isLocallyFiniteHypergraph_kuratowskiLineFamily X (n + 2)).comp_injective
        (Fin.cast_injective hN)
    have hmesh' : HasMesh 2 ℋ' := hasMesh_two_iff.mpr
      ((hasMesh_two_iff.mp (hasMesh_two_kuratowskiLineFamily X (n + 2))).comp_injective
        (Fin.cast_injective hN))
    obtain ⟨A', hcov', hlt'⟩ :=
      exists_cover_card_inter_lt_aleph_of_hasMesh δ n 2 hpi ℋ' hloc' hmesh'
    refine ⟨fun i ↦ A' (Fin.cast hN.symm i), Set.eq_univ_of_forall fun x ↦ ?_, fun i x ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov' ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨Fin.cast hN j, by simpa using hj⟩
    · let Hx : Set (Fin (n + 2) → X) := {y : Fin (n + 2) → X | ∀ j, j ≠ i → y j = x j}
      have hHx_mem : Hx ∈ ℋ' (Fin.cast hN.symm i) := by
        simpa [ℋ'] using (⟨x, rfl⟩ : Hx ∈ kuratowskiLineFamily X (n + 2) i)
      have hinj : Injective
          (fun w : {t : X | Function.update x i t ∈ A' (Fin.cast hN.symm i)} ↦
            (⟨Function.update x i w.1,
              ⟨fun j hj ↦ Function.update_of_ne hj w.1 x, w.2⟩⟩ :
              (Hx ∩ A' (Fin.cast hN.symm i) : Set (Fin (n + 2) → X)))) := by
        rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
        have hfun : Function.update x i t₁ = Function.update x i t₂ := congrArg Subtype.val h
        exact Subtype.ext (by simpa only [Function.update_self] using congrFun hfun i)
      exact (Cardinal.mk_le_of_injective hinj).trans_lt (hlt' (Fin.cast hN.symm i) Hx hHx_mem)
  · rintro ⟨A, hcov, hfib⟩
    by_contra! hgt
    have hY : ∀ i : Fin (n + 1), Cardinal.aleph (δ + (i : ℕ)) ≤ #X := fun i ↦
      (Cardinal.aleph_le_aleph.mpr
        (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) δ)).trans hgt.le
    exact hgt.not_ge (card_le_aleph_add_of_pi_cover_lt_aleph δ n hY hcov hfib)

/-- **Two-Way Erdős–Jackson–Mauldin Mesh Characterization** (pairwise-disjoint form): for every
type `X`, ordinal `δ`, and integer `n ≥ 0`, `#X ≤ ℵ_{δ + n}` holds if and only if for every
integer `r ≥ 2` and every pairwise disjoint locally finite family
`ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X)` of mesh `r`, there exists a covering
`⋃ i, A i = Set.univ` with `#(H ∩ A i) < ℵ_δ` for every `i` and every `H ∈ ℋ i`. -/
theorem card_le_aleph_add_iff_forall_hasMesh_exists_cover
    {X : Type u} (δ : Ordinal.{u}) (n : ℕ) :
    #X ≤ Cardinal.aleph (δ + n) ↔
      ∀ (r : ℕ), 2 ≤ r →
        ∀ (ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X)),
          Pairwise (Disjoint on ℋ) →
          IsLocallyFiniteHypergraph ℋ →
          HasMesh r ℋ →
          ∃ A : Fin ((n + 1) * (r - 1) + 1) → Set X,
            (⋃ i, A i) = Set.univ ∧
            ∀ (i : Fin ((n + 1) * (r - 1) + 1)) (H : Set X),
              H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ := by
  refine ⟨fun hX r hr ℋ _ hloc hm ↦
      exists_cover_card_inter_lt_aleph_of_hasFiniteTupleIntersections
        δ n r hr hX ℋ hloc hm.hasFiniteTupleIntersections,
    fun hall ↦ ?_⟩
  by_contra! hgt
  have hX_inf_card : ℵ₀ ≤ #X := (Cardinal.aleph0_le_aleph _).trans hgt.le
  have hinf : Infinite X := Cardinal.infinite_iff.mpr hX_inf_card
  have hpi_eq : #(Fin (n + 2) → X) = #X := le_antisymm
    (mk_pi_fin_le_of_le (n + 2) hX_inf_card fun _ ↦ le_rfl)
    (Cardinal.mk_le_of_injective (f := fun x : X ↦ fun _ : Fin (n + 2) ↦ x)
      fun x₁ x₂ h ↦ congrFun h 0)
  obtain ⟨e⟩ := Cardinal.eq.mp hpi_eq
  have hN : (n + 1) * (2 - 1) + 1 = n + 2 := by omega
  let ℋ₀ : Fin ((n + 1) * (2 - 1) + 1) → Set (Set (Fin (n + 2) → X)) :=
    kuratowskiLineFamily X (n + 2) ∘ Fin.cast hN
  let ℋ : Fin ((n + 1) * (2 - 1) + 1) → Set (Set X) :=
    fun j ↦ (fun H ↦ e.symm ⁻¹' H) '' ℋ₀ j
  have hdisj : Pairwise (Disjoint on ℋ) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨H₁, hH₁, rfl⟩ ⟨H₂, hH₂, hEq⟩
    have hH_eq : H₁ = H₂ := e.symm.surjective.preimage_injective hEq.symm
    subst hH_eq
    exact Set.disjoint_left.mp
      (pairwise_disjoint_kuratowskiLineFamily X (n + 2) ((Fin.cast_injective hN).ne hne)) hH₁ hH₂
  have hloc : IsLocallyFiniteHypergraph ℋ :=
    ((isLocallyFiniteHypergraph_kuratowskiLineFamily X (n + 2)).comp_injective
      (Fin.cast_injective hN)).preimage_image e.symm.injective
  have hmesh : HasMesh 2 ℋ := hasMesh_two_iff.mpr
    (((hasMesh_two_iff.mp (hasMesh_two_kuratowskiLineFamily X (n + 2))).comp_injective
      (Fin.cast_injective hN)).preimage_image e.symm.injective)
  obtain ⟨B, hBcov, hBlt⟩ := hall 2 le_rfl ℋ hdisj hloc hmesh
  let A : Fin (n + 2) → Set (Fin (n + 2) → X) := fun i ↦ e ⁻¹' B (Fin.cast hN.symm i)
  have hAcov : (⋃ i, A i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hBcov ▸ Set.mem_univ (e x))
    exact Set.mem_iUnion.mpr ⟨Fin.cast hN j, by simpa [A] using hj⟩
  have hAfib : ∀ (i : Fin (n + 2)) (x : Fin (n + 2) → X),
      #{t : X | Function.update x i t ∈ A i} < Cardinal.aleph δ := fun i x ↦ by
    let j : Fin ((n + 1) * (2 - 1) + 1) := Fin.cast hN.symm i
    let Hx : Set (Fin (n + 2) → X) := {y : Fin (n + 2) → X | ∀ k, k ≠ i → y k = x k}
    have hHx_mem : Hx ∈ ℋ₀ j := by
      simpa [ℋ₀, j] using (⟨x, rfl⟩ : Hx ∈ kuratowskiLineFamily X (n + 2) i)
    let Kx : Set X := e.symm ⁻¹' Hx
    have hinj : Injective
        (fun w : {t : X | Function.update x i t ∈ A i} ↦
          (⟨e (Function.update x i w.1),
            ⟨by simpa [Kx, Hx] using fun k hk ↦ Function.update_of_ne hk w.1 x, w.2⟩⟩ :
            (Kx ∩ B j : Set X))) := by
      rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
      have hfun : Function.update x i t₁ = Function.update x i t₂ :=
        e.injective (congrArg Subtype.val h)
      exact Subtype.ext (by simpa only [Function.update_self] using congrFun hfun i)
    exact (Cardinal.mk_le_of_injective hinj).trans_lt (hBlt j Kx ⟨Hx, hHx_mem, rfl⟩)
  exact hgt.not_ge ((card_le_aleph_add_iff_exists_pi_cover_lt_aleph δ n).mpr ⟨A, hAcov, hAfib⟩)

/-- **Two-Way Erdős–Jackson–Mauldin Mesh Characterization** (general locally finite form): for
every type `X`, ordinal `δ`, and integer `n ≥ 0`, `#X ≤ ℵ_{δ + n}` holds if and only if for every
integer `r ≥ 2` and every locally finite family `ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X)` of
mesh `r`, there exists a covering `⋃ i, A i = Set.univ` with `#(H ∩ A i) < ℵ_δ` for every `i` and
every `H ∈ ℋ i`. -/
theorem card_le_aleph_add_iff_forall_hasMesh_exists_cover_of_isLocallyFiniteHypergraph
    {X : Type u} (δ : Ordinal.{u}) (n : ℕ) :
    #X ≤ Cardinal.aleph (δ + n) ↔
      ∀ (r : ℕ), 2 ≤ r →
        ∀ (ℋ : Fin ((n + 1) * (r - 1) + 1) → Set (Set X)),
          IsLocallyFiniteHypergraph ℋ →
          HasMesh r ℋ →
          ∃ A : Fin ((n + 1) * (r - 1) + 1) → Set X,
            (⋃ i, A i) = Set.univ ∧
            ∀ (i : Fin ((n + 1) * (r - 1) + 1)) (H : Set X),
              H ∈ ℋ i → #(H ∩ A i : Set X) < Cardinal.aleph δ := by
  refine ⟨fun hX r hr ℋ hloc hm ↦
      exists_cover_card_inter_lt_aleph_of_hasFiniteTupleIntersections
        δ n r hr hX ℋ hloc hm.hasFiniteTupleIntersections,
    fun hall ↦ (card_le_aleph_add_iff_forall_hasMesh_exists_cover δ n).mpr
      fun r hr ℋ _ hloc hm ↦ hall r hr ℋ hloc hm⟩

end KuratowskiBoxAndMeshEquivalence

end PaperLib.Set

namespace PaperLib.Cardinal

/-- **Sierpiński's Planar Decomposition Characterization of `CH` (1919)**: the Continuum Hypothesis
`2 ^ ℵ₀ = ℵ₁` holds if and only if `ℝ × ℝ` can be covered by two sets `A₁, A₂ : Set (ℝ × ℝ)` such
that every vertical fiber `{y : ℝ | (x, y) ∈ A₁}` and every horizontal fiber
`{x : ℝ | (x, y) ∈ A₂}` is countable. -/
theorem continuumHypothesis_iff_exists_prod_real_countable_fibers :
    Cardinal.ContinuumHypothesis ↔
      ∃ A₁ A₂ : Set (ℝ × ℝ), A₁ ∪ A₂ = Set.univ ∧
        (∀ x : ℝ, {y : ℝ | (x, y) ∈ A₁}.Countable) ∧
        (∀ y : ℝ, {x : ℝ | (x, y) ∈ A₂}.Countable) := by
  have h_aleph1_le : Cardinal.aleph 1 ≤ #ℝ := by
    rw [Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  rw [Cardinal.continuumHypothesis_iff, ← Cardinal.mk_real,
    PaperLib.Set.card_eq_aleph_iff_exists_prod_cover_lt_aleph 1 h_aleph1_le]
  refine exists_congr fun A₁ ↦ exists_congr fun A₂ ↦ and_congr_right fun _ ↦ ?_
  have hcnt : ∀ S : Set ℝ, #S < Cardinal.aleph 1 ↔ S.Countable := fun S ↦
    Cardinal.lt_aleph_one_iff.trans Cardinal.le_aleph0_iff_set_countable
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ (hcnt _).mp (h₁ x), fun y ↦ (hcnt _).mp (h₂ y)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ (hcnt _).mpr (h₁ x), fun y ↦ (hcnt _).mpr (h₂ y)⟩⟩

/-- Under `Cardinal.ContinuumHypothesis`, `ℝ × ℝ` admits a *disjoint* two-piece covering whose
vertical fibers on the first piece and horizontal fibers on the second piece are countable. -/
theorem ContinuumHypothesis.exists_disjoint_prod_real_countable_fibers
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ A₁ A₂ : Set (ℝ × ℝ), Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = Set.univ ∧
      (∀ x : ℝ, {y : ℝ | (x, y) ∈ A₁}.Countable) ∧
      (∀ y : ℝ, {x : ℝ | (x, y) ∈ A₂}.Countable) := by
  have h_le : #ℝ ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_real, Cardinal.continuumHypothesis_iff.mp hCH]
  obtain ⟨A₁, A₂, hdisj, hcov, h₁, h₂⟩ :=
    PaperLib.Set.exists_prod_cover_lt_aleph_of_card_le_aleph 1 h_le
  have hcnt : ∀ S : Set ℝ, #S < Cardinal.aleph 1 ↔ S.Countable := fun S ↦
    Cardinal.lt_aleph_one_iff.trans Cardinal.le_aleph0_iff_set_countable
  exact ⟨A₁, A₂, hdisj, hcov, fun x ↦ (hcnt _).mp (h₁ x), fun y ↦ (hcnt _).mp (h₂ y)⟩

/-- **Kuratowski's Euclidean Coordinate-Line Characterization of `2 ^ ℵ₀ ≤ ℵ_n` (1951)**: for
every integer `n ≥ 0`, `2 ^ ℵ₀ ≤ ℵ_n` holds if and only if `Fin (n + 2) → ℝ` admits an
`(n + 2)`-piece covering whose axis-parallel coordinate-line fibers are finite. -/
theorem continuum_le_aleph_iff_exists_pi_real_finite_fibers (n : ℕ) :
    (2 : Cardinal.{u}) ^ ℵ₀ ≤ Cardinal.aleph n ↔
      ∃ A : Fin (n + 2) → Set (Fin (n + 2) → ℝ),
        (⋃ i, A i) = Set.univ ∧
        ∀ (i : Fin (n + 2)) (x : Fin (n + 2) → ℝ),
          {t : ℝ | Function.update x i t ∈ A i}.Finite := by
  have hlift : ((2 : Cardinal.{u}) ^ ℵ₀ ≤ Cardinal.aleph (n : Ordinal.{u})) ↔
      ((2 : Cardinal.{0}) ^ ℵ₀ ≤ Cardinal.aleph (n : Ordinal.{0})) := by
    rw [← Cardinal.lift_le.{u, 0}]
    simp [Cardinal.lift_aleph]
  have hreal : (2 : Cardinal.{0}) ^ ℵ₀ = #ℝ := by
    rw [Cardinal.mk_real, Cardinal.two_power_aleph0]
  have haleph : Cardinal.aleph (n : Ordinal.{0}) = Cardinal.aleph (0 + (n : Ordinal.{0})) := by
    rw [zero_add]
  rw [hlift, hreal, haleph, PaperLib.Set.card_le_aleph_add_iff_exists_pi_cover_lt_aleph 0 n]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun x ↦ ?_
  rw [Cardinal.aleph_zero]
  exact Cardinal.lt_aleph0_iff_set_finite

/-- **Sierpiński's Three-Dimensional Coordinate-Line Characterization of `CH` (1951)**: the
Continuum Hypothesis `2 ^ ℵ₀ = ℵ₁` holds if and only if `Fin 3 → ℝ` admits a three-piece covering
whose axis-parallel coordinate-line fibers are finite. -/
theorem continuumHypothesis_iff_exists_fin_three_real_finite_fibers :
    Cardinal.ContinuumHypothesis ↔
      ∃ A : Fin 3 → Set (Fin 3 → ℝ),
        (⋃ i, A i) = Set.univ ∧
        ∀ (i : Fin 3) (x : Fin 3 → ℝ),
          {t : ℝ | Function.update x i t ∈ A i}.Finite := by
  have hch : Cardinal.ContinuumHypothesis ↔ (2 : Cardinal.{0}) ^ ℵ₀ ≤ Cardinal.aleph (1 : ℕ) := by
    rw [Cardinal.continuumHypothesis_iff, ← Cardinal.two_power_aleph0, Nat.cast_one]
    exact ⟨le_of_eq, fun h ↦ le_antisymm h (by simpa only [Cardinal.two_power_aleph0] using
      Cardinal.aleph_one_le_continuum)⟩
  exact hch.trans (continuum_le_aleph_iff_exists_pi_real_finite_fibers.{0} 1)

end PaperLib.Cardinal
