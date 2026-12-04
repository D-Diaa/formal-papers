module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partial Steiner Triple Systems and Pasch Configurations

Foundational theory of partial Steiner triple systems (`PartialSteiner.IsPartialTriple`) on finite
block families `blocks : Finset (Finset V)`, collinearity (`PartialSteiner.Collinear`) and
collinearity graphs (`PartialSteiner.collinearityGraph`), unique blocks
(`PartialSteiner.blockOfCollinear`) and cancellation laws for `SteinerTriple.third` on collinear
pairs, transport along `SteinerTriple.Iso`, and the quadrilateral characterization of Pasch
configurations (`PartialSteiner.IsPasch`).

## Main declarations

- `PartialSteiner.IsPartialTriple`, `PartialSteiner.isPartialTriple_iff`: `Prop`-valued mixin class
  asserting that every block in `blocks` has cardinality `3` and any two distinct points lie in at
  most one block.
- `PartialSteiner.Collinear`, `PartialSteiner.collinearityGraph`,
  `PartialSteiner.blockOfCollinear`: collinearity relation, associated `SimpleGraph V`, unique
  block through a collinear pair, and cancellation laws for `SteinerTriple.third`.
- `PartialSteiner.IsPasch`, `PartialSteiner.card_inter_eq_one_of_isPasch`,
  `PartialSteiner.isPasch_iff_exists_six`: Pasch configurations ($4$ blocks spanning $6$ points),
  singleton pairwise block intersections, and explicit $6$-point quadrilateral characterization.
- `PartialSteiner.finSixPaschBlocks`: canonical $6$-point, $4$-block Pasch partial Steiner triple
  system that is not a Steiner triple system.

## Source correspondence (see also C. J. Colbourn and
A. Rosa, *Triple Systems*, Oxford University Press, 1999):

- `\label{sec:psts-foundations}`: module overview.
- `\label{def:psts-partial-triple}`: `PartialSteiner.IsPartialTriple`, `PartialSteiner.Collinear`,
  `PartialSteiner.collinearityGraph`, `PartialSteiner.blockOfCollinear`, `PartialSteiner.IsPasch`.
- `\label{prop:psts-basic-properties}`: `PartialSteiner.instIsPartialTripleOfIsSteinerTriple`,
  `PartialSteiner.instIsPartialTripleEmpty`, `PartialSteiner.IsPartialTriple.subset`,
  `PartialSteiner.isLinear_toHypergraph`, `PartialSteiner.Collinear.existsUnique_block`,
  `PartialSteiner.third_comm_of_collinear`, `PartialSteiner.third_third_left_of_collinear`,
  `PartialSteiner.third_third_right_of_collinear`, `PartialSteiner.Iso.isPartialTriple_iff`,
  `PartialSteiner.Iso.collinearityGraphIso`.
- `\label{thm:psts-pasch-characterization}`:
  `PartialSteiner.card_inter_eq_one_of_isPasch`,
  `PartialSteiner.isPasch_iff_exists_six`, `PartialSteiner.finSixPaschBlocks`,
  `PartialSteiner.isPasch_finSixPaschBlocks`,
  `PartialSteiner.not_isSteinerTriple_finSixPaschBlocks`.
-/

public section

open Finset

namespace PartialSteiner

section BasicDefs

variable {V : Type*}

/-- A finite family `blocks : Finset (Finset V)` is a *partial Steiner triple system*
(`PartialSteiner.IsPartialTriple`) if every block has cardinality `3` and any two distinct points
of `V` belong to at most one block of `blocks`. -/
class IsPartialTriple (blocks : Finset (Finset V)) : Prop where
  /-- Every block in `blocks` has cardinality `3`. -/
  card_eq_three : ∀ B ∈ blocks, #B = 3
  /-- Any two blocks sharing two distinct points are equal. -/
  eq_of_mem_of_mem :
    ∀ ⦃B₁⦄, B₁ ∈ blocks → ∀ ⦃B₂⦄, B₂ ∈ blocks →
      ∀ ⦃x y : V⦄, x ≠ y → x ∈ B₁ → y ∈ B₁ → x ∈ B₂ → y ∈ B₂ → B₁ = B₂

/-- Explicit characterization of `PartialSteiner.IsPartialTriple`. -/
@[grind =]
theorem isPartialTriple_iff (blocks : Finset (Finset V)) :
    IsPartialTriple blocks ↔
      (∀ B ∈ blocks, #B = 3) ∧
        ∀ ⦃B₁⦄, B₁ ∈ blocks → ∀ ⦃B₂⦄, B₂ ∈ blocks →
          ∀ ⦃x y : V⦄, x ≠ y → x ∈ B₁ → y ∈ B₁ → x ∈ B₂ → y ∈ B₂ → B₁ = B₂ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every block `B ∈ blocks` in a partial Steiner triple system has cardinality `3`. -/
theorem card_of_mem {blocks : Finset (Finset V)} [hS : IsPartialTriple blocks] {B : Finset V}
    (hB : B ∈ blocks) : #B = 3 :=
  hS.card_eq_three B hB

/-- Two blocks of a partial Steiner triple system sharing two distinct points coincide. -/
theorem eq_of_mem_of_mem {blocks : Finset (Finset V)} [hS : IsPartialTriple blocks]
    {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocks) (hB₂ : B₂ ∈ blocks) {x y : V} (hxy : x ≠ y)
    (hx₁ : x ∈ B₁) (hy₁ : y ∈ B₁) (hx₂ : x ∈ B₂) (hy₂ : y ∈ B₂) : B₁ = B₂ :=
  hS.eq_of_mem_of_mem hB₁ hB₂ hxy hx₁ hy₁ hx₂ hy₂

/-- Every Steiner triple design is a partial Steiner triple system. -/
instance instIsPartialTripleOfIsSteinerTriple (blocks : Finset (Finset V))
    [IsSteinerTriple blocks] : IsPartialTriple blocks where
  card_eq_three _ hB := SteinerTriple.card_of_mem hB
  eq_of_mem_of_mem _ hB₁ _ hB₂ _ _ hxy hx₁ hy₁ hx₂ hy₂ :=
    SteinerTriple.eq_of_mem_of_mem hB₁ hB₂ hxy hx₁ hy₁ hx₂ hy₂

/-- The empty block family on any type is a partial Steiner triple system. -/
instance instIsPartialTripleEmpty : IsPartialTriple (∅ : Finset (Finset V)) where
  card_eq_three _ hB := absurd hB (notMem_empty _)
  eq_of_mem_of_mem _ hB := absurd hB (notMem_empty _)

/-- Any subfamily of a partial Steiner triple system is a partial Steiner triple system. -/
theorem IsPartialTriple.subset {blocks₁ blocks₂ : Finset (Finset V)} (h : IsPartialTriple blocks₂)
    (hsub : blocks₁ ⊆ blocks₂) : IsPartialTriple blocks₁ where
  card_eq_three B hB := h.card_eq_three B (hsub hB)
  eq_of_mem_of_mem _ hB₁ _ hB₂ _ _ hxy hx₁ hy₁ hx₂ hy₂ :=
    h.eq_of_mem_of_mem (hsub hB₁) (hsub hB₂) hxy hx₁ hy₁ hx₂ hy₂

/-- The associated `Hypergraph` (`SteinerTriple.toHypergraph blocks`) of a partial Steiner triple
system is linear. -/
theorem isLinear_toHypergraph (blocks : Finset (Finset V)) [IsPartialTriple blocks] :
    (SteinerTriple.toHypergraph blocks).IsLinear := by
  rw [Hypergraph.isLinear_def]
  rintro e₁ ⟨B₁, hB₁, rfl⟩ e₂ ⟨B₂, hB₂, rfl⟩ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  by_contra hxy
  exact hne (congrArg SetLike.coe (eq_of_mem_of_mem hB₁ hB₂ hxy hx₁ hy₁ hx₂ hy₂))

/-- For any two distinct blocks `B₁ ≠ B₂` in a partial Steiner triple system, `#(B₁ ∩ B₂) ≤ 1`. -/
theorem card_inter_le_one {blocks : Finset (Finset V)} [IsPartialTriple blocks] [DecidableEq V]
    {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocks) (hB₂ : B₂ ∈ blocks) (hne : B₁ ≠ B₂) :
    #(B₁ ∩ B₂) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [mem_inter] at hx hy
  by_contra hxy
  exact hne (eq_of_mem_of_mem hB₁ hB₂ hxy hx.1 hy.1 hx.2 hy.2)

/-- For any block `B ∈ blocks` and distinct `a, b ∈ B` in a partial Steiner triple system, there
exists `c ∈ B` distinct from `a` and `b` with `(B : Set V) = {a, b, c}`. -/
theorem exists_eq_triple_of_mem {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {B : Finset V} (hB : B ∈ blocks) {a b : V} (hab : a ≠ b) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ (B : Set V) = {a, b, c} := by
  classical
  have hcard : #((B.erase b).erase a) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab, ha⟩), card_erase_of_mem hb, card_of_mem hB]
  obtain ⟨c, hc⟩ := card_eq_one.mp hcard
  have hmem : c ∈ (B.erase b).erase a := hc ▸ mem_singleton_self c
  rw [mem_erase, mem_erase] at hmem
  refine ⟨c, hmem.1, hmem.2.1, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hx' : x ∈ (B.erase b).erase a := mem_erase.mpr ⟨hxa, mem_erase.mpr ⟨hxb, hx⟩⟩
        rw [hc, mem_singleton] at hx'
        exact Or.inr (Or.inr hx')
  · rintro (rfl | rfl | rfl); exacts [ha, hb, hmem.2.2]

end BasicDefs

section Collinearity

variable {V : Type*}

/-- Two points `x, y : V` are *collinear* in `blocks` if `x ≠ y` and some block `B ∈ blocks`
contains both `x` and `y`. -/
def Collinear (blocks : Finset (Finset V)) (x y : V) : Prop :=
  x ≠ y ∧ ∃ B ∈ blocks, x ∈ B ∧ y ∈ B

/-- Definitional unfolding of `PartialSteiner.Collinear`. -/
theorem collinear_def (blocks : Finset (Finset V)) (x y : V) :
    Collinear blocks x y = (x ≠ y ∧ ∃ B ∈ blocks, x ∈ B ∧ y ∈ B) := by rfl

/-- Characterization of `PartialSteiner.Collinear`. -/
@[grind =]
theorem collinear_iff {blocks : Finset (Finset V)} {x y : V} :
    Collinear blocks x y ↔ x ≠ y ∧ ∃ B ∈ blocks, x ∈ B ∧ y ∈ B := by rfl

/-- Collinear points are distinct. -/
theorem Collinear.ne {blocks : Finset (Finset V)} {x y : V} (h : Collinear blocks x y) :
    x ≠ y := h.1

/-- Collinearity is symmetric. -/
@[symm]
theorem Collinear.symm {blocks : Finset (Finset V)} {x y : V} (h : Collinear blocks x y) :
    Collinear blocks y x := by
  rcases h with ⟨hne, B, hB, hx, hy⟩
  exact ⟨hne.symm, B, hB, hy, hx⟩

/-- Symmetry equivalence for `PartialSteiner.Collinear`. -/
theorem collinear_comm {blocks : Finset (Finset V)} {x y : V} :
    Collinear blocks x y ↔ Collinear blocks y x :=
  ⟨Collinear.symm, Collinear.symm⟩

/-- Irreflexivity of `PartialSteiner.Collinear`. -/
@[simp]
theorem not_collinear_self (blocks : Finset (Finset V)) (x : V) : ¬ Collinear blocks x x :=
  fun h ↦ h.1 rfl

/-- The collinearity `SimpleGraph V` of a finite block family `blocks`. -/
def collinearityGraph (blocks : Finset (Finset V)) : SimpleGraph V where
  Adj := Collinear blocks
  symm := ⟨fun _ _ ↦ Collinear.symm⟩
  loopless := ⟨not_collinear_self blocks⟩

/-- Adjacency in `PartialSteiner.collinearityGraph` is `PartialSteiner.Collinear`. -/
@[simp, grind =]
theorem collinearityGraph_adj {blocks : Finset (Finset V)} {x y : V} :
    (collinearityGraph blocks).Adj x y ↔ Collinear blocks x y := by rfl

/-- Decidability of `PartialSteiner.Collinear` when `V` has decidable equality. -/
instance instDecidableRelCollinear (blocks : Finset (Finset V)) [DecidableEq V] :
    DecidableRel (Collinear blocks) :=
  fun _ _ ↦ decidable_of_iff' _ collinear_iff

/-- Decidability of adjacency in `PartialSteiner.collinearityGraph`. -/
instance instDecidableRelCollinearityGraphAdj (blocks : Finset (Finset V)) [DecidableEq V] :
    DecidableRel (collinearityGraph blocks).Adj :=
  fun _ _ ↦ decidable_of_iff' _ collinearityGraph_adj

/-- In a partial Steiner triple system, collinear points lie in a unique block. -/
theorem Collinear.existsUnique_block {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) : ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B := by
  rcases h with ⟨hxy, B, hB, hx, hy⟩
  exact ⟨B, ⟨hB, hx, hy⟩, fun B' ⟨hB', hx', hy'⟩ ↦ eq_of_mem_of_mem hB' hB hxy hx' hy' hx hy⟩

/-- The unique block in `blocks` containing a collinear pair `x, y`. -/
noncomputable def blockOfCollinear {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) : Finset V :=
  h.existsUnique_block.choose

/-- Definitional unfolding of `PartialSteiner.blockOfCollinear`. -/
theorem blockOfCollinear_def {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) :
    blockOfCollinear h = h.existsUnique_block.choose := by rfl

/-- `blockOfCollinear h` belongs to `blocks`. -/
@[simp]
theorem blockOfCollinear_mem {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) : blockOfCollinear h ∈ blocks :=
  h.existsUnique_block.choose_spec.1.1

/-- The first point belongs to `blockOfCollinear h`. -/
@[simp]
theorem fst_mem_blockOfCollinear {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) : x ∈ blockOfCollinear h :=
  h.existsUnique_block.choose_spec.1.2.1

/-- The second point belongs to `blockOfCollinear h`. -/
@[simp]
theorem snd_mem_blockOfCollinear {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) : y ∈ blockOfCollinear h :=
  h.existsUnique_block.choose_spec.1.2.2

/-- Any block `B ∈ blocks` containing a collinear pair `x, y` equals `blockOfCollinear h`. -/
theorem eq_blockOfCollinear {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) {B : Finset V} (hB : B ∈ blocks) (hx : x ∈ B) (hy : y ∈ B) :
    B = blockOfCollinear h :=
  h.existsUnique_block.choose_spec.2 B ⟨hB, hx, hy⟩

/-- Symmetry of `blockOfCollinear`. -/
theorem blockOfCollinear_symm {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) : blockOfCollinear h.symm = blockOfCollinear h :=
  eq_blockOfCollinear h (blockOfCollinear_mem h.symm)
    (snd_mem_blockOfCollinear h.symm) (fst_mem_blockOfCollinear h.symm)

section ThirdPoint

variable [DecidableEq V]

private lemma card_thirdCandidates_of_collinear {blocks : Finset (Finset V)}
    [IsPartialTriple blocks] {x y : V} (h : Collinear blocks x y) :
    #(SteinerTriple.thirdCandidates blocks x y) = 1 := by
  have hfilt : blocks.filter (fun B' ↦ x ∈ B' ∧ y ∈ B') = {blockOfCollinear h} := by
    ext B'
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hB', hx', hy'⟩ ↦ eq_blockOfCollinear h hB' hx' hy',
      fun hEq ↦ hEq ▸ ⟨blockOfCollinear_mem h, fst_mem_blockOfCollinear h,
        snd_mem_blockOfCollinear h⟩⟩
  rw [SteinerTriple.thirdCandidates_def, hfilt, singleton_biUnion,
    card_erase_of_mem (mem_erase.mpr ⟨h.ne, fst_mem_blockOfCollinear h⟩),
    card_erase_of_mem (snd_mem_blockOfCollinear h), card_of_mem (blockOfCollinear_mem h)]

private lemma third_mem_thirdCandidates_of_collinear {blocks : Finset (Finset V)}
    [IsPartialTriple blocks] {x y : V} (h : Collinear blocks x y) :
    SteinerTriple.third blocks x y ∈ SteinerTriple.thirdCandidates blocks x y := by
  have hcard := card_thirdCandidates_of_collinear h
  have hne := h.ne
  rw [SteinerTriple.third_def]
  split_ifs with h1
  · exact absurd h1 hne
  · exact choose_mem (fun _ ↦ True) _ _

/-- For collinear `x, y` in a partial Steiner triple system, `SteinerTriple.third blocks x y = z`
iff `z ≠ x`, `z ≠ y`, and some block in `blocks` contains `x`, `y`, and `z`. -/
theorem third_eq_iff_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y z : V} (h : Collinear blocks x y) :
    SteinerTriple.third blocks x y = z ↔
      z ≠ x ∧ z ≠ y ∧ ∃ B ∈ blocks, x ∈ B ∧ y ∈ B ∧ z ∈ B := by
  obtain ⟨w, hw⟩ := card_eq_one.mp (card_thirdCandidates_of_collinear h)
  have hmem := hw ▸ third_mem_thirdCandidates_of_collinear h
  rw [mem_singleton] at hmem
  rw [← SteinerTriple.mem_thirdCandidates_iff, hw, ← hmem, mem_singleton, eq_comm]

/-- For non-collinear `x, y` in a partial Steiner triple system, `SteinerTriple.third blocks x y`
returns `x`. -/
theorem third_of_not_collinear {blocks : Finset (Finset V)} {x y : V}
    (h : ¬ Collinear blocks x y) :
    SteinerTriple.third blocks x y = x := by
  rcases eq_or_ne x y with rfl | hxy
  · exact SteinerTriple.third_self blocks x
  · have hempty : SteinerTriple.thirdCandidates blocks x y = ∅ := by
      ext z
      simp only [SteinerTriple.mem_thirdCandidates_iff, notMem_empty, iff_false]
      rintro ⟨_, _, B, hB, hx, hy, _⟩
      exact h ⟨hxy, B, hB, hx, hy⟩
    rw [SteinerTriple.third_def]
    split_ifs with h1 hs
    · exact absurd h1 hxy
    · rw [hempty] at hs; simp at hs
    · rfl

/-- `SteinerTriple.third blocks x y` belongs to `blockOfCollinear h`. -/
@[simp]
theorem third_mem_blockOfCollinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) :
    SteinerTriple.third blocks x y ∈ blockOfCollinear h := by
  rcases (third_eq_iff_of_collinear h).mp rfl with ⟨_, _, B, hB, hx, hy, hz⟩
  rwa [← eq_blockOfCollinear h hB hx hy]

/-- `SteinerTriple.third blocks x y ≠ x` when `x` and `y` are collinear. -/
theorem third_ne_left_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) : SteinerTriple.third blocks x y ≠ x :=
  ((third_eq_iff_of_collinear h).mp rfl).1

/-- `SteinerTriple.third blocks x y ≠ y` when `x` and `y` are collinear. -/
theorem third_ne_right_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) : SteinerTriple.third blocks x y ≠ y :=
  ((third_eq_iff_of_collinear h).mp rfl).2.1

/-- For collinear `x, y`, `blockOfCollinear h = {x, y, SteinerTriple.third blocks x y}`. -/
theorem blockOfCollinear_eq_insert {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) :
    blockOfCollinear h = {x, y, SteinerTriple.third blocks x y} := by
  obtain ⟨c, hcx, hcy, hset⟩ := exists_eq_triple_of_mem (blockOfCollinear_mem h) h.ne
    (fst_mem_blockOfCollinear h) (snd_mem_blockOfCollinear h)
  have hcB : c ∈ blockOfCollinear h := by rw [← mem_coe, hset]; simp
  have hc : SteinerTriple.third blocks x y = c :=
    (third_eq_iff_of_collinear h).mpr
      ⟨hcx, hcy, blockOfCollinear h, blockOfCollinear_mem h, fst_mem_blockOfCollinear h,
        snd_mem_blockOfCollinear h, hcB⟩
  ext z
  rw [← mem_coe, hset, hc]
  simp

/-- Commutativity of `SteinerTriple.third` on collinear pairs in a partial Steiner triple system. -/
theorem third_comm_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks] {x y : V}
    (h : Collinear blocks x y) :
    SteinerTriple.third blocks x y = SteinerTriple.third blocks y x := by
  rcases (third_eq_iff_of_collinear h).mp rfl with ⟨hzx, hzy, B, hB, hx, hy, hz⟩
  exact ((third_eq_iff_of_collinear h.symm).mpr ⟨hzy, hzx, B, hB, hy, hx, hz⟩).symm

/-- Left collinearity with `SteinerTriple.third`: `Collinear blocks x (third blocks x y)`. -/
theorem Collinear.collinear_third_left {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) : Collinear blocks x (SteinerTriple.third blocks x y) :=
  ⟨(third_ne_left_of_collinear h).symm, blockOfCollinear h, blockOfCollinear_mem h,
    fst_mem_blockOfCollinear h, third_mem_blockOfCollinear h⟩

/-- Right collinearity with `SteinerTriple.third`: `Collinear blocks (third blocks x y) y`. -/
theorem Collinear.collinear_third_right {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) : Collinear blocks (SteinerTriple.third blocks x y) y :=
  ⟨third_ne_right_of_collinear h, blockOfCollinear h, blockOfCollinear_mem h,
    third_mem_blockOfCollinear h, snd_mem_blockOfCollinear h⟩

/-- Left cancellation `third blocks x (third blocks x y) = y` for collinear `x, y`. -/
theorem third_third_left_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) :
    SteinerTriple.third blocks x (SteinerTriple.third blocks x y) = y :=
  (third_eq_iff_of_collinear h.collinear_third_left).mpr
    ⟨h.ne.symm, (third_ne_right_of_collinear h).symm, blockOfCollinear h, blockOfCollinear_mem h,
      fst_mem_blockOfCollinear h, third_mem_blockOfCollinear h, snd_mem_blockOfCollinear h⟩

/-- Right cancellation `third blocks (third blocks x y) y = x` for collinear `x, y`. -/
theorem third_third_right_of_collinear {blocks : Finset (Finset V)} [IsPartialTriple blocks]
    {x y : V} (h : Collinear blocks x y) :
    SteinerTriple.third blocks (SteinerTriple.third blocks x y) y = x := by
  rw [third_comm_of_collinear h.collinear_third_right, third_comm_of_collinear h,
    third_third_left_of_collinear h.symm]

end ThirdPoint

end Collinearity

section IsoTransport

variable {X Y : Type*}

/-- Transport along `e : X ≃ Y` preserves `PartialSteiner.IsPartialTriple`. -/
instance instIsPartialTripleMap (e : X ≃ Y) (blocks : Finset (Finset X))
    [hS : IsPartialTriple blocks] : IsPartialTriple (SteinerTriple.map e blocks) where
  card_eq_three B hB := by
    rw [SteinerTriple.mem_map_iff] at hB
    simpa using hS.card_eq_three _ hB
  eq_of_mem_of_mem B₁ hB₁ B₂ hB₂ x y hxy hx₁ hy₁ hx₂ hy₂ := by
    rw [SteinerTriple.mem_map_iff] at hB₁ hB₂
    have hEq := hS.eq_of_mem_of_mem hB₁ hB₂ (e.symm.injective.ne hxy)
      (mem_map_of_mem _ hx₁) (mem_map_of_mem _ hy₁)
      (mem_map_of_mem _ hx₂) (mem_map_of_mem _ hy₂)
    apply (Equiv.finsetCongr e.symm).injective
    exact hEq

/-- A block-family isomorphism preserves and reflects `PartialSteiner.IsPartialTriple`. -/
theorem Iso.isPartialTriple_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : SteinerTriple.Iso blocks₁ blocks₂) :
    IsPartialTriple blocks₁ ↔ IsPartialTriple blocks₂ := by
  have hmap : blocks₂ = SteinerTriple.map f.toEquiv blocks₁ := by
    ext B; rw [SteinerTriple.mem_map_iff, f.symm_map_mem]
  have hsymm : blocks₁ = SteinerTriple.map f.toEquiv.symm blocks₂ := by
    ext B; rw [SteinerTriple.mem_map_iff]; simp
  exact ⟨fun _ ↦ hmap ▸ inferInstance, fun _ ↦ hsymm ▸ inferInstance⟩

/-- A block-family isomorphism preserves and reflects collinearity. -/
@[simp]
theorem Iso.collinear_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : SteinerTriple.Iso blocks₁ blocks₂) {x y : X} :
    Collinear blocks₂ (f x) (f y) ↔ Collinear blocks₁ x y := by
  constructor
  · rintro ⟨hne, B, hB, hx, hy⟩
    refine ⟨fun h ↦ hne (congrArg f h), B.map f.toEquiv.symm.toEmbedding,
      f.symm_map_mem.mpr hB, ?_, ?_⟩
    · exact by simpa using mem_map_of_mem f.toEquiv.symm.toEmbedding (show f.toEquiv x ∈ B from hx)
    · exact by simpa using mem_map_of_mem f.toEquiv.symm.toEmbedding (show f.toEquiv y ∈ B from hy)
  · rintro ⟨hne, B, hB, hx, hy⟩
    exact ⟨f.toEquiv.injective.ne hne, B.map f.toEquiv.toEmbedding, f.map_mem.mpr hB,
      mem_map_of_mem _ hx, mem_map_of_mem _ hy⟩

/-- Graph isomorphism between collinearity graphs induced by `SteinerTriple.Iso`. -/
def Iso.collinearityGraphIso {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : SteinerTriple.Iso blocks₁ blocks₂) :
    collinearityGraph blocks₁ ≃g collinearityGraph blocks₂ where
  toEquiv := f.toEquiv
  map_rel_iff' := Iso.collinear_iff f

/-- A block-family isomorphism commutes with `SteinerTriple.third` on collinear pairs. -/
theorem Iso.map_third_of_collinear {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    [IsPartialTriple blocks₁] [DecidableEq X] [DecidableEq Y]
    (f : SteinerTriple.Iso blocks₁ blocks₂) {x y : X} (h : Collinear blocks₁ x y) :
    f (SteinerTriple.third blocks₁ x y) = SteinerTriple.third blocks₂ (f x) (f y) := by
  have : IsPartialTriple blocks₂ := (Iso.isPartialTriple_iff f).mp ‹_›
  have hf : Collinear blocks₂ (f x) (f y) := (Iso.collinear_iff f).mpr h
  rcases (third_eq_iff_of_collinear h).mp rfl with ⟨hzx, hzy, B, hB, hx, hy, hz⟩
  symm
  exact (third_eq_iff_of_collinear hf).mpr
    ⟨f.toEquiv.injective.ne hzx, f.toEquiv.injective.ne hzy, B.map f.toEquiv.toEmbedding,
      f.map_mem.mpr hB, mem_map_of_mem _ hx, mem_map_of_mem _ hy, mem_map_of_mem _ hz⟩

end IsoTransport

section Pasch

variable {V : Type*}

/-- A subset `P ⊆ blocks` is a *Pasch configuration* (quadrilateral) of `blocks` if `#P = 4` and
the union of its four blocks has cardinality `6`. -/
def IsPasch (blocks : Finset (Finset V)) (P : Finset (Finset V)) : Prop :=
  P ⊆ blocks ∧ #P = 4 ∧ (⋃ B ∈ (P : Set (Finset V)), (B : Set V)).ncard = 6

/-- Definitional unfolding of `PartialSteiner.IsPasch`. -/
theorem isPasch_def (blocks P : Finset (Finset V)) :
    IsPasch blocks P =
      (P ⊆ blocks ∧ #P = 4 ∧ (⋃ B ∈ (P : Set (Finset V)), (B : Set V)).ncard = 6) := by rfl

/-- Characterization of `PartialSteiner.IsPasch`. -/
@[grind =]
theorem isPasch_iff {blocks P : Finset (Finset V)} :
    IsPasch blocks P ↔
      P ⊆ blocks ∧ #P = 4 ∧ (⋃ B ∈ (P : Set (Finset V)), (B : Set V)).ncard = 6 := by rfl

/-- `Finset.biUnion` characterization of `PartialSteiner.IsPasch` under `[DecidableEq V]`. -/
theorem isPasch_iff_card_biUnion [DecidableEq V] {blocks P : Finset (Finset V)} :
    IsPasch blocks P ↔ P ⊆ blocks ∧ #P = 4 ∧ #(P.biUnion id) = 6 := by
  have hcoe : ((P.biUnion id : Finset V) : Set V) = ⋃ B ∈ (P : Set (Finset V)), (B : Set V) := by
    ext x; simp
  rw [isPasch_iff, ← hcoe, Set.ncard_coe_finset]

/-- Preservation of `PartialSteiner.IsPasch` along `SteinerTriple.Iso`. -/
theorem Iso.isPasch_map_iff {X Y : Type*} {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} (f : SteinerTriple.Iso blocks₁ blocks₂)
    {P : Finset (Finset X)} :
    IsPasch blocks₂ (SteinerTriple.map f.toEquiv P) ↔ IsPasch blocks₁ P := by
  classical
  rw [isPasch_iff_card_biUnion, isPasch_iff_card_biUnion,
    SteinerTriple.card_map]
  have hsub : SteinerTriple.map f.toEquiv P ⊆ blocks₂ ↔ P ⊆ blocks₁ := by
    constructor
    · intro h B hB
      exact f.map_mem.mp (h (SteinerTriple.map_mem_map_iff.mpr hB))
    · intro h B hB
      rw [SteinerTriple.mem_map_iff] at hB
      have hEq : (B.map f.toEquiv.symm.toEmbedding).map f.toEquiv.toEmbedding = B := by
        ext y; simp
      rw [← hEq, f.map_mem]
      exact h hB
  have hbi : (SteinerTriple.map f.toEquiv P).biUnion id =
      (P.biUnion id).map f.toEquiv.toEmbedding := by
    ext y
    simp only [SteinerTriple.mem_map_iff, mem_biUnion, id_eq, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨B, hB, hy⟩
      exact ⟨f.toEquiv.symm y, ⟨B.map f.toEquiv.symm.toEmbedding, hB,
        mem_map_of_mem _ hy⟩, f.toEquiv.apply_symm_apply y⟩
    · rintro ⟨x, ⟨B, hB, hx⟩, rfl⟩
      refine ⟨B.map f.toEquiv.toEmbedding, ?_, mem_map_of_mem _ hx⟩
      have hEq : (B.map f.toEquiv.toEmbedding).map f.toEquiv.symm.toEmbedding = B := by
        ext z; simp
      rwa [hEq]
  rw [hsub, hbi, card_map]

private lemma degree_eq_two_of_isPasch [DecidableEq V] {blocks P : Finset (Finset V)}
    [IsPartialTriple blocks] (hP : IsPasch blocks P) {u : V} (hu : u ∈ P.biUnion id) :
    #(P.filter (u ∈ ·)) = 2 := by
  rcases isPasch_iff_card_biUnion.mp hP with ⟨hPsub, hPcard, hUcard⟩
  have hle : ∀ v ∈ P.biUnion id, #(P.filter (v ∈ ·)) ≤ 2 := by
    intro v hv
    by_contra hgt
    have h3 : 3 ≤ #(P.filter (v ∈ ·)) := by omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
    have hdisj : (T : Set (Finset V)).PairwiseDisjoint (fun B ↦ B.erase v) := by
      intro B₁ hB₁ B₂ hB₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [mem_erase] at hw₁ hw₂
      have hmem₁ := mem_filter.mp (hTsub hB₁)
      have hmem₂ := mem_filter.mp (hTsub hB₂)
      exact hne (eq_of_mem_of_mem (hPsub hmem₁.1) (hPsub hmem₂.1) hw₁.1
        hw₁.2 hmem₁.2 hw₂.2 hmem₂.2)
    have hsubU : T.biUnion (fun B ↦ B.erase v) ⊆ (P.biUnion id).erase v := by
      intro w hw
      rw [mem_biUnion] at hw
      rcases hw with ⟨B, hBT, hwB⟩
      rw [mem_erase] at hwB ⊢
      exact ⟨hwB.1, mem_biUnion.mpr ⟨B, (mem_filter.mp (hTsub hBT)).1, hwB.2⟩⟩
    have hcard6 : 6 ≤ #((P.biUnion id).erase v) := by
      calc 6 = ∑ B ∈ T, 2 := by rw [sum_const, hTcard]; rfl
        _ = ∑ B ∈ T, #(B.erase v) := by
          refine sum_congr rfl fun B hBT ↦ ?_
          have hmem := mem_filter.mp (hTsub hBT)
          rw [card_erase_of_mem hmem.2, card_of_mem (hPsub hmem.1)]
        _ = #(T.biUnion (fun B ↦ B.erase v)) := (card_biUnion hdisj).symm
        _ ≤ #((P.biUnion id).erase v) := card_le_card hsubU
    have hUerase : #((P.biUnion id).erase v) = 5 := by
      rw [card_erase_of_mem hv, hUcard]
    omega
  have hsum12 : ∑ v ∈ P.biUnion id, #(P.filter (v ∈ ·)) = 12 := by
    calc ∑ v ∈ P.biUnion id, #(P.filter (v ∈ ·))
      _ = ∑ v ∈ P.biUnion id, ∑ B ∈ P, if v ∈ B then 1 else 0 := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [card_filter]
      _ = ∑ B ∈ P, ∑ v ∈ P.biUnion id, if v ∈ B then 1 else 0 := sum_comm
      _ = ∑ B ∈ P, #B := by
        refine sum_congr rfl fun B hBP ↦ ?_
        have hsubB : B ⊆ P.biUnion id := subset_biUnion_of_mem id hBP
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsubB]
      _ = ∑ _B ∈ P, 3 := sum_congr rfl fun B hBP ↦ card_of_mem (hPsub hBP)
      _ = 12 := by rw [sum_const, hPcard]; rfl
  have hsum_ub : ∑ v ∈ P.biUnion id, 2 = 12 := by rw [sum_const, hUcard]; rfl
  by_contra hne2
  have hlt : #(P.filter (u ∈ ·)) < 2 := lt_of_le_of_ne (hle u hu) hne2
  have hlt_sum : ∑ v ∈ P.biUnion id, #(P.filter (v ∈ ·)) < ∑ v ∈ P.biUnion id, 2 :=
    sum_lt_sum (fun v hv ↦ hle v hv) ⟨u, hu, hlt⟩
  omega

/-- Any two distinct blocks in a Pasch configuration of a partial Steiner triple system intersect
in a single point. -/
theorem card_inter_eq_one_of_isPasch [DecidableEq V] {blocks P : Finset (Finset V)}
    [IsPartialTriple blocks] (hP : IsPasch blocks P) {B₁ B₂ : Finset V}
    (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P) (hne : B₁ ≠ B₂) : #(B₁ ∩ B₂) = 1 := by
  rcases isPasch_iff_card_biUnion.mp hP with ⟨hPsub, hPcard, _⟩
  have hle1 : ∀ C ∈ P.erase B₁, #(B₁ ∩ C) ≤ 1 := fun C hC ↦
    card_inter_le_one (hPsub hB₁) (hPsub (mem_of_mem_erase hC)) (ne_of_mem_erase hC).symm
  have hsum3 : ∑ C ∈ P.erase B₁, #(B₁ ∩ C) = 3 := by
    calc ∑ C ∈ P.erase B₁, #(B₁ ∩ C)
      _ = ∑ C ∈ P.erase B₁, ∑ x ∈ B₁, if x ∈ C then 1 else 0 := by
        refine sum_congr rfl fun C _ ↦ ?_
        rw [← card_filter, filter_mem_eq_inter]
      _ = ∑ x ∈ B₁, ∑ C ∈ P.erase B₁, if x ∈ C then 1 else 0 := sum_comm
      _ = ∑ x ∈ B₁, #((P.erase B₁).filter (x ∈ ·)) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [card_filter]
      _ = ∑ _x ∈ B₁, 1 := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hxU : x ∈ P.biUnion id := mem_biUnion.mpr ⟨B₁, hB₁, hx⟩
        have hdeg := degree_eq_two_of_isPasch hP hxU
        have hfilt : (P.erase B₁).filter (x ∈ ·) = (P.filter (x ∈ ·)).erase B₁ := by
          ext D; simp [mem_erase, mem_filter, and_assoc]
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨hB₁, hx⟩), hdeg]
      _ = 3 := by rw [sum_const, card_of_mem (hPsub hB₁)]; rfl
  have hcard_erase : #(P.erase B₁) = 3 := by rw [card_erase_of_mem hB₁, hPcard]
  have hsum_ub : ∑ _C ∈ P.erase B₁, 1 = 3 := by rw [sum_const, hcard_erase]; rfl
  have hB₂mem : B₂ ∈ P.erase B₁ := mem_erase.mpr ⟨hne.symm, hB₂⟩
  by_contra hne1
  have hlt : #(B₁ ∩ B₂) < 1 := lt_of_le_of_ne (hle1 B₂ hB₂mem) hne1
  have hlt_sum : ∑ C ∈ P.erase B₁, #(B₁ ∩ C) < ∑ _C ∈ P.erase B₁, 1 :=
    sum_lt_sum hle1 ⟨B₂, hB₂mem, hlt⟩
  omega

/-- Explicit $6$-point quadrilateral characterization of `PartialSteiner.IsPasch`. -/
theorem isPasch_iff_exists_six [DecidableEq V] {blocks P : Finset (Finset V)}
    [IsPartialTriple blocks] :
    IsPasch blocks P ↔
      ∃ x₁ x₂ x₃ y₁ y₂ y₃ : V,
        List.Nodup [x₁, x₂, x₃, y₁, y₂, y₃] ∧
        P = {{x₁, x₂, x₃}, {x₁, y₂, y₃}, {y₁, x₂, y₃}, {y₁, y₂, x₃}} ∧
        P ⊆ blocks := by
  constructor
  · intro hP
    rcases isPasch_iff_card_biUnion.mp hP with ⟨hPsub, hPcard, _⟩
    have hPne : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨B₀, hB₀⟩ := hPne
    obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, rfl⟩ := card_eq_three.mp (card_of_mem (hPsub hB₀))
    let B₀ : Finset V := {x₁, x₂, x₃}
    have hexB : ∀ u ∈ B₀, ∃ B ∈ P.erase B₀, B₀ ∩ B = {u} := by
      intro u hu
      have huU : u ∈ P.biUnion id := mem_biUnion.mpr ⟨B₀, hB₀, hu⟩
      have hdeg := degree_eq_two_of_isPasch hP huU
      have h1 : #((P.filter (u ∈ ·)).erase B₀) = 1 := by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hB₀, hu⟩), hdeg]
      obtain ⟨B, hB⟩ := card_eq_one.mp h1
      have hBm : B ∈ (P.filter (u ∈ ·)).erase B₀ := hB ▸ mem_singleton_self B
      rw [mem_erase, mem_filter] at hBm
      have hint1 := card_inter_eq_one_of_isPasch hP hB₀ hBm.2.1 hBm.1.symm
      obtain ⟨w, hw⟩ := card_eq_one.mp hint1
      have huw : u ∈ B₀ ∩ B := mem_inter.mpr ⟨hu, hBm.2.2⟩
      rw [hw, mem_singleton] at huw
      subst huw
      exact ⟨B, mem_erase.mpr ⟨hBm.1, hBm.2.1⟩, hw⟩
    obtain ⟨B₁, hB₁e, hB₀B₁⟩ := hexB x₁ (by simp [B₀])
    obtain ⟨B₂, hB₂e, hB₀B₂⟩ := hexB x₂ (by simp [B₀])
    obtain ⟨B₃, hB₃e, hB₀B₃⟩ := hexB x₃ (by simp [B₀])
    have hB₁P : B₁ ∈ P := mem_of_mem_erase hB₁e
    have hB₂P : B₂ ∈ P := mem_of_mem_erase hB₂e
    have hB₃P : B₃ ∈ P := mem_of_mem_erase hB₃e
    have hB12 : B₁ ≠ B₂ := fun h ↦ hx12 <| singleton_injective <| by rw [← hB₀B₁, h, hB₀B₂]
    have hB13 : B₁ ≠ B₃ := fun h ↦ hx13 <| singleton_injective <| by rw [← hB₀B₁, h, hB₀B₃]
    have hB23 : B₂ ≠ B₃ := fun h ↦ hx23 <| singleton_injective <| by rw [← hB₀B₂, h, hB₀B₃]
    obtain ⟨y₁, hy₁⟩ := card_eq_one.mp (card_inter_eq_one_of_isPasch hP hB₂P hB₃P hB23)
    obtain ⟨y₂, hy₂⟩ := card_eq_one.mp (card_inter_eq_one_of_isPasch hP hB₁P hB₃P hB13)
    obtain ⟨y₃, hy₃⟩ := card_eq_one.mp (card_inter_eq_one_of_isPasch hP hB₁P hB₂P hB12)
    have hy₁_mem : y₁ ∈ B₂ ∧ y₁ ∈ B₃ := mem_inter.mp (hy₁ ▸ mem_singleton_self y₁)
    have hy₂_mem : y₂ ∈ B₁ ∧ y₂ ∈ B₃ := mem_inter.mp (hy₂ ▸ mem_singleton_self y₂)
    have hy₃_mem : y₃ ∈ B₁ ∧ y₃ ∈ B₂ := mem_inter.mp (hy₃ ▸ mem_singleton_self y₃)
    have hy₁_notB₀ : y₁ ∉ B₀ := fun h ↦ by
      have h2 : y₁ ∈ B₀ ∩ B₂ := mem_inter.mpr ⟨h, hy₁_mem.1⟩
      have h3 : y₁ ∈ B₀ ∩ B₃ := mem_inter.mpr ⟨h, hy₁_mem.2⟩
      rw [hB₀B₂, mem_singleton] at h2
      rw [hB₀B₃, mem_singleton] at h3
      exact hx23 (h2.symm.trans h3)
    have hy₂_notB₀ : y₂ ∉ B₀ := fun h ↦ by
      have h1 : y₂ ∈ B₀ ∩ B₁ := mem_inter.mpr ⟨h, hy₂_mem.1⟩
      have h3 : y₂ ∈ B₀ ∩ B₃ := mem_inter.mpr ⟨h, hy₂_mem.2⟩
      rw [hB₀B₁, mem_singleton] at h1
      rw [hB₀B₃, mem_singleton] at h3
      exact hx13 (h1.symm.trans h3)
    have hy₃_notB₀ : y₃ ∉ B₀ := fun h ↦ by
      have h1 : y₃ ∈ B₀ ∩ B₁ := mem_inter.mpr ⟨h, hy₃_mem.1⟩
      have h2 : y₃ ∈ B₀ ∩ B₂ := mem_inter.mpr ⟨h, hy₃_mem.2⟩
      rw [hB₀B₁, mem_singleton] at h1
      rw [hB₀B₂, mem_singleton] at h2
      exact hx12 (h1.symm.trans h2)
    have hy12 : y₁ ≠ y₂ := fun h ↦ by
      subst h
      have hdeg := degree_eq_two_of_isPasch hP (mem_biUnion.mpr ⟨B₁, hB₁P, hy₂_mem.1⟩)
      have hsub3 : ({B₁, B₂, B₃} : Finset (Finset V)) ⊆ P.filter (y₁ ∈ ·) := by
        intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hB₁P, hy₂_mem.1⟩
        · exact mem_filter.mpr ⟨hB₂P, hy₁_mem.1⟩
        · exact mem_filter.mpr ⟨hB₃P, hy₁_mem.2⟩
      have hcard3 : #({B₁, B₂, B₃} : Finset (Finset V)) = 3 :=
        card_eq_three.mpr ⟨B₁, B₂, B₃, hB12, hB13, hB23, rfl⟩
      have := card_le_card hsub3
      omega
    have hy13 : y₁ ≠ y₃ := fun h ↦ by
      subst h
      have hdeg := degree_eq_two_of_isPasch hP (mem_biUnion.mpr ⟨B₁, hB₁P, hy₃_mem.1⟩)
      have hsub3 : ({B₁, B₂, B₃} : Finset (Finset V)) ⊆ P.filter (y₁ ∈ ·) := by
        intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hB₁P, hy₃_mem.1⟩
        · exact mem_filter.mpr ⟨hB₂P, hy₁_mem.1⟩
        · exact mem_filter.mpr ⟨hB₃P, hy₁_mem.2⟩
      have hcard3 : #({B₁, B₂, B₃} : Finset (Finset V)) = 3 :=
        card_eq_three.mpr ⟨B₁, B₂, B₃, hB12, hB13, hB23, rfl⟩
      have := card_le_card hsub3
      omega
    have hy23 : y₂ ≠ y₃ := fun h ↦ by
      subst h
      have hdeg := degree_eq_two_of_isPasch hP (mem_biUnion.mpr ⟨B₁, hB₁P, hy₂_mem.1⟩)
      have hsub3 : ({B₁, B₂, B₃} : Finset (Finset V)) ⊆ P.filter (y₂ ∈ ·) := by
        intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hB₁P, hy₂_mem.1⟩
        · exact mem_filter.mpr ⟨hB₂P, hy₃_mem.2⟩
        · exact mem_filter.mpr ⟨hB₃P, hy₂_mem.2⟩
      have hcard3 : #({B₁, B₂, B₃} : Finset (Finset V)) = 3 :=
        card_eq_three.mpr ⟨B₁, B₂, B₃, hB12, hB13, hB23, rfl⟩
      have := card_le_card hsub3
      omega
    have hx₁B₁ : x₁ ∈ B₁ := (mem_inter.mp (hB₀B₁ ▸ mem_singleton_self x₁)).2
    have hx₂B₂ : x₂ ∈ B₂ := (mem_inter.mp (hB₀B₂ ▸ mem_singleton_self x₂)).2
    have hx₃B₃ : x₃ ∈ B₃ := (mem_inter.mp (hB₀B₃ ▸ mem_singleton_self x₃)).2
    simp only [B₀, mem_insert, mem_singleton, not_or] at hy₁_notB₀ hy₂_notB₀ hy₃_notB₀
    have hB₁_eq : B₁ = {x₁, y₂, y₃} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> grind
      · rw [card_of_mem (hPsub hB₁P),
          card_eq_three.mpr ⟨x₁, y₂, y₃, Ne.symm hy₂_notB₀.1, Ne.symm hy₃_notB₀.1, hy23, rfl⟩]
    have hB₂_eq : B₂ = {y₁, x₂, y₃} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> grind
      · rw [card_of_mem (hPsub hB₂P),
          card_eq_three.mpr ⟨y₁, x₂, y₃, hy₁_notB₀.2.1, hy13, Ne.symm hy₃_notB₀.2.1, rfl⟩]
    have hB₃_eq : B₃ = {y₁, y₂, x₃} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> grind
      · rw [card_of_mem (hPsub hB₃P),
          card_eq_three.mpr ⟨y₁, y₂, x₃, hy12, hy₁_notB₀.2.2, hy₂_notB₀.2.2, rfl⟩]
    have hP_eq : P = {B₀, B₁, B₂, B₃} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl | rfl <;> assumption
      · rw [hPcard]
        have hnot₀ : B₀ ∉ ({B₁, B₂, B₃} : Finset (Finset V)) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(ne_of_mem_erase hB₁e).symm, (ne_of_mem_erase hB₂e).symm,
            (ne_of_mem_erase hB₃e).symm⟩
        rw [card_insert_of_notMem hnot₀,
          card_eq_three.mpr ⟨B₁, B₂, B₃, hB12, hB13, hB23, rfl⟩]
    refine ⟨x₁, x₂, x₃, y₁, y₂, y₃, ?_, ?_, hPsub⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      grind
    · rw [hP_eq, hB₁_eq, hB₂_eq, hB₃_eq]
  · rintro ⟨x₁, x₂, x₃, y₁, y₂, y₃, hnodup, rfl, hsub⟩
    rw [isPasch_iff_card_biUnion]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨⟨hx12, hx13, hx1y1, hx1y2, hx1y3⟩, ⟨hx23, hx2y1, hx2y2, hx2y3⟩,
      ⟨hx3y1, hx3y2, hx3y3⟩, ⟨hy12, hy13⟩, hy23⟩
    refine ⟨hsub, ?_, ?_⟩
    · have hne01 : ({x₁, x₂, x₃} : Finset V) ≠ {x₁, y₂, y₃} := fun h ↦ by
        have hx₂ : x₂ ∈ ({x₁, y₂, y₃} : Finset V) := h ▸ by simp
        grind
      have hne02 : ({x₁, x₂, x₃} : Finset V) ≠ {y₁, x₂, y₃} := fun h ↦ by
        have hx₁ : x₁ ∈ ({y₁, x₂, y₃} : Finset V) := h ▸ by simp
        grind
      have hne03 : ({x₁, x₂, x₃} : Finset V) ≠ {y₁, y₂, x₃} := fun h ↦ by
        have hx₁ : x₁ ∈ ({y₁, y₂, x₃} : Finset V) := h ▸ by simp
        grind
      have hne12 : ({x₁, y₂, y₃} : Finset V) ≠ {y₁, x₂, y₃} := fun h ↦ by
        have hx₁ : x₁ ∈ ({y₁, x₂, y₃} : Finset V) := h ▸ by simp
        grind
      have hne13 : ({x₁, y₂, y₃} : Finset V) ≠ {y₁, y₂, x₃} := fun h ↦ by
        have hx₁ : x₁ ∈ ({y₁, y₂, x₃} : Finset V) := h ▸ by simp
        grind
      have hne23 : ({y₁, x₂, y₃} : Finset V) ≠ {y₁, y₂, x₃} := fun h ↦ by
        have hx₂ : x₂ ∈ ({y₁, y₂, x₃} : Finset V) := h ▸ by simp
        grind
      rw [card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        card_insert_of_notMem (by simp [hne12, hne13]),
        card_insert_of_notMem (by simp [hne23]), card_singleton]
    · have hU : ({ {x₁, x₂, x₃}, {x₁, y₂, y₃}, {y₁, x₂, y₃}, {y₁, y₂, x₃} } :
          Finset (Finset V)).biUnion id = {x₁, x₂, x₃, y₁, y₂, y₃} := by
        rw [biUnion_insert, biUnion_insert, biUnion_insert, singleton_biUnion]
        ext z
        simp only [id_eq, mem_union, mem_insert, mem_singleton]
        tauto
      rw [hU]
      rw [card_insert_of_notMem (by simp [hx12, hx13, hx1y1, hx1y2, hx1y3]),
        card_insert_of_notMem (by simp [hx23, hx2y1, hx2y2, hx2y3]),
        card_insert_of_notMem (by simp [hx3y1, hx3y2, hx3y3]),
        card_insert_of_notMem (by simp [hy12, hy13]),
        card_insert_of_notMem (by simp [hy23]), card_singleton]

end Pasch

section Examples

/-- The canonical $4$-block Pasch partial Steiner triple system on `Fin 6`. -/
def finSixPaschBlocks : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}}

/-- Definitional unfolding of `PartialSteiner.finSixPaschBlocks`. -/
theorem finSixPaschBlocks_def :
    finSixPaschBlocks = ({{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}} : Finset (Finset (Fin 6))) :=
  by rfl

/-- `PartialSteiner.finSixPaschBlocks` is a partial Steiner triple system on `Fin 6`. -/
instance instIsPartialTripleFinSixPaschBlocks : IsPartialTriple finSixPaschBlocks := by
  rw [isPartialTriple_iff, finSixPaschBlocks_def]
  decide

/-- `PartialSteiner.finSixPaschBlocks` is a Pasch configuration of itself. -/
theorem isPasch_finSixPaschBlocks : IsPasch finSixPaschBlocks finSixPaschBlocks := by
  rw [isPasch_iff_card_biUnion, finSixPaschBlocks_def]
  exact ⟨Subset.refl _, by decide, by decide⟩

/-- `PartialSteiner.finSixPaschBlocks` is not a full Steiner triple system (`0` and `3` are not
collinear). -/
theorem not_isSteinerTriple_finSixPaschBlocks : ¬ IsSteinerTriple finSixPaschBlocks := by
  intro h
  obtain ⟨B, ⟨hB, h0, h3⟩, _⟩ := h.existsUnique_block (show (0 : Fin 6) ≠ 3 by decide)
  rw [finSixPaschBlocks_def] at hB
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl <;> simp at h0 h3

end Examples

end PartialSteiner
