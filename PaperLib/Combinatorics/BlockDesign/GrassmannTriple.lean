module

public import PaperLib.Combinatorics.BlockDesign.PartialSteiner
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import Mathlib.Data.Fintype.Perm

/-!
# Combinatorial Grassmannian Partial Steiner Triple Systems

Theory of the combinatorial Grassmannian partial Steiner triple geometry on `2`-element subsets
`GrassmannPoint V = {p : Finset V // #p = 2}` of a type `V`, whose blocks `grassmannBlocks V` are
indexed by `3`-element subsets `{t : Finset V // #t = 3}` via `t ↦ {p : GrassmannPoint V | p.1 ⊆ t}`
(see A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989, §9.3,
and C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford University Press, 1999).

## Main declarations

- `PartialSteiner.GrassmannPoint`, `PartialSteiner.grassmannPointOfPair`,
  `PartialSteiner.card_grassmannPoint`, `PartialSteiner.exists_pair_of_grassmannPoint`: unordered
  pair points `{p : Finset V // #p = 2}` (definitionally matching the vertex type of
  `SimpleGraph.johnsonGraph V 2`) and pair constructors.
- `PartialSteiner.grassmannBlock`, `PartialSteiner.grassmannBlockOfTriple`,
  `PartialSteiner.blockSupport`, `PartialSteiner.grassmannBlocks`,
  `PartialSteiner.grassmannBlockEquiv`: blocks of size `3` associated to `3`-subsets, union
  support inversion, and the bijection `{b // b ∈ grassmannBlocks V} ≃ {t : Finset V // #t = 3}`.
- `PartialSteiner.instIsPartialTripleGrassmannBlocks`,
  `PartialSteiner.collinear_grassmannBlocks_iff`,
  `PartialSteiner.collinearityGraph_grassmannBlocks`,
  `PartialSteiner.blockOfCollinear_grassmannBlocks`,
  `PartialSteiner.third_grassmannBlocks_val_of_collinear`,
  `PartialSteiner.third_grassmannPointOfPair`: partial Steiner triple instance, identification of
  the collinearity graph with `SimpleGraph.johnsonGraph V 2`, and the symmetric-difference formula
  for `SteinerTriple.third`.
- `PartialSteiner.grassmannPasch`, `PartialSteiner.isPasch_grassmannPasch`,
  `PartialSteiner.grassmannPaschEquiv`: canonical bijection
  `{ρ : Finset V // #ρ = 4} ≃ {P // IsPasch (grassmannBlocks V) P}` between `4`-element subsets and
  Pasch quadrilaterals.
- `PartialSteiner.grassmannPointEquiv`, `PartialSteiner.grassmannIso`,
  `PartialSteiner.grassmannAutHom`, `PartialSteiner.grassmannAutMulEquiv`: functoriality and the
  group isomorphism `Equiv.Perm V ≃* SteinerTriple.Aut (grassmannBlocks V)` for
  `3 ≤ Fintype.card V`, together with boundary-order witnesses on `Fin 2`, `Fin 3`, and `Fin 4`.
-/

public section

open Finset

namespace PartialSteiner

/-! ### 1. Grassmann Points and Pair Constructors -/

section PointsAndPairs

/-- The point type of the combinatorial Grassmannian triple geometry on `V`: `2`-element subsets
`{p : Finset V // #p = 2}`, matching the vertex type of `SimpleGraph.johnsonGraph V 2`. -/
abbrev GrassmannPoint (V : Type*) : Type _ := {p : Finset V // #p = 2}

/-- A finite type `V` has `(Fintype.card V).choose 2` Grassmann points. -/
theorem card_grassmannPoint (V : Type*) [Fintype V] :
    Fintype.card (GrassmannPoint V) = (Fintype.card V).choose 2 :=
  SimpleGraph.card_finset_card_eq 2

variable {V : Type*} [DecidableEq V]

/-- The Grassmann point `{u, v}` associated to two distinct elements `u ≠ v` of `V`. -/
def grassmannPointOfPair {u v : V} (huv : u ≠ v) : GrassmannPoint V := ⟨{u, v}, card_pair huv⟩

/-- Definitional unfolding of `PartialSteiner.grassmannPointOfPair`. -/
theorem grassmannPointOfPair_def {u v : V} (huv : u ≠ v) :
    grassmannPointOfPair huv = ⟨{u, v}, card_pair huv⟩ := by rfl

/-- Underlying `2`-element `Finset` of `PartialSteiner.grassmannPointOfPair`. -/
@[simp, grind =] theorem grassmannPointOfPair_val {u v : V} (huv : u ≠ v) :
    (grassmannPointOfPair huv).1 = {u, v} := by rfl

/-- Membership in the underlying `Finset` of `PartialSteiner.grassmannPointOfPair`. -/
@[grind =] theorem mem_grassmannPointOfPair_iff {u v x : V} (huv : u ≠ v) :
    x ∈ (grassmannPointOfPair huv).1 ↔ x = u ∨ x = v := by
  rw [grassmannPointOfPair_val, mem_insert, mem_singleton]

/-- Symmetry of `PartialSteiner.grassmannPointOfPair` in its two arguments. -/
theorem grassmannPointOfPair_comm {u v : V} (huv : u ≠ v) :
    grassmannPointOfPair huv.symm = grassmannPointOfPair huv :=
  Subtype.ext (by rw [grassmannPointOfPair_val, grassmannPointOfPair_val, pair_comm])

/-- Every `p : GrassmannPoint V` arises as `grassmannPointOfPair huv` for `u ≠ v` in `V`. -/
theorem exists_pair_of_grassmannPoint (p : GrassmannPoint V) :
    ∃ (u v : V) (huv : u ≠ v), p = grassmannPointOfPair huv := by
  obtain ⟨u, v, huv, hp⟩ := card_eq_two.mp p.2; exact ⟨u, v, huv, Subtype.ext hp⟩

private lemma three_le_card_union_of_ne {p q : GrassmannPoint V} (hpq : p ≠ q) :
    3 ≤ #(p.1 ∪ q.1) := by
  by_contra hlt
  have hle : #(p.1 ∪ q.1) ≤ 2 := by omega
  have hp : p.1 = p.1 ∪ q.1 := eq_of_subset_of_card_le subset_union_left (hle.trans_eq p.2.symm)
  have hq : q.1 = p.1 ∪ q.1 := eq_of_subset_of_card_le subset_union_right (hle.trans_eq q.2.symm)
  exact hpq (Subtype.ext (hp.trans hq.symm))

end PointsAndPairs

/-! ### 2. Grassmann Blocks, Support, and Bijection with `3`-Subsets -/

section BlocksAndSupport

variable {V : Type*} [DecidableEq V]

/-- The `3`-element Grassmann block of all `2`-subsets contained in `t : {t : Finset V // #t = 3}`,
defined without `[Fintype V]`. -/
def grassmannBlock (t : {t : Finset V // #t = 3}) : Finset (GrassmannPoint V) :=
  (t.1.powersetCard 2).attach.image fun p ↦ ⟨p.1, (mem_powersetCard.mp p.2).2⟩

/-- Definitional unfolding of `PartialSteiner.grassmannBlock`. -/
theorem grassmannBlock_def (t : {t : Finset V // #t = 3}) :
    grassmannBlock t =
      (t.1.powersetCard 2).attach.image fun p ↦ ⟨p.1, (mem_powersetCard.mp p.2).2⟩ := by rfl

/-- A Grassmann point `p` belongs to `grassmannBlock t` iff `p.1 ⊆ t.1`. -/
@[simp, grind =] theorem mem_grassmannBlock_iff {t : {t : Finset V // #t = 3}}
    {p : GrassmannPoint V} : p ∈ grassmannBlock t ↔ p.1 ⊆ t.1 := by
  rw [grassmannBlock_def, mem_image]
  exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ (mem_powersetCard.mp q.2).1, fun hsub ↦
    ⟨⟨p.1, mem_powersetCard.mpr ⟨hsub, p.2⟩⟩, mem_attach _ _, Subtype.ext rfl⟩⟩

/-- Every `grassmannBlock t` has cardinality `3`. -/
@[simp, grind =] theorem card_grassmannBlock (t : {t : Finset V // #t = 3}) :
    #(grassmannBlock t) = 3 := by
  rw [grassmannBlock_def, card_image_of_injective]
  · rw [card_attach, card_powersetCard, t.2]; decide
  · intro a b hab; dsimp only at hab; exact Subtype.ext (Subtype.mk.inj hab)

/-- The Grassmann block associated to three pairwise distinct elements `i, j, k : V`. -/
def grassmannBlockOfTriple {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset (GrassmannPoint V) :=
  grassmannBlock ⟨{i, j, k}, card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩⟩

/-- Definitional unfolding of `PartialSteiner.grassmannBlockOfTriple`. -/
theorem grassmannBlockOfTriple_def {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    grassmannBlockOfTriple hij hik hjk =
      grassmannBlock ⟨{i, j, k}, card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩⟩ := by rfl

/-- Explicit three-point enumeration of `PartialSteiner.grassmannBlockOfTriple`. -/
theorem grassmannBlockOfTriple_eq_insert {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    grassmannBlockOfTriple hij hik hjk =
      {grassmannPointOfPair hij, grassmannPointOfPair hik, grassmannPointOfPair hjk} := by
  have h12 : grassmannPointOfPair hij ≠ grassmannPointOfPair hik := fun h ↦ by
    have hj : j ∈ (grassmannPointOfPair hik).1 := h ▸ by simp
    simp [hij.symm, hjk] at hj
  have h13 : grassmannPointOfPair hij ≠ grassmannPointOfPair hjk := fun h ↦ by
    have hi : i ∈ (grassmannPointOfPair hjk).1 := h ▸ by simp
    simp [hij, hik] at hi
  have h23 : grassmannPointOfPair hik ≠ grassmannPointOfPair hjk := fun h ↦ by
    have hi : i ∈ (grassmannPointOfPair hjk).1 := h ▸ by simp
    simp [hij, hik] at hi
  symm; refine eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
  · simp only [mem_insert, mem_singleton] at hp
    rw [grassmannBlockOfTriple_def, mem_grassmannBlock_iff]
    rcases hp with rfl | rfl | rfl <;> intro x hx <;> simp at hx ⊢ <;> grind
  · rw [grassmannBlockOfTriple_def, card_grassmannBlock,
      card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩]

/-- The union support in `V` of a finite collection `b` of Grassmann points. -/
def blockSupport (b : Finset (GrassmannPoint V)) : Finset V := b.biUnion Subtype.val

/-- Definitional unfolding of `PartialSteiner.blockSupport`. -/
theorem blockSupport_def (b : Finset (GrassmannPoint V)) :
    blockSupport b = b.biUnion Subtype.val := by rfl

/-- An element `v : V` belongs to `blockSupport b` iff `v ∈ p.1` for some `p ∈ b`. -/
@[simp, grind =] theorem mem_blockSupport_iff {b : Finset (GrassmannPoint V)} {v : V} :
    v ∈ blockSupport b ↔ ∃ p ∈ b, v ∈ p.1 := by rw [blockSupport_def, mem_biUnion]

/-- The support of `grassmannBlock t` recovers `t.1`. -/
@[simp] theorem blockSupport_grassmannBlock (t : {t : Finset V // #t = 3}) :
    blockSupport (grassmannBlock t) = t.1 := by
  ext v; rw [mem_blockSupport_iff]
  refine ⟨fun ⟨p, hp, hv⟩ ↦ mem_grassmannBlock_iff.mp hp hv, fun hv ↦ ?_⟩
  have hcard : #(t.1.erase v) = 2 := by rw [card_erase_of_mem hv, t.2]
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #(t.1.erase v) by omega)
  refine ⟨grassmannPointOfPair (ne_of_mem_erase hw).symm, mem_grassmannBlock_iff.mpr ?_, by simp⟩
  rw [grassmannPointOfPair_val, insert_subset_iff, singleton_subset_iff]
  exact ⟨hv, mem_of_mem_erase hw⟩

/-- The support of `grassmannBlockOfTriple hij hik hjk` is `{i, j, k}`. -/
@[simp] theorem blockSupport_grassmannBlockOfTriple {i j k : V} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : blockSupport (grassmannBlockOfTriple hij hik hjk) = {i, j, k} := by
  rw [grassmannBlockOfTriple_def, blockSupport_grassmannBlock]

/-- `PartialSteiner.grassmannBlock` is injective. -/
theorem grassmannBlock_injective : Function.Injective (grassmannBlock (V := V)) := fun _ _ h ↦
  Subtype.ext (by simpa using congrArg blockSupport h)

/-- Equality characterization for `PartialSteiner.grassmannBlock`. -/
@[simp] theorem grassmannBlock_inj {t₁ t₂ : {t : Finset V // #t = 3}} :
    grassmannBlock t₁ = grassmannBlock t₂ ↔ t₁ = t₂ := grassmannBlock_injective.eq_iff

/-- The Grassmannian block family on `GrassmannPoint U` for a finite type `U`. -/
def grassmannBlocks (U : Type*) [Fintype U] [DecidableEq U] : Finset (Finset (GrassmannPoint U)) :=
  Finset.univ.image grassmannBlock

/-- Definitional unfolding of `PartialSteiner.grassmannBlocks`. -/
theorem grassmannBlocks_def (U : Type*) [Fintype U] [DecidableEq U] :
    grassmannBlocks U = Finset.univ.image grassmannBlock := by rfl

variable [Fintype V]

/-- Membership characterization for `PartialSteiner.grassmannBlocks`. -/
@[grind =] theorem mem_grassmannBlocks_iff {b : Finset (GrassmannPoint V)} :
    b ∈ grassmannBlocks V ↔ ∃ t : {t : Finset V // #t = 3}, grassmannBlock t = b := by
  simp [grassmannBlocks_def]

/-- Every `grassmannBlock t` belongs to `grassmannBlocks V`. -/
@[simp] theorem grassmannBlock_mem_grassmannBlocks (t : {t : Finset V // #t = 3}) :
    grassmannBlock t ∈ grassmannBlocks V := mem_grassmannBlocks_iff.mpr ⟨t, rfl⟩

/-- Every `grassmannBlockOfTriple hij hik hjk` belongs to `grassmannBlocks V`. -/
@[simp] theorem grassmannBlockOfTriple_mem_grassmannBlocks {i j k : V} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : grassmannBlockOfTriple hij hik hjk ∈ grassmannBlocks V := by
  rw [grassmannBlockOfTriple_def]; exact grassmannBlock_mem_grassmannBlocks _

/-- The number of blocks in `grassmannBlocks U` is `(Fintype.card U).choose 3`. -/
@[simp] theorem card_grassmannBlocks (U : Type*) [Fintype U] [DecidableEq U] :
    #(grassmannBlocks U) = (Fintype.card U).choose 3 := by
  rw [grassmannBlocks_def, card_image_of_injective _ grassmannBlock_injective, card_univ,
    SimpleGraph.card_finset_card_eq]

/-- Every block `b ∈ grassmannBlocks V` has `#(blockSupport b) = 3`. -/
theorem card_blockSupport_of_mem {b : Finset (GrassmannPoint V)} (hb : b ∈ grassmannBlocks V) :
    #(blockSupport b) = 3 := by
  obtain ⟨t, rfl⟩ := mem_grassmannBlocks_iff.mp hb; simpa using t.2

/-- Reconstructing `b ∈ grassmannBlocks V` from its `3`-element support `blockSupport b`. -/
@[simp] theorem grassmannBlock_blockSupport {b : Finset (GrassmannPoint V)}
    (hb : b ∈ grassmannBlocks V) :
    grassmannBlock ⟨blockSupport b, card_blockSupport_of_mem hb⟩ = b := by
  obtain ⟨t, rfl⟩ := mem_grassmannBlocks_iff.mp hb; simp

/-- Canonical bijection `{b // b ∈ grassmannBlocks U} ≃ {t : Finset U // #t = 3}` via
`blockSupport` and `grassmannBlock`. -/
def grassmannBlockEquiv (U : Type*) [Fintype U] [DecidableEq U] :
    {b // b ∈ grassmannBlocks U} ≃ {t : Finset U // #t = 3} where
  toFun b := ⟨blockSupport b.1, card_blockSupport_of_mem b.2⟩
  invFun t := ⟨grassmannBlock t, grassmannBlock_mem_grassmannBlocks t⟩
  left_inv b := Subtype.ext (grassmannBlock_blockSupport b.2)
  right_inv t := Subtype.ext (blockSupport_grassmannBlock t)

/-- Forward action of `PartialSteiner.grassmannBlockEquiv` takes `blockSupport`. -/
@[simp] theorem grassmannBlockEquiv_apply_val (b : {b // b ∈ grassmannBlocks V}) :
    (grassmannBlockEquiv V b).1 = blockSupport b.1 := by rfl

/-- Inverse action of `PartialSteiner.grassmannBlockEquiv` takes `grassmannBlock`. -/
@[simp] theorem grassmannBlockEquiv_symm_apply_val (t : {t : Finset V // #t = 3}) :
    ((grassmannBlockEquiv V).symm t).1 = grassmannBlock t := by rfl

end BlocksAndSupport

/-! ### 3. Partial Steiner Triple Instance, Johnson Collinearity, and `SteinerTriple.third` -/

section PartialTripleAndJohnson

/-- `grassmannBlocks V` is a partial Steiner triple system on `GrassmannPoint V`. -/
instance instIsPartialTripleGrassmannBlocks (V : Type*) [Fintype V] [DecidableEq V] :
    IsPartialTriple (grassmannBlocks V) where
  card_eq_three B hB := by
    obtain ⟨t, rfl⟩ := mem_grassmannBlocks_iff.mp hB; exact card_grassmannBlock t
  eq_of_mem_of_mem B₁ hB₁ B₂ hB₂ p q hpq hp₁ hq₁ hp₂ hq₂ := by
    obtain ⟨t₁, rfl⟩ := mem_grassmannBlocks_iff.mp hB₁
    obtain ⟨t₂, rfl⟩ := mem_grassmannBlocks_iff.mp hB₂
    have hu₁ := union_subset (mem_grassmannBlock_iff.mp hp₁) (mem_grassmannBlock_iff.mp hq₁)
    have hu₂ := union_subset (mem_grassmannBlock_iff.mp hp₂) (mem_grassmannBlock_iff.mp hq₂)
    have hcard := three_le_card_union_of_ne hpq
    have ht₁ := eq_of_subset_of_card_le hu₁ (by rw [t₁.2]; exact hcard)
    have ht₂ := eq_of_subset_of_card_le hu₂ (by rw [t₂.2]; exact hcard)
    exact congrArg grassmannBlock (Subtype.ext (ht₁.symm.trans ht₂))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two Grassmann points `p, q` are collinear in `grassmannBlocks V` iff `#(p.1 ∪ q.1) = 3`. -/
theorem collinear_grassmannBlocks_iff_card_union {p q : GrassmannPoint V} :
    Collinear (grassmannBlocks V) p q ↔ #(p.1 ∪ q.1) = 3 := by
  rw [collinear_iff]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨hpq, B, hB, hpB, hqB⟩
    obtain ⟨t, rfl⟩ := mem_grassmannBlocks_iff.mp hB
    have hsub := union_subset (mem_grassmannBlock_iff.mp hpB) (mem_grassmannBlock_iff.mp hqB)
    exact le_antisymm (by rw [← t.2]; exact card_le_card hsub) (three_le_card_union_of_ne hpq)
  · have hpq : p ≠ q := fun h ↦ by subst h; rw [union_idempotent, p.2] at hu; omega
    exact ⟨hpq, grassmannBlock ⟨p.1 ∪ q.1, hu⟩, grassmannBlock_mem_grassmannBlocks _,
      mem_grassmannBlock_iff.mpr subset_union_left,
      mem_grassmannBlock_iff.mpr subset_union_right⟩

/-- Two Grassmann points `p, q` are collinear in `grassmannBlocks V` iff `#(p.1 ∩ q.1) = 1`. -/
theorem collinear_grassmannBlocks_iff {p q : GrassmannPoint V} :
    Collinear (grassmannBlocks V) p q ↔ #(p.1 ∩ q.1) = 1 := by
  have h := card_union_add_card_inter p.1 q.1
  rw [p.2, q.2] at h; rw [collinear_grassmannBlocks_iff_card_union]; omega

/-- The collinearity graph of `grassmannBlocks U` is `SimpleGraph.johnsonGraph U 2`. -/
@[simp] theorem collinearityGraph_grassmannBlocks (U : Type*) [Fintype U] [DecidableEq U] :
    collinearityGraph (grassmannBlocks U) = SimpleGraph.johnsonGraph U 2 := by
  ext p q
  rw [collinearityGraph_adj, collinear_grassmannBlocks_iff, SimpleGraph.johnsonGraph_adj]; omega

/-- For collinear `p, q`, `blockOfCollinear h` equals `grassmannBlock ⟨p.1 ∪ q.1, ...⟩`. -/
theorem blockOfCollinear_eq_grassmannBlock {p q : GrassmannPoint V}
    (h : Collinear (grassmannBlocks V) p q) :
    blockOfCollinear h =
      grassmannBlock ⟨p.1 ∪ q.1, collinear_grassmannBlocks_iff_card_union.mp h⟩ :=
  (eq_blockOfCollinear h (grassmannBlock_mem_grassmannBlocks _)
    (mem_grassmannBlock_iff.mpr subset_union_left)
    (mem_grassmannBlock_iff.mpr subset_union_right)).symm

/-- For collinear `p, q` in `grassmannBlocks V`, `blockSupport (blockOfCollinear h) = p.1 ∪ q.1`. -/
theorem blockOfCollinear_grassmannBlocks {p q : GrassmannPoint V}
    (h : Collinear (grassmannBlocks V) p q) : blockSupport (blockOfCollinear h) = p.1 ∪ q.1 := by
  rw [blockOfCollinear_eq_grassmannBlock h, blockSupport_grassmannBlock]

/-- For collinear `p, q` in `grassmannBlocks V`, the underlying `2`-subset of
`SteinerTriple.third (grassmannBlocks V) p q` is `symmDiff p.1 q.1`. -/
theorem third_grassmannBlocks_val_of_collinear {p q : GrassmannPoint V}
    (h : Collinear (grassmannBlocks V) p q) :
    (SteinerTriple.third (grassmannBlocks V) p q).1 = symmDiff p.1 q.1 := by
  have hu : #(p.1 ∪ q.1) = 3 := collinear_grassmannBlocks_iff_card_union.mp h
  have hi : #(p.1 ∩ q.1) = 1 := collinear_grassmannBlocks_iff.mp h
  have hsd_eq : symmDiff p.1 q.1 = (p.1 ∪ q.1) \ (p.1 ∩ q.1) := by ext x; simp [mem_symmDiff]; tauto
  have hcard_sd : #(symmDiff p.1 q.1) = 2 := by
    have hsub : p.1 ∩ q.1 ⊆ p.1 ∪ q.1 := inter_subset_left.trans subset_union_left
    have hadd := card_sdiff_add_card_eq_card hsub
    rw [hsd_eq]; omega
  let r : GrassmannPoint V := ⟨symmDiff p.1 q.1, hcard_sd⟩
  obtain ⟨w, hw⟩ := card_eq_one.mp hi
  have hw_mem : w ∈ p.1 ∧ w ∈ q.1 := mem_inter.mp (hw ▸ mem_singleton_self w)
  have hw_not_r : w ∉ r.1 := by
    change w ∉ symmDiff p.1 q.1; rw [hsd_eq, mem_sdiff, mem_inter]; exact fun ⟨_, hn⟩ ↦ hn hw_mem
  have hthird : SteinerTriple.third (grassmannBlocks V) p q = r :=
    (third_eq_iff_of_collinear h).mpr
      ⟨fun heq ↦ hw_not_r (heq ▸ hw_mem.1), fun heq ↦ hw_not_r (heq ▸ hw_mem.2),
        grassmannBlock ⟨p.1 ∪ q.1, hu⟩, grassmannBlock_mem_grassmannBlocks _,
        mem_grassmannBlock_iff.mpr subset_union_left,
        mem_grassmannBlock_iff.mpr subset_union_right,
        mem_grassmannBlock_iff.mpr (by rw [show r.1 = _ from hsd_eq]; exact sdiff_subset)⟩
  exact congrArg Subtype.val hthird

/-- Pairwise distinct `i, j, k : V` determine collinear Grassmann points `{i, j}` and `{i, k}`. -/
theorem collinear_grassmannPointOfPair {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Collinear (grassmannBlocks V) (grassmannPointOfPair hij) (grassmannPointOfPair hik) := by
  rw [collinear_iff]
  have hne : grassmannPointOfPair hij ≠ grassmannPointOfPair hik := fun h ↦ by
    have hj : j ∈ (grassmannPointOfPair hik).1 := h ▸ by simp
    simp [hij.symm, hjk] at hj
  refine ⟨hne, grassmannBlockOfTriple hij hik hjk, grassmannBlockOfTriple_mem_grassmannBlocks _ _ _,
    ?_, ?_⟩ <;> · rw [grassmannBlockOfTriple_eq_insert]; simp

/-- The unique block through `grassmannPointOfPair hij` and `grassmannPointOfPair hik` is
`grassmannBlockOfTriple hij hik hjk`. -/
@[simp] theorem blockOfCollinear_grassmannPointOfPair {i j k : V} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    (h : Collinear (grassmannBlocks V) (grassmannPointOfPair hij) (grassmannPointOfPair hik) :=
      collinear_grassmannPointOfPair hij hik hjk) :
    blockOfCollinear h = grassmannBlockOfTriple hij hik hjk := by
  symm
  refine eq_blockOfCollinear h (grassmannBlockOfTriple_mem_grassmannBlocks hij hik hjk) ?_ ?_ <;>
    · rw [grassmannBlockOfTriple_eq_insert]; simp

/-- In `grassmannBlocks V`, `SteinerTriple.third` takes `{i, j}` and `{i, k}` to `{j, k}`. -/
@[simp] theorem third_grassmannPointOfPair {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    SteinerTriple.third (grassmannBlocks V) (grassmannPointOfPair hij) (grassmannPointOfPair hik) =
      grassmannPointOfPair hjk := by
  apply Subtype.ext
  rw [third_grassmannBlocks_val_of_collinear (collinear_grassmannPointOfPair hij hik hjk)]
  ext x; simp only [grassmannPointOfPair_val, mem_symmDiff, mem_insert, mem_singleton]; grind

end PartialTripleAndJohnson

/-! ### 4. Pasch Quadrilaterals and Bijection with `4`-Subsets -/

section GrassmannPasch

variable {V : Type*} [DecidableEq V]

/-- The `4`-block Pasch family associated to `ρ : {ρ : Finset V // #ρ = 4}`. -/
def grassmannPasch (ρ : {ρ : Finset V // #ρ = 4}) : Finset (Finset (GrassmannPoint V)) :=
  (ρ.1.powersetCard 3).attach.image fun t ↦ grassmannBlock ⟨t.1, (mem_powersetCard.mp t.2).2⟩

/-- Definitional unfolding of `PartialSteiner.grassmannPasch`. -/
theorem grassmannPasch_def (ρ : {ρ : Finset V // #ρ = 4}) :
    grassmannPasch ρ =
      (ρ.1.powersetCard 3).attach.image fun t ↦
        grassmannBlock ⟨t.1, (mem_powersetCard.mp t.2).2⟩ := by rfl

/-- Membership characterization for `PartialSteiner.grassmannPasch`. -/
@[simp, grind =] theorem mem_grassmannPasch_iff {ρ : {ρ : Finset V // #ρ = 4}}
    {b : Finset (GrassmannPoint V)} :
    b ∈ grassmannPasch ρ ↔ ∃ t : {t : Finset V // #t = 3}, t.1 ⊆ ρ.1 ∧ b = grassmannBlock t := by
  rw [grassmannPasch_def, mem_image]
  exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨⟨t.1, (mem_powersetCard.mp t.2).2⟩, (mem_powersetCard.mp t.2).1,
    ht.symm⟩, fun ⟨t, hsub, hEq⟩ ↦
    ⟨⟨t.1, mem_powersetCard.mpr ⟨hsub, t.2⟩⟩, mem_attach _ _, hEq.symm⟩⟩

/-- Every `grassmannPasch ρ` consists of `4` blocks. -/
@[simp, grind =] theorem card_grassmannPasch (ρ : {ρ : Finset V // #ρ = 4}) :
    #(grassmannPasch ρ) = 4 := by
  rw [grassmannPasch_def, card_image_of_injective]
  · rw [card_attach, card_powersetCard, ρ.2]; decide
  · intro a b hab; dsimp only at hab
    exact Subtype.ext (Subtype.mk.inj (grassmannBlock_injective hab))

/-- The union of `blockSupport` over `grassmannPasch ρ` recovers `ρ.1`. -/
@[simp] theorem biUnion_blockSupport_grassmannPasch (ρ : {ρ : Finset V // #ρ = 4}) :
    (grassmannPasch ρ).biUnion blockSupport = ρ.1 := by
  ext v; simp only [mem_biUnion, mem_grassmannPasch_iff]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨_, ⟨t, hsub, rfl⟩, hv⟩; rw [blockSupport_grassmannBlock] at hv; exact hsub hv
  · have hcard : #(ρ.1.erase v) = 3 := by rw [card_erase_of_mem hv, ρ.2]
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #(ρ.1.erase v) by omega)
    let t : {t : Finset V // #t = 3} :=
      ⟨ρ.1.erase w, by rw [card_erase_of_mem (mem_of_mem_erase hw), ρ.2]⟩
    refine ⟨grassmannBlock t, ⟨t, erase_subset w ρ.1, rfl⟩, ?_⟩
    rw [blockSupport_grassmannBlock]; exact mem_erase.mpr ⟨(ne_of_mem_erase hw).symm, hv⟩

/-- `PartialSteiner.grassmannPasch` is injective. -/
theorem grassmannPasch_injective : Function.Injective (grassmannPasch (V := V)) := fun _ _ h ↦
  Subtype.ext (by simpa using congrArg (fun P ↦ P.biUnion blockSupport) h)

private lemma biUnion_id_grassmannPasch (ρ : {ρ : Finset V // #ρ = 4}) :
    (grassmannPasch ρ).biUnion id =
      (ρ.1.powersetCard 2).attach.image fun p ↦ ⟨p.1, (mem_powersetCard.mp p.2).2⟩ := by
  ext p; simp only [mem_biUnion, id_eq, mem_grassmannPasch_iff, mem_image, mem_attach, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, hsub, rfl⟩, hp⟩
    exact ⟨⟨p.1, mem_powersetCard.mpr ⟨(mem_grassmannBlock_iff.mp hp).trans hsub, p.2⟩⟩,
      Subtype.ext rfl⟩
  · rintro ⟨q, rfl⟩
    have hqsub : q.1 ⊆ ρ.1 := (mem_powersetCard.mp q.2).1
    have hqcard : #q.1 = 2 := (mem_powersetCard.mp q.2).2
    have hadd := card_sdiff_add_card_eq_card hqsub; rw [ρ.2, hqcard] at hadd
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #(ρ.1 \ q.1) by omega)
    rw [mem_sdiff] at hw
    let t : {t : Finset V // #t = 3} := ⟨insert w q.1, by rw [card_insert_of_notMem hw.2, hqcard]⟩
    exact ⟨grassmannBlock t, ⟨t, insert_subset hw.1 hqsub, rfl⟩,
      mem_grassmannBlock_iff.mpr (subset_insert w q.1)⟩

variable [Fintype V]

/-- Under `[Fintype V]`, `b ∈ grassmannPasch ρ` iff `b ∈ grassmannBlocks V` and
`blockSupport b ⊆ ρ.1`. -/
theorem mem_grassmannPasch_iff_blockSupport {ρ : {ρ : Finset V // #ρ = 4}}
    {b : Finset (GrassmannPoint V)} :
    b ∈ grassmannPasch ρ ↔ b ∈ grassmannBlocks V ∧ blockSupport b ⊆ ρ.1 := by
  rw [mem_grassmannPasch_iff]
  exact ⟨fun ⟨t, hsub, hEq⟩ ↦ ⟨hEq ▸ grassmannBlock_mem_grassmannBlocks t,
      by subst hEq; simpa using hsub⟩,
    fun ⟨hb, hsub⟩ ↦ ⟨⟨blockSupport b, card_blockSupport_of_mem hb⟩, hsub,
      (grassmannBlock_blockSupport hb).symm⟩⟩

/-- Every `grassmannPasch ρ` is a Pasch configuration of `grassmannBlocks V`. -/
theorem isPasch_grassmannPasch (ρ : {ρ : Finset V // #ρ = 4}) :
    IsPasch (grassmannBlocks V) (grassmannPasch ρ) := by
  rw [isPasch_iff_card_biUnion]
  refine ⟨fun b hb ↦ (mem_grassmannPasch_iff_blockSupport.mp hb).1, card_grassmannPasch ρ, ?_⟩
  rw [biUnion_id_grassmannPasch, card_image_of_injective]
  · rw [card_attach, card_powersetCard, ρ.2]; decide
  · intro a b hab; dsimp only at hab; exact Subtype.ext (Subtype.mk.inj hab)

private lemma exists_insert_blockSupport_of_off_base {B₀ B : Finset (GrassmannPoint V)}
    (hB₀ : B₀ ∈ grassmannBlocks V) (hB : B ∈ grassmannBlocks V) (x y : GrassmannPoint V)
    (hxB₀ : x ∈ B₀) (hynotB₀ : y ∉ B₀) (hxB : x ∈ B) (hyB : y ∈ B) :
    ∃ r : V, r ∉ blockSupport B₀ ∧ blockSupport B = insert r x.1 ∧
      ∀ z ∈ B, z ≠ x → r ∈ z.1 := by
  have hB₀eq := grassmannBlock_blockSupport hB₀
  have hBeq := grassmannBlock_blockSupport hB
  have hxt₀ : x.1 ⊆ blockSupport B₀ :=
    (mem_grassmannBlock_iff (t := ⟨blockSupport B₀, card_blockSupport_of_mem hB₀⟩)).mp
      (by rwa [hB₀eq])
  have hxt : x.1 ⊆ blockSupport B :=
    (mem_grassmannBlock_iff (t := ⟨blockSupport B, card_blockSupport_of_mem hB⟩)).mp
      (by rwa [hBeq])
  have hadd := card_sdiff_add_card_eq_card hxt
  rw [card_blockSupport_of_mem hB, x.2] at hadd
  obtain ⟨r, hr⟩ := card_eq_one.mp (show #(blockSupport B \ x.1) = 1 by omega)
  have hrmem : r ∈ blockSupport B ∧ r ∉ x.1 := mem_sdiff.mp (hr ▸ mem_singleton_self r)
  have hins : blockSupport B = insert r x.1 := (eq_of_subset_of_card_le (insert_subset hrmem.1 hxt)
    (by rw [card_blockSupport_of_mem hB, card_insert_of_notMem hrmem.2, x.2])).symm
  have hrnot : r ∉ blockSupport B₀ := fun hr₀ ↦ by
    have ht_eq : blockSupport B = blockSupport B₀ :=
      eq_of_subset_of_card_le (hins ▸ insert_subset hr₀ hxt₀)
        (by rw [card_blockSupport_of_mem hB₀, card_blockSupport_of_mem hB])
    have hBB₀ : B = B₀ := by
      rw [← hBeq, ← hB₀eq]; exact congrArg grassmannBlock (Subtype.ext ht_eq)
    exact hynotB₀ (hBB₀ ▸ hyB)
  refine ⟨r, hrnot, hins, fun z hzB hzx ↦ ?_⟩
  have hzt : z.1 ⊆ insert r x.1 := by
    rw [← hins]
    exact (mem_grassmannBlock_iff (t := ⟨blockSupport B, card_blockSupport_of_mem hB⟩)).mp
      (by rwa [hBeq])
  by_contra hrnotz
  have hzx_sub : z.1 ⊆ x.1 := fun w hw ↦
    (mem_insert.mp (hzt hw)).resolve_left (fun hwr ↦ hrnotz (hwr ▸ hw))
  exact hzx (Subtype.ext (eq_of_subset_of_card_le hzx_sub (by rw [z.2, x.2])))

private lemma exists_eq_grassmannPasch_of_isPasch {P : Finset (Finset (GrassmannPoint V))}
    (hP : IsPasch (grassmannBlocks V) P) :
    ∃ ρ : {ρ : Finset V // #ρ = 4}, P = grassmannPasch ρ := by
  have hPcard : #P = 4 := (isPasch_iff.mp hP).2.1
  obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, hnodup, hPeq, hPsub⟩ := isPasch_iff_exists_six.mp hP
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hx12, hx13, hx1y1, hx1y2, hx1y3⟩, ⟨hx23, hx2y1, hx2y2, hx2y3⟩,
    ⟨hx3y1, hx3y2, hx3y3⟩, ⟨_, _⟩, _⟩
  let B₀ : Finset (GrassmannPoint V) := {x₁, x₂, x₃}
  let B₁ : Finset (GrassmannPoint V) := {x₁, y₂, y₃}
  let B₂ : Finset (GrassmannPoint V) := {y₁, x₂, y₃}
  let B₃ : Finset (GrassmannPoint V) := {y₁, y₂, x₃}
  have hB₀ : B₀ ∈ grassmannBlocks V := hPsub (hPeq ▸ by simp [B₀])
  have hB₁ : B₁ ∈ grassmannBlocks V := hPsub (hPeq ▸ by simp [B₁])
  have hB₂ : B₂ ∈ grassmannBlocks V := hPsub (hPeq ▸ by simp [B₂])
  have hB₃ : B₃ ∈ grassmannBlocks V := hPsub (hPeq ▸ by simp [B₃])
  have hy₂notB₀ : y₂ ∉ B₀ := by simp [B₀, Ne.symm hx1y2, Ne.symm hx2y2, Ne.symm hx3y2]
  have hy₃notB₀ : y₃ ∉ B₀ := by simp [B₀, Ne.symm hx1y3, Ne.symm hx2y3, Ne.symm hx3y3]
  obtain ⟨r₁, hr₁not, ht₁, hr₁mem⟩ := exists_insert_blockSupport_of_off_base hB₀ hB₁ x₁ y₃
    (by simp [B₀]) hy₃notB₀ (by simp [B₁]) (by simp [B₁])
  obtain ⟨r₂, _, ht₂, _⟩ := exists_insert_blockSupport_of_off_base hB₀ hB₂ x₂ y₃
    (by simp [B₀]) hy₃notB₀ (by simp [B₂]) (by simp [B₂])
  obtain ⟨r₃, _, ht₃, _⟩ := exists_insert_blockSupport_of_off_base hB₀ hB₃ x₃ y₂
    (by simp [B₀]) hy₂notB₀ (by simp [B₃]) (by simp [B₃])
  have hr₁y₂ : r₁ ∈ y₂.1 := hr₁mem y₂ (by simp [B₁]) (Ne.symm hx1y2)
  have hr₁y₃ : r₁ ∈ y₃.1 := hr₁mem y₃ (by simp [B₁]) (Ne.symm hx1y3)
  have hy₃t₂ : y₃.1 ⊆ insert r₂ x₂.1 :=
    ht₂ ▸ fun w hw ↦ mem_blockSupport_iff.mpr ⟨y₃, by simp [B₂], hw⟩
  have hy₂t₃ : y₂.1 ⊆ insert r₃ x₃.1 :=
    ht₃ ▸ fun w hw ↦ mem_blockSupport_iff.mpr ⟨y₂, by simp [B₃], hw⟩
  have hr12 : r₁ = r₂ := (mem_insert.mp (hy₃t₂ hr₁y₃)).resolve_right fun h ↦
    hr₁not (mem_blockSupport_iff.mpr ⟨x₂, by simp [B₀], h⟩)
  have hr13 : r₁ = r₃ := (mem_insert.mp (hy₂t₃ hr₁y₂)).resolve_right fun h ↦
    hr₁not (mem_blockSupport_iff.mpr ⟨x₃, by simp [B₀], h⟩)
  let ρ : {ρ : Finset V // #ρ = 4} :=
    ⟨insert r₁ (blockSupport B₀), by
      rw [card_insert_of_notMem hr₁not, card_blockSupport_of_mem hB₀]⟩
  refine ⟨ρ, eq_of_subset_of_card_le (fun D hD ↦ ?_) (by rw [card_grassmannPasch, hPcard])⟩
  rw [mem_grassmannPasch_iff_blockSupport]
  refine ⟨hPsub hD, ?_⟩
  rw [hPeq] at hD; simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact subset_insert r₁ (blockSupport B₀)
  · rw [ht₁]
    exact insert_subset_insert r₁ fun w hw ↦ mem_blockSupport_iff.mpr ⟨x₁, by simp [B₀], hw⟩
  · rw [ht₂, ← hr12]
    exact insert_subset_insert r₁ fun w hw ↦ mem_blockSupport_iff.mpr ⟨x₂, by simp [B₀], hw⟩
  · rw [ht₃, ← hr13]
    exact insert_subset_insert r₁ fun w hw ↦ mem_blockSupport_iff.mpr ⟨x₃, by simp [B₀], hw⟩

private lemma card_biUnion_blockSupport_of_isPasch {P : Finset (Finset (GrassmannPoint V))}
    (hP : IsPasch (grassmannBlocks V) P) : #(P.biUnion blockSupport) = 4 := by
  obtain ⟨ρ, rfl⟩ := exists_eq_grassmannPasch_of_isPasch hP; simpa using ρ.2

/-- Canonical bijection `{ρ : Finset U // #ρ = 4} ≃ {P // IsPasch (grassmannBlocks U) P}` between
`4`-subsets of `U` and Pasch configurations of `grassmannBlocks U`. -/
def grassmannPaschEquiv (U : Type*) [Fintype U] [DecidableEq U] :
    {ρ : Finset U // #ρ = 4} ≃ {P // IsPasch (grassmannBlocks U) P} where
  toFun ρ := ⟨grassmannPasch ρ, isPasch_grassmannPasch ρ⟩
  invFun P := ⟨P.1.biUnion blockSupport, card_biUnion_blockSupport_of_isPasch P.2⟩
  left_inv ρ := Subtype.ext (biUnion_blockSupport_grassmannPasch ρ)
  right_inv P := by
    apply Subtype.ext; dsimp only
    obtain ⟨ρ, hρ⟩ := exists_eq_grassmannPasch_of_isPasch P.2
    have hsub : (⟨P.1.biUnion blockSupport, card_biUnion_blockSupport_of_isPasch P.2⟩ :
        {ρ : Finset U // #ρ = 4}) = ρ := by
      apply Subtype.ext; dsimp only; rw [hρ, biUnion_blockSupport_grassmannPasch]
    rw [hsub, hρ]

/-- Forward action of `PartialSteiner.grassmannPaschEquiv` applies `grassmannPasch`. -/
@[simp] theorem grassmannPaschEquiv_apply_val (ρ : {ρ : Finset V // #ρ = 4}) :
    (grassmannPaschEquiv V ρ).1 = grassmannPasch ρ := by rfl

/-- Inverse action of `PartialSteiner.grassmannPaschEquiv` takes the union of `blockSupport`. -/
@[simp] theorem grassmannPaschEquiv_symm_apply_val (P : {P // IsPasch (grassmannBlocks V) P}) :
    ((grassmannPaschEquiv V).symm P).1 = P.1.biUnion blockSupport := by rfl

end GrassmannPasch

/-! ### 5. Functoriality, Automorphism Group `Perm V ≃* Aut`, and Boundary Orders -/

section AutomorphismsAndOrders

/-- Equivalence `GrassmannPoint V ≃ GrassmannPoint W` induced by `e : V ≃ W`. -/
def grassmannPointEquiv {V W : Type*} (e : V ≃ W) : GrassmannPoint V ≃ GrassmannPoint W where
  toFun p := ⟨p.1.map e.toEmbedding, by simp [p.2]⟩
  invFun q := ⟨q.1.map e.symm.toEmbedding, by simp [q.2]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp

/-- Underlying `2`-subset action of `PartialSteiner.grassmannPointEquiv`. -/
@[simp, grind =] theorem grassmannPointEquiv_apply_val {V W : Type*} (e : V ≃ W)
    (p : GrassmannPoint V) : (grassmannPointEquiv e p).1 = p.1.map e.toEmbedding := by rfl

/-- Symmetry of `PartialSteiner.grassmannPointEquiv`. -/
@[simp] theorem grassmannPointEquiv_symm {V W : Type*} (e : V ≃ W) :
    (grassmannPointEquiv e).symm = grassmannPointEquiv e.symm := by rfl

/-- `PartialSteiner.grassmannPointEquiv` sends `Equiv.refl V` to `Equiv.refl (GrassmannPoint V)`. -/
@[simp] theorem grassmannPointEquiv_refl (V : Type*) :
    grassmannPointEquiv (Equiv.refl V) = Equiv.refl (GrassmannPoint V) := by ext p x; simp

/-- Action of `PartialSteiner.grassmannPointEquiv` on `grassmannPointOfPair`. -/
@[simp] theorem grassmannPointEquiv_grassmannPointOfPair {V W : Type*} [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) {u v : V} (huv : u ≠ v) :
    grassmannPointEquiv e (grassmannPointOfPair huv) =
      grassmannPointOfPair (e.injective.ne huv) := by ext w; simp

private lemma map_grassmannBlock_eq {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (t : {t : Finset V // #t = 3}) :
    (grassmannBlock t).map (grassmannPointEquiv e).toEmbedding =
      grassmannBlock ⟨t.1.map e.toEmbedding, by simp [t.2]⟩ := by
  ext q
  rw [mem_map_equiv, grassmannPointEquiv_symm, mem_grassmannBlock_iff, mem_grassmannBlock_iff]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa using mem_map_of_mem e.toEmbedding (h (mem_map_of_mem _ hy))
  · rw [grassmannPointEquiv_apply_val, mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa using mem_map_of_mem e.symm.toEmbedding (h hy)

/-- Functorial block-family isomorphism
`SteinerTriple.Iso (grassmannBlocks V) (grassmannBlocks W)` induced by `e : V ≃ W`. -/
def grassmannIso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) : SteinerTriple.Iso (grassmannBlocks V) (grassmannBlocks W) where
  toEquiv := grassmannPointEquiv e
  map_mem_iff {B} := by
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨t', ht'⟩ := mem_grassmannBlocks_iff.mp hB
      have hB_eq : B = (B.map (grassmannPointEquiv e).toEmbedding).map
          (grassmannPointEquiv e.symm).toEmbedding := by ext p; simp
      rw [hB_eq, ← ht', map_grassmannBlock_eq]; exact grassmannBlock_mem_grassmannBlocks _
    · obtain ⟨t, rfl⟩ := mem_grassmannBlocks_iff.mp hB
      rw [map_grassmannBlock_eq]; exact grassmannBlock_mem_grassmannBlocks _

/-- Underlying equivalence of `PartialSteiner.grassmannIso`. -/
@[simp] theorem grassmannIso_toEquiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) : (grassmannIso e).toEquiv = grassmannPointEquiv e := by rfl

/-- Underlying `2`-subset action of `PartialSteiner.grassmannIso`. -/
@[simp, grind =] theorem grassmannIso_apply_val {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (p : GrassmannPoint V) :
    (grassmannIso e p).1 = p.1.map e.toEmbedding := by rfl

/-- Action of `PartialSteiner.grassmannIso` on `grassmannPointOfPair`. -/
@[simp] theorem grassmannIso_apply_grassmannPointOfPair {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) {u v : V} (huv : u ≠ v) :
    grassmannIso e (grassmannPointOfPair huv) = grassmannPointOfPair (e.injective.ne huv) :=
  grassmannPointEquiv_grassmannPointOfPair e huv

/-- `PartialSteiner.grassmannIso` sends `Equiv.refl V` to `SteinerTriple.Iso.refl`. -/
@[simp] theorem grassmannIso_refl (V : Type*) [Fintype V] [DecidableEq V] :
    grassmannIso (Equiv.refl V) = SteinerTriple.Iso.refl (grassmannBlocks V) := by
  apply SteinerTriple.Iso.ext; simp

/-- `PartialSteiner.grassmannIso` commutes with `.symm`. -/
@[simp] theorem grassmannIso_symm {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) : (grassmannIso e).symm = grassmannIso e.symm := by
  apply SteinerTriple.Iso.ext; simp

/-- `PartialSteiner.grassmannIso` commutes with `.trans`. -/
theorem grassmannIso_trans {V W U : Type*} [Fintype V] [Fintype W] [Fintype U] [DecidableEq V]
    [DecidableEq W] [DecidableEq U] (e₁ : V ≃ W) (e₂ : W ≃ U) :
    (grassmannIso e₁).trans (grassmannIso e₂) = grassmannIso (e₁.trans e₂) := by
  apply SteinerTriple.Iso.ext; ext p z
  simp only [SteinerTriple.Iso.trans_toEquiv, grassmannIso_toEquiv, Equiv.trans_apply,
    grassmannPointEquiv_apply_val, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨e₁ v, ⟨v, hv, rfl⟩, h⟩⟩

/-- Group homomorphism `Equiv.Perm V →* SteinerTriple.Aut (grassmannBlocks V)` sending `σ` to
`grassmannIso σ`. -/
def grassmannAutHom (V : Type*) [Fintype V] [DecidableEq V] :
    Equiv.Perm V →* SteinerTriple.Aut (grassmannBlocks V) where
  toFun σ := grassmannIso σ
  map_one' := grassmannIso_refl V
  map_mul' σ₁ σ₂ := (grassmannIso_trans σ₂ σ₁).symm

/-- Evaluation of `PartialSteiner.grassmannAutHom` is `PartialSteiner.grassmannIso`. -/
@[simp] theorem grassmannAutHom_apply {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    grassmannAutHom V σ = grassmannIso σ := by rfl

/-- When `3 ≤ Fintype.card V`, `PartialSteiner.grassmannAutHom V` is injective. -/
theorem injective_grassmannAutHom {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) : Function.Injective (grassmannAutHom V) := by
  rw [injective_iff_map_eq_one]; intro σ hσ; ext v
  have hcard : 1 < #((Finset.univ : Finset V).erase v) := by
    rw [card_erase_of_mem (mem_univ v), card_univ]; omega
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp hcard
  have hvx : v ≠ x := (ne_of_mem_erase hx).symm
  have hvy : v ≠ y := (ne_of_mem_erase hy).symm
  have hp₁ : grassmannIso σ (grassmannPointOfPair hvx) = grassmannPointOfPair hvx := by
    simpa using DFunLike.congr_fun hσ (grassmannPointOfPair hvx)
  have hp₂ : grassmannIso σ (grassmannPointOfPair hvy) = grassmannPointOfPair hvy := by
    simpa using DFunLike.congr_fun hσ (grassmannPointOfPair hvy)
  have hmem₁ : σ v ∈ ({v, x} : Finset V) := by
    have hval := congrArg Subtype.val hp₁
    rw [grassmannIso_apply_grassmannPointOfPair, grassmannPointOfPair_val,
      grassmannPointOfPair_val] at hval
    exact hval ▸ mem_insert_self (σ v) _
  have hmem₂ : σ v ∈ ({v, y} : Finset V) := by
    have hval := congrArg Subtype.val hp₂
    rw [grassmannIso_apply_grassmannPointOfPair, grassmannPointOfPair_val,
      grassmannPointOfPair_val] at hval
    exact hval ▸ mem_insert_self (σ v) _
  simp only [mem_insert, mem_singleton, Equiv.Perm.one_apply] at hmem₁ hmem₂ ⊢; grind

private def pointStar {V : Type*} [Fintype V] [DecidableEq V] (ω : V) : Finset (GrassmannPoint V) :=
  Finset.univ.filter (fun p ↦ ω ∈ p.1)

private lemma mem_pointStar_iff {V : Type*} [Fintype V] [DecidableEq V] {ω : V}
    {p : GrassmannPoint V} : p ∈ pointStar ω ↔ ω ∈ p.1 := by simp [pointStar]

private lemma card_pointStar {V : Type*} [Fintype V] [DecidableEq V] (ω : V) :
    #(pointStar ω) = Fintype.card V - 1 := by
  have hbij : #(pointStar ω) = #((Finset.univ : Finset V).erase ω) := by
    symm
    refine card_bij (fun x hx ↦ grassmannPointOfPair (ne_of_mem_erase hx).symm)
      (fun x _ ↦ mem_pointStar_iff.mpr (by simp)) (fun x₁ hx₁ x₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · have hval := congrArg Subtype.val heq
      rw [grassmannPointOfPair_val, grassmannPointOfPair_val] at hval
      have hmem : x₁ ∈ ({ω, x₂} : Finset V) := hval ▸ by simp
      exact (mem_insert.mp hmem).elim (fun h ↦ absurd h (ne_of_mem_erase hx₁)) mem_singleton.mp
    · rw [mem_pointStar_iff] at hp
      obtain ⟨x, hx⟩ := card_eq_one.mp (show #(p.1.erase ω) = 1 by rw [card_erase_of_mem hp, p.2])
      have hxm : x ∈ p.1.erase ω := hx ▸ mem_singleton_self x
      refine ⟨x, mem_erase.mpr ⟨ne_of_mem_erase hxm, mem_univ x⟩, Subtype.ext ?_⟩
      rw [grassmannPointOfPair_val, ← hx, insert_erase hp]
  rw [hbij, card_erase_of_mem (mem_univ ω), card_univ]

private lemma pointStar_injective {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) : Function.Injective (pointStar (V := V)) := by
  intro u v huv_eq; by_contra huv
  have hcard : 0 < #(((Finset.univ : Finset V).erase u).erase v) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ]; omega
  obtain ⟨w, hw⟩ := card_pos.mp hcard
  rw [mem_erase, mem_erase] at hw
  have hmem : grassmannPointOfPair hw.2.1.symm ∈ pointStar v :=
    huv_eq ▸ mem_pointStar_iff.mpr (by simp)
  rw [mem_pointStar_iff, grassmannPointOfPair_val, mem_insert, mem_singleton] at hmem
  exact hmem.elim (fun h ↦ huv h.symm) (fun h ↦ hw.1 h.symm)

private def IsPointStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (GrassmannPoint V)) : Prop :=
  #S = Fintype.card V - 1 ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Collinear (grassmannBlocks V) p q) ∧
    S ∉ grassmannBlocks V

private lemma isPointStar_pointStar {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 4 ≤ Fintype.card V) (ω : V) : IsPointStar (pointStar ω) := by
  refine ⟨card_pointStar ω, fun p hp q hq hpq ↦ ?_, fun hmem ↦ ?_⟩
  · rw [collinear_grassmannBlocks_iff]
    have hpos : 0 < #(p.1 ∩ q.1) :=
      card_pos.mpr ⟨ω, mem_inter.mpr ⟨mem_pointStar_iff.mp hp, mem_pointStar_iff.mp hq⟩⟩
    have hlt : #(p.1 ∩ q.1) < 2 := by
      by_contra hge
      have hp_eq : p.1 ∩ q.1 = p.1 :=
        eq_of_subset_of_card_le inter_subset_left (by rw [p.2]; omega)
      have hq_eq : p.1 ∩ q.1 = q.1 :=
        eq_of_subset_of_card_le inter_subset_right (by rw [q.2]; omega)
      exact hpq (Subtype.ext (hp_eq.symm.trans hq_eq))
    omega
  · have hsupp_univ : blockSupport (pointStar ω) = Finset.univ := by
      ext v; simp only [mem_blockSupport_iff, mem_pointStar_iff, mem_univ, iff_true]
      rcases eq_or_ne v ω with rfl | hvω
      · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < #((Finset.univ : Finset V).erase v) by
          rw [card_erase_of_mem (mem_univ v), card_univ]; omega)
        exact ⟨grassmannPointOfPair (ne_of_mem_erase hu).symm, by simp, by simp⟩
      · exact ⟨grassmannPointOfPair hvω.symm, by simp, by simp⟩
    have h3 := card_blockSupport_of_mem hmem
    rw [hsupp_univ, card_univ] at h3; omega

private lemma exists_pointStar_of_isPointStar {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 4 ≤ Fintype.card V) {S : Finset (GrassmannPoint V)} (hS : IsPointStar S) :
    ∃ ω : V, S = pointStar ω := by
  rcases hS with ⟨hScard, hScoll, hSnotB⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hp12⟩ := one_lt_card_iff.mp (show 1 < #S by omega)
  obtain ⟨ω, hω⟩ := card_eq_one.mp (collinear_grassmannBlocks_iff.mp (hScoll p₁ hp₁ p₂ hp₂ hp12))
  have hω_mem : ω ∈ p₁.1 ∧ ω ∈ p₂.1 := mem_inter.mp (hω ▸ mem_singleton_self ω)
  have h1x : #(p₁.1.erase ω) = 1 := by rw [card_erase_of_mem hω_mem.1, p₁.2]
  have h1y : #(p₂.1.erase ω) = 1 := by rw [card_erase_of_mem hω_mem.2, p₂.2]
  obtain ⟨x, hx⟩ := card_eq_one.mp h1x
  obtain ⟨y, hy⟩ := card_eq_one.mp h1y
  have hωx : ω ≠ x := (ne_of_mem_erase (hx ▸ mem_singleton_self x)).symm
  have hωy : ω ≠ y := (ne_of_mem_erase (hy ▸ mem_singleton_self y)).symm
  have hp₁_val : p₁.1 = {ω, x} := by rw [← hx, insert_erase hω_mem.1]
  have hp₂_val : p₂.1 = {ω, y} := by rw [← hy, insert_erase hω_mem.2]
  have hxy : x ≠ y := fun h ↦ hp12 (Subtype.ext (by rw [hp₁_val, hp₂_val, h]))
  have hsub_star : S ⊆ pointStar ω := by
    intro q₀ hq₀; rw [mem_pointStar_iff]; by_contra hωq₀
    have hq₀_eq : ∀ q ∈ S, ω ∉ q.1 → q.1 = {x, y} := by
      intro q hq hωq
      obtain ⟨z₁, hz₁⟩ := card_eq_one.mp (collinear_grassmannBlocks_iff.mp
        (hScoll p₁ hp₁ q hq fun h ↦ hωq (h ▸ hω_mem.1)))
      obtain ⟨z₂, hz₂⟩ := card_eq_one.mp (collinear_grassmannBlocks_iff.mp
        (hScoll p₂ hp₂ q hq fun h ↦ hωq (h ▸ hω_mem.2)))
      have hz₁m : z₁ ∈ p₁.1 ∧ z₁ ∈ q.1 := mem_inter.mp (hz₁ ▸ mem_singleton_self z₁)
      have hz₂m : z₂ ∈ p₂.1 ∧ z₂ ∈ q.1 := mem_inter.mp (hz₂ ▸ mem_singleton_self z₂)
      rw [hp₁_val, mem_insert, mem_singleton] at hz₁m
      rw [hp₂_val, mem_insert, mem_singleton] at hz₂m
      have hxq : x ∈ q.1 := hz₁m.1.elim (fun h ↦ absurd (h ▸ hz₁m.2) hωq) (· ▸ hz₁m.2)
      have hyq : y ∈ q.1 := hz₂m.1.elim (fun h ↦ absurd (h ▸ hz₂m.2) hωq) (· ▸ hz₂m.2)
      exact (eq_of_subset_of_card_le (insert_subset hxq (singleton_subset_iff.mpr hyq))
        (by rw [q.2, card_pair hxy])).symm
    have hsubB : S ⊆ grassmannBlockOfTriple hωx hωy hxy := by
      intro q hq; rw [grassmannBlockOfTriple_def, mem_grassmannBlock_iff]
      by_cases hωq : ω ∈ q.1
      · obtain ⟨z, hz⟩ := card_eq_one.mp (collinear_grassmannBlocks_iff.mp
          (hScoll q hq q₀ hq₀ fun h ↦ hωq₀ (h ▸ hωq)))
        have hzm : z ∈ q.1 ∧ z ∈ q₀.1 := mem_inter.mp (hz ▸ mem_singleton_self z)
        have hωz : ω ≠ z := fun h ↦ hωq₀ (h ▸ hzm.2)
        have hq_val : q.1 = {ω, z} := (eq_of_subset_of_card_le
          (insert_subset hωq (singleton_subset_iff.mpr hzm.1))
          (by rw [q.2, card_pair hωz])).symm
        rw [hq_val]; rw [hq₀_eq q₀ hq₀ hωq₀] at hzm
        intro w hw; simp only [mem_insert, mem_singleton] at hw hzm ⊢; grind
      · rw [hq₀_eq q hq hωq]; intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto
    have hSB : S = grassmannBlockOfTriple hωx hωy hxy :=
      eq_of_subset_of_card_le hsubB
        (by rw [grassmannBlockOfTriple_def, card_grassmannBlock, hScard]; omega)
    exact hSnotB (hSB.symm ▸ grassmannBlockOfTriple_mem_grassmannBlocks hωx hωy hxy)
  exact ⟨ω, eq_of_subset_of_card_le hsub_star (by rw [card_pointStar, hScard])⟩

private lemma surjective_grassmannAutHom_of_card_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (hV3 : Fintype.card V = 3) : Function.Surjective (grassmannAutHom V) := by
  let complMap : V → GrassmannPoint V := fun v ↦
    ⟨Finset.univ.erase v, by rw [card_erase_of_mem (mem_univ v), card_univ, hV3]⟩
  have hcompl_inj : Function.Injective complMap := fun u v huv ↦ by
    by_contra hne
    have hu : u ∈ (complMap v).1 := mem_erase.mpr ⟨hne, mem_univ u⟩
    exact (ne_of_mem_erase (huv ▸ hu)) rfl
  let c : V ≃ GrassmannPoint V := Equiv.ofBijective complMap
    ((Fintype.bijective_iff_injective_and_card complMap).mpr
      ⟨hcompl_inj, by rw [card_grassmannPoint, hV3]; decide⟩)
  intro f
  let σ : Equiv.Perm V := c.trans (f.toEquiv.trans c.symm)
  refine ⟨σ, SteinerTriple.Iso.ext (Equiv.ext fun p ↦ ?_)⟩
  obtain ⟨v, rfl⟩ := c.surjective p
  have hiso : grassmannIso σ (c v) = c (σ v) := by
    ext w
    change w ∈ ((Finset.univ.erase v).map σ.toEmbedding) ↔ w ∈ Finset.univ.erase (σ v)
    rw [mem_map_equiv, mem_erase, mem_erase]
    simp only [mem_univ, and_true, ne_eq]
    exact ⟨fun h heq ↦ h (by simp [heq]), fun h heq ↦ h (by rw [← heq]; simp)⟩
  exact hiso.trans (c.apply_symm_apply (f (c v)))

private lemma surjective_grassmannAutHom_of_four_le {V : Type*} [Fintype V] [DecidableEq V]
    (hV4 : 4 ≤ Fintype.card V) : Function.Surjective (grassmannAutHom V) := by
  intro f
  have hf_star : ∀ ω : V, ∃ ω' : V, (pointStar ω).map f.toEquiv.toEmbedding = pointStar ω' := by
    intro ω
    obtain ⟨hcard, hcoll, hnotB⟩ := isPointStar_pointStar hV4 ω
    refine exists_pointStar_of_isPointStar hV4 ⟨by rw [card_map, hcard], fun p hp q hq hpq ↦ ?_,
      by rwa [f.map_mem]⟩
    obtain ⟨p₀, hp₀, rfl⟩ := mem_map.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := mem_map.mp hq
    exact (Iso.collinear_iff f).mpr (hcoll p₀ hp₀ q₀ hq₀ fun h ↦ hpq (congrArg f.toEquiv h))
  choose g hg using hf_star
  have hg_inj : Function.Injective g := fun u v huv ↦ pointStar_injective (by omega)
    (map_injective f.toEquiv.toEmbedding (by rw [hg u, huv, ← hg v]))
  let σ : Equiv.Perm V :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  refine ⟨σ, SteinerTriple.Iso.ext (Equiv.ext fun p ↦ ?_)⟩
  obtain ⟨u, v, huv, rfl⟩ := exists_pair_of_grassmannPoint p
  have hσu : σ u ∈ (f (grassmannPointOfPair huv)).1 := mem_pointStar_iff.mp
    (hg u ▸ mem_map_of_mem _ (mem_pointStar_iff.mpr (by simp)))
  have hσv : σ v ∈ (f (grassmannPointOfPair huv)).1 := mem_pointStar_iff.mp
    (hg v ▸ mem_map_of_mem _ (mem_pointStar_iff.mpr (by simp)))
  symm
  change f (grassmannPointOfPair huv) = grassmannIso σ (grassmannPointOfPair huv)
  rw [grassmannIso_apply_grassmannPointOfPair]; apply Subtype.ext; rw [grassmannPointOfPair_val]
  exact (eq_of_subset_of_card_le (insert_subset hσu (singleton_subset_iff.mpr hσv))
    (by rw [(f (grassmannPointOfPair huv)).2, card_pair (σ.injective.ne huv)])).symm

/-- When `3 ≤ Fintype.card V`, `PartialSteiner.grassmannAutHom V` is bijective. -/
theorem bijective_grassmannAutHom {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) : Function.Bijective (grassmannAutHom V) :=
  ⟨injective_grassmannAutHom hV, (eq_or_lt_of_le hV).elim
    (fun h3 ↦ surjective_grassmannAutHom_of_card_eq_three h3.symm)
    surjective_grassmannAutHom_of_four_le⟩

/-- Canonical group isomorphism `Equiv.Perm V ≃* SteinerTriple.Aut (grassmannBlocks V)` whenever
`3 ≤ Fintype.card V`. -/
noncomputable def grassmannAutMulEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) :
    Equiv.Perm V ≃* SteinerTriple.Aut (grassmannBlocks V) :=
  MulEquiv.ofBijective (grassmannAutHom V) (bijective_grassmannAutHom hV)

/-- Underlying `MonoidHom` of `PartialSteiner.grassmannAutMulEquiv` is `grassmannAutHom V`. -/
@[simp] theorem grassmannAutMulEquiv_toMonoidHom {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) :
    (grassmannAutMulEquiv hV : Equiv.Perm V →* SteinerTriple.Aut (grassmannBlocks V)) =
      grassmannAutHom V := by rfl

/-- Forward action of `PartialSteiner.grassmannAutMulEquiv` sends `σ` to `grassmannIso σ`. -/
@[simp] theorem grassmannAutMulEquiv_apply {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) (σ : Equiv.Perm V) :
    grassmannAutMulEquiv hV σ = grassmannIso σ := by rfl

/-- On `Fin 2`, `grassmannBlocks (Fin 2)` is empty. -/
theorem grassmannBlocks_fin_two_eq_empty : grassmannBlocks (Fin 2) = ∅ := by
  rw [← card_eq_zero, card_grassmannBlocks]; decide

/-- On `Fin 3`, `grassmannBlocks (Fin 3)` is a full Steiner triple design on the `3`-element point
type `GrassmannPoint (Fin 3)`. -/
theorem isSteinerTriple_grassmannBlocks_fin_three : IsSteinerTriple (grassmannBlocks (Fin 3)) where
  card_eq_three _ hB := card_of_mem hB
  existsUnique_block p q hpq := by
    have hle : #(p.1 ∪ q.1) ≤ 3 := (card_le_univ (p.1 ∪ q.1)).trans_eq (Fintype.card_fin 3)
    exact (collinear_grassmannBlocks_iff_card_union.mpr
      (le_antisymm hle (three_le_card_union_of_ne hpq))).existsUnique_block

/-- On `Fin 4`, `grassmannBlocks (Fin 4)` is not a full Steiner triple design (`{0, 1}` and `{2, 3}`
are disjoint and non-collinear). -/
theorem not_isSteinerTriple_grassmannBlocks_fin_four :
    ¬ IsSteinerTriple (grassmannBlocks (Fin 4)) := by
  intro hS
  let p : GrassmannPoint (Fin 4) := grassmannPointOfPair (show (0 : Fin 4) ≠ 1 by decide)
  let q : GrassmannPoint (Fin 4) := grassmannPointOfPair (show (2 : Fin 4) ≠ 3 by decide)
  have hpq : p ≠ q := fun h ↦ by
    have h0 : (0 : Fin 4) ∈ q.1 := h ▸ by simp [p]
    simp [q] at h0
  obtain ⟨B, ⟨hB, hpB, hqB⟩, _⟩ := hS.existsUnique_block hpq
  have hi : #(p.1 ∩ q.1) = 1 :=
    collinear_grassmannBlocks_iff.mp (collinear_iff.mpr ⟨hpq, B, hB, hpB, hqB⟩)
  have hi0 : #(p.1 ∩ q.1) = 0 := by decide
  omega

/-- Sharpness of `3 ≤ Fintype.card V` in `grassmannAutMulEquiv`: `grassmannAutHom (Fin 2)` is not
bijective. -/
theorem not_bijective_grassmannAutHom_fin_two :
    ¬ Function.Bijective (grassmannAutHom (Fin 2)) := by
  intro hbij
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ_ne : σ ≠ 1 := fun h ↦ by
    have h0 : σ 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrArg (fun τ : Equiv.Perm (Fin 2) ↦ τ 0) h
    simp [σ] at h0
  have hmap : grassmannAutHom (Fin 2) σ = grassmannAutHom (Fin 2) 1 := by
    rw [map_one]; ext p x
    have hp : p.1 = Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [p.2, card_univ, Fintype.card_fin])
    have hσp : (grassmannAutHom (Fin 2) σ p).1 = Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _)
        (by rw [(grassmannAutHom (Fin 2) σ p).2, card_univ, Fintype.card_fin])
    change x ∈ (grassmannAutHom (Fin 2) σ p).1 ↔ x ∈ p.1; rw [hσp, hp]
  exact hσ_ne (hbij.1 hmap)

end AutomorphismsAndOrders

end PartialSteiner
