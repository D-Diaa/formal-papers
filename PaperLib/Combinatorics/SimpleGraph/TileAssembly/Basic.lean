/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Tile-Based DNA Graph Self-Assembly

This module develops tile-based DNA graph self-assembly on Mathlib multigraphs `Graph α β` and
TauCeti orientations (`Graph.Orientation`), connectedness (`Graph.Connected`), and isomorphisms
(`Graph.Iso`). Every orientation `o` and positive edge-coloring `lam` of a finite multigraph `G`
induces vertex tiles `Orientation.inducedTile o lam x` (non-loops contribute `+lam e` at tail and
`-lam e` at head; loops contribute both) and a pot `Orientation.inducedPot o lam`. Forgetting
orientations yields `undirectedTile G` and `undirectedPot G` (Lemma `_lambda`). We prove
isomorphism invariance, component restriction, realization scenarios `1`–`3` (`Pot.RealizesIn`)
with universe-polymorphic transfer, guaranteed `3`-realizability (`exists_realizesIn_three`), and
extremal invariants (`minTiles`, `minBondEdges`, `Pot.IsBiminimal`).

## Main definitions

* `PaperLib.TileAssembly.Tile`, `PaperLib.TileAssembly.Pot`, `PaperLib.TileAssembly.absTile`,
  `PaperLib.TileAssembly.absPot`, `PaperLib.TileAssembly.Pot.bondColors`,
  `PaperLib.TileAssembly.Pot.signedColors`: tiles, pots, sign forgetting, bond colors, and signed
  colors.
* `PaperLib.TileAssembly.Orientation.outEdges`, `PaperLib.TileAssembly.Orientation.inEdges`,
  `PaperLib.TileAssembly.Orientation.inducedTile`,
  `PaperLib.TileAssembly.Orientation.inducedPot`, `PaperLib.TileAssembly.incEdges`,
  `PaperLib.TileAssembly.loopEdges`, `PaperLib.TileAssembly.undirectedTile`,
  `PaperLib.TileAssembly.undirectedPot`: oriented and undirected tiles and pots.
* `PaperLib.TileAssembly.Orientation.comapIso`: orientation pullback along `Graph.Iso`.
* `PaperLib.TileAssembly.HasRealization`, `PaperLib.TileAssembly.Pot.Realizes`,
  `PaperLib.TileAssembly.Pot.RealizesIn`: realization scenarios `1`–`3`.
* `PaperLib.TileAssembly.minTiles`, `PaperLib.TileAssembly.minBondEdges`,
  `PaperLib.TileAssembly.Pot.IsBiminimal`: minimum tile/bond invariants and biminimality.

## Main results

* `PaperLib.TileAssembly.undirectedTile_eq_absTile_inducedTile`,
  `PaperLib.TileAssembly.undirectedPot_eq_absPot_inducedPot`: Lemma `_lambda` relating undirected
  and oriented realizations.
* `PaperLib.TileAssembly.Orientation.inducedTile_comapIso`,
  `PaperLib.TileAssembly.Orientation.inducedPot_comapIso`,
  `PaperLib.TileAssembly.Pot.Realizes.iso_iff`, `PaperLib.TileAssembly.Pot.RealizesIn.iso_iff`:
  multigraph-isomorphism invariance of tiles, pots, and realizations.
* `PaperLib.TileAssembly.Pot.Realizes.of_isConnectedComponent`: connected-component restriction.
* `PaperLib.TileAssembly.Pot.RealizesIn.forall_realizes_le`,
  `PaperLib.TileAssembly.exists_realizesIn_three`: universe-polymorphic scenario transfer and
  guaranteed `3`-realizability.
* `PaperLib.TileAssembly.exists_realizesIn_card_eq_minTiles`,
  `PaperLib.TileAssembly.exists_realizesIn_bondColors_card_eq_minBondEdges`,
  `PaperLib.TileAssembly.Pot.IsBiminimal.iso_iff`: attainment and isomorphism invariance of
  extremal invariants.

## References

* M. Göös and P. Orponen, *Synthesizing Minimal Tile Sets for Patterned DNA Self-assembly*,
  Lecture Notes in Computer Science, Springer, 2011, pp. 71–82,
  DOI: `10.1007/978-3-642-18305-8_7`.
* S. M. Summers, *Reducing Tile Complexity for the Self-assembly of Scaled Shapes Through
  Temperature Programming*, Algorithmica **63** (2011), no. 1–2, 117–136,
  DOI: `10.1007/s00453-011-9522-5`.
* P.-É. Meunier and D. Woods, *The non-cooperative tile assembly model is not intrinsically
  universal or capable of bounded Turing machine simulation*, Proc. 49th Annual ACM SIGACT
  Symposium on Theory of Computing (STOC 2017), ACM, 2017, pp. 328–341,
  DOI: `10.1145/3055399.3055446`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, DOI: `10.1007/978-3-642-17364-6`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, DOI: `10.1007/978-3-642-59101-3`.
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace PaperLib.TileAssembly

open _root_.Graph

private theorem pnat_coe_pos (c : ℕ+) : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr c.2

/-! ### Tiles, Pots, Bond Colors, and Signed Colors -/

section TilesAndPots

/-- A tile is a finite multiset of integer bond labels. -/
abbrev Tile := Multiset ℤ

/-- A pot is a finite set of tiles. -/
abbrev Pot := Finset Tile

/-- Forget the sign orientation of every bond label in a tile `t`. -/
@[expose] def absTile (t : Tile) : Tile := t.map fun z ↦ (z.natAbs : ℤ)

/-- Definitional characterization of `absTile`. -/
theorem absTile_def : absTile = Multiset.map fun z : ℤ ↦ (z.natAbs : ℤ) := rfl

/-- Evaluation of `absTile` on a tile `t`. -/
theorem absTile_apply (t : Tile) : absTile t = t.map fun z ↦ (z.natAbs : ℤ) := rfl

@[simp, grind =] theorem absTile_zero : absTile 0 = 0 := rfl

@[simp, grind =] theorem absTile_cons (z : ℤ) (t : Tile) :
    absTile (z ::ₘ t) = (z.natAbs : ℤ) ::ₘ absTile t := Multiset.map_cons _ z t

@[simp, grind =] theorem absTile_singleton (z : ℤ) :
    absTile ({z} : Tile) = {(z.natAbs : ℤ)} := rfl

@[simp, grind =] theorem absTile_add (s t : Tile) :
    absTile (s + t) = absTile s + absTile t := Multiset.map_add _ s t

@[simp, grind =] theorem card_absTile (t : Tile) : (absTile t).card = t.card :=
  Multiset.card_map _ t

@[simp, grind =] theorem mem_absTile {t : Tile} {z : ℤ} :
    z ∈ absTile t ↔ 0 ≤ z ∧ (z ∈ t ∨ -z ∈ t) := by
  rw [absTile_apply, Multiset.mem_map]; refine ⟨?_, fun ⟨hz, hm⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩; refine ⟨Int.natCast_nonneg _, ?_⟩
    rcases le_total 0 w with h0 | h0
    · exact Or.inl (by simpa [Int.natAbs_of_nonneg h0] using hw)
    · exact Or.inr (by simpa [Int.ofNat_natAbs_of_nonpos h0] using hw)
  · rcases hm with hm | hm
    · exact ⟨z, hm, Int.ofNat_natAbs_of_nonneg hz⟩
    · exact ⟨-z, hm, by rw [Int.natAbs_neg, Int.ofNat_natAbs_of_nonneg hz]⟩

/-- Multiplicity of `z : ℤ` in `absTile t`. -/
@[simp, grind =] theorem count_absTile (t : Tile) (z : ℤ) : (absTile t).count z =
    if z < 0 then 0 else if z = 0 then t.count 0 else t.count z + t.count (-z) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [absTile_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons,
      Multiset.count_cons, ih]
    split_ifs <;> omega

/-- Negative integers have multiplicity `0` in `absTile t`. -/
theorem count_absTile_of_neg {z : ℤ} (hz : z < 0) (t : Tile) : (absTile t).count z = 0 := by
  simp [hz]

/-- Positive `c : ℕ+` appears in `absTile t` with multiplicity `t.count c + t.count (-c)`. -/
theorem count_coe_absTile (c : ℕ+) (t : Tile) :
    (absTile t).count (c : ℤ) = t.count (c : ℤ) + t.count (-(c : ℤ)) := by
  have := pnat_coe_pos c; simp [show ¬ ((c : ℤ) < 0) by omega]

/-- Negating every label of a tile leaves `absTile` unchanged. -/
@[simp, grind =] theorem absTile_neg (t : Tile) : absTile (t.map (-·)) = absTile t := by
  simp only [absTile_apply, Multiset.map_map, Function.comp_apply, Int.natAbs_neg]

@[simp, grind =] theorem absTile_absTile (t : Tile) : absTile (absTile t) = absTile t := by
  simp only [absTile_apply, Multiset.map_map, Function.comp_apply, Int.natAbs_natCast]

/-- Forget all sign orientations in every tile of a pot `P`. -/
@[expose] def absPot (P : Pot) : Pot := P.image absTile

/-- Definitional unfolding of `absPot`. -/
theorem absPot_def (P : Pot) : absPot P = P.image absTile := rfl

/-- Membership characterization for `absPot`. -/
@[simp, grind =] theorem mem_absPot {P : Pot} {t : Tile} :
    t ∈ absPot P ↔ ∃ s ∈ P, absTile s = t := Finset.mem_image

@[simp, grind =] theorem absPot_empty : absPot ∅ = ∅ := rfl

@[simp, grind =] theorem absPot_singleton (t : Tile) : absPot {t} = {absTile t} := rfl

@[simp, grind =] theorem absPot_insert (t : Tile) (P : Pot) :
    absPot (insert t P) = insert (absTile t) (absPot P) := Finset.image_insert absTile t P

@[simp, grind =] theorem absPot_union (P Q : Pot) :
    absPot (P ∪ Q) = absPot P ∪ absPot Q := by
  rw [absPot_def, absPot_def, absPot_def, Finset.image_union]

@[simp, grind =] theorem absPot_absPot (P : Pot) : absPot (absPot P) = absPot P := by
  ext t; simp only [mem_absPot]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h ▸ (absTile_absTile u).symm⟩,
    fun ⟨u, hu, hut⟩ ↦ ⟨absTile u, ⟨u, hu, rfl⟩, by rw [absTile_absTile, hut]⟩⟩

/-- `absPot` is monotone with respect to pot inclusion. -/
@[gcongr] theorem absPot_mono {P Q : Pot} (h : P ⊆ Q) : absPot P ⊆ absPot Q :=
  Finset.image_subset_image h

/-- Forgetting orientations never increases the number of tile types in a pot. -/
theorem card_absPot_le (P : Pot) : (absPot P).card ≤ P.card := Finset.card_image_le

/-- The finite set `Σ(P) ⊆ ℕ+` of positive bond colors `c` whose `+c` or `-c` appears in `P`. -/
@[expose] def Pot.bondColors (P : Pot) : Finset ℕ+ :=
  P.biUnion fun t ↦ (t.toFinset.erase 0).image fun z ↦ Nat.toPNat' z.natAbs

/-- Definitional unfolding of `Pot.bondColors`. -/
theorem Pot.bondColors_def (P : Pot) : P.bondColors =
    P.biUnion fun t ↦ (t.toFinset.erase 0).image fun z ↦ Nat.toPNat' z.natAbs := rfl

/-- A positive integer `c : ℕ+` is a bond color of `P` iff `(c : ℤ)` or `-(c : ℤ)` lies in
some tile of `P`. -/
@[simp, grind =] theorem Pot.mem_bondColors {P : Pot} {c : ℕ+} :
    c ∈ P.bondColors ↔ ∃ t ∈ P, (c : ℤ) ∈ t ∨ -(c : ℤ) ∈ t := by
  rw [Pot.bondColors_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Multiset.mem_toFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, z, ⟨hne, hz⟩, hc⟩
    have hnat : (c : ℕ) = z.natAbs := by
      have hcoe := (congrArg PNat.val hc).symm
      rwa [PNat.toPNat'_coe (Int.natAbs_pos.mpr hne)] at hcoe
    rcases le_total 0 z with hpos | hneg
    · exact ⟨t, ht, Or.inl (by simpa [hnat, Int.ofNat_natAbs_of_nonneg hpos] using hz)⟩
    · exact ⟨t, ht, Or.inr (by simpa [hnat, Int.ofNat_natAbs_of_nonpos hneg] using hz)⟩
  · have := pnat_coe_pos c
    rintro ⟨t, ht, hc | hc⟩
    · refine ⟨t, ht, (c : ℤ), ⟨by omega, hc⟩, ?_⟩; rw [Int.natAbs_natCast, PNat.coe_toPNat']
    · refine ⟨t, ht, -(c : ℤ), ⟨by omega, hc⟩, ?_⟩
      rw [Int.natAbs_neg, Int.natAbs_natCast, PNat.coe_toPNat']

@[simp, grind =] theorem Pot.bondColors_empty : (∅ : Pot).bondColors = ∅ := rfl

/-- `Pot.bondColors` is monotone with respect to pot inclusion. -/
@[gcongr] theorem Pot.bondColors_mono {P Q : Pot} (h : P ⊆ Q) : P.bondColors ⊆ Q.bondColors :=
  fun _ hc ↦ let ⟨t, ht, hm⟩ := Pot.mem_bondColors.mp hc; Pot.mem_bondColors.mpr ⟨t, h ht, hm⟩

/-- Forgetting orientations preserves bond colors: `(absPot P).bondColors = P.bondColors`. -/
@[simp, grind =] theorem Pot.bondColors_absPot (P : Pot) :
    (absPot P).bondColors = P.bondColors := by
  ext c; simp only [Pot.mem_bondColors, mem_absPot]; have := pnat_coe_pos c; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hc | hc⟩
    · exact ⟨s, hs, (mem_absTile.mp hc).2⟩
    · exact absurd (mem_absTile.mp hc).1 (by omega)
  · rintro ⟨s, hs, hc | hc⟩
    · exact ⟨absTile s, ⟨s, hs, rfl⟩, Or.inl (mem_absTile.mpr ⟨by omega, Or.inl hc⟩)⟩
    · exact ⟨absTile s, ⟨s, hs, rfl⟩, Or.inl (mem_absTile.mpr ⟨by omega, Or.inr hc⟩)⟩

/-- The finite set `±Σ(P) ⊆ ℤ` of signed bond labels associated with `P`. -/
@[expose] def Pot.signedColors (P : Pot) : Finset ℤ :=
  P.bondColors.biUnion fun c ↦ {(c : ℤ), -(c : ℤ)}

/-- Definitional unfolding of `Pot.signedColors`. -/
theorem Pot.signedColors_def (P : Pot) :
    P.signedColors = P.bondColors.biUnion fun c ↦ {(c : ℤ), -(c : ℤ)} := rfl

/-- Membership characterization for `P.signedColors`. -/
@[simp, grind =] theorem Pot.mem_signedColors {P : Pot} {z : ℤ} :
    z ∈ P.signedColors ↔ ∃ c ∈ P.bondColors, z = (c : ℤ) ∨ z = -(c : ℤ) := by
  simp [Pot.signedColors_def]

/-- `P.signedColors` is closed under negation. -/
@[grind =] theorem Pot.neg_mem_signedColors {P : Pot} {z : ℤ} :
    -z ∈ P.signedColors ↔ z ∈ P.signedColors := by
  simp only [Pot.mem_signedColors]
  constructor <;> rintro ⟨c, hc, h | h⟩ <;> exact ⟨c, hc, by omega⟩

/-- Zero never belongs to `P.signedColors`. -/
theorem Pot.zero_notMem_signedColors (P : Pot) : (0 : ℤ) ∉ P.signedColors := by
  simp only [Pot.mem_signedColors, not_exists, not_and]; intro c _; have := pnat_coe_pos c; omega

@[simp, grind =] theorem Pot.signedColors_empty : (∅ : Pot).signedColors = ∅ := rfl

/-- `Pot.signedColors` is monotone with respect to pot inclusion. -/
@[gcongr] theorem Pot.signedColors_mono {P Q : Pot} (h : P ⊆ Q) :
    P.signedColors ⊆ Q.signedColors := fun _ hz ↦
  let ⟨c, hc, hcz⟩ := Pot.mem_signedColors.mp hz
  Pot.mem_signedColors.mpr ⟨c, Pot.bondColors_mono h hc, hcz⟩

@[simp, grind =] theorem Pot.signedColors_absPot (P : Pot) :
    (absPot P).signedColors = P.signedColors := by ext z; simp

/-- The signed color set `±Σ(P)` has cardinality `2 * P.bondColors.card`. -/
theorem Pot.card_signedColors (P : Pot) : P.signedColors.card = 2 * P.bondColors.card := by
  let posImg : Finset ℤ := P.bondColors.image fun c : ℕ+ ↦ (c : ℤ)
  let negImg : Finset ℤ := P.bondColors.image fun c : ℕ+ ↦ -(c : ℤ)
  have hunion : P.signedColors = posImg ∪ negImg := by
    ext z; simp only [Pot.mem_signedColors, Finset.mem_union, Finset.mem_image, posImg, negImg]
    exact ⟨by rintro ⟨c, hc, rfl | rfl⟩; exacts [Or.inl ⟨c, hc, rfl⟩, Or.inr ⟨c, hc, rfl⟩],
      by rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩); exacts [⟨c, hc, Or.inl rfl⟩, ⟨c, hc, Or.inr rfl⟩]⟩
  have hdisj : Disjoint posImg negImg := Finset.disjoint_left.mpr fun z hpos hneg ↦ by
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hpos
    obtain ⟨c₂, -, hneg'⟩ := Finset.mem_image.mp hneg
    have := pnat_coe_pos c₁; have := pnat_coe_pos c₂; omega
  have hp : Function.Injective (fun c : ℕ+ ↦ (c : ℤ)) :=
    fun _ _ h ↦ PNat.coe_inj.mp (Int.ofNat.inj h)
  have hn : Function.Injective (fun c : ℕ+ ↦ -(c : ℤ)) :=
    fun _ _ h ↦ PNat.coe_inj.mp (Int.ofNat.inj (neg_inj.mp h))
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hp,
    Finset.card_image_of_injective _ hn, two_mul]

/-- Every nonzero integer in a tile of `P` belongs to `P.signedColors`. -/
theorem Pot.mem_signedColors_of_mem {P : Pot} {t : Tile} {z : ℤ}
    (ht : t ∈ P) (hz : z ∈ t) (hne : z ≠ 0) : z ∈ P.signedColors := by
  let c : ℕ+ := ⟨z.natAbs, Int.natAbs_pos.mpr hne⟩
  have hc : c ∈ P.bondColors := Pot.mem_bondColors.mpr ⟨t, ht, by
    rcases le_total 0 z with h0 | h0
    · left; simpa [c, Int.ofNat_natAbs_of_nonneg h0] using hz
    · right; simpa [c, Int.ofNat_natAbs_of_nonpos h0] using hz⟩
  refine Pot.mem_signedColors.mpr ⟨c, hc, ?_⟩
  rcases le_total 0 z with h0 | h0
  · left; exact (Int.ofNat_natAbs_of_nonneg h0).symm
  · right; have hneg := Int.ofNat_natAbs_of_nonpos h0; change z = -((z.natAbs : ℕ) : ℤ); omega

end TilesAndPots

/-! ### Induced Tiles, Undirected Tiles, Lemma `_lambda`, and Isomorphism Transfer -/

section InducedTilesAndPots

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- The finite set of actual edges whose chosen tail in orientation `o` is `x`. -/
noncomputable def Orientation.outEdges [Finite E(G)] (o : G.Orientation) (x : V(G)) :
    Finset E(G) := (Set.toFinite {e : E(G) | o.tail e = x}).toFinset

/-- The finite set of actual edges whose chosen head in orientation `o` is `x`. -/
noncomputable def Orientation.inEdges [Finite E(G)] (o : G.Orientation) (x : V(G)) :
    Finset E(G) := (Set.toFinite {e : E(G) | o.head e = x}).toFinset

@[simp, grind =] theorem Orientation.mem_outEdges [Finite E(G)] (o : G.Orientation) (x : V(G))
    (e : E(G)) : e ∈ Orientation.outEdges o x ↔ o.tail e = x := by simp [Orientation.outEdges]

@[simp, grind =] theorem Orientation.mem_inEdges [Finite E(G)] (o : G.Orientation) (x : V(G))
    (e : E(G)) : e ∈ Orientation.inEdges o x ↔ o.head e = x := by simp [Orientation.inEdges]

@[simp] theorem Orientation.outEdges_reverse [Finite E(G)] (o : G.Orientation) (x : V(G)) :
    Orientation.outEdges o.reverse x = Orientation.inEdges o x := by ext e; simp

@[simp] theorem Orientation.inEdges_reverse [Finite E(G)] (o : G.Orientation) (x : V(G)) :
    Orientation.inEdges o.reverse x = Orientation.outEdges o x := by ext e; simp

/-- Cardinality of `Orientation.outEdges o x` equals `o.outdegree x`. -/
theorem Orientation.card_outEdges (o : G.Orientation) [Fintype E(G)] (x : V(G)) :
    (Orientation.outEdges o x).card = o.outdegree x := by
  classical
  rw [o.outdegree_def]; exact congrArg Finset.card (Finset.ext fun e ↦ by simp)

/-- Cardinality of `Orientation.inEdges o x` equals `o.indegree x`. -/
theorem Orientation.card_inEdges (o : G.Orientation) [Fintype E(G)] (x : V(G)) :
    (Orientation.inEdges o x).card = o.indegree x := by
  classical
  rw [o.indegree_def]; exact congrArg Finset.card (Finset.ext fun e ↦ by simp)

/-- The tile induced at `x : V(G)` by `o` and `lam`: non-loops give `+lam e` at tail and
`-lam e` at head, while loops at `x` contribute both `+lam e` and `-lam e`. -/
noncomputable def Orientation.inducedTile [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (x : V(G)) : Tile :=
  (Orientation.outEdges o x).val.map (fun e ↦ (lam e : ℤ)) +
    (Orientation.inEdges o x).val.map (fun e ↦ -(lam e : ℤ))

/-- Definitional unfolding of `Orientation.inducedTile`. -/
theorem Orientation.inducedTile_def [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (x : V(G)) : Orientation.inducedTile o lam x =
      (Orientation.outEdges o x).val.map (fun e ↦ (lam e : ℤ)) +
        (Orientation.inEdges o x).val.map (fun e ↦ -(lam e : ℤ)) := by rfl

@[simp] theorem Orientation.inducedTile_reverse [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) :
    Orientation.inducedTile o.reverse lam x = (Orientation.inducedTile o lam x).map (-·) := by
  rw [inducedTile_def, inducedTile_def, outEdges_reverse, inEdges_reverse, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, add_comm]
  congr 1; exact Multiset.map_congr rfl fun e _ ↦ by simp

/-- Membership characterization for `Orientation.inducedTile o lam x`. -/
theorem Orientation.mem_inducedTile [Finite E(G)] (o : G.Orientation) (lam : E(G) → ℕ+)
    (x : V(G)) (z : ℤ) : z ∈ Orientation.inducedTile o lam x ↔
      (∃ e ∈ Orientation.outEdges o x, (lam e : ℤ) = z) ∨
        (∃ e ∈ Orientation.inEdges o x, -(lam e : ℤ) = z) := by
  simp [inducedTile_def]

private theorem count_map_finset_val_eq_card_filter {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (z : ℤ) [DecidablePred fun e ↦ f e = z] :
    (s.val.map f).count z = (s.filter fun e ↦ f e = z).card := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 2; ext e; simp [eq_comm]

/-- Multiplicity of `(c : ℤ)` in `Orientation.inducedTile o lam x` counts outgoing edges at `x`
colored `c`. -/
@[simp, grind =] theorem Orientation.count_coe_inducedTile [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) (c : ℕ+) :
    (Orientation.inducedTile o lam x).count (c : ℤ) =
      ((Orientation.outEdges o x).filter fun e ↦ lam e = c).card := by
  rw [inducedTile_def, Multiset.count_add]
  have hneg : ((Orientation.inEdges o x).val.map (fun e ↦ -(lam e : ℤ))).count (c : ℤ) = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨e, -, he⟩; have := pnat_coe_pos c; have := pnat_coe_pos (lam e); omega
  rw [hneg, add_zero, count_map_finset_val_eq_card_filter]; congr 2; ext e; simp [PNat.coe_inj]

/-- Multiplicity of `-(c : ℤ)` in `Orientation.inducedTile o lam x` counts incoming edges at `x`
colored `c`. -/
@[simp, grind =] theorem Orientation.count_neg_coe_inducedTile [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) (c : ℕ+) :
    (Orientation.inducedTile o lam x).count (-(c : ℤ)) =
      ((Orientation.inEdges o x).filter fun e ↦ lam e = c).card := by
  rw [inducedTile_def, Multiset.count_add]
  have hpos : ((Orientation.outEdges o x).val.map (fun e ↦ (lam e : ℤ))).count (-(c : ℤ)) =
      0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨e, -, he⟩; have := pnat_coe_pos c; have := pnat_coe_pos (lam e); omega
  rw [hpos, zero_add, count_map_finset_val_eq_card_filter]; congr 2; ext e; simp [PNat.coe_inj]

/-- Zero never occurs in `Orientation.inducedTile o lam x`. -/
@[simp, grind =] theorem Orientation.count_zero_inducedTile [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) : (Orientation.inducedTile o lam x).count 0 = 0 := by
  rw [Multiset.count_eq_zero, mem_inducedTile]
  rintro (⟨e, -, he⟩ | ⟨e, -, he⟩) <;> have := pnat_coe_pos (lam e) <;> omega

/-- Zero is not a member of `Orientation.inducedTile o lam x`. -/
theorem Orientation.zero_notMem_inducedTile [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) : (0 : ℤ) ∉ Orientation.inducedTile o lam x :=
  Multiset.count_eq_zero.mp (Orientation.count_zero_inducedTile o lam x)

/-- The cardinality of `Orientation.inducedTile o lam x` equals `G.degree x`. -/
@[simp, grind =] theorem Orientation.card_inducedTile [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (x : V(G)) : (Orientation.inducedTile o lam x).card = G.degree x := by
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [inducedTile_def, Multiset.card_add, Multiset.card_map, Multiset.card_map, Finset.card_val,
    Finset.card_val, Orientation.card_outEdges o x, Orientation.card_inEdges o x, add_comm,
    o.indegree_add_outdegree_eq_degree x]

/-- The pot induced by an orientation `o` and positive edge-coloring `lam` on `G`. -/
noncomputable def Orientation.inducedPot [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) : Pot :=
  (Set.toFinite (Set.univ : Set V(G))).toFinset.image (Orientation.inducedTile o lam)

/-- Definitional unfolding of `Orientation.inducedPot`. -/
theorem Orientation.inducedPot_def [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) : Orientation.inducedPot o lam =
      (Set.toFinite (Set.univ : Set V(G))).toFinset.image (Orientation.inducedTile o lam) := by rfl

/-- Membership characterization for `Orientation.inducedPot o lam`. -/
@[simp, grind =] theorem Orientation.mem_inducedPot [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) (t : Tile) :
    t ∈ Orientation.inducedPot o lam ↔ ∃ x : V(G), Orientation.inducedTile o lam x = t := by
  simp [inducedPot_def]

/-- The bond colors of `Orientation.inducedPot o lam` are precisely the colors in the range of
`lam`. -/
@[grind =] theorem Orientation.mem_bondColors_inducedPot_iff [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (lam : E(G) → ℕ+) (c : ℕ+) :
    c ∈ (Orientation.inducedPot o lam).bondColors ↔ ∃ e : E(G), lam e = c := by
  simp only [Pot.mem_bondColors, mem_inducedPot]; have := pnat_coe_pos c
  refine ⟨?_, fun ⟨e, he⟩ ↦ ⟨Orientation.inducedTile o lam (o.tail e), ⟨o.tail e, rfl⟩,
    Or.inl (he ▸ (Orientation.mem_inducedTile o lam (o.tail e) (lam e : ℤ)).mpr
      (Or.inl ⟨e, (Orientation.mem_outEdges o (o.tail e) e).mpr rfl, rfl⟩))⟩⟩
  rintro ⟨_, ⟨x, rfl⟩, hc | hc⟩
  · obtain ⟨e, -, he⟩ | ⟨e, -, he⟩ := (Orientation.mem_inducedTile o lam x (c : ℤ)).mp hc
    · exact ⟨e, PNat.coe_inj.mp (Int.ofNat.inj he)⟩
    · have := pnat_coe_pos (lam e); omega
  · obtain ⟨e, -, he⟩ | ⟨e, -, he⟩ := (Orientation.mem_inducedTile o lam x (-(c : ℤ))).mp hc
    · have := pnat_coe_pos (lam e); omega
    · exact ⟨e, PNat.coe_inj.mp (Int.ofNat.inj (neg_inj.mp he))⟩

/-- An induced pot has at most `V(G).ncard` tile types. -/
theorem Orientation.card_inducedPot_le [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    (lam : E(G) → ℕ+) : (Orientation.inducedPot o lam).card ≤ V(G).ncard := by
  refine Finset.card_image_le.trans_eq ?_; rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]; simp

/-- An induced pot uses at most `E(G).ncard` bond colors. -/
theorem Orientation.card_bondColors_inducedPot_le [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (lam : E(G) → ℕ+) :
    (Orientation.inducedPot o lam).bondColors.card ≤ E(G).ncard := by
  have hsub : (Orientation.inducedPot o lam).bondColors ⊆
      (Set.toFinite (Set.univ : Set E(G))).toFinset.image lam := fun c hc ↦ by
    obtain ⟨e, rfl⟩ := (Orientation.mem_bondColors_inducedPot_iff o lam c).mp hc
    exact Finset.mem_image.mpr ⟨e, by simp, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]; simp

/-- The finite set of actual edges incident to `x : V(G)`. -/
noncomputable def incEdges (G : Graph α β) [Finite E(G)] (x : V(G)) : Finset E(G) :=
  (Set.toFinite {e : E(G) | G.Inc e.1 x.1}).toFinset

/-- The finite set of actual loop edges at `x : V(G)`. -/
noncomputable def loopEdges (G : Graph α β) [Finite E(G)] (x : V(G)) : Finset E(G) :=
  (Set.toFinite {e : E(G) | G.IsLoopAt e.1 x.1}).toFinset

@[simp, grind =] theorem mem_incEdges (G : Graph α β) [Finite E(G)] (x : V(G)) (e : E(G)) :
    e ∈ incEdges G x ↔ G.Inc e.1 x.1 := by simp [incEdges]

@[simp, grind =] theorem mem_loopEdges (G : Graph α β) [Finite E(G)] (x : V(G)) (e : E(G)) :
    e ∈ loopEdges G x ↔ G.IsLoopAt e.1 x.1 := by simp [loopEdges]

/-- The undirected tile induced at `x : V(G)` by `lam`: non-loops give `+lam e` once and loops
give `+lam e` twice. -/
noncomputable def undirectedTile (G : Graph α β) [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) :
    Tile :=
  (incEdges G x).val.map (fun e ↦ (lam e : ℤ)) +
    (loopEdges G x).val.map (fun e ↦ (lam e : ℤ))

/-- Definitional unfolding of `undirectedTile`. -/
theorem undirectedTile_def (G : Graph α β) [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) :
    undirectedTile G lam x = (incEdges G x).val.map (fun e ↦ (lam e : ℤ)) +
      (loopEdges G x).val.map (fun e ↦ (lam e : ℤ)) := by rfl

/-- The undirected pot induced by a positive edge-coloring `lam` on a finite multigraph `G`. -/
noncomputable def undirectedPot (G : Graph α β) [Finite V(G)] [Finite E(G)] (lam : E(G) → ℕ+) :
    Pot := (Set.toFinite (Set.univ : Set V(G))).toFinset.image (undirectedTile G lam)

/-- Definitional unfolding of `undirectedPot`. -/
theorem undirectedPot_def (G : Graph α β) [Finite V(G)] [Finite E(G)] (lam : E(G) → ℕ+) :
    undirectedPot G lam =
      (Set.toFinite (Set.univ : Set V(G))).toFinset.image (undirectedTile G lam) := by rfl

@[simp, grind =] theorem mem_undirectedPot [Finite V(G)] [Finite E(G)] (lam : E(G) → ℕ+)
    (t : Tile) : t ∈ undirectedPot G lam ↔ ∃ x : V(G), undirectedTile G lam x = t := by
  simp [undirectedPot_def]

private theorem count_finset_val {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι) :
    s.val.count e = if e ∈ s then 1 else 0 := by
  by_cases h : e ∈ s <;> simp [h, Multiset.count_eq_one_of_mem s.nodup]

/-- **Lemma (`_lambda`) — Tile form**:
`undirectedTile G lam x = absTile (Orientation.inducedTile o lam x)` for every orientation `o` of
`G`. -/
theorem undirectedTile_eq_absTile_inducedTile [Finite E(G)] (lam : E(G) → ℕ+)
    (o : G.Orientation) (x : V(G)) :
    undirectedTile G lam x = absTile (Orientation.inducedTile o lam x) := by
  classical
  have hval : (Orientation.outEdges o x).val + (Orientation.inEdges o x).val =
      (incEdges G x).val + (loopEdges G x).val := by
    ext e
    have hor : e ∈ Orientation.outEdges o x ∨ e ∈ Orientation.inEdges o x ↔ e ∈ incEdges G x := by
      simp only [Orientation.mem_outEdges, Orientation.mem_inEdges, mem_incEdges]
      refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ o.tail_inc e) (fun h ↦ h ▸ o.head_inc e), fun h ↦ ?_⟩
      rcases h.eq_or_eq_of_isLink (o.isLink e) with h | h
      exacts [Or.inl (Subtype.ext h.symm), Or.inr (Subtype.ext h.symm)]
    have hand :
        e ∈ Orientation.outEdges o x ∧ e ∈ Orientation.inEdges o x ↔ e ∈ loopEdges G x := by
      simp only [Orientation.mem_outEdges, Orientation.mem_inEdges, mem_loopEdges]
      refine ⟨fun ⟨ht, hh⟩ ↦ by have hl := o.isLink e; rwa [ht, hh] at hl, fun hl ↦
        ⟨(o.tail_inc e).eq_or_eq_of_isLink hl |>.elim Subtype.ext Subtype.ext,
         (o.head_inc e).eq_or_eq_of_isLink hl |>.elim Subtype.ext Subtype.ext⟩⟩
    simp only [Multiset.count_add, count_finset_val, ← hor, ← hand]
    by_cases h1 : e ∈ Orientation.outEdges o x <;>
      by_cases h2 : e ∈ Orientation.inEdges o x <;> simp [h1, h2]
  have hmap := congrArg (Multiset.map fun e ↦ (lam e : ℤ)) hval
  simp only [Multiset.map_add] at hmap
  rw [undirectedTile_def, ← hmap, Orientation.inducedTile_def, absTile_add, absTile_apply,
    absTile_apply, Multiset.map_map, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun e _ ↦ by simp

/-- **Lemma (`_lambda`) — Pot form**:
`undirectedPot G lam = absPot (Orientation.inducedPot o lam)`. -/
theorem undirectedPot_eq_absPot_inducedPot [Finite V(G)] [Finite E(G)] (lam : E(G) → ℕ+)
    (o : G.Orientation) : undirectedPot G lam = absPot (Orientation.inducedPot o lam) := by
  ext t; simp only [mem_undirectedPot, mem_absPot, Orientation.mem_inducedPot]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Orientation.inducedTile o lam x, ⟨x, rfl⟩,
      (undirectedTile_eq_absTile_inducedTile lam o x).symm.trans hx⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, (undirectedTile_eq_absTile_inducedTile lam o x).trans hx⟩⟩

/-- **Lemma (`_lambda`) — Card inequality**:
`(undirectedPot G lam).card ≤ (Orientation.inducedPot o lam).card`. -/
theorem card_undirectedPot_le_card_inducedPot [Finite V(G)] [Finite E(G)] (lam : E(G) → ℕ+)
    (o : G.Orientation) :
    (undirectedPot G lam).card ≤ (Orientation.inducedPot o lam).card := by
  rw [undirectedPot_eq_absPot_inducedPot lam o]; exact card_absPot_le _

@[simp, grind =] theorem card_undirectedTile [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) :
    (undirectedTile G lam x).card = G.degree x := by
  rw [undirectedTile_eq_absTile_inducedTile lam (_root_.Graph.Orientation.ofEdgeEnds G) x,
    card_absTile, Orientation.card_inducedTile]

@[simp, grind =] theorem count_zero_undirectedTile [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) :
    (undirectedTile G lam x).count 0 = 0 := by
  rw [undirectedTile_eq_absTile_inducedTile lam (_root_.Graph.Orientation.ofEdgeEnds G) x,
    count_absTile]
  simp

/-- Negative integers never appear in `undirectedTile G lam x`. -/
theorem count_neg_coe_undirectedTile [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) (c : ℕ+) :
    (undirectedTile G lam x).count (-(c : ℤ)) = 0 := by
  rw [undirectedTile_eq_absTile_inducedTile lam (_root_.Graph.Orientation.ofEdgeEnds G) x]
  have := pnat_coe_pos c; exact count_absTile_of_neg (by omega) _

/-- Multiplicity of `(c : ℤ)` in `undirectedTile G lam x`. -/
theorem count_coe_undirectedTile [Finite E(G)] (lam : E(G) → ℕ+) (x : V(G)) (c : ℕ+) :
    (undirectedTile G lam x).count (c : ℤ) = ((incEdges G x).filter fun e ↦ lam e = c).card +
      ((loopEdges G x).filter fun e ↦ lam e = c).card := by
  rw [undirectedTile_def, Multiset.count_add, count_map_finset_val_eq_card_filter,
    count_map_finset_val_eq_card_filter]; congr 2 <;> ext e <;> simp [PNat.coe_inj]

/-- Pull back an orientation `o : H.Orientation` along a multigraph isomorphism `Φ : G.Iso H`. -/
def Orientation.comapIso (o : H.Orientation) (Φ : G.Iso H) : G.Orientation where
  tail e := Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv e))
  head e := Φ.vertexEquiv.symm (o.head (Φ.edgeEquiv e))
  isLink e := by
    rw [← Φ.map_isLink_iff e _ _]
    simpa only [Equiv.apply_symm_apply] using o.isLink (Φ.edgeEquiv e)

@[simp, grind =] theorem Orientation.comapIso_tail (o : H.Orientation) (Φ : G.Iso H) (e : E(G)) :
    (Orientation.comapIso o Φ).tail e = Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv e)) := by rfl

@[simp, grind =] theorem Orientation.comapIso_head (o : H.Orientation) (Φ : G.Iso H) (e : E(G)) :
    (Orientation.comapIso o Φ).head e = Φ.vertexEquiv.symm (o.head (Φ.edgeEquiv e)) := by rfl

@[simp] theorem Orientation.comapIso_refl (o : G.Orientation) :
    Orientation.comapIso o (Iso.refl G) = o :=
  _root_.Graph.Orientation.ext fun _ ↦ (Iso.refl G).vertexEquiv.injective (by simp)

@[simp] theorem Orientation.comapIso_trans {α'' : Type*} {β'' : Type*} {K : Graph α'' β''}
    (o : K.Orientation) (Φ : G.Iso H) (Ψ : H.Iso K) :
    Orientation.comapIso o (Φ.trans Ψ) = Orientation.comapIso (Orientation.comapIso o Ψ) Φ :=
  _root_.Graph.Orientation.ext fun _ ↦ (Φ.trans Ψ).vertexEquiv.injective (by simp)

@[simp] theorem Orientation.comapIso_reverse (o : H.Orientation) (Φ : G.Iso H) :
    Orientation.comapIso o.reverse Φ = (Orientation.comapIso o Φ).reverse :=
  _root_.Graph.Orientation.ext fun _ ↦ by simp

private theorem Orientation.map_outEdges_comapIso [Finite E(G)] [Finite E(H)]
    (o : H.Orientation) (Φ : G.Iso H) (x : V(G)) :
    (Orientation.outEdges (Orientation.comapIso o Φ) x).map Φ.edgeEquiv.toEmbedding =
      Orientation.outEdges o (Φ.vertexEquiv x) := by
  ext e'; simp only [Finset.mem_map, mem_outEdges, comapIso_tail, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, he, h⟩ ↦ h ▸ by simpa using congrArg Φ.vertexEquiv he,
    fun he ↦ ⟨Φ.edgeEquiv.symm e', by simp [he], Φ.edgeEquiv.apply_symm_apply e'⟩⟩

private theorem Orientation.map_inEdges_comapIso [Finite E(G)] [Finite E(H)]
    (o : H.Orientation) (Φ : G.Iso H) (x : V(G)) :
    (Orientation.inEdges (Orientation.comapIso o Φ) x).map Φ.edgeEquiv.toEmbedding =
      Orientation.inEdges o (Φ.vertexEquiv x) := by
  ext e'; simp only [Finset.mem_map, mem_inEdges, comapIso_head, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, he, h⟩ ↦ h ▸ by simpa using congrArg Φ.vertexEquiv he,
    fun he ↦ ⟨Φ.edgeEquiv.symm e', by simp [he], Φ.edgeEquiv.apply_symm_apply e'⟩⟩

/-- Multigraph isomorphisms preserve induced tiles via `Orientation.comapIso`. -/
@[simp] theorem Orientation.inducedTile_comapIso [Finite E(G)] [Finite E(H)] (o : H.Orientation)
    (Φ : G.Iso H) (lam : E(H) → ℕ+) (x : V(G)) :
    Orientation.inducedTile (Orientation.comapIso o Φ) (lam ∘ Φ.edgeEquiv) x =
      Orientation.inducedTile o lam (Φ.vertexEquiv x) := by
  rw [inducedTile_def, inducedTile_def, ← Orientation.map_outEdges_comapIso o Φ x,
    ← Orientation.map_inEdges_comapIso o Φ x]
  simp only [Finset.map_val, Multiset.map_map]; rfl

/-- Multigraph isomorphisms preserve induced pots via `Orientation.comapIso`. -/
@[simp] theorem Orientation.inducedPot_comapIso [Finite V(G)] [Finite E(G)] [Finite V(H)]
    [Finite E(H)] (o : H.Orientation) (Φ : G.Iso H) (lam : E(H) → ℕ+) :
    Orientation.inducedPot (Orientation.comapIso o Φ) (lam ∘ Φ.edgeEquiv) =
      Orientation.inducedPot o lam := by
  ext t; simp only [mem_inducedPot, inducedTile_comapIso]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Φ.vertexEquiv x, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨Φ.vertexEquiv.symm y, by simpa using hy⟩⟩

@[simp] theorem undirectedTile_comapIso [Finite E(G)] [Finite E(H)] (Φ : G.Iso H)
    (lam : E(H) → ℕ+) (x : V(G)) :
    undirectedTile G (lam ∘ Φ.edgeEquiv) x = undirectedTile H lam (Φ.vertexEquiv x) := by
  let o := _root_.Graph.Orientation.ofEdgeEnds H
  rw [undirectedTile_eq_absTile_inducedTile _ (Orientation.comapIso o Φ) x,
    undirectedTile_eq_absTile_inducedTile _ o (Φ.vertexEquiv x), Orientation.inducedTile_comapIso]

@[simp] theorem undirectedPot_comapIso [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (Φ : G.Iso H) (lam : E(H) → ℕ+) :
    undirectedPot G (lam ∘ Φ.edgeEquiv) = undirectedPot H lam := by
  let o := _root_.Graph.Orientation.ofEdgeEnds H
  rw [undirectedPot_eq_absPot_inducedPot _ (Orientation.comapIso o Φ),
    undirectedPot_eq_absPot_inducedPot _ o, Orientation.inducedPot_comapIso]

/-- Restricting an orientation and edge-coloring to a closed subgraph preserves induced tiles. -/
theorem Orientation.inducedTile_restrict_of_isClosedSubgraph {G K : Graph α β}
    [Finite E(G)] [Finite E(K)] (hKG : K ≤c G) (o : G.Orientation) (lam : E(G) → ℕ+)
    (x : V(K)) :
    Orientation.inducedTile (o.restrict hKG.le)
        (fun e ↦ lam (Set.inclusion hKG.le.edgeSet_mono e)) x =
      Orientation.inducedTile o lam (Set.inclusion hKG.le.vertexSet_mono x) := by
  have hout : (Orientation.outEdges (o.restrict hKG.le) x).map
      ⟨Set.inclusion hKG.le.edgeSet_mono, Set.inclusion_injective _⟩ =
      Orientation.outEdges o (Set.inclusion hKG.le.vertexSet_mono x) := by
    ext e; simp only [Finset.mem_map, mem_outEdges, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, heK, ha⟩ ↦ ha ▸ Subtype.ext (by simpa using congrArg Subtype.val heK),
      fun he ↦ ?_⟩
    have hinc : G.Inc e.1 x.1 := by simpa only [congrArg Subtype.val he] using o.tail_inc e
    exact ⟨⟨e.1, hKG.closed hinc x.2⟩,
      Subtype.ext (by simpa using congrArg Subtype.val he), Subtype.ext rfl⟩
  have hin : (Orientation.inEdges (o.restrict hKG.le) x).map
      ⟨Set.inclusion hKG.le.edgeSet_mono, Set.inclusion_injective _⟩ =
      Orientation.inEdges o (Set.inclusion hKG.le.vertexSet_mono x) := by
    ext e; simp only [Finset.mem_map, mem_inEdges, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, heK, ha⟩ ↦ ha ▸ Subtype.ext (by simpa using congrArg Subtype.val heK),
      fun he ↦ ?_⟩
    have hinc : G.Inc e.1 x.1 := by simpa only [congrArg Subtype.val he] using o.head_inc e
    exact ⟨⟨e.1, hKG.closed hinc x.2⟩,
      Subtype.ext (by simpa using congrArg Subtype.val he), Subtype.ext rfl⟩
  rw [inducedTile_def, inducedTile_def, ← hout, ← hin]
  simp only [Finset.map_val, Multiset.map_map]; rfl

/-- Restricting an orientation and edge-coloring to a closed subgraph yields a subset pot. -/
theorem Orientation.inducedPot_restrict_subset_of_isClosedSubgraph {G K : Graph α β}
    [Finite V(G)] [Finite E(G)] [Finite V(K)] [Finite E(K)] (hKG : K ≤c G)
    (o : G.Orientation) (lam : E(G) → ℕ+) :
    Orientation.inducedPot (o.restrict hKG.le)
        (fun e ↦ lam (Set.inclusion hKG.le.edgeSet_mono e)) ⊆
      Orientation.inducedPot o lam := fun _ ht ↦ by
  obtain ⟨x, rfl⟩ := (mem_inducedPot _ _ _).mp ht
  rw [Orientation.inducedTile_restrict_of_isClosedSubgraph hKG o lam x]
  exact (Orientation.mem_inducedPot o lam _).mpr ⟨_, rfl⟩

end InducedTilesAndPots

/-! ### Graph Realizations and Scenarios `1`, `2`, `3` -/

section RealizationScenarios

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A finite multigraph `G` admits a realization through pot `P` if some orientation `o` and
positive edge-coloring `lam` of `G` induce a sub-pot of `P`. -/
@[expose] def HasRealization (P : Pot) (G : Graph α β) [Finite V(G)] [Finite E(G)] : Prop :=
  ∃ (o : G.Orientation) (lam : E(G) → ℕ+), Orientation.inducedPot o lam ⊆ P

theorem hasRealization_def (P : Pot) (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    HasRealization P G ↔
      ∃ (o : G.Orientation) (lam : E(G) → ℕ+), Orientation.inducedPot o lam ⊆ P := Iff.rfl

/-- `P.Realizes G` means `G` is connected, finite in vertices/edges, and has a realization in `P`.
-/
@[expose] def Pot.Realizes (P : Pot) (G : Graph α β) : Prop :=
  ∃ (_ : G.Connected) (_ : Finite V(G)) (_ : Finite E(G)), HasRealization P G

theorem Pot.realizes_def (P : Pot) (G : Graph α β) : P.Realizes G ↔
    ∃ (_ : G.Connected) (_ : Finite V(G)) (_ : Finite E(G)), HasRealization P G := Iff.rfl

/-- For a connected finite multigraph `G`, `P.Realizes G` reduces to `HasRealization P G`. -/
theorem Pot.realizes_iff_hasRealization {P : Pot} {G : Graph α β} (hconn : G.Connected)
    [Finite V(G)] [Finite E(G)] : P.Realizes G ↔ HasRealization P G :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hconn, ‹_›, ‹_›, h⟩⟩

/-- Any graph realized by a pot is connected. -/
theorem Pot.Realizes.connected {P : Pot} {G : Graph α β} (h : P.Realizes G) : G.Connected :=
  let ⟨hc, _, _, _⟩ := h; hc

/-- Any graph realized by a pot has finitely many vertices. -/
theorem Pot.Realizes.finite_vertexSet {P : Pot} {G : Graph α β} (h : P.Realizes G) : Finite V(G) :=
  let ⟨_, hV, _, _⟩ := h; hV

/-- Any graph realized by a pot has finitely many edges. -/
theorem Pot.Realizes.finite_edgeSet {P : Pot} {G : Graph α β} (h : P.Realizes G) : Finite E(G) :=
  let ⟨_, _, hE, _⟩ := h; hE

/-- Extract `HasRealization P G` from `P.Realizes G` when finiteness instances are in scope. -/
theorem Pot.Realizes.hasRealization {P : Pot} {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (h : P.Realizes G) : HasRealization P G := let ⟨_, _, _, hreal⟩ := h; hreal

/-- Realizability is monotone under pot inclusion. -/
theorem Pot.Realizes.mono {P P' : Pot} {G : Graph α β} (hPP' : P ⊆ P') (h : P.Realizes G) :
    P'.Realizes G := let ⟨hc, hV, hE, o, lam, hsub⟩ := h; ⟨hc, hV, hE, o, lam, hsub.trans hPP'⟩

private theorem iso_connected_of_iso (Φ : G.Iso H) (hG : G.Connected) : H.Connected := by
  rw [connected_iff_forall_reachable]; obtain ⟨x₀, hx₀⟩ := hG.nonempty
  refine ⟨⟨(Φ.vertexEquiv ⟨x₀, hx₀⟩).1, (Φ.vertexEquiv ⟨x₀, hx₀⟩).2⟩, fun x y hx hy ↦ ?_⟩
  let x' : V(G) := Φ.vertexEquiv.symm ⟨x, hx⟩; let y' : V(G) := Φ.vertexEquiv.symm ⟨y, hy⟩
  simpa [x', y'] using (Φ.reachable_iff x' y').mpr (hG.reachable x'.2 y'.2)

/-- Realizability by a pot is invariant under multigraph isomorphism. -/
theorem Pot.Realizes.iso_iff {P : Pot} {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    P.Realizes G ↔ P.Realizes H := by
  constructor
  · rintro ⟨hGc, hGV, hGE, o, lam, hsub⟩
    have hHV : Finite V(H) := Finite.of_equiv V(G) Φ.vertexEquiv
    have hHE : Finite E(H) := Finite.of_equiv E(G) Φ.edgeEquiv
    have hsub' :
        Orientation.inducedPot (Orientation.comapIso o Φ.symm) (lam ∘ Φ.symm.edgeEquiv) ⊆ P := by
      rw [Orientation.inducedPot_comapIso]; exact hsub
    exact ⟨iso_connected_of_iso Φ hGc, hHV, hHE, Orientation.comapIso o Φ.symm,
      lam ∘ Φ.symm.edgeEquiv, hsub'⟩
  · rintro ⟨hHc, hHV, hHE, o, lam, hsub⟩
    have hGV : Finite V(G) := Finite.of_equiv V(H) Φ.vertexEquiv.symm
    have hGE : Finite E(G) := Finite.of_equiv E(H) Φ.edgeEquiv.symm
    have hsub' : Orientation.inducedPot (Orientation.comapIso o Φ) (lam ∘ Φ.edgeEquiv) ⊆ P := by
      rw [Orientation.inducedPot_comapIso]; exact hsub
    exact ⟨iso_connected_of_iso Φ.symm hHc, hGV, hGE, Orientation.comapIso o Φ,
      lam ∘ Φ.edgeEquiv, hsub'⟩

/-- Every connected component of a finite multigraph realized in `P` is realized by `P`. -/
theorem Pot.Realizes.of_isConnectedComponent {P : Pot} {G K : Graph α β}
    [Finite V(G)] [Finite E(G)] (hK : K.IsConnectedComponentOf G)
    {o : G.Orientation} {lam : E(G) → ℕ+} (hsub : Orientation.inducedPot o lam ⊆ P) :
    P.Realizes K := by
  have hKV : Finite V(K) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hK.le.vertexSet_mono)
  have hKE : Finite E(K) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hK.le.edgeSet_mono)
  exact ⟨hK.connected, hKV, hKE, o.restrict hK.le,
    (fun e ↦ lam (Set.inclusion hK.le.edgeSet_mono e)),
    (Orientation.inducedPot_restrict_subset_of_isClosedSubgraph hK.isClosedSubgraph o lam).trans
      hsub⟩

/-- `P.RealizesIn i G` says that pot `P` realizes `G` under scenario `i ∈ {1, 2, 3}`:
* `i = 1`: `P.Realizes G`;
* `i = 2`: `P.Realizes G` and no graph realized by `P` has strictly fewer vertices;
* `i = 3`: `P.Realizes G` and every graph realized by `P` with at most `V(G).encard` vertices is
  isomorphic to `G`. -/
@[expose] def Pot.RealizesIn (i : ℕ) (P : Pot) (G : Graph α β) : Prop :=
  match i with
  | 1 => P.Realizes G
  | 2 => P.Realizes G ∧ ∀ (H : Graph ℕ ℕ), P.Realizes H → V(G).encard ≤ V(H).encard
  | 3 => P.Realizes G ∧ ∀ (H : Graph ℕ ℕ), P.Realizes H → V(H).encard ≤ V(G).encard →
      Nonempty (H.Iso G)
  | _ => False

theorem Pot.realizesIn_one_iff (P : Pot) (G : Graph α β) : P.RealizesIn 1 G ↔ P.Realizes G :=
  Iff.rfl

theorem Pot.realizesIn_two_iff (P : Pot) (G : Graph α β) : P.RealizesIn 2 G ↔
    P.Realizes G ∧ ∀ (H : Graph ℕ ℕ), P.Realizes H → V(G).encard ≤ V(H).encard := Iff.rfl

theorem Pot.realizesIn_three_iff (P : Pot) (G : Graph α β) : P.RealizesIn 3 G ↔ P.Realizes G ∧
    ∀ (H : Graph ℕ ℕ), P.Realizes H → V(H).encard ≤ V(G).encard → Nonempty (H.Iso G) := Iff.rfl

/-- Any scenario index witnessing `P.RealizesIn i G` satisfies `1 ≤ i ∧ i ≤ 3`. -/
theorem Pot.RealizesIn.one_le_and_le_three {i : ℕ} {P : Pot} {G : Graph α β}
    (h : P.RealizesIn i G) : 1 ≤ i ∧ i ≤ 3 := by
  rcases i with _ | _ | _ | _ | i
  exacts [False.elim h, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    False.elim h]

/-- Scenario `3` realization implies scenario `2` realization. -/
theorem Pot.RealizesIn.of_three_two {P : Pot} {G : Graph α β} (h : P.RealizesIn 3 G) :
    P.RealizesIn 2 G := by
  refine ⟨h.1, fun H hH ↦ ?_⟩
  rcases le_total V(H).encard V(G).encard with hle | hle
  · obtain ⟨Φ⟩ := h.2 H hH hle; exact (Set.encard_congr Φ.vertexEquiv).symm.le
  · exact hle

/-- Scenario `2` realization implies scenario `1` realization. -/
theorem Pot.RealizesIn.of_two_one {P : Pot} {G : Graph α β} (h : P.RealizesIn 2 G) :
    P.RealizesIn 1 G := h.1

/-- Any `i`-realization of `G` by `P` gives `P.Realizes G`. -/
theorem Pot.RealizesIn.realizes {i : ℕ} {P : Pot} {G : Graph α β} (h : P.RealizesIn i G) :
    P.Realizes G := by
  rcases i with _ | _ | _ | _ | i
  exacts [False.elim h, h, h.of_two_one, h.of_three_two.of_two_one, False.elim h]

private theorem exists_iso_nat_nat_of_finite (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ∃ H : Graph ℕ ℕ, Nonempty (G.Iso H) := by
  obtain ⟨_, ⟨eV⟩⟩ := Finite.exists_equiv_fin V(G); obtain ⟨_, ⟨eE⟩⟩ := Finite.exists_equiv_fin E(G)
  let fV : V(G) → ℕ := fun x ↦ (eV x).1; let fE : E(G) → ℕ := fun e ↦ (eE e).1
  have hfV : Function.Injective fV := fun _ _ h ↦ eV.injective (Fin.ext h)
  have hfE : Function.Injective fE := fun _ _ h ↦ eE.injective (Fin.ext h)
  let H : Graph ℕ ℕ :=
    { vertexSet := Set.range fV, edgeSet := Set.range fE
      IsLink := fun k m n ↦
        ∃ (e : E(G)) (x y : V(G)), fE e = k ∧ fV x = m ∧ fV y = n ∧ G.IsLink e.1 x.1 y.1
      isLink_symm := fun _ _ ↦
        { symm := fun _ _ ⟨e, x, y, hk, hm, hn, hl⟩ ↦ ⟨e, y, x, hk, hn, hm, hl.symm⟩ }
      eq_or_eq_of_isLink_of_isLink := by
        rintro k m n v w ⟨e₁, x₁, y₁, rfl, rfl, rfl, h₁⟩ ⟨e₂, x₂, y₂, he, hv, hw, h₂⟩
        obtain rfl : e₂ = e₁ := hfE he
        rcases h₁.left_eq_or_eq h₂ with hxx | hxy
        · left; rw [← hv, congrArg fV (Subtype.ext hxx)]
        · right; rw [← hw, congrArg fV (Subtype.ext hxy)]
      edge_mem_iff_exists_isLink := fun k ↦ ⟨fun ⟨e, hk⟩ ↦ by
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
        exact ⟨fV ⟨x, hxy.left_mem⟩, fV ⟨y, hxy.right_mem⟩, e, ⟨x, hxy.left_mem⟩,
          ⟨y, hxy.right_mem⟩, hk, rfl, rfl, hxy⟩, fun ⟨_, _, e, _, _, hk, _, _, _⟩ ↦ ⟨e, hk⟩⟩
      left_mem_of_isLink := fun _ _ _ ⟨_, x, _, _, hx, _, _⟩ ↦ ⟨x, hx⟩ }
  have hVbij : Function.Bijective (fun x : V(G) ↦ (⟨fV x, x, rfl⟩ : V(H))) :=
    ⟨fun _ _ h ↦ hfV (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hEbij : Function.Bijective (fun e : E(G) ↦ (⟨fE e, e, rfl⟩ : E(H))) :=
    ⟨fun _ _ h ↦ hfE (congrArg Subtype.val h), fun ⟨_, e, he⟩ ↦ ⟨e, Subtype.ext he⟩⟩
  refine ⟨H, ⟨{
    vertexEquiv := Equiv.ofBijective _ hVbij, edgeEquiv := Equiv.ofBijective _ hEbij
    map_isLink_iff := fun e x y ↦ ⟨fun ⟨e', x', y', he, hx, hy, hl⟩ ↦ by
      obtain rfl := hfE he; obtain rfl := hfV hx; obtain rfl := hfV hy; exact hl,
      fun hl ↦ ⟨e, x, y, rfl, rfl, rfl, hl⟩⟩ }⟩⟩

/-- **Universe-polymorphic transfer (Scenario `3`)**: if `P.RealizesIn 3 G`, then every graph
`H : Graph α' β'` in arbitrary universes realized by `P` with `V(H).encard ≤ V(G).encard` is
isomorphic to `G`. -/
theorem Pot.RealizesIn.forall_realizes_le {P : Pot} {G : Graph α β} {H : Graph α' β'}
    (h3 : P.RealizesIn 3 G) (hH : P.Realizes H) (hcard : V(H).encard ≤ V(G).encard) :
    Nonempty (H.Iso G) := by
  have _ := hH.finite_vertexSet; have _ := hH.finite_edgeSet
  obtain ⟨H₀, ⟨Φ⟩⟩ := exists_iso_nat_nat_of_finite H
  obtain ⟨Ψ⟩ := h3.2 H₀ ((Pot.Realizes.iso_iff Φ).mp hH)
    ((Set.encard_congr Φ.vertexEquiv.symm).le.trans hcard)
  exact ⟨Φ.trans Ψ⟩

/-- **Universe-polymorphic transfer (Scenario `2`)**: if `P.RealizesIn 2 G`, then every graph
`H : Graph α' β'` in arbitrary universes realized by `P` satisfies `V(G).encard ≤ V(H).encard`.
-/
theorem Pot.RealizesIn.forall_realizes_le_encard {P : Pot} {G : Graph α β} {H : Graph α' β'}
    (h2 : P.RealizesIn 2 G) (hH : P.Realizes H) : V(G).encard ≤ V(H).encard := by
  have _ := hH.finite_vertexSet; have _ := hH.finite_edgeSet
  obtain ⟨H₀, ⟨Φ⟩⟩ := exists_iso_nat_nat_of_finite H
  exact (h2.2 H₀ ((Pot.Realizes.iso_iff Φ).mp hH)).trans (Set.encard_congr Φ.vertexEquiv.symm).le

/-- Scenario `i` realization is invariant under multigraph isomorphism. -/
theorem Pot.RealizesIn.iso_iff {i : ℕ} {P : Pot} {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) : P.RealizesIn i G ↔ P.RealizesIn i H := by
  rcases i with _ | _ | _ | _ | i
  · exact Iff.rfl
  · exact Pot.Realizes.iso_iff Φ
  · rw [Pot.realizesIn_two_iff, Pot.realizesIn_two_iff, Pot.Realizes.iso_iff Φ,
      Set.encard_congr Φ.vertexEquiv]
  · rw [Pot.realizesIn_three_iff, Pot.realizesIn_three_iff, Pot.Realizes.iso_iff Φ,
      Set.encard_congr Φ.vertexEquiv]
    refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦
      imp_congr_right fun _ ↦ ⟨fun ⟨Ψ⟩ ↦ ⟨Ψ.trans Φ⟩, fun ⟨Ψ⟩ ↦ ⟨Ψ.trans Φ.symm⟩⟩
  · exact Iff.rfl

private theorem Orientation.exists_out_of_inducedTile_eq {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (oG : G.Orientation) (lamG : E(G) → ℕ+)
    (oH : H.Orientation) (lamH : E(H) → ℕ+) {x : V(G)} {y : V(H)}
    (htile : Orientation.inducedTile oG lamG x = Orientation.inducedTile oH lamH y)
    {eG : E(G)} (heG : oG.tail eG = x) :
    ∃ eH : E(H), oH.tail eH = y ∧ lamH eH = lamG eG := by
  have hmem : (lamG eG : ℤ) ∈ Orientation.inducedTile oH lamH y := by
    rw [← htile]
    exact (Orientation.mem_inducedTile oG lamG x _).mpr
      (Or.inl ⟨eG, (Orientation.mem_outEdges oG x eG).mpr heG, rfl⟩)
  obtain ⟨eH, heH, hlam⟩ | ⟨eH, -, hlam⟩ := (Orientation.mem_inducedTile oH lamH y _).mp hmem
  · exact ⟨eH, (Orientation.mem_outEdges oH y eH).mp heH, PNat.coe_inj.mp (Int.ofNat.inj hlam)⟩
  · have := pnat_coe_pos (lamG eG); have := pnat_coe_pos (lamH eH); omega

private theorem Orientation.exists_in_of_inducedTile_eq {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (oG : G.Orientation) (lamG : E(G) → ℕ+)
    (oH : H.Orientation) (lamH : E(H) → ℕ+) {x : V(G)} {y : V(H)}
    (htile : Orientation.inducedTile oG lamG x = Orientation.inducedTile oH lamH y)
    {eG : E(G)} (heG : oG.head eG = x) :
    ∃ eH : E(H), oH.head eH = y ∧ lamH eH = lamG eG := by
  have hmem : -(lamG eG : ℤ) ∈ Orientation.inducedTile oH lamH y := by
    rw [← htile]
    exact (Orientation.mem_inducedTile oG lamG x _).mpr
      (Or.inr ⟨eG, (Orientation.mem_inEdges oG x eG).mpr heG, rfl⟩)
  obtain ⟨eH, -, hlam⟩ | ⟨eH, heH, hlam⟩ := (Orientation.mem_inducedTile oH lamH y _).mp hmem
  · have := pnat_coe_pos (lamG eG); have := pnat_coe_pos (lamH eH); omega
  · exact ⟨eH, (Orientation.mem_inEdges oH y eH).mp heH,
      PNat.coe_inj.mp (Int.ofNat.inj (neg_inj.mp hlam))⟩

/-- Any injective positive edge-coloring of an oriented finite connected multigraph `G`
`3`-realizes `G`. -/
theorem Orientation.realizesIn_three_of_injective (hconn : G.Connected)
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) {lam : E(G) → ℕ+}
    (hlam : Function.Injective lam) : (Orientation.inducedPot o lam).RealizesIn 3 G := by
  classical
  refine ⟨⟨hconn, ‹_›, ‹_›, o, lam, Subset.rfl⟩, fun H hH hcard ↦ ?_⟩
  obtain ⟨hHconn, hHV, hHE, oH, lamH, hsub⟩ := hH
  have hf_ex : ∀ y : V(H), ∃ x : V(G),
      Orientation.inducedTile o lam x = Orientation.inducedTile oH lamH y := fun y ↦
    (Orientation.mem_inducedPot o lam _).mp
      (hsub ((Orientation.mem_inducedPot oH lamH _).mpr ⟨y, rfl⟩))
  let f : V(H) → V(G) := fun y ↦ Classical.choose (hf_ex y)
  have hf_tile : ∀ y : V(H),
      Orientation.inducedTile o lam (f y) = Orientation.inducedTile oH lamH y :=
    fun y ↦ Classical.choose_spec (hf_ex y)
  have hhead_match : ∀ eH : E(H), ∀ eG : E(G),
      lam eG = lamH eH → f (oH.head eH) = o.head eG := fun eH eG hlam_eq ↦ by
    obtain ⟨eG', heG', hlam'⟩ :=
      Orientation.exists_in_of_inducedTile_eq oH lamH o lam (hf_tile _).symm (eG := eH) rfl
    rw [← hlam_eq] at hlam'; rw [← heG', hlam hlam']
  have htail_match : ∀ eH : E(H), ∀ eG : E(G),
      lam eG = lamH eH → f (oH.tail eH) = o.tail eG := fun eH eG hlam_eq ↦ by
    obtain ⟨eG', heG', hlam'⟩ :=
      Orientation.exists_out_of_inducedTile_eq oH lamH o lam (hf_tile _).symm (eG := eH) rfl
    rw [← hlam_eq] at hlam'; rw [← heG', hlam hlam']
  have hwalk_surj : ∀ {u v : α}, G.Walk u v → ∀ (y : V(H)), (f y).1 = u →
      ∃ y' : V(H), (f y').1 = v := by
    intro u v p
    induction p with
    | nil => exact fun y hy ↦ ⟨y, hy⟩
    | @cons u w v e hlink _ ih =>
      intro y hy; let eG : E(G) := ⟨e, hlink.edge_mem⟩
      rcases (o.isLink eG).eq_and_eq_or_eq_and_eq hlink with ⟨htu, hhw⟩ | ⟨htw, hhu⟩
      · obtain ⟨eH, _, hlam_eq⟩ :=
        Orientation.exists_out_of_inducedTile_eq o lam oH lamH (hf_tile y)
          (Subtype.ext (htu.trans hy.symm))
        exact ih (oH.head eH) (by rw [hhead_match eH eG hlam_eq.symm, hhw])
      · obtain ⟨eH, _, hlam_eq⟩ := Orientation.exists_in_of_inducedTile_eq o lam oH lamH (hf_tile y)
          (Subtype.ext (hhu.trans hy.symm))
        exact ih (oH.tail eH) (by rw [htail_match eH eG hlam_eq.symm, htw])
  have hf_surj : Function.Surjective f := fun x ↦ by
    obtain ⟨y₀, hy₀⟩ := hHconn.nonempty
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hconn.reachable (f ⟨y₀, hy₀⟩).2 x.2)
    obtain ⟨y, hy⟩ := hwalk_surj p ⟨y₀, hy₀⟩ rfl; exact ⟨y, Subtype.ext hy⟩
  have _ : Fintype V(G) := Fintype.ofFinite V(G); have _ : Fintype V(H) := Fintype.ofFinite V(H)
  have hcard_eq : Fintype.card V(H) = Fintype.card V(G) := by
    have hle₁ : Fintype.card V(H) ≤ Fintype.card V(G) := by
      have hc : V(H).encard ≤ V(G).encard := hcard
      rw [← Set.Finite.cast_ncard_eq (Set.finite_coe_iff.mpr hHV),
        ← Set.Finite.cast_ncard_eq (Set.finite_coe_iff.mpr ‹Finite V(G)›), Nat.cast_le,
        ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hc
      exact hc
    exact le_antisymm hle₁ (Fintype.card_le_of_surjective f hf_surj)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩
  have hg_ex : ∀ eH : E(H), ∃ eG : E(G), o.tail eG = f (oH.tail eH) ∧ lam eG = lamH eH :=
    fun eH ↦ Orientation.exists_out_of_inducedTile_eq oH lamH o lam (hf_tile (oH.tail eH)).symm rfl
  let g : E(H) → E(G) := fun eH ↦ Classical.choose (hg_ex eH)
  have hg_spec : ∀ eH : E(H), o.tail (g eH) = f (oH.tail eH) ∧ lam (g eH) = lamH eH :=
    fun eH ↦ Classical.choose_spec (hg_ex eH)
  have hg_head : ∀ eH : E(H), o.head (g eH) = f (oH.head eH) :=
    fun eH ↦ (hhead_match eH (g eH) (hg_spec eH).2).symm
  have hg_inj : Function.Injective g := fun e₁ e₂ hge ↦ by
    have hlam12 : lamH e₁ = lamH e₂ := by rw [← (hg_spec e₁).2, ← (hg_spec e₂).2, hge]
    have htail12 : oH.tail e₁ = oH.tail e₂ := hf_bij.injective (by
      rw [← (hg_spec e₁).1, ← (hg_spec e₂).1, hge])
    let y := oH.tail e₁; let c := lamH e₁
    have hcnt : ((Orientation.outEdges oH y).filter fun e ↦ lamH e = c).card ≤ 1 := by
      rw [← Orientation.count_coe_inducedTile oH lamH y c, ← hf_tile y,
        Orientation.count_coe_inducedTile o lam (f y) c]
      exact Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter] at ha hb; exact hlam (ha.2.trans hb.2.symm)
    exact Finset.card_le_one.mp hcnt e₁ (by simp [y, c]) e₂ (by simp [y, c, htail12, hlam12])
  have hg_surj : Function.Surjective g := fun eG ↦ by
    obtain ⟨y, hy⟩ := hf_surj (o.tail eG)
    obtain ⟨eH, _, hlam_eq⟩ :=
      Orientation.exists_out_of_inducedTile_eq o lam oH lamH (hf_tile y) hy.symm
    exact ⟨eH, hlam ((hg_spec eH).2.trans hlam_eq)⟩
  have hg_bij : Function.Bijective g := ⟨hg_inj, hg_surj⟩
  exact ⟨{
    vertexEquiv := Equiv.ofBijective f hf_bij, edgeEquiv := Equiv.ofBijective g hg_bij
    map_isLink_iff := fun eH u v ↦ by
      simp only [Equiv.ofBijective_apply]
      have hG := (o.isLink (g eH)).isLink_iff (x' := (f u).1) (y' := (f v).1)
      have hH := (oH.isLink eH).isLink_iff (x' := u.1) (y' := v.1)
      simp only [Subtype.coe_inj] at hG hH
      rw [hG, hH, (hg_spec eH).1, hg_head eH, hf_bij.injective.eq_iff, hf_bij.injective.eq_iff,
        hf_bij.injective.eq_iff, hf_bij.injective.eq_iff] }⟩

private theorem exists_injective_coloring_realizesIn_three (hconn : G.Connected)
    [Finite V(G)] [Finite E(G)] :
    ∃ (o : G.Orientation) (lam : E(G) → ℕ+), (Orientation.inducedPot o lam).RealizesIn 3 G := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let eE := Fintype.equivFin E(G); let o := _root_.Graph.Orientation.ofEdgeEnds G
  let lam : E(G) → ℕ+ := fun e ↦ ⟨(eE e).1 + 1, Nat.succ_pos _⟩
  exact ⟨o, lam, Orientation.realizesIn_three_of_injective hconn o fun _ _ h ↦
    eE.injective (Fin.ext (Nat.succ.inj (congrArg PNat.val h)))⟩

/-- Every finite connected multigraph admits a `3`-realization by coloring each edge with a
distinct positive color. -/
theorem exists_realizesIn_three (hconn : G.Connected) [Finite V(G)] [Finite E(G)] :
    ∃ P : Pot, P.RealizesIn 3 G :=
  let ⟨o, lam, h⟩ := exists_injective_coloring_realizesIn_three hconn
  ⟨Orientation.inducedPot o lam, h⟩

/-- Every finite connected multigraph admits an `i`-realization for each `1 ≤ i ≤ 3`. -/
theorem exists_realizesIn (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : ∃ P : Pot, P.RealizesIn i G := by
  obtain ⟨P, hP⟩ := exists_realizesIn_three hconn; refine ⟨P, ?_⟩
  rcases i with _ | _ | _ | _ | i
  exacts [by omega, hP.of_three_two.of_two_one, hP.of_three_two, hP, by omega]

end RealizationScenarios

/-! ### Minimum Tile Types, Minimum Bond-Edge Types, and Biminimality -/

section Invariants

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Minimum number of tile types `T_i(G)` among pots `i`-realizing `G` (defaults to `0`). -/
noncomputable def minTiles (i : ℕ) (G : Graph α β) : ℕ :=
  sInf {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.card = n}

/-- Minimum number of bond-edge colors `B_i(G)` among pots `i`-realizing `G` (defaults to `0`). -/
noncomputable def minBondEdges (i : ℕ) (G : Graph α β) : ℕ :=
  sInf {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.bondColors.card = n}

/-- A pot `P` is biminimal for `G` in scenario `i` if it `i`-realizes `G` while simultaneously
attaining `minTiles i G` and `minBondEdges i G`. -/
def Pot.IsBiminimal (P : Pot) (i : ℕ) (G : Graph α β) : Prop :=
  P.RealizesIn i G ∧ P.card = minTiles i G ∧ P.bondColors.card = minBondEdges i G

theorem minTiles_def (i : ℕ) (G : Graph α β) :
    minTiles i G = sInf {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.card = n} := by rfl

theorem minBondEdges_def (i : ℕ) (G : Graph α β) : minBondEdges i G =
    sInf {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.bondColors.card = n} := by rfl

theorem Pot.isBiminimal_def (P : Pot) (i : ℕ) (G : Graph α β) : P.IsBiminimal i G ↔
    P.RealizesIn i G ∧ P.card = minTiles i G ∧ P.bondColors.card = minBondEdges i G := Iff.rfl

/-- Any pot `i`-realizing `G` has at least `minTiles i G` tile types. -/
theorem minTiles_le_card {i : ℕ} {P : Pot} {G : Graph α β} (h : P.RealizesIn i G) :
    minTiles i G ≤ P.card := csInf_le (OrderBot.bddBelow _) ⟨P, h, rfl⟩

/-- Any pot `i`-realizing `G` uses at least `minBondEdges i G` bond-edge colors. -/
theorem minBondEdges_le_card {i : ℕ} {P : Pot} {G : Graph α β} (h : P.RealizesIn i G) :
    minBondEdges i G ≤ P.bondColors.card := csInf_le (OrderBot.bddBelow _) ⟨P, h, rfl⟩

/-- Every finite connected multigraph admits an `i`-realizing pot of card `minTiles i G` for
`1 ≤ i ≤ 3`. -/
theorem exists_realizesIn_card_eq_minTiles (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : ∃ P : Pot, P.RealizesIn i G ∧ P.card = minTiles i G := by
  obtain ⟨P₀, hP₀⟩ := exists_realizesIn hconn hi1 hi3
  exact csInf_mem (s := {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.card = n})
    ⟨P₀.card, P₀, hP₀, rfl⟩

/-- Every finite connected multigraph admits an `i`-realizing pot with `minBondEdges i G` bond
colors for `1 ≤ i ≤ 3`. -/
theorem exists_realizesIn_bondColors_card_eq_minBondEdges (hconn : G.Connected)
    [Finite V(G)] [Finite E(G)] {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ∃ P : Pot, P.RealizesIn i G ∧ P.bondColors.card = minBondEdges i G := by
  obtain ⟨P₀, hP₀⟩ := exists_realizesIn hconn hi1 hi3
  exact csInf_mem (s := {n : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.bondColors.card = n})
    ⟨P₀.bondColors.card, P₀, hP₀, rfl⟩

/-- Lower-bound characterization of `minTiles i G` for finite connected `G` and `1 ≤ i ≤ 3`. -/
theorem le_minTiles_iff (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (n : ℕ) :
    n ≤ minTiles i G ↔ ∀ P : Pot, P.RealizesIn i G → n ≤ P.card := by
  obtain ⟨P₀, hP₀⟩ := exists_realizesIn hconn hi1 hi3
  have hne : ({m : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.card = m}).Nonempty :=
    ⟨P₀.card, P₀, hP₀, rfl⟩
  rw [minTiles_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  exact ⟨fun h P hP ↦ h P.card ⟨P, hP, rfl⟩, by rintro h m ⟨P, hP, rfl⟩; exact h P hP⟩

/-- Lower-bound characterization of `minBondEdges i G` for finite connected `G` and `1 ≤ i ≤ 3`.
-/
theorem le_minBondEdges_iff (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (n : ℕ) :
    n ≤ minBondEdges i G ↔ ∀ P : Pot, P.RealizesIn i G → n ≤ P.bondColors.card := by
  obtain ⟨P₀, hP₀⟩ := exists_realizesIn hconn hi1 hi3
  have hne : ({m : ℕ | ∃ P : Pot, P.RealizesIn i G ∧ P.bondColors.card = m}).Nonempty :=
    ⟨P₀.bondColors.card, P₀, hP₀, rfl⟩
  rw [minBondEdges_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  exact ⟨fun h P hP ↦ h P.bondColors.card ⟨P, hP, rfl⟩,
    by rintro h m ⟨P, hP, rfl⟩; exact h P hP⟩

/-- For finite connected `G` and `1 ≤ i ≤ 3`, `1 ≤ minTiles i G`. -/
theorem one_le_minTiles (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : 1 ≤ minTiles i G := by
  rw [le_minTiles_iff hconn hi1 hi3]; intro P hP
  obtain ⟨_, _, _, o, lam, hsub⟩ := hP.realizes; obtain ⟨x, hx⟩ := hconn.nonempty
  exact Finset.card_pos.mpr ⟨_, hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨x, hx⟩, rfl⟩)⟩

private theorem realizesIn_of_realizesIn_three {P : Pot} {G : Graph α β}
    (h3 : P.RealizesIn 3 G) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : P.RealizesIn i G := by
  rcases i with _ | _ | _ | _ | i
  exacts [by omega, h3.of_three_two.of_two_one, h3.of_three_two, h3, by omega]

/-- `minTiles i G` is at most `V(G).ncard` for every finite connected `G` and `1 ≤ i ≤ 3`. -/
theorem minTiles_le_ncard_vertexSet (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : minTiles i G ≤ V(G).ncard := by
  obtain ⟨o, lam, h3⟩ := exists_injective_coloring_realizesIn_three hconn
  exact (minTiles_le_card (realizesIn_of_realizesIn_three h3 hi1 hi3)).trans
    (Orientation.card_inducedPot_le o lam)

/-- `minBondEdges i G` is at most `E(G).ncard` for every finite connected `G` and `1 ≤ i ≤ 3`. -/
theorem minBondEdges_le_ncard_edgeSet (hconn : G.Connected) [Finite V(G)] [Finite E(G)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) : minBondEdges i G ≤ E(G).ncard := by
  obtain ⟨o, lam, h3⟩ := exists_injective_coloring_realizesIn_three hconn
  exact (minBondEdges_le_card (realizesIn_of_realizesIn_three h3 hi1 hi3)).trans
    (Orientation.card_bondColors_inducedPot_le o lam)

/-- Monotonicity across scenarios: `minTiles 1 G ≤ minTiles 2 G`. -/
theorem minTiles_one_le_two (hconn : G.Connected) [Finite V(G)] [Finite E(G)] :
    minTiles 1 G ≤ minTiles 2 G := by
  obtain ⟨_, hP, hcard⟩ := exists_realizesIn_card_eq_minTiles hconn (i := 2) (by decide) (by decide)
  exact hcard ▸ minTiles_le_card hP.of_two_one

/-- Monotonicity across scenarios: `minTiles 2 G ≤ minTiles 3 G`. -/
theorem minTiles_two_le_three (hconn : G.Connected) [Finite V(G)] [Finite E(G)] :
    minTiles 2 G ≤ minTiles 3 G := by
  obtain ⟨_, hP, hcard⟩ := exists_realizesIn_card_eq_minTiles hconn (i := 3) (by decide) (by decide)
  exact hcard ▸ minTiles_le_card hP.of_three_two

/-- Monotonicity across scenarios: `minBondEdges 1 G ≤ minBondEdges 2 G`. -/
theorem minBondEdges_one_le_two (hconn : G.Connected) [Finite V(G)] [Finite E(G)] :
    minBondEdges 1 G ≤ minBondEdges 2 G := by
  obtain ⟨_, hP, hcard⟩ :=
    exists_realizesIn_bondColors_card_eq_minBondEdges hconn (i := 2) (by decide) (by decide)
  exact hcard ▸ minBondEdges_le_card hP.of_two_one

/-- Monotonicity across scenarios: `minBondEdges 2 G ≤ minBondEdges 3 G`. -/
theorem minBondEdges_two_le_three (hconn : G.Connected) [Finite V(G)] [Finite E(G)] :
    minBondEdges 2 G ≤ minBondEdges 3 G := by
  obtain ⟨_, hP, hcard⟩ :=
    exists_realizesIn_bondColors_card_eq_minBondEdges hconn (i := 3) (by decide) (by decide)
  exact hcard ▸ minBondEdges_le_card hP.of_three_two

/-- `minTiles i` is invariant under multigraph isomorphism. -/
theorem minTiles_iso_eq (Φ : G.Iso H) (i : ℕ) : minTiles i G = minTiles i H := by
  rw [minTiles_def, minTiles_def]; congr 1; ext n
  exact exists_congr fun P ↦ and_congr_left fun _ ↦ Pot.RealizesIn.iso_iff Φ

/-- `minBondEdges i` is invariant under multigraph isomorphism. -/
theorem minBondEdges_iso_eq (Φ : G.Iso H) (i : ℕ) : minBondEdges i G = minBondEdges i H := by
  rw [minBondEdges_def, minBondEdges_def]; congr 1; ext n
  exact exists_congr fun P ↦ and_congr_left fun _ ↦ Pot.RealizesIn.iso_iff Φ

/-- Biminimality of a pot `P` is invariant under multigraph isomorphism. -/
theorem Pot.IsBiminimal.iso_iff {P : Pot} (Φ : G.Iso H) (i : ℕ) :
    P.IsBiminimal i G ↔ P.IsBiminimal i H := by
  simp only [Pot.isBiminimal_def, Pot.RealizesIn.iso_iff Φ, minTiles_iso_eq Φ i,
    minBondEdges_iso_eq Φ i]

end Invariants

/-! ### Benchmark Witnesses on Small Multigraphs -/

section Witnesses

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩; exacts [Or.inl rfl, Or.inr rfl, by omega]

private theorem inducedTile_bouquet_one
    (o : (_root_.Graph.bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).Orientation) :
    Orientation.inducedTile o (fun _ ↦ 1) ⟨0, by simp⟩ = {(1 : ℤ), -1} := by
  let G := _root_.Graph.bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))
  let v₀ : V(G) := ⟨0, by simp [G]⟩; let e₀ : E(G) := ⟨0, by simp [G]⟩
  have hsubE : ∀ e : E(G), e = e₀ := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
  have htail : o.tail e₀ = v₀ := Subsingleton.elim _ _
  have hhead : o.head e₀ = v₀ := Subsingleton.elim _ _
  have hout : Orientation.outEdges o v₀ = {e₀} := by ext e; simp [hsubE e, htail]
  have hin : Orientation.inEdges o v₀ = {e₀} := by ext e; simp [hsubE e, hhead]
  rw [Orientation.inducedTile_def, hout, hin]; rfl

private theorem bouquet_one_inducedTile_witness :
    let G := _root_.Graph.bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))
    let P : Pot := {({(1 : ℤ), -1} : Tile)}
    ∀ (o : G.Orientation), Orientation.inducedTile o (fun _ ↦ 1) ⟨0, by simp [G]⟩ =
        {(1 : ℤ), -1} ∧
      undirectedTile G (fun _ ↦ 1) ⟨0, by simp [G]⟩ = {(1 : ℤ), 1} ∧
      P.bondColors = {1} ∧ P.signedColors = {(1 : ℤ), -1} ∧ P.IsBiminimal 3 G := by
  intro G P o
  have _ : Finite V(G) := Set.toFinite _; have _ : Finite E(G) := Set.toFinite _
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have htile := inducedTile_bouquet_one o
  have hund : undirectedTile G (fun _ ↦ 1) ⟨0, by simp [G]⟩ = {(1 : ℤ), 1} := by
    rw [undirectedTile_eq_absTile_inducedTile _ o _, htile]; decide
  have hpot : Orientation.inducedPot o (fun _ ↦ 1) = P := by
    ext t; simp only [Orientation.mem_inducedPot, Finset.mem_singleton, P]
    exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x ⟨0, by simp [G]⟩, htile],
      fun ht ↦ ⟨⟨0, by simp [G]⟩, ht ▸ htile⟩⟩
  have h3 : P.RealizesIn 3 G :=
    hpot ▸ Orientation.realizesIn_three_of_injective hconn o
      fun _ _ _ ↦ Subtype.ext (Subsingleton.elim _ _)
  have hminT : P.card = minTiles 3 G := by
    have := one_le_minTiles hconn (i := 3) (by decide) (by decide)
    have := minTiles_le_card h3; have : P.card = 1 := by decide
    omega
  have hminB : P.bondColors.card = minBondEdges 3 G := by
    have hbc : P.bondColors = {1} := by decide
    have := minBondEdges_le_card h3
    have : 1 ≤ minBondEdges 3 G := by
      rw [le_minBondEdges_iff hconn (by decide) (by decide)]
      intro Q hQ; obtain ⟨_, _, _, oQ, lamQ, hsub⟩ := hQ.realizes
      exact Finset.card_pos.mpr ⟨_, Pot.bondColors_mono hsub
        ((Orientation.mem_bondColors_inducedPot_iff oQ lamQ _).mpr ⟨⟨0, by simp [G]⟩, rfl⟩)⟩
    have : P.bondColors.card = 1 := by rw [hbc]; decide
    omega
  exact ⟨htile, hund, by decide, by decide, h3, hminT, hminB⟩

example :
    let G := _root_.Graph.bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))
    ({(1 : ℤ), 1} : Tile) ∈ undirectedPot G (fun _ ↦ 1) ∧
      ¬ ({({(1 : ℤ), 1} : Tile)} : Pot).Realizes G := by
  intro G
  have _ : Finite V(G) := Set.toFinite _; have _ : Finite E(G) := Set.toFinite _
  refine ⟨(mem_undirectedPot (fun _ ↦ 1) _).mpr
    ⟨⟨0, by simp [G]⟩,
      (bouquet_one_inducedTile_witness (_root_.Graph.Orientation.ofEdgeEnds G)).2.1⟩, ?_⟩
  rintro ⟨_, _, _, o, lam, hsub⟩
  have hmem : Orientation.inducedTile o lam ⟨0, by simp [G]⟩ = {(1 : ℤ), 1} := by
    simpa using hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨⟨0, by simp [G]⟩, rfl⟩)
  let e₀ : E(G) := ⟨0, by simp [G]⟩
  have hneg : -(lam e₀ : ℤ) ∈ Orientation.inducedTile o lam ⟨0, by simp [G]⟩ :=
    (Orientation.mem_inducedTile o lam _ _).mpr
      (Or.inr ⟨e₀, (Orientation.mem_inEdges o _ _).mpr (Subsingleton.elim _ _), rfl⟩)
  rw [hmem] at hneg; have hmem' : -(lam e₀ : ℤ) = 1 := by simpa using hneg
  have := pnat_coe_pos (lam e₀); omega

private theorem not_realizes_completeTwo_singleton_witness (t : Tile) :
    ¬ ({t} : Pot).Realizes (_root_.Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) := by
  let K₂ := _root_.Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  rintro ⟨_, _, _, o, lam, hsub⟩
  let e₀ : E(K₂) := ⟨s(0, 1), by simp [K₂]⟩
  have htail : Orientation.inducedTile o lam (o.tail e₀) = t := by
    simpa using hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨o.tail e₀, rfl⟩)
  have hhead : Orientation.inducedTile o lam (o.head e₀) = t := by
    simpa using hsub ((Orientation.mem_inducedPot o lam _).mpr ⟨o.head e₀, rfl⟩)
  have hcard : t.card = 1 := by
    rw [← htail, Orientation.card_inducedTile]
    have hd0 : K₂.degree (0 : Fin 2) = 1 := by rw [degree_ofSimpleGraph]; decide
    have hd1 : K₂.degree (1 : Fin 2) = 1 := by rw [degree_ofSimpleGraph]; decide
    rcases fin_two_cases (o.tail e₀).1 with h | h <;> rw [h] <;> [exact hd0; exact hd1]
  have hpos : (lam e₀ : ℤ) ∈ t :=
    htail ▸ (Orientation.mem_inducedTile o lam _ _).mpr
      (Or.inl ⟨e₀, (Orientation.mem_outEdges o _ _).mpr rfl, rfl⟩)
  have hneg : -(lam e₀ : ℤ) ∈ t :=
    hhead ▸ (Orientation.mem_inducedTile o lam _ _).mpr
      (Or.inr ⟨e₀, (Orientation.mem_inEdges o _ _).mpr rfl, rfl⟩)
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
  simp only [Multiset.mem_singleton] at hpos hneg; have := pnat_coe_pos (lam e₀); omega

example :
    let K₂ := _root_.Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let P : Pot := {({(1 : ℤ)} : Tile), {(-1 : ℤ)}}
    P.IsBiminimal 3 K₂ ∧ minTiles 3 K₂ = 2 ∧ minBondEdges 3 K₂ = 1 := by
  intro K₂ P
  have _ : Finite V(K₂) := Set.toFinite _; have _ : Finite E(K₂) := Set.toFinite _
  have hconn : K₂.Connected := by
    rw [connected_iff_forall_reachable]
    have h01 : K₂.Reachable 0 1 := IsLink.reachable (e := s(0, 1)) (by simp [K₂])
    have h0 : ∀ x : Fin 2, K₂.Reachable 0 x := fun x ↦ by
      rcases fin_two_cases x with rfl | rfl; exacts [Reachable.refl trivial, h01]
    exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0 x).symm.trans (h0 y)⟩
  let e₀ : E(K₂) := ⟨s(0, 1), by simp [K₂]⟩
  have hsubE : ∀ e : E(K₂), e = e₀ := fun ⟨e, he⟩ ↦ Subtype.ext (by
    induction e using Sym2.ind with | _ a b =>
    rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
      simp [K₂] at he ⊢ <;> simp [e₀, Sym2.eq_swap])
  let o : K₂.Orientation :=
    { tail := fun _ ↦ ⟨0, trivial⟩, head := fun _ ↦ ⟨1, trivial⟩
      isLink := fun e ↦ by rw [hsubE e]; simp [K₂, e₀] }
  have h01_ne : (⟨0, trivial⟩ : V(K₂)) ≠ ⟨1, trivial⟩ :=
    fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hpot : Orientation.inducedPot o (fun _ ↦ 1) = P := by
    have h0 : Orientation.inducedTile o (fun _ ↦ 1) ⟨0, trivial⟩ = {(1 : ℤ)} := by
      have hout : Orientation.outEdges o ⟨0, trivial⟩ = {e₀} := by ext e; simp [hsubE e, o]
      have hin : Orientation.inEdges o ⟨0, trivial⟩ = ∅ := by ext e; simp [o, h01_ne.symm]
      rw [Orientation.inducedTile_def, hout, hin]; rfl
    have h1 : Orientation.inducedTile o (fun _ ↦ 1) ⟨1, trivial⟩ = {(-1 : ℤ)} := by
      have hout : Orientation.outEdges o ⟨1, trivial⟩ = ∅ := by ext e; simp [o, h01_ne]
      have hin : Orientation.inEdges o ⟨1, trivial⟩ = {e₀} := by ext e; simp [hsubE e, o]
      rw [Orientation.inducedTile_def, hout, hin]; rfl
    ext t; simp only [Orientation.mem_inducedPot, Finset.mem_insert, Finset.mem_singleton, P]
    refine ⟨fun ⟨⟨x, _⟩, hx⟩ ↦ ?_,
      by rintro (rfl | rfl); exacts [⟨⟨0, trivial⟩, h0⟩, ⟨⟨1, trivial⟩, h1⟩]⟩
    rcases fin_two_cases x with rfl | rfl
    exacts [Or.inl (hx.symm.trans h0), Or.inr (hx.symm.trans h1)]
  have h3 : P.RealizesIn 3 K₂ :=
    hpot ▸ Orientation.realizesIn_three_of_injective hconn o
      fun a b _ ↦ (hsubE a).trans (hsubE b).symm
  have hminT : minTiles 3 K₂ = 2 := by
    have := (minTiles_le_card h3).trans (by decide : P.card ≤ 2)
    have : 2 ≤ minTiles 3 K₂ := by
      rw [le_minTiles_iff hconn (by decide) (by decide)]
      intro Q hQ; by_contra! hlt
      rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : Q.card ≤ 1) with ⟨t, ht⟩
      obtain ⟨hc, hV, hE, oQ, lamQ, hsubQ⟩ := hQ.realizes
      exact not_realizes_completeTwo_singleton_witness t ⟨hc, hV, hE, oQ, lamQ, hsubQ.trans ht⟩
    omega
  have hminB : minBondEdges 3 K₂ = 1 := by
    have hbc : P.bondColors = {1} := by decide
    have hbc_card : P.bondColors.card = 1 := by rw [hbc]; decide
    have := (minBondEdges_le_card h3).trans hbc_card.le
    have : 1 ≤ minBondEdges 3 K₂ := by
      rw [le_minBondEdges_iff hconn (by decide) (by decide)]
      intro Q hQ; obtain ⟨_, _, _, oQ, lamQ, hsubQ⟩ := hQ.realizes
      exact Finset.card_pos.mpr ⟨lamQ e₀, Pot.bondColors_mono hsubQ
        ((Orientation.mem_bondColors_inducedPot_iff oQ lamQ _).mpr ⟨e₀, rfl⟩)⟩
    omega
  refine ⟨⟨h3, ?_, ?_⟩, hminT, hminB⟩ <;> [rw [hminT]; rw [hminB]] <;> decide

example :
    let B₂ := _root_.Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    let P : Pot := {({(1 : ℤ), -1} : Tile)}
    P.RealizesIn 1 B₂ ∧ ¬ P.RealizesIn 2 B₂ := by
  intro B₂ P
  have _ : Finite V(B₂) := Set.toFinite _; have _ : Finite E(B₂) := Set.toFinite _
  have hconn : B₂.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  let v₀ : V(B₂) := ⟨0, by simp [B₂]⟩; let v₁ : V(B₂) := ⟨1, by simp [B₂]⟩
  let o : B₂.Orientation :=
    { tail := fun e ↦ if e.1 = 0 then v₀ else v₁, head := fun e ↦ if e.1 = 0 then v₁ else v₀
      isLink := fun e ↦ by rcases fin_two_cases e.1 with h | h <;> simp [B₂, v₀, v₁, h] }
  have h1 : P.RealizesIn 1 B₂ := by
    refine ⟨hconn, ‹_›, ‹_›, o, (fun _ ↦ 1), fun t ht ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := (Orientation.mem_inducedPot o (fun _ ↦ 1) t).mp ht
    rcases fin_two_cases x with rfl | rfl
    · have ho : Orientation.outEdges o ⟨0, hx⟩ = {⟨0, by simp [B₂]⟩} := by
        ext e; rcases fin_two_cases e.1 with h | h <;> simp [o, v₀, v₁, Subtype.ext_iff, h]
      have hi : Orientation.inEdges o ⟨0, hx⟩ = {⟨1, by simp [B₂]⟩} := by
        ext e; rcases fin_two_cases e.1 with h | h <;> simp [o, v₀, v₁, Subtype.ext_iff, h]
      rw [Orientation.inducedTile_def, ho, hi]; simp [P]
    · have ho : Orientation.outEdges o ⟨1, hx⟩ = {⟨1, by simp [B₂]⟩} := by
        ext e; rcases fin_two_cases e.1 with h | h <;> simp [o, v₀, v₁, Subtype.ext_iff, h]
      have hi : Orientation.inEdges o ⟨1, hx⟩ = {⟨0, by simp [B₂]⟩} := by
        ext e; rcases fin_two_cases e.1 with h | h <;> simp [o, v₀, v₁, Subtype.ext_iff, h]
      rw [Orientation.inducedTile_def, ho, hi]; simp [P]
  refine ⟨h1, fun h2 ↦ ?_⟩
  let L₁ : Graph ℕ ℕ := _root_.Graph.bouquet 0 {0}
  have hL₁_real : P.Realizes L₁ := by
    have hLV : Finite V(L₁) := by
      rw [vertexSet_bouquet]; exact (Set.finite_singleton 0).to_subtype
    have hLE : Finite E(L₁) := (Set.finite_singleton 0).to_subtype
    refine ⟨componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty 0)), hLV, hLE,
      _root_.Graph.Orientation.ofEdgeEnds L₁, (fun _ ↦ 1), fun t ht ↦ ?_⟩
    obtain ⟨x, rfl⟩ :=
      (Orientation.mem_inducedPot (_root_.Graph.Orientation.ofEdgeEnds L₁) (fun _ ↦ 1) t).mp ht
    have hx : x = ⟨0, by simp [L₁]⟩ := Subtype.ext (by simpa [L₁] using x.2)
    have hout : Orientation.outEdges (_root_.Graph.Orientation.ofEdgeEnds L₁) x =
        {⟨0, by simp [L₁]⟩} := by
      ext ⟨e, he⟩; exact ⟨fun _ ↦ by simpa [L₁] using he,
        fun _ ↦ (Orientation.mem_outEdges _ _ _).mpr (Subtype.ext
          (by simpa [hx, L₁] using ((_root_.Graph.Orientation.ofEdgeEnds L₁).tail ⟨e, he⟩).2))⟩
    have hin : Orientation.inEdges (_root_.Graph.Orientation.ofEdgeEnds L₁) x =
        {⟨0, by simp [L₁]⟩} := by
      ext ⟨e, he⟩; exact ⟨fun _ ↦ by simpa [L₁] using he,
        fun _ ↦ (Orientation.mem_inEdges _ _ _).mpr (Subtype.ext
          (by simpa [hx, L₁] using ((_root_.Graph.Orientation.ofEdgeEnds L₁).head ⟨e, he⟩).2))⟩
    rw [Orientation.inducedTile_def, hout, hin]; simp [P]
  have hcard := h2.2 L₁ hL₁_real
  have hB₂ : V(B₂).encard = 2 := by simp [B₂, Set.encard_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hL₁ : V(L₁).encard = 1 := by simp [L₁]
  rw [hB₂, hL₁] at hcard; exact absurd hcard (by simp)

end Witnesses

end PaperLib.TileAssembly
