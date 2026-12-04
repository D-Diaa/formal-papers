module

public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Hypergraph.Hypertournament.Basic

/-!
# Multipartite Hypertournaments, Transmitters, and Majority Tournaments

This module develops `k`-uniform multipartite hypertournaments
(`PaperLib.MultipartiteHypertournament`) with an arbitrary surjective part assignment
`part : V → ι` onto a nontrivial index type `ι`, extending
`PaperLib.Combinatorics.Hypergraph.Hypertournament.Basic` and bridging to
`PaperLib.Combinatorics.Digraph.MultipartiteTournament`:

1. **Carrier, structural basics, and cross-part arc sets**:
   `PaperLib.MultipartiteHypertournament` (`arcs`, `arc_valid`, `unique_arc`, `not_same_part`,
   `surjective`, `nontrivial`), vertex nonemptiness and nontriviality, non-monochromaticity of
   arcs (`PaperLib.MultipartiteHypertournament.part_ne_of_mem_arcs`,
   `PaperLib.MultipartiteHypertournament.two_le_length_of_mem_arcs`,
   `PaperLib.MultipartiteHypertournament.arcs_eq_empty_of_lt_two`),
   `PaperLib.MultipartiteHypertournament.part_ne_of_precedes` for `k = 2`, and directed
   cross-part arc sets `PaperLib.MultipartiteHypertournament.arcsBetween` (empty on same-part
   pairs, disjoint across opposite directions, and partitioning cross-part arcs containing both
   endpoints).
2. **Finiteness and counting**: `PaperLib.MultipartiteHypertournament.finite_arcs`,
   `PaperLib.MultipartiteHypertournament.finite_arcsBetween`, total arc upper bound
   `PaperLib.MultipartiteHypertournament.ncard_arcs_le`, and exact cross-part pair-sum
   `PaperLib.MultipartiteHypertournament.ncard_arcsBetween_add_symm`.
3. **Constructions and functoriality**: deleting monochromatic arcs from a hypertournament
   (`PaperLib.MultipartiteHypertournament.ofHypertournament`) together with the converse extension
   theorem `PaperLib.MultipartiteHypertournament.exists_hypertournament_eq_ofHypertournament`,
   arc reversal (`PaperLib.MultipartiteHypertournament.reverse`), vertex bijection transport
   (`PaperLib.MultipartiteHypertournament.mapEquiv`), and part-index relabeling
   (`PaperLib.MultipartiteHypertournament.compEquiv`).
4. **Binary multipartite tournament bridge (`k = 2`)**: underlying digraph
   `PaperLib.MultipartiteHypertournament.toDigraph`, proof of
   `PaperLib.MultipartiteHypertournament.isMultipartiteTournament_toDigraph`, and the canonical
   bijection `PaperLib.MultipartiteHypertournament.equivMultipartiteTournament`.
5. **Transmitters, majority multipartite tournaments, and examples**:
   `PaperLib.MultipartiteHypertournament.IsTransmitter` (including pair-count attainment,
   cross-part nonemptiness, same-part rigidity
   `PaperLib.MultipartiteHypertournament.part_eq_of_isTransmitter`, and `k = 2` source
   equivalence), `PaperLib.MultipartiteHypertournament.IsMajorityTournament` (bounds, reversal
   duality, transmitter-to-source lifting, `k = 2` uniqueness, and universal finite existence
   `PaperLib.MultipartiteHypertournament.exists_isMajorityTournament`), plus concrete examples on
   `Fin 3`, `Fin 4`, and `Fin 5`.

## Main definitions

- `PaperLib.MultipartiteHypertournament`
- `PaperLib.MultipartiteHypertournament.arcsBetween`
- `PaperLib.MultipartiteHypertournament.ofHypertournament`
- `PaperLib.MultipartiteHypertournament.reverse`
- `PaperLib.MultipartiteHypertournament.mapEquiv`
- `PaperLib.MultipartiteHypertournament.compEquiv`
- `PaperLib.MultipartiteHypertournament.toDigraph`
- `PaperLib.MultipartiteHypertournament.equivMultipartiteTournament`
- `PaperLib.MultipartiteHypertournament.IsTransmitter`
- `PaperLib.MultipartiteHypertournament.IsMajorityTournament`

## Main results

- `PaperLib.MultipartiteHypertournament.nodup_of_mem_arcs`,
  `PaperLib.MultipartiteHypertournament.length_of_mem_arcs`,
  `PaperLib.MultipartiteHypertournament.toFinset_card_of_mem_arcs`,
  `PaperLib.MultipartiteHypertournament.unique_arc_of_toFinset`,
  `PaperLib.MultipartiteHypertournament.eq_of_mem_iff`,
  `PaperLib.MultipartiteHypertournament.eq_of_toFinset_eq`,
  `PaperLib.MultipartiteHypertournament.eq_of_mem_arcs_iff`,
  `PaperLib.MultipartiteHypertournament.eq_of_arcs_subset`,
  `PaperLib.MultipartiteHypertournament.exists_ne_part`,
  `PaperLib.MultipartiteHypertournament.nonempty`,
  `PaperLib.MultipartiteHypertournament.nontrivial_vertices`,
  `PaperLib.MultipartiteHypertournament.part_ne_of_mem_arcs`,
  `PaperLib.MultipartiteHypertournament.two_le_length_of_mem_arcs`,
  `PaperLib.MultipartiteHypertournament.arcs_eq_empty_of_lt_two`,
  `PaperLib.MultipartiteHypertournament.part_ne_of_precedes`
- `PaperLib.MultipartiteHypertournament.arcsBetween_subset`,
  `PaperLib.MultipartiteHypertournament.arcsBetween_self`,
  `PaperLib.MultipartiteHypertournament.arcsBetween_eq_empty_of_part_eq`,
  `PaperLib.MultipartiteHypertournament.ne_part_of_mem_arcsBetween`,
  `PaperLib.MultipartiteHypertournament.ne_of_mem_arcsBetween`,
  `PaperLib.MultipartiteHypertournament.disjoint_arcsBetween`,
  `PaperLib.MultipartiteHypertournament.arcsBetween_eq_empty_of_lt_two`,
  `PaperLib.MultipartiteHypertournament.union_arcsBetween_eq`
- `PaperLib.MultipartiteHypertournament.finite_arcs`,
  `PaperLib.MultipartiteHypertournament.finite_arcsBetween`,
  `PaperLib.MultipartiteHypertournament.ncard_arcs_le`,
  `PaperLib.MultipartiteHypertournament.ncard_arcsBetween_add_symm`
- `PaperLib.MultipartiteHypertournament.exists_hypertournament_eq_ofHypertournament`
- `PaperLib.MultipartiteHypertournament.toDigraph_adj_iff_arcsBetween_nonempty`,
  `PaperLib.MultipartiteHypertournament.isMultipartiteTournament_toDigraph`,
  `PaperLib.MultipartiteHypertournament.toDigraph_reverse`
- `PaperLib.MultipartiteHypertournament.isTransmitter_iff_forall_arcsBetween_eq_empty`,
  `PaperLib.MultipartiteHypertournament.IsTransmitter.ncard_arcsBetween_eq`,
  `PaperLib.MultipartiteHypertournament.IsTransmitter.arcsBetween_nonempty`,
  `PaperLib.MultipartiteHypertournament.part_eq_of_isTransmitter`,
  `PaperLib.MultipartiteHypertournament.toDigraph_isSource_iff_isTransmitter`
- `PaperLib.MultipartiteHypertournament.IsMajorityTournament.choose_le_two_mul_ncard_of_adj`,
  `PaperLib.MultipartiteHypertournament.IsMajorityTournament.ncard_symm_le_of_adj`,
  `PaperLib.MultipartiteHypertournament.IsMajorityTournament.reverse`,
  `PaperLib.MultipartiteHypertournament.IsMajorityTournament.isSource_of_isTransmitter`,
  `PaperLib.MultipartiteHypertournament.isMajorityTournament_two_iff`,
  `PaperLib.MultipartiteHypertournament.exists_isMajorityTournament`

## References

* S. Pirzada, T. A. Chishti, and T. A. Naikoo, *Score lists in [h-k]-bipartite
  hypertournaments*, Discrete Math. Appl. **19** (2009), no. 3,
  DOI: `10.1515/dma.2009.020`.
* S. Pirzada, T. A. Naikoo, and G. Zhou, *Score Lists in Tripartite Hypertournaments*,
  Graphs Combin. **23** (2007), no. 4, 445–454, DOI: `10.1007/s00373-007-0735-y`.
* G. Gutin and A. Yeo, *Hamiltonian paths and cycles in hypertournaments*, J. Graph Theory
  **25** (1997), no. 4, 277–286,
  DOI: `10.1002/(sici)1097-0118(199708)25:4<277::aid-jgt5>3.0.co;2-h`.
* C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, 1989,
  ISBN `9780444874894`.
-/

public section

open Finset Function
open scoped List

namespace PaperLib

/-- A `k`-uniform multipartite hypertournament on a vertex type `V` with part assignment
`part : V → ι`: a set of duplicate-free `k`-arcs, none lying entirely within a single part, such
that every non-monochromatic `k`-element finite subset of `V` is spanned by a unique arc, where
`part` is surjective onto a nontrivial part-index type `ι`. -/
@[ext]
structure MultipartiteHypertournament (k : ℕ) {V ι : Type*} (part : V → ι) where
  /-- The set of directed `k`-arcs, each given as a duplicate-free list of length `k`. -/
  arcs : Set (List V)
  /-- Every arc in `arcs` is duplicate-free and has length `k`. -/
  arc_valid : ∀ a ∈ arcs, a.Nodup ∧ a.length = k
  /-- Every non-monochromatic `k`-element finite subset of `V` is spanned by a unique arc. -/
  unique_arc : ∀ S : Finset V, S.card = k → (¬ ∃ i : ι, ∀ x ∈ S, part x = i) →
    ∃! a ∈ arcs, ∀ x : V, x ∈ a ↔ x ∈ S
  /-- No arc has all of its vertices in a single part. -/
  not_same_part : ∀ a ∈ arcs, ¬ ∃ i : ι, ∀ x ∈ a, part x = i
  /-- Every part index in `ι` is realized by at least one vertex. -/
  surjective : Function.Surjective part
  /-- There are at least two distinct parts. -/
  nontrivial : Nontrivial ι

namespace MultipartiteHypertournament

/-! ### 1. Structural Basics -/

section StructuralBasics

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- Every arc of a multipartite hypertournament `H` is duplicate-free. -/
theorem nodup_of_mem_arcs {H : MultipartiteHypertournament k part} {a : List V}
    (ha : a ∈ H.arcs) : a.Nodup :=
  (H.arc_valid a ha).1

/-- Every arc of a `k`-uniform multipartite hypertournament `H` has length `k`. -/
theorem length_of_mem_arcs {H : MultipartiteHypertournament k part} {a : List V}
    (ha : a ∈ H.arcs) : a.length = k :=
  (H.arc_valid a ha).2

/-- On a vertex type with decidable equality, the finset of elements of an arc of `H` has
cardinality `k`. -/
theorem toFinset_card_of_mem_arcs [DecidableEq V] {H : MultipartiteHypertournament k part}
    {a : List V} (ha : a ∈ H.arcs) : a.toFinset.card = k :=
  (List.toFinset_card_of_nodup (H.nodup_of_mem_arcs ha)).trans (H.length_of_mem_arcs ha)

/-- For every non-monochromatic `k`-element finset `S` of `V`, `H` contains a unique arc with
`a.toFinset = S`. -/
theorem unique_arc_of_toFinset [DecidableEq V] (H : MultipartiteHypertournament k part)
    {S : Finset V} (hS : S.card = k) (hpart : ¬ ∃ i : ι, ∀ x ∈ S, part x = i) :
    ∃! a ∈ H.arcs, a.toFinset = S := by
  simpa only [Finset.ext_iff, List.mem_toFinset] using H.unique_arc S hS hpart

/-- Two arcs of a multipartite hypertournament `H` having the same vertex membership are equal. -/
theorem eq_of_mem_iff {H : MultipartiteHypertournament k part} {a b : List V} (ha : a ∈ H.arcs)
    (hb : b ∈ H.arcs) (h : ∀ x : V, x ∈ a ↔ x ∈ b) : a = b := by
  classical
  have hS : a.toFinset.card = k := H.toFinset_card_of_mem_arcs ha
  have hpart : ¬ ∃ i : ι, ∀ x ∈ a.toFinset, part x = i := by
    rintro ⟨i, hi⟩
    exact H.not_same_part a ha ⟨i, fun x hx ↦ hi x (List.mem_toFinset.mpr hx)⟩
  obtain ⟨c, -, huniq⟩ := H.unique_arc a.toFinset hS hpart
  have hac : a = c := huniq a ⟨ha, fun x ↦ List.mem_toFinset.symm⟩
  have hbc : b = c := huniq b ⟨hb, fun x ↦ (h x).symm.trans List.mem_toFinset.symm⟩
  exact hac.trans hbc.symm

/-- Two arcs of a multipartite hypertournament `H` having the same underlying finset of vertices
are equal. -/
theorem eq_of_toFinset_eq [DecidableEq V] {H : MultipartiteHypertournament k part} {a b : List V}
    (ha : a ∈ H.arcs) (hb : b ∈ H.arcs) (h : a.toFinset = b.toFinset) : a = b :=
  H.eq_of_mem_iff ha hb fun x ↦ by simpa [Finset.ext_iff] using Finset.ext_iff.mp h x

/-- Two multipartite `k`-hypertournaments with the same part map are equal if and only if they
share the same arc membership. -/
theorem eq_of_mem_arcs_iff {H₁ H₂ : MultipartiteHypertournament k part}
    (h : ∀ a : List V, a ∈ H₁.arcs ↔ a ∈ H₂.arcs) : H₁ = H₂ := by
  ext a
  exact h a

/-- If every arc of `H₁` is an arc of `H₂`, then `H₁ = H₂`. -/
theorem eq_of_arcs_subset {H₁ H₂ : MultipartiteHypertournament k part}
    (h : H₁.arcs ⊆ H₂.arcs) : H₁ = H₂ := by
  classical
  refine eq_of_mem_arcs_iff fun b ↦ ⟨fun hb ↦ h hb, fun hb ↦ ?_⟩
  have hcard : b.toFinset.card = k := H₂.toFinset_card_of_mem_arcs hb
  have hpart : ¬ ∃ i : ι, ∀ x ∈ b.toFinset, part x = i := by
    rintro ⟨i, hi⟩
    exact H₂.not_same_part b hb ⟨i, fun x hx ↦ hi x (List.mem_toFinset.mpr hx)⟩
  obtain ⟨a, ⟨ha, hmem⟩, -⟩ := H₁.unique_arc b.toFinset hcard hpart
  have hab : a = b := H₂.eq_of_mem_iff (h ha) hb fun x ↦ (hmem x).trans List.mem_toFinset
  exact hab ▸ ha

/-- Every vertex in a multipartite hypertournament has a partner in a different part. -/
theorem exists_ne_part (H : MultipartiteHypertournament k part) (v : V) :
    ∃ w : V, part w ≠ part v := by
  obtain ⟨j, hj⟩ := @exists_ne ι H.nontrivial (part v)
  obtain ⟨w, hw⟩ := H.surjective j
  exact ⟨w, hw ▸ hj⟩

/-- Every multipartite hypertournament has a nonempty vertex type. -/
theorem nonempty (H : MultipartiteHypertournament k part) : Nonempty V := by
  obtain ⟨i⟩ := H.nontrivial.to_nonempty
  obtain ⟨v, _⟩ := H.surjective i
  exact ⟨v⟩

/-- Every multipartite hypertournament has at least two distinct vertices. -/
theorem nontrivial_vertices (H : MultipartiteHypertournament k part) : Nontrivial V := by
  obtain ⟨v⟩ := H.nonempty
  obtain ⟨w, hw⟩ := H.exists_ne_part v
  exact ⟨⟨w, v, fun heq ↦ hw (congrArg part heq)⟩⟩

/-- Every arc of a multipartite hypertournament contains two vertices in distinct parts. -/
theorem part_ne_of_mem_arcs {H : MultipartiteHypertournament k part} {a : List V}
    (ha : a ∈ H.arcs) : ∃ u ∈ a, ∃ v ∈ a, part u ≠ part v := by
  rcases a with _ | ⟨u, xs⟩
  · obtain ⟨i⟩ := H.nontrivial.to_nonempty
    exact (H.not_same_part [] ha ⟨i, fun _ h ↦ by simp at h⟩).elim
  · by_contra hsame
    push Not at hsame
    exact H.not_same_part (u :: xs) ha ⟨part u, fun x hx ↦ hsame x hx u List.mem_cons_self⟩

/-- Every arc of a multipartite hypertournament has length at least `2`. -/
theorem two_le_length_of_mem_arcs {H : MultipartiteHypertournament k part} {a : List V}
    (ha : a ∈ H.arcs) : 2 ≤ a.length := by
  classical
  obtain ⟨u, hu, v, hv, hpart⟩ := H.part_ne_of_mem_arcs ha
  have huv : u ≠ v := fun heq ↦ hpart (congrArg part heq)
  have hsub : ({u, v} : Finset V) ⊆ a.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact List.mem_toFinset.mpr hu
    · rw [Finset.mem_singleton.mp hxv]
      exact List.mem_toFinset.mpr hv
  have hcard : 2 ≤ a.toFinset.card := by
    simpa [Finset.card_pair huv] using Finset.card_le_card hsub
  exact hcard.trans (List.toFinset_card_le a)

/-- When `k < 2`, a multipartite `k`-hypertournament has empty arc set. -/
theorem arcs_eq_empty_of_lt_two (H : MultipartiteHypertournament k part) (hk : k < 2) :
    H.arcs = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  have hle : 2 ≤ a.length := H.two_le_length_of_mem_arcs ha
  rw [H.length_of_mem_arcs ha] at hle
  omega

/-- In a binary (`k = 2`) multipartite hypertournament, any two vertices ordered by `Precedes` in
an arc lie in distinct parts. -/
theorem part_ne_of_precedes {H : MultipartiteHypertournament 2 part} {a : List V} {u v : V}
    (ha : a ∈ H.arcs) (hpre : Hypertournament.Precedes a u v) : part u ≠ part v := by
  have hlen : a.length = 2 := H.length_of_mem_arcs ha
  have hsub : [u, v] <+ a := (Hypertournament.precedes_iff a u v).mp hpre
  have heq : [u, v] = a := List.Sublist.eq_of_length hsub (by simp [hlen])
  intro hpart
  refine H.not_same_part a ha ⟨part u, fun x hx ↦ ?_⟩
  rw [← heq] at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · rfl
  · rw [List.mem_singleton.mp hx']
    exact hpart.symm

end StructuralBasics

/-! ### 2. Directed Cross-Part Arc Sets (`arcsBetween`) -/

section ArcsBetween

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- The set of arcs of `H` in which `u` precedes `v`, restricted to vertices in distinct parts
(`part u ≠ part v`). -/
@[expose] def arcsBetween (H : MultipartiteHypertournament k part) (u v : V) : Set (List V) :=
  {a ∈ H.arcs | part u ≠ part v ∧ Hypertournament.Precedes a u v}

/-- Definitional unfolding of `MultipartiteHypertournament.arcsBetween`. -/
lemma arcsBetween_def (H : MultipartiteHypertournament k part) (u v : V) :
    H.arcsBetween u v = {a ∈ H.arcs | part u ≠ part v ∧ Hypertournament.Precedes a u v} := rfl

/-- Membership characterization of `MultipartiteHypertournament.arcsBetween`. -/
@[simp, grind =] theorem mem_arcsBetween {H : MultipartiteHypertournament k part} {u v : V}
    {a : List V} :
    a ∈ H.arcsBetween u v ↔
      a ∈ H.arcs ∧ part u ≠ part v ∧ Hypertournament.Precedes a u v := .rfl

/-- Every arc in `H.arcsBetween u v` is an arc of `H`. -/
theorem arcsBetween_subset (H : MultipartiteHypertournament k part) (u v : V) :
    H.arcsBetween u v ⊆ H.arcs :=
  fun _ h ↦ h.1

/-- No arc places a vertex `u` before itself in `H.arcsBetween`. -/
@[simp] theorem arcsBetween_self (H : MultipartiteHypertournament k part) (u : V) :
    H.arcsBetween u u = ∅ := by
  ext a
  simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hne
  exact (hne rfl).elim

/-- Same-part vertex pairs have empty `H.arcsBetween u v`. -/
theorem arcsBetween_eq_empty_of_part_eq (H : MultipartiteHypertournament k part) {u v : V}
    (heq : part u = part v) : H.arcsBetween u v = ∅ := by
  ext a
  simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hne
  exact (hne heq).elim

/-- Any pair admitting an arc in `H.arcsBetween u v` lies in distinct parts. -/
theorem ne_part_of_mem_arcsBetween {H : MultipartiteHypertournament k part} {u v : V} {a : List V}
    (ha : a ∈ H.arcsBetween u v) : part u ≠ part v :=
  ha.2.1

/-- Any pair admitting an arc in `H.arcsBetween u v` consists of distinct vertices. -/
theorem ne_of_mem_arcsBetween {H : MultipartiteHypertournament k part} {u v : V} {a : List V}
    (ha : a ∈ H.arcsBetween u v) : u ≠ v :=
  fun heq ↦ ha.2.1 (congrArg part heq)

/-- The sets `H.arcsBetween u v` and `H.arcsBetween v u` are disjoint. -/
theorem disjoint_arcsBetween (H : MultipartiteHypertournament k part) (u v : V) :
    Disjoint (H.arcsBetween u v) (H.arcsBetween v u) :=
  Set.disjoint_left.mpr fun _ huv hvu ↦
    huv.2.2.asymm (H.nodup_of_mem_arcs huv.1) hvu.2.2

/-- When `k < 2`, `H.arcsBetween u v` is empty. -/
@[simp] theorem arcsBetween_eq_empty_of_lt_two {H : MultipartiteHypertournament k part}
    (hk : k < 2) (u v : V) : H.arcsBetween u v = ∅ :=
  Set.eq_empty_of_subset_empty
    ((H.arcsBetween_subset u v).trans (H.arcs_eq_empty_of_lt_two hk).subset)

/-- For vertices in distinct parts (`part u ≠ part v`), `H.arcsBetween u v ∪ H.arcsBetween v u`
consists precisely of all arcs of `H` containing both `u` and `v`. -/
theorem union_arcsBetween_eq {H : MultipartiteHypertournament k part} {u v : V}
    (hne : part u ≠ part v) :
    H.arcsBetween u v ∪ H.arcsBetween v u = {a ∈ H.arcs | u ∈ a ∧ v ∈ a} := by
  ext a
  simp only [Set.mem_union, mem_arcsBetween, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨ha, hu, hv⟩ ↦ ?_⟩
  · rintro (⟨ha, _, hpre⟩ | ⟨ha, _, hpre⟩)
    · exact ⟨ha, hpre.mem_left, hpre.mem_right⟩
    · exact ⟨ha, hpre.mem_right, hpre.mem_left⟩
  · have huv : u ≠ v := fun heq ↦ hne (congrArg part heq)
    exact (Hypertournament.precedes_or_precedes_of_nodup
      (H.nodup_of_mem_arcs ha) hu hv huv).imp
        (fun h ↦ ⟨ha, hne, h⟩) (fun h ↦ ⟨ha, hne.symm, h⟩)

end ArcsBetween

/-! ### 3. Finiteness and Arc Counting -/

section Counting

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- The arc set of any multipartite hypertournament on a finite vertex type is finite. -/
theorem finite_arcs [Finite V] (H : MultipartiteHypertournament k part) : H.arcs.Finite := by
  cases nonempty_fintype V
  classical
  refine Set.Finite.of_finite_image (f := List.toFinset)
    (Set.finite_univ.subset (Set.subset_univ _)) fun a ha b hb h ↦ H.eq_of_toFinset_eq ha hb h

/-- Every directed cross-part arc set `H.arcsBetween u v` on a finite vertex type is finite. -/
theorem finite_arcsBetween [Finite V] (H : MultipartiteHypertournament k part) (u v : V) :
    (H.arcsBetween u v).Finite :=
  H.finite_arcs.subset (H.arcsBetween_subset u v)

/-- A multipartite `k`-hypertournament on a finite vertex type `V` has at most
`(Fintype.card V).choose k` arcs. -/
theorem ncard_arcs_le [Fintype V] (H : MultipartiteHypertournament k part) :
    H.arcs.ncard ≤ (Fintype.card V).choose k := by
  classical
  have hle : H.arcs.ncard ≤
      ((Finset.univ.powersetCard k : Finset (Finset V)) : Set (Finset V)).ncard := by
    refine Set.ncard_le_ncard_of_injOn List.toFinset ?_ ?_ (Set.toFinite _)
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, H.toFinset_card_of_mem_arcs ha⟩
    · intro a ha b hb h
      exact H.eq_of_toFinset_eq ha hb h
  simpa [Finset.card_powersetCard, Finset.card_univ] using hle

/-- For `2 ≤ k` and vertices in distinct parts (`part u ≠ part v`) on a finite type `V`, the
number of arcs placing `u` before `v` plus the number placing `v` before `u` equals
`(Fintype.card V - 2).choose (k - 2)`. -/
theorem ncard_arcsBetween_add_symm [Fintype V] (H : MultipartiteHypertournament k part)
    (hk : 2 ≤ k) {u v : V} (hne : part u ≠ part v) :
    (H.arcsBetween u v).ncard + (H.arcsBetween v u).ncard =
      (Fintype.card V - 2).choose (k - 2) := by
  classical
  have huv : u ≠ v := fun heq ↦ hne (congrArg part heq)
  rw [← Set.ncard_union_eq (H.disjoint_arcsBetween u v) (H.finite_arcsBetween u v)
    (H.finite_arcsBetween v u), H.union_arcsBetween_eq hne]
  have hcongr : {a ∈ H.arcs | u ∈ a ∧ v ∈ a}.ncard =
      (((Finset.univ \ {u, v}).powersetCard (k - 2) : Finset (Finset V)) :
        Set (Finset V)).ncard := by
    refine Set.ncard_congr (fun a _ ↦ a.toFinset \ {u, v}) ?_ ?_ ?_
    · rintro a ⟨ha, hu, hv⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, ?_⟩
      have hsub : {u, v} ⊆ a.toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxv
        · exact List.mem_toFinset.mpr hu
        · rw [Finset.mem_singleton.mp hxv]
          exact List.mem_toFinset.mpr hv
      rw [Finset.card_sdiff_of_subset hsub, H.toFinset_card_of_mem_arcs ha, Finset.card_pair huv]
    · rintro a b ⟨ha, hua, hva⟩ ⟨hb, hub, hvb⟩ h
      have hsuba : {u, v} ⊆ a.toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxv
        · exact List.mem_toFinset.mpr hua
        · rw [Finset.mem_singleton.mp hxv]
          exact List.mem_toFinset.mpr hva
      have hsubb : {u, v} ⊆ b.toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxv
        · exact List.mem_toFinset.mpr hub
        · rw [Finset.mem_singleton.mp hxv]
          exact List.mem_toFinset.mpr hvb
      have heq : a.toFinset = b.toFinset := by
        calc
          a.toFinset = a.toFinset \ {u, v} ∪ {u, v} := (Finset.sdiff_union_of_subset hsuba).symm
          _ = b.toFinset \ {u, v} ∪ {u, v} := by rw [h]
          _ = b.toFinset := Finset.sdiff_union_of_subset hsubb
      exact H.eq_of_toFinset_eq ha hb heq
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hR
      have huR : u ∉ R := fun hu ↦ (Finset.mem_sdiff.mp (hR.1 hu)).2 (by simp)
      have hvR : v ∉ R := fun hv ↦ (Finset.mem_sdiff.mp (hR.1 hv)).2 (by simp)
      let S : Finset V := insert u (insert v R)
      have hScard : S.card = k := by
        have h1 : (insert v R).card = R.card + 1 := Finset.card_insert_of_notMem hvR
        have hu_ins : u ∉ insert v R := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hu'
          · exact huv rfl
          · exact huR hu'
        have h2 : S.card = (insert v R).card + 1 := Finset.card_insert_of_notMem hu_ins
        omega
      have hSpart : ¬ ∃ i : ι, ∀ x ∈ S, part x = i := by
        rintro ⟨i, hi⟩
        have hpu : part u = i := hi u (Finset.mem_insert_self u _)
        have hpv : part v = i := hi v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        exact hne (hpu.trans hpv.symm)
      obtain ⟨a, ⟨ha, haS⟩, -⟩ := H.unique_arc_of_toFinset hScard hSpart
      have hu_a : u ∈ a := List.mem_toFinset.mp (haS ▸ Finset.mem_insert_self u _)
      have hv_a : v ∈ a := List.mem_toFinset.mp
        (haS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
      refine ⟨a, ⟨ha, hu_a, hv_a⟩, ?_⟩
      rw [haS]
      ext x
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl | hx), hnot⟩
        · exact (hnot (.inl rfl)).elim
        · exact (hnot (.inr rfl)).elim
        · exact hx
      · intro hx
        refine ⟨.inr (.inr hx), ?_⟩
        rintro (rfl | rfl)
        exacts [huR hx, hvR hx]
  have hsub_univ : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [hcongr, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Finset.card_pair huv]

end Counting

/-! ### 4. Constructions, Deletion of Monochromatic Arcs, Reversal, and Equivalences -/

section Constructions

variable {k : ℕ} {V W U ι : Type*} {part : V → ι}

/-- The multipartite `k`-hypertournament obtained from a `k`-hypertournament `T` on `V` by
deleting all monochromatic arcs (all arcs whose vertices lie in a single part under `part`). -/
@[expose] def ofHypertournament (T : Hypertournament k V) (part : V → ι)
    (hsurj : Function.Surjective part) (hnt : Nontrivial ι) :
    MultipartiteHypertournament k part where
  arcs := {a ∈ T.arcs | ¬ ∃ i : ι, ∀ x ∈ a, part x = i}
  arc_valid _ ha := T.arc_valid _ ha.1
  unique_arc S hS hpart := by
    obtain ⟨a, ⟨ha, hmem⟩, huniq⟩ := T.unique_arc S hS
    have ha_part : ¬ ∃ i : ι, ∀ x ∈ a, part x = i := by
      rintro ⟨i, hi⟩
      exact hpart ⟨i, fun x hx ↦ hi x ((hmem x).mpr hx)⟩
    refine ⟨a, ⟨⟨ha, ha_part⟩, hmem⟩, fun b ⟨hb, hmem_b⟩ ↦ huniq b ⟨hb.1, hmem_b⟩⟩
  not_same_part _ ha := ha.2
  surjective := hsurj
  nontrivial := hnt

/-- Definitional unfolding of `MultipartiteHypertournament.ofHypertournament`. -/
lemma ofHypertournament_def (T : Hypertournament k V) (part : V → ι)
    (hsurj : Function.Surjective part) (hnt : Nontrivial ι) :
    (ofHypertournament T part hsurj hnt).arcs =
      {a ∈ T.arcs | ¬ ∃ i : ι, ∀ x ∈ a, part x = i} := rfl

/-- Membership characterization for arcs of `ofHypertournament T part hsurj hnt`. -/
@[simp] theorem mem_arcs_ofHypertournament (T : Hypertournament k V) (part : V → ι)
    (hsurj : Function.Surjective part) (hnt : Nontrivial ι) {a : List V} :
    a ∈ (ofHypertournament T part hsurj hnt).arcs ↔
      a ∈ T.arcs ∧ ¬ ∃ i : ι, ∀ x ∈ a, part x = i := .rfl

/-- Directed arc sets between distinct parts in `ofHypertournament T part hsurj hnt` agree with
`T.arcsBetween u v`. -/
@[simp] theorem arcsBetween_ofHypertournament (T : Hypertournament k V) (part : V → ι)
    (hsurj : Function.Surjective part) (hnt : Nontrivial ι) {u v : V} (hne : part u ≠ part v) :
    (ofHypertournament T part hsurj hnt).arcsBetween u v = T.arcsBetween u v := by
  ext a
  simp only [mem_arcsBetween, mem_arcs_ofHypertournament, Hypertournament.mem_arcsBetween]
  refine ⟨fun ⟨⟨ha, _⟩, _, hpre⟩ ↦ ⟨ha, hpre⟩, fun ⟨ha, hpre⟩ ↦ ⟨⟨ha, ?_⟩, hne, hpre⟩⟩
  rintro ⟨i, hi⟩
  exact hne ((hi u hpre.mem_left).trans (hi v hpre.mem_right).symm)

/-- Every multipartite `k`-hypertournament arises from at least one `k`-hypertournament on `V` by
deleting monochromatic arcs. -/
theorem exists_hypertournament_eq_ofHypertournament (H : MultipartiteHypertournament k part) :
    ∃ T : Hypertournament k V, H = ofHypertournament T part H.surjective H.nontrivial := by
  classical
  let l : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let T₀ : Hypertournament k V := Hypertournament.ofLinearOrder l k
  let T : Hypertournament k V :=
    { arcs := H.arcs ∪ {a ∈ T₀.arcs | ∃ i : ι, ∀ x ∈ a, part x = i}
      arc_valid := by
        rintro a (ha | ⟨ha, _⟩)
        exacts [H.arc_valid a ha, T₀.arc_valid a ha]
      unique_arc S hS := by
        by_cases hmono : ∃ i : ι, ∀ x ∈ S, part x = i
        · obtain ⟨a, ⟨ha, hmem⟩, huniq⟩ := T₀.unique_arc S hS
          have ha_mono : ∃ i : ι, ∀ x ∈ a, part x = i := by
            obtain ⟨i, hi⟩ := hmono
            exact ⟨i, fun x hx ↦ hi x ((hmem x).mp hx)⟩
          refine ⟨a, ⟨.inr ⟨ha, ha_mono⟩, hmem⟩, ?_⟩
          rintro b ⟨hb | ⟨hb, _⟩, hmem_b⟩
          · obtain ⟨i, hi⟩ := hmono
            exact (H.not_same_part b hb ⟨i, fun x hx ↦ hi x ((hmem_b x).mp hx)⟩).elim
          · exact huniq b ⟨hb, hmem_b⟩
        · obtain ⟨a, ⟨ha, hmem⟩, huniq⟩ := H.unique_arc S hS hmono
          refine ⟨a, ⟨.inl ha, hmem⟩, ?_⟩
          rintro b ⟨hb | ⟨_, i, hi⟩, hmem_b⟩
          · exact huniq b ⟨hb, hmem_b⟩
          · exact (hmono ⟨i, fun x hx ↦ hi x ((hmem_b x).mpr hx)⟩).elim }
  refine ⟨T, ?_⟩
  ext a
  simp only [mem_arcs_ofHypertournament, T]
  refine ⟨fun ha ↦ ⟨.inl ha, H.not_same_part a ha⟩, ?_⟩
  rintro ⟨ha | ⟨_, hmono⟩, hnot⟩
  · exact ha
  · exact (hnot hmono).elim

/-- The arc-reversed multipartite hypertournament `H.reverse`, replacing every arc `a` by
`a.reverse`. -/
@[expose] def reverse (H : MultipartiteHypertournament k part) :
    MultipartiteHypertournament k part where
  arcs := List.reverse '' H.arcs
  arc_valid := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨List.nodup_reverse.mpr (H.nodup_of_mem_arcs ha),
      List.length_reverse.trans (H.length_of_mem_arcs ha)⟩
  unique_arc S hS hpart := by
    obtain ⟨a, ⟨ha, hmem⟩, huniq⟩ := H.unique_arc S hS hpart
    refine ⟨a.reverse, ⟨⟨a, ha, rfl⟩, fun x ↦ ?_⟩, ?_⟩
    · rw [List.mem_reverse]
      exact hmem x
    · rintro _ ⟨⟨b, hb, rfl⟩, hmem_b⟩
      have hb_eq : b = a := huniq b ⟨hb, fun x ↦ by simpa [List.mem_reverse] using hmem_b x⟩
      rw [hb_eq]
  not_same_part := by
    rintro _ ⟨a, ha, rfl⟩ ⟨i, hi⟩
    exact H.not_same_part a ha ⟨i, fun x hx ↦ hi x (List.mem_reverse.mpr hx)⟩
  surjective := H.surjective
  nontrivial := H.nontrivial

/-- Definitional unfolding of `MultipartiteHypertournament.reverse`. -/
lemma reverse_def (H : MultipartiteHypertournament k part) :
    H.reverse.arcs = List.reverse '' H.arcs := rfl

/-- An arc `a` belongs to `H.reverse.arcs` if and only if `a.reverse ∈ H.arcs`. -/
@[simp] theorem mem_arcs_reverse {H : MultipartiteHypertournament k part} {a : List V} :
    a ∈ H.reverse.arcs ↔ a.reverse ∈ H.arcs := by
  refine ⟨?_, fun h ↦ ⟨a.reverse, h, List.reverse_reverse a⟩⟩
  rintro ⟨b, hb, rfl⟩
  simpa using hb

/-- Reversing a multipartite hypertournament twice recovers the original one. -/
@[simp] theorem reverse_reverse (H : MultipartiteHypertournament k part) :
    H.reverse.reverse = H := by
  ext a
  simp

/-- Arc sets between `u` and `v` in `H.reverse` are the reversals of arcs between `v` and `u` in
`H`. -/
@[simp] theorem arcsBetween_reverse (H : MultipartiteHypertournament k part) (u v : V) :
    H.reverse.arcsBetween u v = List.reverse '' H.arcsBetween v u := by
  ext a
  simp only [mem_arcsBetween, mem_arcs_reverse, Set.mem_image]
  refine ⟨fun ⟨ha, hne, hpre⟩ ↦ ⟨a.reverse,
      ⟨ha, hne.symm, (Hypertournament.precedes_reverse_iff a v u).mpr hpre⟩,
      List.reverse_reverse a⟩, ?_⟩
  rintro ⟨b, ⟨hb, hne, hpre⟩, rfl⟩
  exact ⟨by simpa using hb, hne.symm, (Hypertournament.precedes_reverse_iff b u v).mpr hpre⟩

/-- Transport a multipartite `k`-hypertournament along a vertex bijection `e : V ≃ W`. -/
@[expose] def mapEquiv (e : V ≃ W) (H : MultipartiteHypertournament k part) :
    MultipartiteHypertournament k (part ∘ e.symm) where
  arcs := List.map e '' H.arcs
  arc_valid := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(H.nodup_of_mem_arcs ha).map e.injective,
      (List.length_map _).trans (H.length_of_mem_arcs ha)⟩
  unique_arc S hS hpart := by
    let S' : Finset V := S.map e.symm.toEmbedding
    have hS' : S'.card = k := (Finset.card_map _).trans hS
    have hpart' : ¬ ∃ i : ι, ∀ x ∈ S', part x = i := by
      rintro ⟨i, hi⟩
      refine hpart ⟨i, fun y hy ↦ ?_⟩
      exact hi (e.symm y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    obtain ⟨a, ⟨ha, hmem_a⟩, huniq⟩ := H.unique_arc S' hS' hpart'
    refine ⟨a.map e, ⟨⟨a, ha, rfl⟩, fun y ↦ ?_⟩, ?_⟩
    · simp only [List.mem_map]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_,
        fun hy ↦ ⟨e.symm y, (hmem_a _).mpr ?_, e.apply_symm_apply y⟩⟩
      · obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp ((hmem_a x).mp hx)
        have hzx' : e.symm z = x := hzx
        rw [← hxy, ← hzx', e.apply_symm_apply]
        exact hz
      · exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
    · rintro _ ⟨⟨b, hb, rfl⟩, hmem_b⟩
      have hb_eq : b = a := by
        refine huniq b ⟨hb, fun x ↦ ?_⟩
        simp only [S', Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hx
          exact ⟨e x, (hmem_b (e x)).mp (List.mem_map_of_mem hx), e.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩
          have he : e (e.symm y) ∈ b.map e :=
            (hmem_b (e (e.symm y))).mpr (by simpa using hy)
          exact (List.mem_map_of_injective e.injective).mp he
      rw [hb_eq]
  not_same_part := by
    rintro _ ⟨a, ha, rfl⟩ ⟨i, hi⟩
    refine H.not_same_part a ha ⟨i, fun x hx ↦ ?_⟩
    simpa using hi (e x) (List.mem_map_of_mem hx)
  surjective := H.surjective.comp e.symm.surjective
  nontrivial := H.nontrivial

/-- Definitional unfolding of `MultipartiteHypertournament.mapEquiv`. -/
lemma mapEquiv_def (e : V ≃ W) (H : MultipartiteHypertournament k part) :
    (H.mapEquiv e).arcs = List.map e '' H.arcs := rfl

/-- Membership characterization for arcs of `H.mapEquiv e`. -/
@[simp] theorem mem_arcs_mapEquiv (e : V ≃ W) (H : MultipartiteHypertournament k part)
    (b : List W) : b ∈ (H.mapEquiv e).arcs ↔ b.map e.symm ∈ H.arcs := by
  refine ⟨?_, fun h ↦ ⟨b.map e.symm, h, by simp⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

/-- Arcs between `x` and `y` in `H.mapEquiv e` are the `e`-images of arcs between `e.symm x` and
`e.symm y` in `H`. -/
theorem arcsBetween_mapEquiv (e : V ≃ W) (H : MultipartiteHypertournament k part) (x y : W) :
    (H.mapEquiv e).arcsBetween x y = List.map e '' H.arcsBetween (e.symm x) (e.symm y) := by
  ext b
  simp only [mem_arcsBetween, mem_arcs_mapEquiv, Set.mem_image]
  constructor
  · rintro ⟨hb, hne, hpre⟩
    refine ⟨b.map e.symm, ⟨hb, hne, ?_⟩, by simp⟩
    simpa using hpre.map e.symm
  · rintro ⟨a, ⟨ha, hne, hpre⟩, rfl⟩
    refine ⟨by simpa using ha, hne, ?_⟩
    simpa using hpre.map e

/-- Transporting along the identity equivalence fixes `H`. -/
@[simp] theorem mapEquiv_refl (H : MultipartiteHypertournament k part) :
    H.mapEquiv (.refl V) = H := by
  ext a
  simp

/-- Transporting along a composition of equivalences equals iterated transport. -/
theorem mapEquiv_trans (e₁ : V ≃ W) (e₂ : W ≃ U) (H : MultipartiteHypertournament k part) :
    H.mapEquiv (e₁.trans e₂) = (H.mapEquiv e₁).mapEquiv e₂ := by
  ext c
  simp [List.map_map]

/-- Relabeling the part-index type of a multipartite hypertournament along a bijection `e : ι ≃ κ`.
-/
@[expose] def compEquiv {κ : Type*} (e : ι ≃ κ) (H : MultipartiteHypertournament k part) :
    MultipartiteHypertournament k (e ∘ part) where
  arcs := H.arcs
  arc_valid := H.arc_valid
  unique_arc S hS hpart := H.unique_arc S hS fun ⟨i, hi⟩ ↦
    hpart ⟨e i, fun x hx ↦ congrArg e (hi x hx)⟩
  not_same_part a ha := fun ⟨j, hj⟩ ↦
    H.not_same_part a ha ⟨e.symm j, fun x hx ↦ by simpa using congrArg e.symm (hj x hx)⟩
  surjective := e.surjective.comp H.surjective
  nontrivial := @Function.Injective.nontrivial ι κ H.nontrivial e e.injective

/-- Definitional unfolding of `MultipartiteHypertournament.compEquiv`. -/
lemma compEquiv_def {κ : Type*} (e : ι ≃ κ) (H : MultipartiteHypertournament k part) :
    (H.compEquiv e).arcs = H.arcs := rfl

/-- Arc membership is unchanged under part-index relabeling `H.compEquiv e`. -/
@[simp] theorem mem_arcs_compEquiv {κ : Type*} (e : ι ≃ κ)
    (H : MultipartiteHypertournament k part) {a : List V} :
    a ∈ (H.compEquiv e).arcs ↔ a ∈ H.arcs := .rfl

/-- Directed arc sets are unchanged under part-index relabeling `H.compEquiv e`. -/
@[simp] theorem arcsBetween_compEquiv {κ : Type*} (e : ι ≃ κ)
    (H : MultipartiteHypertournament k part) (u v : V) :
    (H.compEquiv e).arcsBetween u v = H.arcsBetween u v := by
  ext a
  simp only [mem_arcsBetween, mem_arcs_compEquiv, Function.comp_apply, ne_eq,
    e.injective.eq_iff]

end Constructions

/-! ### 5. Binary Multipartite Tournament Bridge (`k = 2`) -/

section MultipartiteTournamentBridge

variable {V ι : Type*} {part : V → ι}

/-- The directed graph on `V` associated to a binary (`k = 2`) multipartite hypertournament `H`,
with an arc `(u, v)` whenever `[u, v] ∈ H.arcs`. -/
@[expose] def toDigraph (H : MultipartiteHypertournament 2 part) : Digraph V where
  Adj u v := [u, v] ∈ H.arcs

/-- Definitional unfolding of `MultipartiteHypertournament.toDigraph`. -/
lemma toDigraph_def (H : MultipartiteHypertournament 2 part) :
    H.toDigraph = ⟨fun u v ↦ [u, v] ∈ H.arcs⟩ := rfl

/-- Adjacency in `H.toDigraph` is membership of `[u, v]` in `H.arcs`. -/
@[simp, grind =] theorem toDigraph_adj (H : MultipartiteHypertournament 2 part) (u v : V) :
    H.toDigraph.Adj u v ↔ [u, v] ∈ H.arcs := .rfl

/-- In a binary multipartite hypertournament `H`, `H.toDigraph.Adj u v` holds if and only if
`H.arcsBetween u v` is nonempty. -/
theorem toDigraph_adj_iff_arcsBetween_nonempty (H : MultipartiteHypertournament 2 part)
    (u v : V) : H.toDigraph.Adj u v ↔ (H.arcsBetween u v).Nonempty := by
  refine ⟨fun huv ↦ ?_, ?_⟩
  · have hpre : Hypertournament.Precedes [u, v] u v :=
      (Hypertournament.precedes_iff [u, v] u v).mpr (List.Sublist.refl _)
    exact ⟨[u, v], huv, H.part_ne_of_precedes huv hpre, hpre⟩
  · rintro ⟨a, ha, _, hpre⟩
    have hlen : a.length = 2 := H.length_of_mem_arcs ha
    have hsub : [u, v] <+ a := (Hypertournament.precedes_iff a u v).mp hpre
    have heq : [u, v] = a := List.Sublist.eq_of_length hsub (by simp [hlen])
    rw [toDigraph_adj, heq]
    exact ha

private lemma pair_list_eq_or_swap {a : List V} {u v : V} (hlen : a.length = 2)
    (hu : u ∈ a) (hv : v ∈ a) (hne : u ≠ v) : a = [u, v] ∨ a = [v, u] := by
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hux : u = x ∨ u = y := by simpa using hu
    have hvx : v = x ∨ v = y := by simpa using hv
    rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
    · exact absurd rfl hne
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hne
  · simp at hlen

/-- The digraph `H.toDigraph` of any binary multipartite hypertournament `H` is a multipartite
tournament with part map `part`. -/
theorem isMultipartiteTournament_toDigraph (H : MultipartiteHypertournament 2 part) :
    H.toDigraph.IsMultipartiteTournament part where
  isOriented u v huv hvu := by
    rw [toDigraph_adj] at huv hvu
    have hpart : part u ≠ part v := H.part_ne_of_precedes huv
      ((Hypertournament.precedes_iff [u, v] u v).mpr (List.Sublist.refl _))
    have heq : [u, v] = [v, u] := H.eq_of_mem_iff huv hvu fun x ↦ by simp [or_comm]
    exact hpart (congrArg part (List.cons.inj heq).1)
  adj_or_adj_iff u v := by
    rw [toDigraph_adj, toDigraph_adj]
    refine ⟨fun h ↦ ?_, fun hne ↦ ?_⟩
    · rcases h with huv | hvu
      · exact H.part_ne_of_precedes huv
          ((Hypertournament.precedes_iff [u, v] u v).mpr (List.Sublist.refl _))
      · exact (H.part_ne_of_precedes hvu
          ((Hypertournament.precedes_iff [v, u] v u).mpr (List.Sublist.refl _))).symm
    · classical
      have huv : u ≠ v := fun heq ↦ hne (congrArg part heq)
      have hScard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      have hSpart : ¬ ∃ i : ι, ∀ x ∈ ({u, v} : Finset V), part x = i := by
        rintro ⟨i, hi⟩
        exact hne ((hi u (by simp)).trans (hi v (by simp)).symm)
      obtain ⟨a, ⟨ha, hmem⟩, -⟩ := H.unique_arc {u, v} hScard hSpart
      rcases pair_list_eq_or_swap (H.length_of_mem_arcs ha) ((hmem u).mpr (by simp))
          ((hmem v).mpr (by simp)) huv with rfl | rfl
      exacts [.inl ha, .inr ha]
  surjective := H.surjective
  nontrivial := H.nontrivial

/-- Reversing a binary multipartite hypertournament reverses its underlying multipartite
tournament digraph. -/
@[simp] theorem toDigraph_reverse (H : MultipartiteHypertournament 2 part) :
    H.reverse.toDigraph = H.toDigraph.reverse := by
  ext u v
  simp [toDigraph_adj, mem_arcs_reverse, Digraph.reverse_adj]

/-- Canonical equivalence between binary (`k = 2`) multipartite hypertournaments with part map
`part` and multipartite tournaments on `V` with part map `part`. -/
noncomputable def equivMultipartiteTournament (part : V → ι) (hsurj : Function.Surjective part)
    (hnt : Nontrivial ι) :
    MultipartiteHypertournament 2 part ≃ {D : Digraph V // D.IsMultipartiteTournament part} where
  toFun H := ⟨H.toDigraph, H.isMultipartiteTournament_toDigraph⟩
  invFun D :=
    { arcs := {a : List V | ∃ u v : V, D.1.Adj u v ∧ a = [u, v]}
      arc_valid := by
        rintro a ⟨u, v, huv, rfl⟩
        exact ⟨by simp [D.2.isLoopless.ne_of_adj huv], rfl⟩
      unique_arc S hS hpart := by
        classical
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
        have hpart_ne : part u ≠ part v := fun heq ↦ hpart ⟨part u, fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rfl
          · rw [Finset.mem_singleton.mp hx']
            exact heq.symm⟩
        rcases D.2.adj_or_adj_of_ne_part hpart_ne with hadj | hadj
        · refine ⟨[u, v], ⟨⟨u, v, hadj, rfl⟩, fun x ↦ by simp⟩, ?_⟩
          rintro _ ⟨⟨x, y, hxy, rfl⟩, hmem⟩
          rcases pair_list_eq_or_swap rfl ((hmem u).mpr (by simp)) ((hmem v).mpr (by simp))
              huv with heq | heq
          · exact heq
          · have hxy' : x = v ∧ y = u := by simpa using heq
            exact (D.2.isOriented.not_adj_symm hadj (hxy'.1 ▸ hxy'.2 ▸ hxy)).elim
        · refine ⟨[v, u], ⟨⟨v, u, hadj, rfl⟩, fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro _ ⟨⟨x, y, hxy, rfl⟩, hmem⟩
          rcases pair_list_eq_or_swap rfl ((hmem u).mpr (by simp)) ((hmem v).mpr (by simp))
              huv with heq | heq
          · have hxy' : x = u ∧ y = v := by simpa using heq
            exact (D.2.isOriented.not_adj_symm hadj (hxy'.1 ▸ hxy'.2 ▸ hxy)).elim
          · exact heq
      not_same_part := by
        rintro _ ⟨u, v, huv, rfl⟩ ⟨i, hi⟩
        exact D.2.ne_part_of_adj huv ((hi u (by simp)).trans (hi v (by simp)).symm)
      surjective := hsurj
      nontrivial := hnt }
  left_inv H := by
    ext a
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact huv
    · have hlen : a.length = 2 := H.length_of_mem_arcs ha
      rcases a with _ | ⟨u, _ | ⟨v, _ | ⟨w, ws⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · exact ⟨u, v, ha, rfl⟩
      · simp at hlen
  right_inv D := by
    apply Subtype.ext
    ext u v
    simp only [toDigraph_adj, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ⟨u, v, h, rfl⟩⟩
    rintro ⟨x, y, hxy, heq⟩
    rcases List.cons.inj heq with ⟨rfl, heq2⟩
    rcases List.cons.inj heq2 with ⟨rfl, _⟩
    exact hxy

/-- Adjacency in `equivMultipartiteTournament part hsurj hnt H` agrees with `[u, v] ∈ H.arcs`.
-/
@[simp] theorem equivMultipartiteTournament_apply_adj (hsurj : Function.Surjective part)
    (hnt : Nontrivial ι) (H : MultipartiteHypertournament 2 part) (u v : V) :
    (equivMultipartiteTournament part hsurj hnt H).1.Adj u v ↔ [u, v] ∈ H.arcs := .rfl

/-- Arc membership for `[u, v]` in `(equivMultipartiteTournament part hsurj hnt).symm D` agrees
with `D.1.Adj u v`. -/
@[simp] theorem equivMultipartiteTournament_symm_adj (hsurj : Function.Surjective part)
    (hnt : Nontrivial ι) (D : {D : Digraph V // D.IsMultipartiteTournament part}) (u v : V) :
    [u, v] ∈ ((equivMultipartiteTournament part hsurj hnt).symm D).arcs ↔ D.1.Adj u v := by
  have heq :
      (equivMultipartiteTournament part hsurj hnt
        ((equivMultipartiteTournament part hsurj hnt).symm D)).1 = D.1 :=
    congrArg Subtype.val ((equivMultipartiteTournament part hsurj hnt).apply_symm_apply D)
  rw [← equivMultipartiteTournament_apply_adj hsurj hnt
    ((equivMultipartiteTournament part hsurj hnt).symm D) u v, heq]

end MultipartiteTournamentBridge

/-! ### 6. Transmitters (`IsTransmitter`) -/

section Transmitters

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- A vertex `v` in a multipartite hypertournament `H` is a transmitter if no vertex `u` in a
different part precedes `v` in any arc of `H` (`H.arcsBetween u v = ∅`). -/
@[expose] def IsTransmitter (H : MultipartiteHypertournament k part) (v : V) : Prop :=
  ∀ u : V, part u ≠ part v → H.arcsBetween u v = ∅

/-- Definitional unfolding of `MultipartiteHypertournament.IsTransmitter`. -/
lemma isTransmitter_def (H : MultipartiteHypertournament k part) (v : V) :
    H.IsTransmitter v = (∀ u : V, part u ≠ part v → H.arcsBetween u v = ∅) := rfl

/-- Characterization of `MultipartiteHypertournament.IsTransmitter`. -/
@[grind =] theorem isTransmitter_iff {H : MultipartiteHypertournament k part} {v : V} :
    H.IsTransmitter v ↔ ∀ u : V, part u ≠ part v → H.arcsBetween u v = ∅ := .rfl

/-- A vertex `v` is a transmitter of `H` if and only if `H.arcsBetween u v = ∅` for every vertex
`u : V`. -/
theorem isTransmitter_iff_forall_arcsBetween_eq_empty
    {H : MultipartiteHypertournament k part} {v : V} :
    H.IsTransmitter v ↔ ∀ u : V, H.arcsBetween u v = ∅ := by
  refine ⟨fun hv u ↦ ?_, fun hv u _ ↦ hv u⟩
  by_cases heq : part u = part v
  · exact H.arcsBetween_eq_empty_of_part_eq heq
  · exact hv u heq

/-- If `v` is a transmitter of `H`, then `H.arcsBetween u v = ∅` for every vertex `u : V`. -/
theorem IsTransmitter.arcsBetween_eq_empty {H : MultipartiteHypertournament k part} {v : V}
    (hv : H.IsTransmitter v) (u : V) : H.arcsBetween u v = ∅ :=
  isTransmitter_iff_forall_arcsBetween_eq_empty.mp hv u

/-- In a finite multipartite `k`-hypertournament with `2 ≤ k`, a transmitter `v` precedes every
vertex `u` outside its part in all `(Fintype.card V - 2).choose (k - 2)` shared arcs. -/
theorem IsTransmitter.ncard_arcsBetween_eq [Fintype V] {H : MultipartiteHypertournament k part}
    (hk : 2 ≤ k) {v u : V} (hv : H.IsTransmitter v) (hne : part u ≠ part v) :
    (H.arcsBetween v u).ncard = (Fintype.card V - 2).choose (k - 2) := by
  have hsum := H.ncard_arcsBetween_add_symm hk hne
  rw [hv.arcsBetween_eq_empty u, Set.ncard_empty, zero_add] at hsum
  exact hsum

/-- In a finite multipartite `k`-hypertournament with `2 ≤ k` and `k ≤ Fintype.card V`, for any
transmitter `v` and any vertex `u` in a different part, `H.arcsBetween v u` is nonempty. -/
theorem IsTransmitter.arcsBetween_nonempty [Fintype V] {H : MultipartiteHypertournament k part}
    (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) {v u : V} (hv : H.IsTransmitter v)
    (hne : part u ≠ part v) : (H.arcsBetween v u).Nonempty := by
  refine (Set.ncard_pos (H.finite_arcsBetween v u)).mp ?_
  rw [hv.ncard_arcsBetween_eq hk hne]
  exact Nat.choose_pos (by omega)

/-- In a finite multipartite `k`-hypertournament with `2 ≤ k ≤ Fintype.card V`, any two
transmitters belong to the same part. -/
theorem part_eq_of_isTransmitter [Fintype V] (H : MultipartiteHypertournament k part)
    (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) {s₁ s₂ : V}
    (hs₁ : H.IsTransmitter s₁) (hs₂ : H.IsTransmitter s₂) : part s₁ = part s₂ := by
  by_contra hne
  obtain ⟨a, ha⟩ := hs₁.arcsBetween_nonempty hk hcard (Ne.symm hne)
  rw [hs₂.arcsBetween_eq_empty s₁] at ha
  exact ha

/-- In a binary (`k = 2`) multipartite hypertournament, `v` is a source of `H.toDigraph` if and
only if `v` is a transmitter of `H`. -/
theorem toDigraph_isSource_iff_isTransmitter (H : MultipartiteHypertournament 2 part) {v : V} :
    H.toDigraph.IsSource v ↔ H.IsTransmitter v := by
  rw [H.isMultipartiteTournament_toDigraph.isSource_iff, isTransmitter_iff]
  refine forall₂_congr fun u _ ↦ ?_
  rw [H.toDigraph_adj_iff_arcsBetween_nonempty u v, Set.not_nonempty_iff_eq_empty]

end Transmitters

/-! ### 7. Majority Multipartite Tournaments (`IsMajorityTournament`) -/

section MajorityTournaments

variable {k : ℕ} {V ι : Type*} {part : V → ι}

/-- A digraph `D` on a finite vertex type `V` is a majority multipartite tournament of `H` if `D`
is a multipartite tournament with the same part map `part` and includes every arc `(u, w)` across
distinct parts for which strictly more than half of the shared `k`-arcs place `u` before `w`. -/
@[expose] def IsMajorityTournament [Fintype V] (H : MultipartiteHypertournament k part)
    (D : Digraph V) : Prop :=
  D.IsMultipartiteTournament part ∧
    ∀ ⦃u w : V⦄, part u ≠ part w →
      (Fintype.card V - 2).choose (k - 2) < 2 * (H.arcsBetween u w).ncard → D.Adj u w

/-- Definitional unfolding of `MultipartiteHypertournament.IsMajorityTournament`. -/
lemma isMajorityTournament_def [Fintype V] (H : MultipartiteHypertournament k part)
    (D : Digraph V) :
    H.IsMajorityTournament D =
      (D.IsMultipartiteTournament part ∧
        ∀ ⦃u w : V⦄, part u ≠ part w →
          (Fintype.card V - 2).choose (k - 2) < 2 * (H.arcsBetween u w).ncard → D.Adj u w) :=
  rfl

/-- Characterization of `MultipartiteHypertournament.IsMajorityTournament`. -/
@[grind =] theorem isMajorityTournament_iff [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} :
    H.IsMajorityTournament D ↔
      D.IsMultipartiteTournament part ∧
        ∀ ⦃u w : V⦄, part u ≠ part w →
          (Fintype.card V - 2).choose (k - 2) < 2 * (H.arcsBetween u w).ncard → D.Adj u w :=
  .rfl

/-- Any majority tournament of `H` is a multipartite tournament with part map `part`. -/
theorem IsMajorityTournament.isMultipartiteTournament [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} (h : H.IsMajorityTournament D) :
    D.IsMultipartiteTournament part :=
  h.1

/-- Strict majority in `H.arcsBetween u w` forces the arc `D.Adj u w` in any majority tournament
`D` of `H`. -/
theorem IsMajorityTournament.adj_of_lt [Fintype V] {H : MultipartiteHypertournament k part}
    {D : Digraph V} (h : H.IsMajorityTournament D) {u w : V} (hne : part u ≠ part w)
    (hlt : (Fintype.card V - 2).choose (k - 2) < 2 * (H.arcsBetween u w).ncard) :
    D.Adj u w :=
  h.2 hne hlt

/-- Adjacent vertices in a majority tournament of `H` lie in distinct parts. -/
theorem IsMajorityTournament.ne_part_of_adj [Fintype V] {H : MultipartiteHypertournament k part}
    {D : Digraph V} (h : H.IsMajorityTournament D) {u w : V} (hadj : D.Adj u w) :
    part u ≠ part w :=
  h.isMultipartiteTournament.ne_part_of_adj hadj

/-- No arc of a majority tournament of `H` joins vertices in the same part. -/
theorem IsMajorityTournament.not_adj_of_part_eq [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} (h : H.IsMajorityTournament D)
    {u w : V} (heq : part u = part w) : ¬ D.Adj u w :=
  h.isMultipartiteTournament.not_adj_of_part_eq heq

/-- For `2 ≤ k`, every arc `D.Adj u w` in a majority tournament `D` of `H` satisfies the weak
majority bound `(Fintype.card V - 2).choose (k - 2) ≤ 2 * (H.arcsBetween u w).ncard`. -/
theorem IsMajorityTournament.choose_le_two_mul_ncard_of_adj [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} (h : H.IsMajorityTournament D)
    (hk : 2 ≤ k) {u w : V} (hadj : D.Adj u w) :
    (Fintype.card V - 2).choose (k - 2) ≤ 2 * (H.arcsBetween u w).ncard := by
  by_contra hlt
  push Not at hlt
  have hne : part u ≠ part w := h.ne_part_of_adj hadj
  have hsum := H.ncard_arcsBetween_add_symm hk hne
  have hrev_adj : D.Adj w u := h.adj_of_lt hne.symm (by omega)
  exact h.isMultipartiteTournament.isOriented.not_adj_symm hadj hrev_adj

/-- For `2 ≤ k`, every arc `D.Adj u w` in a majority tournament `D` of `H` satisfies
`(H.arcsBetween w u).ncard ≤ (H.arcsBetween u w).ncard`. -/
theorem IsMajorityTournament.ncard_symm_le_of_adj [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} (h : H.IsMajorityTournament D)
    (hk : 2 ≤ k) {u w : V} (hadj : D.Adj u w) :
    (H.arcsBetween w u).ncard ≤ (H.arcsBetween u w).ncard := by
  have hsum := H.ncard_arcsBetween_add_symm hk (h.ne_part_of_adj hadj)
  have hle := h.choose_le_two_mul_ncard_of_adj hk hadj
  omega

/-- Reversing both `H` and a majority tournament `D` yields a majority tournament of `H.reverse`.
-/
theorem IsMajorityTournament.reverse [Fintype V] {H : MultipartiteHypertournament k part}
    {D : Digraph V} (h : H.IsMajorityTournament D) : H.reverse.IsMajorityTournament D.reverse := by
  refine ⟨h.isMultipartiteTournament.reverse, fun u w hne hlt ↦ ?_⟩
  rw [H.arcsBetween_reverse u w,
    Set.ncard_image_of_injective _ List.reverse_injective] at hlt
  rw [Digraph.reverse_adj]
  exact h.adj_of_lt hne.symm hlt

/-- When `2 ≤ k ≤ Fintype.card V`, every transmitter of `H` is a source of every majority
tournament `D` of `H`. -/
theorem IsMajorityTournament.isSource_of_isTransmitter [Fintype V]
    {H : MultipartiteHypertournament k part} {D : Digraph V} (h : H.IsMajorityTournament D)
    (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) {v : V} (hv : H.IsTransmitter v) :
    D.IsSource v := by
  rw [h.isMultipartiteTournament.isSource_iff_forall_adj]
  intro u hne
  apply h.adj_of_lt hne.symm
  rw [hv.ncard_arcsBetween_eq hk hne]
  have hpos : 0 < (Fintype.card V - 2).choose (k - 2) := Nat.choose_pos (by omega)
  omega

/-- For `k = 2`, the unique majority tournament of `H` is `H.toDigraph`. -/
theorem isMajorityTournament_two_iff [Fintype V] (H : MultipartiteHypertournament 2 part)
    (D : Digraph V) : H.IsMajorityTournament D ↔ D = H.toDigraph := by
  constructor
  · intro h
    have htoD : ∀ x y : V, part x ≠ part y → H.toDigraph.Adj x y → D.Adj x y := by
      intro x y hxy hadj
      have hpos : 0 < (H.arcsBetween x y).ncard := (Set.ncard_pos (H.finite_arcsBetween x y)).mpr
        ((H.toDigraph_adj_iff_arcsBetween_nonempty x y).mp hadj)
      refine h.adj_of_lt hxy ?_
      simp only [Nat.sub_self, Nat.choose_zero_right]
      omega
    ext u w
    by_cases hpart : part u = part w
    · exact iff_of_false (h.not_adj_of_part_eq hpart)
        (H.isMultipartiteTournament_toDigraph.not_adj_of_part_eq hpart)
    · refine ⟨fun hadj ↦ ?_, htoD u w hpart⟩
      by_contra hnot
      have hwu : H.toDigraph.Adj w u :=
        (H.isMultipartiteTournament_toDigraph.adj_iff_not_adj (Ne.symm hpart)).mpr hnot
      exact h.isMultipartiteTournament.isOriented.not_adj_symm hadj (htoD w u (Ne.symm hpart) hwu)
  · rintro rfl
    refine ⟨H.isMultipartiteTournament_toDigraph, fun u w _ hlt ↦ ?_⟩
    simp only [Nat.sub_self, Nat.choose_zero_right] at hlt
    exact (H.toDigraph_adj_iff_arcsBetween_nonempty u w).mpr
      ((Set.ncard_pos (H.finite_arcsBetween u w)).mp (by omega))

/-- Every finite multipartite `k`-hypertournament with `2 ≤ k` admits at least one majority
multipartite tournament. -/
theorem exists_isMajorityTournament [Fintype V] (H : MultipartiteHypertournament k part)
    (hk : 2 ≤ k) : ∃ D : Digraph V, H.IsMajorityTournament D := by
  let c : ℕ := (Fintype.card V - 2).choose (k - 2)
  let D : Digraph V :=
    { Adj u w := part u ≠ part w ∧
        (c < 2 * (H.arcsBetween u w).ncard ∨
          (2 * (H.arcsBetween u w).ncard = c ∧ WellOrderingRel u w)) }
  refine ⟨D, ⟨?_, ?_, H.surjective, H.nontrivial⟩, fun u w hne hlt ↦ ⟨hne, .inl hlt⟩⟩
  · rintro u w ⟨hne, huw⟩ ⟨_, hwu⟩
    have hsum : (H.arcsBetween u w).ncard + (H.arcsBetween w u).ncard = c :=
      H.ncard_arcsBetween_add_symm hk hne
    rcases huw with hlt | ⟨heq, hord⟩ <;> rcases hwu with hlt' | ⟨heq', hord'⟩
    · omega
    · omega
    · omega
    · exact asymm hord hord'
  · intro u w
    refine ⟨fun h ↦ h.elim (fun huv ↦ huv.1) (fun hvu ↦ hvu.1.symm), fun hne ↦ ?_⟩
    have huv : u ≠ w := fun heq ↦ hne (congrArg part heq)
    have hsum : (H.arcsBetween u w).ncard + (H.arcsBetween w u).ncard = c :=
      H.ncard_arcsBetween_add_symm hk hne
    rcases lt_trichotomy (2 * (H.arcsBetween u w).ncard) c with hlt | heq | hgt
    · exact .inr ⟨hne.symm, .inl (by omega)⟩
    · have heq' : 2 * (H.arcsBetween w u).ncard = c := by omega
      rcases trichotomous_of WellOrderingRel u w with hord | rfl | hord
      · exact .inl ⟨hne, .inr ⟨heq, hord⟩⟩
      · exact (huv rfl).elim
      · exact .inr ⟨hne.symm, .inr ⟨heq', hord⟩⟩
    · exact .inl ⟨hne, .inl hgt⟩

end MajorityTournaments

/-! ### 8. Nontrivial Positive and Negative Examples on `Fin 3`, `Fin 4`, `Fin 5` -/

section Examples

/- Positive and negative examples on `Fin 3` with `Bool` parts `{0, 1}` and `{2}`:
every `1`-multipartite hypertournament has empty arc set, while `ofLinearOrder` yields a
`2`-multipartite hypertournament with `2` arcs, two distinct transmitters `0` and `1` in the same
part, and a non-tournament underlying digraph. -/
example :
    let part : Fin 3 → Bool := fun x ↦ decide (x = 2)
    (∀ H₁ : MultipartiteHypertournament 1 part, H₁.arcs = ∅) ∧
      ∃ H : MultipartiteHypertournament 2 part,
        H.arcs.ncard = 2 ∧ H.IsTransmitter 0 ∧ H.IsTransmitter 1 ∧ part 0 = part 1 ∧
          ¬ H.toDigraph.IsTournament := by
  let part : Fin 3 → Bool := fun x ↦ decide (x = 2)
  have hsurj : Function.Surjective part := fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
  refine ⟨fun H₁ ↦ H₁.arcs_eq_empty_of_lt_two (by decide), ?_⟩
  let T : Hypertournament 2 (Fin 3) := Hypertournament.ofLinearOrder inferInstance 2
  let H : MultipartiteHypertournament 2 part := ofHypertournament T part hsurj inferInstance
  have hmem_pair (x : Fin 3) (hx : x < 2) : [x, 2] ∈ H.arcs := by
    rw [mem_arcs_ofHypertournament]
    refine ⟨Hypertournament.mem_arcs_ofLinearOrder.mpr ⟨by simp [Fin.ne_of_lt hx], ?_⟩, ?_⟩
    · simp [hx]
    rintro ⟨i, hi⟩
    have hpx : part x = i := hi x (by simp)
    have hp2 : part 2 = i := hi 2 (by simp)
    rw [← hp2] at hpx
    revert hpx
    fin_cases x <;> [decide; decide; exact absurd hx (by decide)]
  have hEq : H.arcs = {[0, 2], [1, 2]} := by
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hmem_pair 0 (by decide))
      (fun h ↦ h ▸ hmem_pair 1 (by decide))⟩
    have haT := (mem_arcs_ofHypertournament T part hsurj inferInstance).mp ha
    have hprop := Hypertournament.mem_arcs_ofLinearOrder.mp haT.1
    rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at hprop
    · simp at hprop
    · fin_cases x <;> fin_cases y
      all_goals dsimp at *
      · exfalso; revert hprop; decide
      · exfalso; apply haT.2; exact ⟨false, fun w hw ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> decide⟩
      · exact .inl rfl
      · exfalso; revert hprop; decide
      · exfalso; revert hprop; decide
      · exact .inr rfl
      · exfalso; revert hprop; decide
      · exfalso; revert hprop; decide
      · exfalso; revert hprop; decide
    · simp at hprop
  have hcard : H.arcs.ncard = 2 := by
    rw [hEq, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  have htrans (v : Fin 3) (hv : v < 2) : H.IsTransmitter v := by
    rw [isTransmitter_iff]
    intro u hu
    ext a
    simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ha, _, hpre⟩
    rw [hEq] at ha
    have hu2 : u = 2 := by
      fin_cases v <;> fin_cases u <;> simp_all [part]
    subst hu2
    rcases ha with rfl | rfl <;> revert hpre <;> rw [Hypertournament.precedes_iff] <;>
      fin_cases v <;> decide
  have hnotT : ¬ H.toDigraph.IsTournament := by
    intro ht
    rcases ht.adj_or_adj (by decide : (0 : Fin 3) ≠ 1) with h01 | h10
    · exact H.isMultipartiteTournament_toDigraph.not_adj_of_part_eq (by decide) h01
    · exact H.isMultipartiteTournament_toDigraph.not_adj_of_part_eq (by decide) h10
  exact ⟨H, hcard, htrans 0 (by decide), htrans 1 (by decide), by decide, hnotT⟩

private lemma fin4_erase_cases {S : Finset (Fin 4)} (hS : S.card = 3) :
    S = {0, 1, 2} ∨ S = {1, 2, 3} ∨ S = {2, 3, 0} ∨ S = {3, 0, 1} := by
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcompl
  have hSy : S = Finset.univ.erase y := by
    ext x
    have hx : x ∈ Finset.univ \ S ↔ x = y := by rw [hy, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hx ⊢
    tauto
  rw [hSy]
  fin_cases y
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (.inl (by decide)))
  · exact .inr (.inr (.inr (by decide)))
  · exact .inl (by decide)

/- Positive example on `Fin 4`: the concrete bipartite `3`-hypertournament on `Fin 4` with
`Bool` parts `{0, 2}` and `{1, 3}` and cyclic `3`-arcs `[0, 1, 2]`, `[1, 2, 3]`, `[2, 3, 0]`,
`[3, 0, 1]` has zero monochromatic arcs, exact cross-part pair-sum
`(H.arcsBetween 0 1).ncard + (H.arcsBetween 1 0).ncard = 2`, empty same-part arc set
`H.arcsBetween 0 2 = ∅`, zero transmitters, and the directed `4`-cycle as a majority
multipartite tournament. -/
example :
    let part : Fin 4 → Bool := fun x ↦ decide (x = 0 ∨ x = 2)
    let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
    ∃ H : MultipartiteHypertournament 3 part,
      (∀ a ∈ H.arcs, ¬ ∃ i : Bool, ∀ x ∈ a, part x = i) ∧
        H.arcs.ncard = 4 ∧
        (H.arcsBetween 0 1).ncard + (H.arcsBetween 1 0).ncard = 2 ∧
        H.arcsBetween 0 2 = ∅ ∧
        (∀ v : Fin 4, ¬ H.IsTransmitter v) ∧
        H.IsMajorityTournament D := by
  let part : Fin 4 → Bool := fun x ↦ decide (x = 0 ∨ x = 2)
  let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
  let arcs4 : Set (List (Fin 4)) := {[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]}
  have hvalid : ∀ a ∈ arcs4, a.Nodup ∧ a.length = 3 := by
    rintro a (rfl | rfl | rfl | rfl) <;> decide
  have hpart : ∀ a ∈ arcs4, ¬ ∃ i : Bool, ∀ x ∈ a, part x = i := by
    rintro a (rfl | rfl | rfl | rfl) ⟨i, hi⟩ <;> cases i
    · exact absurd (hi 0 (by simp)) (by decide)
    · exact absurd (hi 1 (by simp)) (by decide)
    · exact absurd (hi 2 (by simp)) (by decide)
    · exact absurd (hi 1 (by simp)) (by decide)
    · exact absurd (hi 2 (by simp)) (by decide)
    · exact absurd (hi 3 (by simp)) (by decide)
    · exact absurd (hi 0 (by simp)) (by decide)
    · exact absurd (hi 3 (by simp)) (by decide)
  have hsurj : Function.Surjective part := fun b ↦ by cases b <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  let H : MultipartiteHypertournament 3 part :=
    { arcs := arcs4
      arc_valid := hvalid
      unique_arc S hS _ := by
        rcases fin4_erase_cases hS with rfl | rfl | rfl | rfl
        · refine ⟨[0, 1, 2], ⟨by simp [arcs4], fun x ↦ by simp⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · rfl
          all_goals exact absurd ((hb 3).mp (by simp)) (by decide)
        · refine ⟨[1, 2, 3], ⟨by simp [arcs4], fun x ↦ by simp⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 0).mp (by simp)) (by decide)
          · rfl
          all_goals exact absurd ((hb 0).mp (by simp)) (by decide)
        · refine ⟨[2, 3, 0], ⟨by simp [arcs4], fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 1).mp (by simp)) (by decide)
          · exact absurd ((hb 1).mp (by simp)) (by decide)
          · rfl
          · exact absurd ((hb 1).mp (by simp)) (by decide)
        · refine ⟨[3, 0, 1], ⟨by simp [arcs4], fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro b ⟨rfl | rfl | rfl | rfl, hb⟩
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · exact absurd ((hb 2).mp (by simp)) (by decide)
          · rfl
      not_same_part := hpart
      surjective := hsurj
      nontrivial := inferInstance }
  have hncard : H.arcs.ncard = 4 := by
    change arcs4.ncard = 4
    simp only [arcs4]
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  have hsum : (H.arcsBetween 0 1).ncard + (H.arcsBetween 1 0).ncard = 2 := by
    have h := H.ncard_arcsBetween_add_symm (by decide) (by decide : part 0 ≠ part 1)
    rwa [Fintype.card_fin] at h
  have h02 : H.arcsBetween 0 2 = ∅ := H.arcsBetween_eq_empty_of_part_eq (by decide)
  have hnosrc : ∀ v : Fin 4, ¬ H.IsTransmitter v := by
    intro v hv
    fin_cases v <;> dsimp at hv
    · have h : [3, 0, 1] ∈ H.arcsBetween 3 0 :=
        ⟨by simp [H, arcs4], by decide,
          (Hypertournament.precedes_iff [3, 0, 1] 3 0).mpr (by decide)⟩
      rw [hv.arcsBetween_eq_empty 3] at h; exact h
    · have h : [0, 1, 2] ∈ H.arcsBetween 0 1 :=
        ⟨by simp [H, arcs4], by decide,
          (Hypertournament.precedes_iff [0, 1, 2] 0 1).mpr (by decide)⟩
      rw [hv.arcsBetween_eq_empty 0] at h; exact h
    · have h : [1, 2, 3] ∈ H.arcsBetween 1 2 :=
        ⟨by simp [H, arcs4], by decide,
          (Hypertournament.precedes_iff [1, 2, 3] 1 2).mpr (by decide)⟩
      rw [hv.arcsBetween_eq_empty 1] at h; exact h
    · have h : [2, 3, 0] ∈ H.arcsBetween 2 3 :=
        ⟨by simp [H, arcs4], by decide,
          (Hypertournament.precedes_iff [2, 3, 0] 2 3).mpr (by decide)⟩
      rw [hv.arcsBetween_eq_empty 2] at h; exact h
  have hmaj : H.IsMajorityTournament D := by
    rw [isMajorityTournament_iff, Digraph.isMultipartiteTournament_iff]
    refine ⟨⟨?_, ?_, hsurj, inferInstance⟩, ?_⟩
    · intro u v huv hvu; revert huv hvu; fin_cases u <;> fin_cases v <;> decide
    · intro u v; change (v = u + 1 ∨ u = v + 1) ↔ part u ≠ part v
      fin_cases u <;> fin_cases v <;> decide
    · intro u w hne hlt
      rw [Fintype.card_fin] at hlt
      have hpos : 0 < (H.arcsBetween u w).ncard := by
        have hch : (4 - 2).choose (3 - 2) = 2 := by decide
        omega
      obtain ⟨a, ha⟩ := (Set.ncard_pos (H.finite_arcsBetween u w)).mp hpos
      have hmem : a ∈ arcs4 := ha.1
      have hpre : [u, w] <+ a := (Hypertournament.precedes_iff a u w).mp ha.2.2
      fin_cases u <;> fin_cases w <;>
        first
        | decide
        | (exfalso; revert hne; decide)
        | (exfalso; rcases hmem with rfl | rfl | rfl | rfl <;> revert hpre <;> decide)
  exact ⟨H, H.not_same_part, hncard, hsum, h02, hnosrc, hmaj⟩

/- Separation example on `Fin 5`: deleting the monochromatic `3`-subset `{0, 2, 4}` from the
ordinal `3`-hypertournament `T` on `Fin 5` (with parts `{0, 2, 4}` and `{1, 3}`) yields a
multipartite `3`-hypertournament `H` whose arc set strictly differs from `T.arcs` (`9` arcs
versus `10`). -/
example :
    let part : Fin 5 → Bool := fun x ↦ decide (x = 1 ∨ x = 3)
    let T : Hypertournament 3 (Fin 5) := Hypertournament.ofLinearOrder inferInstance 3
    ∃ H : MultipartiteHypertournament 3 part,
      [0, 2, 4] ∈ T.arcs ∧ [0, 2, 4] ∉ H.arcs ∧ H.arcs ≠ T.arcs ∧
        H.arcs.ncard = 9 ∧ T.arcs.ncard = 10 := by
  let part : Fin 5 → Bool := fun x ↦ decide (x = 1 ∨ x = 3)
  let T : Hypertournament 3 (Fin 5) := Hypertournament.ofLinearOrder inferInstance 3
  have hsurj : Function.Surjective part := fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  let H : MultipartiteHypertournament 3 part := ofHypertournament T part hsurj inferInstance
  have h024T : [0, 2, 4] ∈ T.arcs := Hypertournament.mem_arcs_ofLinearOrder.mpr (by decide)
  have h024_notH : [0, 2, 4] ∉ H.arcs := by
    intro hmem
    rw [mem_arcs_ofHypertournament] at hmem
    apply hmem.2
    refine ⟨false, fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hne : H.arcs ≠ T.arcs := fun heq ↦ h024_notH (heq ▸ h024T)
  have hTcard : T.arcs.ncard = 10 := by rw [T.ncard_arcs, Fintype.card_fin]; decide
  have hT_eq_ins : T.arcs = insert [0, 2, 4] H.arcs := by
    ext a
    simp only [Set.mem_insert_iff, H, mem_arcs_ofHypertournament]
    refine ⟨fun ha ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ h024T) (fun h ↦ h.1)⟩
    by_cases hmono : ∃ i : Bool, ∀ x ∈ a, part x = i
    · left
      obtain ⟨i, hi⟩ := hmono
      cases i
      · have ha_sub : ∀ x ∈ a, x = 0 ∨ x = 2 ∨ x = 4 := fun x hx ↦ by
          have hpx : part x = false := hi x hx
          fin_cases x <;> simp_all [part]
        refine T.eq_of_mem_iff ha h024T fun x ↦ ⟨fun hx ↦ by simpa using ha_sub x hx, fun hx ↦ ?_⟩
        by_contra hxna
        have hsub : a.toFinset ⊆ ({0, 2, 4} : Finset (Fin 5)) := fun y hy ↦ by
          simpa using ha_sub y (List.mem_toFinset.mp hy)
        have hssub : a.toFinset ⊂ ({0, 2, 4} : Finset (Fin 5)) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
            hxna (by rw [← List.mem_toFinset, heq]; simpa using hx)⟩
        have hlt := Finset.card_lt_card hssub
        have hcard_a : a.toFinset.card = 3 := T.toFinset_card_of_mem_arcs ha
        have hcard_024 : ({0, 2, 4} : Finset (Fin 5)).card = 3 := by decide
        omega
      · exfalso
        have ha_sub : a.toFinset ⊆ ({1, 3} : Finset (Fin 5)) := fun x hx ↦ by
          have hpx : part x = true := hi x (List.mem_toFinset.mp hx)
          fin_cases x <;> simp_all [part]
        have hle := Finset.card_le_card ha_sub
        have hcard_a : a.toFinset.card = 3 := T.toFinset_card_of_mem_arcs ha
        have hcard_13 : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
        omega
    · exact .inr ⟨ha, hmono⟩
  have hHcard : H.arcs.ncard = 9 := by
    have hins : (insert [0, 2, 4] H.arcs).ncard = H.arcs.ncard + 1 :=
      Set.ncard_insert_of_notMem h024_notH H.finite_arcs
    rw [← hT_eq_ins, hTcard] at hins
    omega
  exact ⟨H, h024T, h024_notH, hne, hHcard, hTcard⟩

end Examples

end MultipartiteHypertournament

end PaperLib
