module

public import PaperLib.Combinatorics.Digraph.Tournament
public import TauCeti.Combinatorics.Hypergraph.Basic

/-!
# Hypertournaments: Basic Structure, Arc Precedence, Counting, and Tournaments

This module introduces `PaperLib.Hypertournament k V`, a `k`-uniform directed hypergraph on an
arbitrary vertex type `V` in which every `k`-element subset of `V` is linearly ordered by a
unique directed `k`-arc (a duplicate-free list of length `k`), and develops its foundational
structural, counting, functorial, and `k = 2` tournament theory:

1. **Carrier and arc-precedence relation**: `PaperLib.Hypertournament k V` (`arcs`, `arc_valid`,
   `unique_arc`), arc uniqueness by vertex membership (`PaperLib.Hypertournament.eq_of_mem_iff`),
   the sublist-based vertex precedence relation `PaperLib.Hypertournament.Precedes`
   (`[u, v] <+ a`) with irreflexivity, asymmetry, reversal duality, map preservation, and
   totality on distinct members of a duplicate-free list, and the directed arc set
   `PaperLib.Hypertournament.arcsBetween`.
2. **Finiteness and arc counting**: `PaperLib.Hypertournament.finite_arcs`,
   `PaperLib.Hypertournament.finite_arcsBetween`, total arc count
   `PaperLib.Hypertournament.ncard_arcs : T.arcs.ncard = (Fintype.card V).choose k`, and
   pair-partition counting `PaperLib.Hypertournament.ncard_arcsBetween_add_symm` for `2 ≤ k`
   and `u ≠ v`.
3. **Constructions and functoriality**: arc reversal (`PaperLib.Hypertournament.reverse`),
   induced sub-hypertournaments (`PaperLib.Hypertournament.induce`), transport along vertex
   equivalences (`PaperLib.Hypertournament.mapEquiv`), transitive/ordinal hypertournaments from a
   linear order (`PaperLib.Hypertournament.ofLinearOrder`), and the forgetful map to uniform
   hypergraphs (`PaperLib.Hypertournament.toUniformHypergraph` equaling
   `TauCeti.UniformHypergraph.complete k V`).
4. **Binary tournament bridge (`k = 2`)**: the underlying digraph
   `PaperLib.Hypertournament.toDigraph`, proof that `T.toDigraph.IsTournament`, and the canonical
   equivalence `PaperLib.Hypertournament.equivTournament V`
   (`PaperLib.Hypertournament 2 V ≃ {D : Digraph V // D.IsTournament}`).

## Main definitions

- `PaperLib.Hypertournament`, `PaperLib.Hypertournament.Precedes`,
  `PaperLib.Hypertournament.arcsBetween`, `PaperLib.Hypertournament.reverse`,
  `PaperLib.Hypertournament.induce`, `PaperLib.Hypertournament.mapEquiv`,
  `PaperLib.Hypertournament.ofLinearOrder`, `PaperLib.Hypertournament.toUniformHypergraph`,
  `PaperLib.Hypertournament.toDigraph`, `PaperLib.Hypertournament.equivTournament`

## Main results

- `PaperLib.Hypertournament.nodup_of_mem_arcs`, `PaperLib.Hypertournament.length_of_mem_arcs`,
  `PaperLib.Hypertournament.unique_arc_of_toFinset`,
  `PaperLib.Hypertournament.eq_of_mem_arcs_iff`, `PaperLib.Hypertournament.eq_of_mem_iff`
- `PaperLib.Hypertournament.Precedes.ne`, `PaperLib.Hypertournament.Precedes.mem_left`,
  `PaperLib.Hypertournament.Precedes.mem_right`, `PaperLib.Hypertournament.Precedes.asymm`,
  `PaperLib.Hypertournament.precedes_reverse_iff`, `PaperLib.Hypertournament.Precedes.map`,
  `PaperLib.Hypertournament.precedes_or_precedes_of_nodup`
- `PaperLib.Hypertournament.arcsBetween_subset`, `PaperLib.Hypertournament.arcsBetween_self`,
  `PaperLib.Hypertournament.disjoint_arcsBetween`,
  `PaperLib.Hypertournament.arcsBetween_eq_empty_of_lt_two`,
  `PaperLib.Hypertournament.union_arcsBetween_eq`
- `PaperLib.Hypertournament.finite_arcs`, `PaperLib.Hypertournament.finite_arcsBetween`,
  `PaperLib.Hypertournament.ncard_arcs`, `PaperLib.Hypertournament.ncard_arcsBetween_add_symm`
- `PaperLib.Hypertournament.reverse_reverse`, `PaperLib.Hypertournament.arcsBetween_reverse`,
  `PaperLib.Hypertournament.arcsBetween_induce`, `PaperLib.Hypertournament.arcsBetween_mapEquiv`,
  `PaperLib.Hypertournament.arcsBetween_ofLinearOrder`,
  `PaperLib.Hypertournament.toUniformHypergraph_eq_complete`,
  `PaperLib.Hypertournament.isTournament_toDigraph`, `PaperLib.Hypertournament.toDigraph_reverse`,
  `PaperLib.Hypertournament.equivTournament_apply_adj`,
  `PaperLib.Hypertournament.equivTournament_symm_adj`

## References

- G. Gutin and A. Yeo, "Hamiltonian paths and cycles in hypertournaments,"
  *J. Graph Theory* **25** (1997), no. 4, 277–286,
  DOI `10.1002/(sici)1097-0118(199708)25:4<277::aid-jgt5>3.0.co;2-h`.
- G. Zhou, T. Yao, and K. Zhang, "On score sequences of `k`-hypertournaments,"
  *Eur. J. Combin.* **21** (2000), no. 8, 993–1000, DOI `10.1006/eujc.2000.0393`.
- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, 1989,
  ISBN `9780444874894`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, ISBN `9780387984889`.
-/

public section

open Finset Function
open scoped List

namespace PaperLib

/-- A `k`-hypertournament on a vertex type `V`: a set of duplicate-free lists of length `k`
(`arcs`) such that every `k`-element finite subset of `V` is realized by a unique arc in `arcs`.
-/
@[ext]
structure Hypertournament (k : ℕ) (V : Type*) where
  /-- The set of directed `k`-arcs, each given as a duplicate-free list of length `k`. -/
  arcs : Set (List V)
  /-- Every arc in `arcs` is duplicate-free and has length `k`. -/
  arc_valid : ∀ a ∈ arcs, a.Nodup ∧ a.length = k
  /-- Every `k`-element finite subset of `V` is spanned by a unique arc in `arcs`. -/
  unique_arc : ∀ S : Finset V, S.card = k → ∃! a ∈ arcs, ∀ x : V, x ∈ a ↔ x ∈ S

namespace Hypertournament

/-! ### 1. Structural Basics, Precedence, and Arcs Between Vertices -/

section StructuralAndPrecedes

variable {k : ℕ} {V W : Type*}

/-- Every arc of a hypertournament `T` is duplicate-free. -/
theorem nodup_of_mem_arcs {T : Hypertournament k V} {a : List V} (ha : a ∈ T.arcs) : a.Nodup :=
  (T.arc_valid a ha).1

/-- Every arc of a `k`-hypertournament `T` has length `k`. -/
theorem length_of_mem_arcs {T : Hypertournament k V} {a : List V} (ha : a ∈ T.arcs) :
    a.length = k :=
  (T.arc_valid a ha).2

/-- On a vertex type with decidable equality, the finset of elements of an arc of `T` has
cardinality `k`. -/
theorem toFinset_card_of_mem_arcs [DecidableEq V] {T : Hypertournament k V} {a : List V}
    (ha : a ∈ T.arcs) : a.toFinset.card = k :=
  (List.toFinset_card_of_nodup (T.nodup_of_mem_arcs ha)).trans (T.length_of_mem_arcs ha)

/-- For every `k`-element finset `S` of `V`, `T` contains a unique arc with `a.toFinset = S`. -/
theorem unique_arc_of_toFinset [DecidableEq V] (T : Hypertournament k V) {S : Finset V}
    (hS : S.card = k) : ∃! a ∈ T.arcs, a.toFinset = S := by
  simpa only [Finset.ext_iff, List.mem_toFinset] using T.unique_arc S hS

/-- Two arcs of a hypertournament `T` having the same vertex membership are equal. -/
theorem eq_of_mem_iff {T : Hypertournament k V} {a b : List V} (ha : a ∈ T.arcs)
    (hb : b ∈ T.arcs) (h : ∀ x : V, x ∈ a ↔ x ∈ b) : a = b := by
  classical
  have hS : a.toFinset.card = k := T.toFinset_card_of_mem_arcs ha
  obtain ⟨c, -, huniq⟩ := T.unique_arc a.toFinset hS
  have hac : a = c := huniq a ⟨ha, fun x ↦ List.mem_toFinset.symm⟩
  have hbc : b = c := huniq b ⟨hb, fun x ↦ (h x).symm.trans List.mem_toFinset.symm⟩
  exact hac.trans hbc.symm

/-- Two arcs of a hypertournament `T` having the same underlying finset of vertices are equal. -/
theorem eq_of_toFinset_eq [DecidableEq V] {T : Hypertournament k V} {a b : List V}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (h : a.toFinset = b.toFinset) : a = b :=
  T.eq_of_mem_iff ha hb fun x ↦ by simpa [Finset.ext_iff] using Finset.ext_iff.mp h x

/-- Two `k`-hypertournaments on `V` are equal if and only if they share the same arc membership. -/
theorem eq_of_mem_arcs_iff {T₁ T₂ : Hypertournament k V}
    (h : ∀ a : List V, a ∈ T₁.arcs ↔ a ∈ T₂.arcs) : T₁ = T₂ := by
  ext a
  exact h a

/-- If every arc of `T₁` is an arc of `T₂`, then `T₁ = T₂`. -/
theorem eq_of_arcs_subset {T₁ T₂ : Hypertournament k V} (h : T₁.arcs ⊆ T₂.arcs) : T₁ = T₂ := by
  classical
  refine eq_of_mem_arcs_iff fun b ↦ ⟨fun hb ↦ h hb, fun hb ↦ ?_⟩
  have hcard : b.toFinset.card = k := T₂.toFinset_card_of_mem_arcs hb
  obtain ⟨a, ⟨ha, hmem⟩, -⟩ := T₁.unique_arc b.toFinset hcard
  have hab : a = b := T₂.eq_of_mem_iff (h ha) hb fun x ↦ (hmem x).trans List.mem_toFinset
  exact hab ▸ ha

/-- Vertex `u` precedes vertex `v` in a list `a` when `[u, v]` is a sublist of `a`. -/
@[expose] def Precedes (a : List V) (u v : V) : Prop := [u, v] <+ a

/-- Definitional unfolding of `Hypertournament.Precedes`. -/
lemma precedes_def (a : List V) (u v : V) : Precedes a u v = ([u, v] <+ a) := rfl

/-- Sublist characterization of `Hypertournament.Precedes`. -/
@[grind =] theorem precedes_iff (a : List V) (u v : V) : Precedes a u v ↔ [u, v] <+ a := .rfl

/-- If `u` precedes `v` in `a`, then `u ∈ a`. -/
theorem Precedes.mem_left {a : List V} {u v : V} (h : Precedes a u v) : u ∈ a :=
  ((precedes_iff a u v).mp h).subset (by simp)

/-- If `u` precedes `v` in `a`, then `v ∈ a`. -/
theorem Precedes.mem_right {a : List V} {u v : V} (h : Precedes a u v) : v ∈ a :=
  ((precedes_iff a u v).mp h).subset (by simp)

/-- In a duplicate-free list `a`, if `u` precedes `v`, then `u ≠ v`. -/
theorem Precedes.ne {a : List V} {u v : V} (ha : a.Nodup) (h : Precedes a u v) : u ≠ v := by
  rintro rfl
  have hnod : ([u, u] : List V).Nodup := ha.sublist ((precedes_iff a u u).mp h)
  simp at hnod

private lemma sublist_cons_cases {α : Type*} {a b : α} {as bs : List α}
    (h : a :: as <+ b :: bs) : a :: as <+ bs ∨ (a = b ∧ as <+ bs) := by
  match h with
  | .cons _ h' => exact .inl h'
  | .cons_cons _ h' => exact .inr ⟨rfl, h'⟩

/-- Precedence in a duplicate-free list `a` is asymmetric. -/
theorem Precedes.asymm {a : List V} {u v : V} (ha : a.Nodup) (huv : Precedes a u v) :
    ¬ Precedes a v u := by
  rw [precedes_iff] at huv ⊢
  induction a with
  | nil => cases huv
  | cons x xs ih =>
    intro hvu
    have hnod_xs : xs.Nodup := (List.nodup_cons.mp ha).2
    have hx_notMem : x ∉ xs := (List.nodup_cons.mp ha).1
    rcases sublist_cons_cases huv with huv' | ⟨rfl, huv'⟩
    · rcases sublist_cons_cases hvu with hvu' | ⟨rfl, _⟩
      · exact ih hnod_xs huv' hvu'
      · exact hx_notMem (huv'.subset (by simp))
    · rcases sublist_cons_cases hvu with hvu' | ⟨hvu_eq, _⟩
      · exact hx_notMem (hvu'.subset (by simp))
      · exact Precedes.ne ha (List.Sublist.cons_cons u huv') hvu_eq.symm

/-- Reversing a list reverses precedence. -/
@[simp] theorem precedes_reverse_iff (a : List V) (u v : V) :
    Precedes a.reverse u v ↔ Precedes a v u := by
  rw [precedes_iff, precedes_iff]
  simpa using (List.reverse_sublist (l₁ := [v, u]) (l₂ := a))

/-- Mapping a list by any function preserves `Precedes`. -/
theorem Precedes.map (f : V → W) {a : List V} {u v : V} (h : Precedes a u v) :
    Precedes (a.map f) (f u) (f v) := by
  rw [precedes_iff] at h ⊢
  simpa using h.map f

/-- Mapping a list by an injective function preserves and reflects `Precedes`. -/
theorem precedes_map_iff {f : V → W} (hf : Function.Injective f) (a : List V) (u v : V) :
    Precedes (a.map f) (f u) (f v) ↔ Precedes a u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [precedes_iff] at h ⊢
  induction a with
  | nil => cases h
  | cons x xs ih =>
    rw [List.map_cons] at h
    rcases sublist_cons_cases h with h' | ⟨hfx, h'⟩
    · exact List.Sublist.cons x (ih h')
    · have hxu : u = x := hf hfx
      have hv_mem : f v ∈ xs.map f := h'.subset (by simp)
      obtain ⟨w, hw_mem, hfw⟩ := List.mem_map.mp hv_mem
      have hwv : w = v := hf hfw
      exact hxu ▸ List.Sublist.cons_cons x (List.singleton_sublist.mpr (hwv ▸ hw_mem))

/-- Any two distinct vertices belonging to a duplicate-free list `a` are comparable under
`Precedes`. -/
theorem precedes_or_precedes_of_nodup {a : List V} {u v : V} (ha : a.Nodup) (hu : u ∈ a)
    (hv : v ∈ a) (hne : u ≠ v) : Precedes a u v ∨ Precedes a v u := by
  rw [precedes_iff, precedes_iff]
  induction a with
  | nil => cases hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | hu_xs <;> rcases List.mem_cons.mp hv with rfl | hv_xs
    · exact absurd rfl hne
    · exact .inl (List.Sublist.cons_cons u (List.singleton_sublist.mpr hv_xs))
    · exact .inr (List.Sublist.cons_cons v (List.singleton_sublist.mpr hu_xs))
    · exact (ih (List.nodup_cons.mp ha).2 hu_xs hv_xs).imp
        (List.Sublist.cons x) (List.Sublist.cons x)

/-- The set of arcs of `T` in which `u` precedes `v`. -/
@[expose] def arcsBetween (T : Hypertournament k V) (u v : V) : Set (List V) :=
  {a ∈ T.arcs | Precedes a u v}

/-- Definitional unfolding of `Hypertournament.arcsBetween`. -/
lemma arcsBetween_def (T : Hypertournament k V) (u v : V) :
    T.arcsBetween u v = {a ∈ T.arcs | Precedes a u v} := rfl

/-- Membership characterization of `Hypertournament.arcsBetween`. -/
@[simp, grind =] theorem mem_arcsBetween {T : Hypertournament k V} {u v : V} {a : List V} :
    a ∈ T.arcsBetween u v ↔ a ∈ T.arcs ∧ Precedes a u v := .rfl

/-- Every arc in `T.arcsBetween u v` is an arc of `T`. -/
theorem arcsBetween_subset (T : Hypertournament k V) (u v : V) : T.arcsBetween u v ⊆ T.arcs :=
  fun _ h ↦ h.1

/-- No arc places a vertex `u` strictly before itself. -/
@[simp] theorem arcsBetween_self (T : Hypertournament k V) (u : V) : T.arcsBetween u u = ∅ := by
  ext a
  simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha hpre
  exact hpre.ne (T.nodup_of_mem_arcs ha) rfl

/-- The sets `T.arcsBetween u v` and `T.arcsBetween v u` are disjoint. -/
theorem disjoint_arcsBetween (T : Hypertournament k V) (u v : V) :
    Disjoint (T.arcsBetween u v) (T.arcsBetween v u) :=
  Set.disjoint_left.mpr fun _ huv hvu ↦
    huv.2.asymm (T.nodup_of_mem_arcs huv.1) hvu.2

/-- When `k < 2`, no arc has length at least `2`, so `T.arcsBetween u v` is empty. -/
@[simp] theorem arcsBetween_eq_empty_of_lt_two {T : Hypertournament k V} (hk : k < 2) (u v : V) :
    T.arcsBetween u v = ∅ := by
  ext a
  simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha hpre
  have hle : ([u, v] : List V).length ≤ a.length := ((precedes_iff a u v).mp hpre).length_le
  rw [T.length_of_mem_arcs ha] at hle
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- For distinct `u ≠ v`, `T.arcsBetween u v ∪ T.arcsBetween v u` consists precisely of all arcs of
`T` containing both `u` and `v`. -/
theorem union_arcsBetween_eq {T : Hypertournament k V} {u v : V} (hne : u ≠ v) :
    T.arcsBetween u v ∪ T.arcsBetween v u = {a ∈ T.arcs | u ∈ a ∧ v ∈ a} := by
  ext a
  simp only [Set.mem_union, mem_arcsBetween, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨ha, hu, hv⟩ ↦ ?_⟩
  · rintro (⟨ha, hpre⟩ | ⟨ha, hpre⟩)
    · exact ⟨ha, hpre.mem_left, hpre.mem_right⟩
    · exact ⟨ha, hpre.mem_right, hpre.mem_left⟩
  · exact (precedes_or_precedes_of_nodup (T.nodup_of_mem_arcs ha) hu hv hne).imp
      (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩)

end StructuralAndPrecedes

/-! ### 2. Finiteness and Arc Counting -/

section Counting

variable {k : ℕ} {V : Type*}

/-- The arc set of any hypertournament on a finite vertex type is finite. -/
theorem finite_arcs [Finite V] (T : Hypertournament k V) : T.arcs.Finite := by
  cases nonempty_fintype V
  classical
  refine Set.Finite.of_finite_image (f := List.toFinset)
    (Set.finite_univ.subset (Set.subset_univ _)) fun a ha b hb h ↦ T.eq_of_toFinset_eq ha hb h

/-- Every directed arc set `T.arcsBetween u v` on a finite vertex type is finite. -/
theorem finite_arcsBetween [Finite V] (T : Hypertournament k V) (u v : V) :
    (T.arcsBetween u v).Finite :=
  T.finite_arcs.subset (T.arcsBetween_subset u v)

/-- A `k`-hypertournament on a finite vertex type `V` has `(Fintype.card V).choose k` arcs. -/
theorem ncard_arcs [Fintype V] (T : Hypertournament k V) :
    T.arcs.ncard = (Fintype.card V).choose k := by
  classical
  have hcongr : T.arcs.ncard = ((Finset.univ.powersetCard k : Finset (Finset V)) :
      Set (Finset V)).ncard := by
    refine Set.ncard_congr (fun a _ ↦ a.toFinset) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, T.toFinset_card_of_mem_arcs ha⟩
    · intro a b ha hb h
      exact T.eq_of_toFinset_eq ha hb h
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      obtain ⟨a, ⟨ha, haS⟩, -⟩ := T.unique_arc_of_toFinset hS.2
      exact ⟨a, ha, haS⟩
  rw [hcongr, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]

/-- For `2 ≤ k` and distinct vertices `u ≠ v` on a finite type `V`, the number of arcs placing `u`
before `v` plus the number placing `v` before `u` equals `(Fintype.card V - 2).choose (k - 2)`.
-/
theorem ncard_arcsBetween_add_symm [Fintype V] (T : Hypertournament k V) (hk : 2 ≤ k)
    {u v : V} (hne : u ≠ v) :
    (T.arcsBetween u v).ncard + (T.arcsBetween v u).ncard =
      (Fintype.card V - 2).choose (k - 2) := by
  classical
  rw [← Set.ncard_union_eq (T.disjoint_arcsBetween u v) (T.finite_arcsBetween u v)
    (T.finite_arcsBetween v u), T.union_arcsBetween_eq hne]
  have hcongr : {a ∈ T.arcs | u ∈ a ∧ v ∈ a}.ncard =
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
      rw [Finset.card_sdiff_of_subset hsub, T.toFinset_card_of_mem_arcs ha,
        Finset.card_pair hne]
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
      exact T.eq_of_toFinset_eq ha hb heq
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hR
      have huR : u ∉ R := fun hu ↦ (Finset.mem_sdiff.mp (hR.1 hu)).2 (by simp)
      have hvR : v ∉ R := fun hv ↦ (Finset.mem_sdiff.mp (hR.1 hv)).2 (by simp)
      let S : Finset V := insert u (insert v R)
      have hScard : S.card = k := by
        have h1 : (insert v R).card = R.card + 1 := Finset.card_insert_of_notMem hvR
        have hu_ins : u ∉ insert v R := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hu'
          · exact hne rfl
          · exact huR hu'
        have h2 : S.card = (insert v R).card + 1 := Finset.card_insert_of_notMem hu_ins
        omega
      obtain ⟨a, ⟨ha, haS⟩, -⟩ := T.unique_arc_of_toFinset hScard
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
    Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Finset.card_pair hne]

end Counting

/-! ### 3. Reversal, Induced Sub-Hypertournaments, Equivalences, Linear Orders, and Hypergraphs -/

section Constructions

variable {k : ℕ} {V W U : Type*}

/-- The arc-reversed hypertournament `T.reverse`, replacing every arc `a` by `a.reverse`. -/
@[expose] def reverse (T : Hypertournament k V) : Hypertournament k V where
  arcs := List.reverse '' T.arcs
  arc_valid := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨List.nodup_reverse.mpr (T.nodup_of_mem_arcs ha),
      (List.length_reverse).trans (T.length_of_mem_arcs ha)⟩
  unique_arc S hS := by
    obtain ⟨a, ⟨ha, hmem⟩, huniq⟩ := T.unique_arc S hS
    refine ⟨a.reverse, ⟨⟨a, ha, rfl⟩, fun x ↦ ?_⟩, ?_⟩
    · rw [List.mem_reverse]
      exact hmem x
    · rintro _ ⟨⟨b, hb, rfl⟩, hmem_b⟩
      have hb_eq : b = a := huniq b ⟨hb, fun x ↦ by simpa [List.mem_reverse] using hmem_b x⟩
      rw [hb_eq]

/-- Definitional unfolding of `Hypertournament.reverse`. -/
lemma reverse_def (T : Hypertournament k V) : T.reverse.arcs = List.reverse '' T.arcs := rfl

/-- An arc `a` belongs to `T.reverse.arcs` if and only if `a.reverse ∈ T.arcs`. -/
@[simp] theorem mem_arcs_reverse {T : Hypertournament k V} {a : List V} :
    a ∈ T.reverse.arcs ↔ a.reverse ∈ T.arcs := by
  refine ⟨?_, fun h ↦ ⟨a.reverse, h, List.reverse_reverse a⟩⟩
  rintro ⟨b, hb, rfl⟩
  simpa using hb

/-- Reversing a hypertournament twice recovers the original hypertournament. -/
@[simp] theorem reverse_reverse (T : Hypertournament k V) : T.reverse.reverse = T := by
  ext a
  simp

/-- Arc sets between `u` and `v` in `T.reverse` are the reversals of arcs between `v` and `u` in
`T`. -/
@[simp] theorem arcsBetween_reverse (T : Hypertournament k V) (u v : V) :
    T.reverse.arcsBetween u v = List.reverse '' T.arcsBetween v u := by
  ext a
  simp only [mem_arcsBetween, mem_arcs_reverse, Set.mem_image]
  refine ⟨fun ⟨ha, hpre⟩ ↦ ⟨a.reverse, ⟨ha, (precedes_reverse_iff a v u).mpr hpre⟩,
    List.reverse_reverse a⟩, ?_⟩
  rintro ⟨b, ⟨hb, hpre⟩, rfl⟩
  exact ⟨by simpa using hb, (precedes_reverse_iff b u v).mpr hpre⟩

/-- The induced `k`-hypertournament `T.induce S` on a vertex subset `S : Set V`. -/
@[expose] def induce (T : Hypertournament k V) (S : Set V) : Hypertournament k S where
  arcs := {a : List S | a.map Subtype.val ∈ T.arcs}
  arc_valid a ha :=
    ⟨(T.nodup_of_mem_arcs ha).of_map _, by simpa using T.length_of_mem_arcs ha⟩
  unique_arc A hA := by
    let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
    have hA' : A'.card = k := (Finset.card_map _).trans hA
    obtain ⟨b, ⟨hb, hmem_b⟩, huniq⟩ := T.unique_arc A' hA'
    have hbS : ∀ x ∈ b, x ∈ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp ((hmem_b x).mp hx)
      exact y.2
    let a : List S := b.pmap (fun x hx ↦ ⟨x, hx⟩) hbS
    have ha_map : a.map Subtype.val = b := by
      simp [a, List.map_pmap]
    refine ⟨a, ⟨show a.map Subtype.val ∈ T.arcs from ha_map.symm ▸ hb, fun y ↦ ?_⟩, ?_⟩
    · rw [← List.mem_map_of_injective (f := Subtype.val) Subtype.val_injective, ha_map, hmem_b]
      simp [A']
    · intro a' ⟨ha', hmem_a'⟩
      have ha'_eq : a'.map Subtype.val = b := by
        refine huniq (a'.map Subtype.val) ⟨ha', fun x ↦ ?_⟩
        simp only [List.mem_map, A', Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem_a' y).mp hy, hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem_a' y).mpr hy, hyx⟩⟩
      exact List.map_injective_iff.mpr Subtype.val_injective (ha'_eq.trans ha_map.symm)

/-- Definitional unfolding of `Hypertournament.induce`. -/
lemma induce_def (T : Hypertournament k V) (S : Set V) :
    (T.induce S).arcs = {a : List S | a.map Subtype.val ∈ T.arcs} := rfl

/-- Membership characterization for arcs of `T.induce S`. -/
@[simp] theorem mem_arcs_induce {T : Hypertournament k V} {S : Set V} {a : List S} :
    a ∈ (T.induce S).arcs ↔ a.map Subtype.val ∈ T.arcs := .rfl

/-- Arcs between `u` and `v` in `T.induce S` are precisely the lists whose image in `V` lies in
`T.arcsBetween u.1 v.1`. -/
theorem arcsBetween_induce (T : Hypertournament k V) (S : Set V) (u v : S) :
    (T.induce S).arcsBetween u v = (List.map Subtype.val) ⁻¹' T.arcsBetween u.1 v.1 := by
  ext a
  simp only [mem_arcsBetween, mem_arcs_induce, Set.mem_preimage]
  exact and_congr_right fun _ ↦ (precedes_map_iff Subtype.val_injective a u v).symm

/-- Transport a `k`-hypertournament along a vertex bijection `e : V ≃ W`. -/
@[expose] def mapEquiv (e : V ≃ W) (T : Hypertournament k V) : Hypertournament k W where
  arcs := List.map e '' T.arcs
  arc_valid := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(T.nodup_of_mem_arcs ha).map e.injective,
      (List.length_map _).trans (T.length_of_mem_arcs ha)⟩
  unique_arc S hS := by
    let S' : Finset V := S.map e.symm.toEmbedding
    have hS' : S'.card = k := (Finset.card_map _).trans hS
    obtain ⟨a, ⟨ha, hmem_a⟩, huniq⟩ := T.unique_arc S' hS'
    refine ⟨a.map e, ⟨⟨a, ha, rfl⟩, fun y ↦ ?_⟩, ?_⟩
    · simp only [List.mem_map]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, (hmem_a _).mpr ?_, e.apply_symm_apply y⟩⟩
      · obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp ((hmem_a x).mp hx)
        have : e.symm z = x := hzx
        rw [← hxy, ← this, e.apply_symm_apply]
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

/-- Definitional unfolding of `Hypertournament.mapEquiv`. -/
lemma mapEquiv_def (e : V ≃ W) (T : Hypertournament k V) :
    (T.mapEquiv e).arcs = List.map e '' T.arcs := rfl

/-- Membership characterization for arcs of `T.mapEquiv e`. -/
@[simp] theorem mem_arcs_mapEquiv (e : V ≃ W) (T : Hypertournament k V) (b : List W) :
    b ∈ (T.mapEquiv e).arcs ↔ b.map e.symm ∈ T.arcs := by
  refine ⟨?_, fun h ↦ ⟨b.map e.symm, h, by simp⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

/-- Arcs between `x` and `y` in `T.mapEquiv e` are the `e`-images of arcs between `e.symm x` and
`e.symm y` in `T`. -/
theorem arcsBetween_mapEquiv (e : V ≃ W) (T : Hypertournament k V) (x y : W) :
    (T.mapEquiv e).arcsBetween x y = List.map e '' T.arcsBetween (e.symm x) (e.symm y) := by
  ext b
  simp only [mem_arcsBetween, mem_arcs_mapEquiv, Set.mem_image]
  constructor
  · rintro ⟨hb, hpre⟩
    refine ⟨b.map e.symm, ⟨hb, ?_⟩, by simp⟩
    have h1 := hpre.map e.symm
    simpa using h1
  · rintro ⟨a, ⟨ha, hpre⟩, rfl⟩
    refine ⟨by simpa using ha, ?_⟩
    simpa using hpre.map e

/-- Transporting along the identity equivalence fixes `T`. -/
@[simp] theorem mapEquiv_refl (T : Hypertournament k V) : T.mapEquiv (.refl V) = T := by
  ext a
  simp

/-- Transporting along a composition of equivalences equals iterated transport. -/
theorem mapEquiv_trans (e₁ : V ≃ W) (e₂ : W ≃ U) (T : Hypertournament k V) :
    T.mapEquiv (e₁.trans e₂) = (T.mapEquiv e₁).mapEquiv e₂ := by
  ext c
  simp [List.map_map]

/-- The transitive (ordinal) `k`-hypertournament associated to a linear order `l` on `V`, whose
arcs are the `≤`-sorted lists of `k`-element finite subsets of `V`. -/
@[expose] def ofLinearOrder (l : LinearOrder V) (k : ℕ) : Hypertournament k V where
  arcs :=
    {a : List V | ∃ S : Finset V, S.card = k ∧
      a = @Finset.sort V S (fun x y ↦ @LE.le V l.toLE x y) l.toDecidableLE
        ⟨fun _ _ _ ↦ @le_trans V l.toPreorder _ _ _⟩
        ⟨fun _ _ ↦ @le_antisymm V l.toPartialOrder _ _⟩
        ⟨fun _ _ ↦ @le_total V l _ _⟩}
  arc_valid := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨Finset.sort_nodup S _, (Finset.length_sort _).trans hS⟩
  unique_arc S hS := by
    refine ⟨@Finset.sort V S (fun x y ↦ @LE.le V l.toLE x y) l.toDecidableLE
      ⟨fun _ _ _ ↦ @le_trans V l.toPreorder _ _ _⟩
      ⟨fun _ _ ↦ @le_antisymm V l.toPartialOrder _ _⟩
      ⟨fun _ _ ↦ @le_total V l _ _⟩,
      ⟨⟨S, hS, rfl⟩, fun x ↦ Finset.mem_sort _⟩, ?_⟩
    rintro _ ⟨⟨S', -, rfl⟩, hmem⟩
    have hSS' : S' = S := Finset.ext fun x ↦
      (Finset.mem_sort (r := fun a b ↦ @LE.le V l.toLE a b)).symm.trans (hmem x)
    rw [hSS']

/-- Definitional characterization of the arc set of `Hypertournament.ofLinearOrder`. -/
lemma ofLinearOrder_def [l : LinearOrder V] (k : ℕ) :
    (ofLinearOrder l k).arcs = {a : List V | ∃ S : Finset V, S.card = k ∧ a = S.sort} := rfl

/-- Membership characterization for arcs of `ofLinearOrder l k`: duplicate-free `≤`-strictly
increasing lists of length `k`. -/
theorem mem_arcs_ofLinearOrder [l : LinearOrder V] {k : ℕ} {a : List V} :
    a ∈ (ofLinearOrder l k).arcs ↔ a.Nodup ∧ a.length = k ∧ a.Pairwise (· < ·) := by
  rw [ofLinearOrder_def]
  refine ⟨?_, fun ⟨hnod, hlen, hp⟩ ↦ ⟨a.toFinset, ?_, ?_⟩⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.sort_nodup _, (S.length_sort _).trans hS, ?_⟩
    exact ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup _)).imp
      (fun h ↦ lt_of_le_of_ne h.1 h.2)
  · exact (List.toFinset_card_of_nodup hnod).trans hlen
  · have hperm : a.Perm a.toFinset.sort :=
      (List.perm_ext_iff_of_nodup hnod (a.toFinset.sort_nodup _)).mpr
        (fun x ↦ by simp)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
      (hp.imp fun h ↦ h.le) (a.toFinset.pairwise_sort _) hperm

/-- In `ofLinearOrder l k`, `u` precedes `v` in an arc `a` if and only if `u ∈ a`, `v ∈ a`, and
`u < v`. -/
theorem precedes_of_mem_arcs_ofLinearOrder [l : LinearOrder V] {k : ℕ} {a : List V}
    (ha : a ∈ (ofLinearOrder l k).arcs) {u v : V} :
    Precedes a u v ↔ u ∈ a ∧ v ∈ a ∧ u < v := by
  rw [ofLinearOrder_def] at ha
  rcases ha with ⟨S, _, rfl⟩
  refine ⟨fun hpre ↦ ⟨hpre.mem_left, hpre.mem_right, ?_⟩, fun ⟨hu, hv, huv⟩ ↦ ?_⟩
  · have hpair : List.Pairwise (· ≤ ·) [u, v] :=
      (S.pairwise_sort (· ≤ ·)).sublist ((precedes_iff _ u v).mp hpre)
    have hle : u ≤ v := List.pairwise_pair.mp hpair
    exact lt_of_le_of_ne hle (hpre.ne (S.sort_nodup _))
  · rcases precedes_or_precedes_of_nodup (S.sort_nodup _) hu hv huv.ne with h | h
    · exact h
    · have hpair : List.Pairwise (· ≤ ·) [v, u] :=
        (S.pairwise_sort (· ≤ ·)).sublist ((precedes_iff _ v u).mp h)
      exact absurd (List.pairwise_pair.mp hpair) (not_le_of_gt huv)

/-- Arcs between `u` and `v` in `ofLinearOrder l k` are empty unless `u < v`, in which case they
are all arcs containing both `u` and `v`. -/
@[simp] theorem arcsBetween_ofLinearOrder [l : LinearOrder V] (k : ℕ) (u v : V) :
    (ofLinearOrder l k).arcsBetween u v =
      if u < v then {a ∈ (ofLinearOrder l k).arcs | u ∈ a ∧ v ∈ a} else ∅ := by
  ext a
  split_ifs with huv
  · simp only [mem_arcsBetween, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, hpre⟩ ↦ ⟨ha, (precedes_of_mem_arcs_ofLinearOrder ha).mp hpre |>.1,
      (precedes_of_mem_arcs_ofLinearOrder ha).mp hpre |>.2.1⟩,
      fun ⟨ha, hu, hv⟩ ↦ ⟨ha, (precedes_of_mem_arcs_ofLinearOrder ha).mpr ⟨hu, hv, huv⟩⟩⟩
  · simp only [mem_arcsBetween, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hpre
    exact huv ((precedes_of_mem_arcs_ofLinearOrder ha).mp hpre).2.2

/-- The underlying `k`-uniform hypergraph of a hypertournament on a finite vertex type `V`, obtained
by forgetting arc orderings. -/
noncomputable def toUniformHypergraph [Fintype V] (T : Hypertournament k V) :
    TauCeti.UniformHypergraph k V := by
  classical
  exact
    { edges := T.finite_arcs.toFinset.image List.toFinset
      edge_card := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
        exact T.toFinset_card_of_mem_arcs (T.finite_arcs.mem_toFinset.mp ha) }

/-- Every hypertournament forgets to the complete `k`-uniform hypergraph on `V`. -/
@[simp] theorem toUniformHypergraph_eq_complete [Fintype V] (T : Hypertournament k V) :
    T.toUniformHypergraph = TauCeti.UniformHypergraph.complete k V := by
  classical
  ext e
  simp only [TauCeti.UniformHypergraph.mem_edges_complete]
  change e ∈ T.finite_arcs.toFinset.image List.toFinset ↔ e.card = k
  simp only [Finset.mem_image, Set.Finite.mem_toFinset]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact T.toFinset_card_of_mem_arcs ha
  · obtain ⟨a, ⟨ha, hae⟩, -⟩ := T.unique_arc_of_toFinset he
    exact ⟨a, ha, hae⟩

end Constructions

/-! ### 4. Tournament Bridge (`k = 2`) and Nontrivial Witnesses -/

section TournamentBridge

variable {V : Type*}

/-- The directed graph on `V` associated to a `2`-hypertournament `T`, with arc `(u, v)` whenever
`[u, v] ∈ T.arcs`. -/
@[expose] def toDigraph (T : Hypertournament 2 V) : Digraph V where
  Adj u v := [u, v] ∈ T.arcs

/-- Definitional unfolding of `Hypertournament.toDigraph`. -/
lemma toDigraph_def (T : Hypertournament 2 V) :
    T.toDigraph = ⟨fun u v ↦ [u, v] ∈ T.arcs⟩ := rfl

/-- Adjacency in `T.toDigraph` is membership of `[u, v]` in `T.arcs`. -/
@[simp, grind =] theorem toDigraph_adj (T : Hypertournament 2 V) (u v : V) :
    T.toDigraph.Adj u v ↔ [u, v] ∈ T.arcs := .rfl

/-- In a `2`-hypertournament `T`, `T.toDigraph.Adj u v` holds if and only if `T.arcsBetween u v`
is nonempty. -/
theorem toDigraph_adj_iff_arcsBetween_nonempty (T : Hypertournament 2 V) (u v : V) :
    T.toDigraph.Adj u v ↔ (T.arcsBetween u v).Nonempty := by
  refine ⟨fun huv ↦ ⟨[u, v], huv, (precedes_iff [u, v] u v).mpr (List.Sublist.refl _)⟩, ?_⟩
  rintro ⟨a, ha, hpre⟩
  have hlen : a.length = 2 := T.length_of_mem_arcs ha
  have hsub : [u, v] <+ a := (precedes_iff a u v).mp hpre
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hxy : [u, v] = [x, y] := List.Sublist.eq_of_length hsub (by simp)
    rw [toDigraph_adj, hxy]
    exact ha
  · simp at hlen

private lemma pair_list_eq_or_swap {a : List V} {u v : V} (hnod : a.Nodup) (hlen : a.length = 2)
    (hu : u ∈ a) (hv : v ∈ a) (hne : u ≠ v) : a = [u, v] ∨ a = [v, u] := by
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hxy : x ≠ y := by simpa using hnod
    have hux : u = x ∨ u = y := by simpa using hu
    have hvx : v = x ∨ v = y := by simpa using hv
    rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
    · exact absurd rfl hne
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hne
  · simp at hlen

/-- The digraph `T.toDigraph` of any `2`-hypertournament `T` is a tournament. -/
theorem isTournament_toDigraph (T : Hypertournament 2 V) : T.toDigraph.IsTournament := by
  classical
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ?_⟩
  · have hnod : ([v, v] : List V).Nodup := T.nodup_of_mem_arcs hv
    simp at hnod
  · rw [toDigraph_adj, toDigraph_adj]
    refine ⟨fun huv hvu ↦ ?_, fun hnot ↦ ?_⟩
    · have heq : [u, v] = [v, u] :=
        T.eq_of_mem_iff huv hvu fun x ↦ by simp [or_comm]
      exact hne (List.cons.inj heq).1
    · have hScard : ({u, v} : Finset V).card = 2 := Finset.card_pair hne
      obtain ⟨a, ⟨ha, hmem⟩, -⟩ := T.unique_arc {u, v} hScard
      have hu : u ∈ a := (hmem u).mpr (by simp)
      have hv : v ∈ a := (hmem v).mpr (by simp)
      rcases pair_list_eq_or_swap (T.nodup_of_mem_arcs ha) (T.length_of_mem_arcs ha)
          hu hv hne with rfl | rfl
      · exact ha
      · exact (hnot ha).elim

/-- Reversing a `2`-hypertournament reverses its underlying tournament digraph. -/
@[simp] theorem toDigraph_reverse (T : Hypertournament 2 V) :
    T.reverse.toDigraph = T.toDigraph.reverse := by
  ext u v
  simp [toDigraph_adj, mem_arcs_reverse, Digraph.reverse_adj]

/-- Canonical equivalence between `2`-hypertournaments on `V` and tournaments on `V`. -/
noncomputable def equivTournament (V : Type*) :
    Hypertournament 2 V ≃ {D : Digraph V // D.IsTournament} where
  toFun T := ⟨T.toDigraph, T.isTournament_toDigraph⟩
  invFun D :=
    { arcs := {a : List V | ∃ u v : V, D.1.Adj u v ∧ a = [u, v]}
      arc_valid := by
        rintro a ⟨u, v, huv, rfl⟩
        exact ⟨by simp [D.2.isLoopless.ne_of_adj huv], rfl⟩
      unique_arc S hS := by
        classical
        obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hS
        rcases D.2.adj_or_adj hne with huv | hvu
        · refine ⟨[u, v], ⟨⟨u, v, huv, rfl⟩, fun x ↦ by simp⟩, ?_⟩
          rintro _ ⟨⟨x, y, hxy, rfl⟩, hmem⟩
          rcases pair_list_eq_or_swap (by simp [D.2.isLoopless.ne_of_adj hxy]) rfl
              ((hmem u).mpr (by simp)) ((hmem v).mpr (by simp)) hne with heq | heq
          · exact heq
          · have : x = v ∧ y = u := by simpa using heq
            exact (D.2.isOriented.not_adj_symm huv (this.1 ▸ this.2 ▸ hxy)).elim
        · refine ⟨[v, u], ⟨⟨v, u, hvu, rfl⟩, fun x ↦ by simp [or_comm]⟩, ?_⟩
          rintro _ ⟨⟨x, y, hxy, rfl⟩, hmem⟩
          rcases pair_list_eq_or_swap (by simp [D.2.isLoopless.ne_of_adj hxy]) rfl
              ((hmem u).mpr (by simp)) ((hmem v).mpr (by simp)) hne with heq | heq
          · have : x = u ∧ y = v := by simpa using heq
            exact (D.2.isOriented.not_adj_symm hvu (this.1 ▸ this.2 ▸ hxy)).elim
          · exact heq }
  left_inv T := by
    ext a
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact huv
    · have hlen : a.length = 2 := T.length_of_mem_arcs ha
      rcases a with _ | ⟨u, _ | ⟨v, _ | ⟨w, ws⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · exact ⟨u, v, ha, rfl⟩
      · simp at hlen
  right_inv D := by
    ext u v
    simp only [toDigraph_adj, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ⟨u, v, h, rfl⟩⟩
    rintro ⟨x, y, hxy, heq⟩
    rcases List.cons.inj heq with ⟨rfl, heq2⟩
    rcases List.cons.inj heq2 with ⟨rfl, _⟩
    exact hxy

/-- Adjacency in `equivTournament V T` agrees with `[u, v] ∈ T.arcs`. -/
@[simp] theorem equivTournament_apply_adj (T : Hypertournament 2 V) (u v : V) :
    (equivTournament V T).1.Adj u v ↔ [u, v] ∈ T.arcs := .rfl

/-- Arc membership for `[u, v]` in `(equivTournament V).symm D` agrees with `D.1.Adj u v`. -/
@[simp] theorem equivTournament_symm_adj (D : {D : Digraph V // D.IsTournament}) (u v : V) :
    [u, v] ∈ ((equivTournament V).symm D).arcs ↔ D.1.Adj u v := by
  have heq : (equivTournament V ((equivTournament V).symm D)).1 = D.1 :=
    congrArg Subtype.val ((equivTournament V).apply_symm_apply D)
  rw [← equivTournament_apply_adj ((equivTournament V).symm D) u v, heq]

/- Nontrivial positive witness on `Fin 4`: the ordinal `3`-hypertournament on `Fin 4` has `4`
arcs, `(T.arcsBetween 0 1).ncard + (T.arcsBetween 1 0).ncard = 2`, and directional asymmetry
`[0, 1, 2] ∈ T.arcsBetween 0 1` while `T.arcsBetween 1 0 = ∅`. -/
example :
    let T : Hypertournament 3 (Fin 4) := ofLinearOrder inferInstance 3
    T.arcs.ncard = 4 ∧
      (T.arcsBetween 0 1).ncard + (T.arcsBetween 1 0).ncard = 2 ∧
      [0, 1, 2] ∈ T.arcsBetween 0 1 ∧
      T.arcsBetween 1 0 = ∅ := by
  let T : Hypertournament 3 (Fin 4) := ofLinearOrder inferInstance 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [T.ncard_arcs, Fintype.card_fin]
    decide
  · have hsum := T.ncard_arcsBetween_add_symm (by decide) (by decide : (0 : Fin 4) ≠ 1)
    rw [Fintype.card_fin] at hsum
    exact hsum
  · have hmem_arcs : [0, 1, 2] ∈ T.arcs :=
      mem_arcs_ofLinearOrder.mpr (by decide)
    refine ⟨hmem_arcs, (precedes_of_mem_arcs_ofLinearOrder hmem_arcs).mpr ⟨by simp, by simp, ?_⟩⟩
    decide
  · simp

/- Nontrivial negative and cyclic witnesses on `Fin 3`: no `2`-hypertournament on `Fin 3` has
empty arc set, and `Digraph.cycTournamentFinThree` induces a `2`-hypertournament on `Fin 3`
distinct from `ofLinearOrder`. -/
example :
    (∀ T : Hypertournament 2 (Fin 3), T.arcs ≠ ∅) ∧
      ∃ T : Hypertournament 2 (Fin 3),
        [0, 1] ∈ T.arcs ∧ [1, 2] ∈ T.arcs ∧ [2, 0] ∈ T.arcs ∧
          T ≠ ofLinearOrder inferInstance 2 := by
  refine ⟨fun T h ↦ ?_, ?_⟩
  · have hc := T.ncard_arcs
    rw [h, Set.ncard_empty, Fintype.card_fin] at hc
    simp at hc
  · let T : Hypertournament 2 (Fin 3) :=
      (equivTournament (Fin 3)).symm
        ⟨Digraph.cycTournamentFinThree, Digraph.isTournament_cycTournamentFinThree⟩
    refine ⟨T, ?_, ?_, ?_, fun heq ↦ ?_⟩
    · exact (equivTournament_symm_adj _ 0 1).mpr (by simp)
    · exact (equivTournament_symm_adj _ 1 2).mpr (by simp)
    · exact (equivTournament_symm_adj _ 2 0).mpr (by simp)
    · have hmem : [2, 0] ∈ (ofLinearOrder (inferInstance : LinearOrder (Fin 3)) 2).arcs := by
        rw [← heq]
        exact (equivTournament_symm_adj _ 2 0).mpr (by simp)
      have hlt : (2 : Fin 3) < 0 :=
        ((precedes_of_mem_arcs_ofLinearOrder hmem).mp
          ((precedes_iff [2, 0] 2 0).mpr (List.Sublist.refl _))).2.2
      revert hlt
      decide

end TournamentBridge
end Hypertournament

end PaperLib
