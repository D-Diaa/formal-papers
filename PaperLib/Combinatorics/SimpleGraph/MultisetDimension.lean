module

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Filter

/-!
# Multiset Metric Dimension and Distance Degree Injectivity of Simple Graphs

This module develops multiset distance representations, multiset resolving sets, the extended
multiset metric dimension `SimpleGraph.multisetDim`, distance degree sequences and distance degree
injectivity (Bloom--Kennedy--Quintas), and concrete non-vacuity and separation witnesses on
canonical `Mathlib` `SimpleGraph` carriers:

1. **Multiset distance representations**: `SimpleGraph.multisetRep` (in `Multiset ℕ∞`) and
   `SimpleGraph.natMultisetRep` (in `Multiset ℕ`), with `@[simp, grind =]` evaluation rules on
   `∅` and `{s}`, cardinality preservation, zero-distance membership, multiplicity counts as
   filtered-finset cardinalities, and connected `ℕ`-to-`ℕ∞` cast bridges.
2. **Multiset metric generators and `multisetDim`**: `SimpleGraph.IsMultisetMetricGenerator`
   (via `Set.encard` of distance fibers, valid for arbitrary infinite vertex sets and resolving
   sets) and `SimpleGraph.multisetDim : ℕ∞`, with multiset-injectivity characterizations on finite
   sets, the implication to ordinary metric generators (`metricDim ≤ multisetDim`), impossibility
   of `∅` (on `[Nontrivial V]`) and `2`-element multiset resolving sets (`multisetDim ≠ 2`),
   attainment of finite `multisetDim`, characterization of `multisetDim = ⊤`, and
   graph-isomorphism invariance.
3. **Distance degree sequences and distance degree injectivity**: `SimpleGraph.distDegreeCount`
   and `SimpleGraph.IsDistanceDegreeInjective`, proving equivalence with `Set.univ` being a
   multiset metric generator, connected `dist` and `Finset.card` characterizations,
   characterization of `multisetDim = Fintype.card V`, triviality of the automorphism group of
   any distance degree injective graph, and non-existence of finite nontrivial distance degree
   injective graphs of diameter at most `2`.
4. **Non-vacuity and separation witnesses**: `pathGraph 2` ($K_2$) has `multisetDim = 1` via `{0}`
   while `Set.univ` fails to multiset-resolve (demonstrating non-monotonicity under supersets),
   `completeGraph (Fin 3)` ($K_3$) has `multisetDim = ⊤`, and `pathGraph 4` ($P_4$) is resolved
   by `{0}` with `multisetDim = 1`.

## Main declarations

* `SimpleGraph.multisetRep`, `SimpleGraph.natMultisetRep`,
  `SimpleGraph.IsMultisetMetricGenerator`, `SimpleGraph.multisetDim`.
* `SimpleGraph.isMultisetMetricGenerator_finset_iff_injective`,
  `SimpleGraph.IsMultisetMetricGenerator.isMetricGenerator`,
  `SimpleGraph.not_isMultisetMetricGenerator_pair`, `SimpleGraph.multisetDim_ne_two`,
  `SimpleGraph.metricDim_le_multisetDim`, `SimpleGraph.Iso.multisetDim_eq`.
* `SimpleGraph.distDegreeCount`, `SimpleGraph.IsDistanceDegreeInjective`,
  `SimpleGraph.isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective`,
  `SimpleGraph.multisetDim_eq_card_iff`, `SimpleGraph.IsDistanceDegreeInjective.eq_of_iso_self`,
  `SimpleGraph.not_isDistanceDegreeInjective_of_edist_le_two`.
-/

public section

namespace SimpleGraph

/-! ### Multiset distance representations -/

section MultisetRep

variable {V : Type*}

/-- The extended-distance multiset representation of `x` with respect to a finite vertex subset
`S : Finset V`, formed by the multiset of `G.edist x s` for `s ∈ S`. -/
noncomputable def multisetRep (G : SimpleGraph V) (S : Finset V) (x : V) : Multiset ℕ∞ :=
  S.val.map (G.edist x)

/-- Definitional expansion of `SimpleGraph.multisetRep`. -/
theorem multisetRep_def (G : SimpleGraph V) (S : Finset V) (x : V) :
    G.multisetRep S x = S.val.map (G.edist x) := by
  rw [multisetRep]

/-- Evaluation of `SimpleGraph.multisetRep` on the empty finset. -/
@[simp, grind =] theorem multisetRep_empty (G : SimpleGraph V) (x : V) :
    G.multisetRep ∅ x = 0 := by
  rw [multisetRep_def]; rfl

/-- Evaluation of `SimpleGraph.multisetRep` on a singleton finset `{s}`. -/
@[simp, grind =] theorem multisetRep_singleton (G : SimpleGraph V) (s x : V) :
    G.multisetRep {s} x = {G.edist x s} := by
  rw [multisetRep_def]; rfl

/-- The cardinality of `G.multisetRep S x` equals `S.card`. -/
@[simp, grind =] theorem card_multisetRep (G : SimpleGraph V) (S : Finset V) (x : V) :
    (G.multisetRep S x).card = S.card := by
  simp [multisetRep_def]

/-- Zero belongs to `G.multisetRep S x` if and only if `x ∈ S`. -/
theorem zero_mem_multisetRep_iff {G : SimpleGraph V} {S : Finset V} {x : V} :
    (0 : ℕ∞) ∈ G.multisetRep S x ↔ x ∈ S := by
  rw [multisetRep_def, Multiset.mem_map]
  exact ⟨fun ⟨s, hs, h0⟩ ↦ (edist_eq_zero_iff.mp h0) ▸ hs,
    fun hx ↦ ⟨x, Finset.mem_def.mp hx, edist_self⟩⟩

/-- Multiplicity of `d : ℕ∞` in `G.multisetRep S x` equals the cardinality of
`S.filter fun s ↦ G.edist x s = d`. -/
theorem count_multisetRep_eq_card_filter (G : SimpleGraph V) (S : Finset V) (x : V)
    (d : ℕ∞) :
    (G.multisetRep S x).count d = (S.filter fun s ↦ G.edist x s = d).card := by
  rw [multisetRep_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun s _ ↦ ?_)
  exact eq_comm

/-- The natural-number-distance multiset representation of `x` with respect to a finite vertex
subset `S : Finset V`, formed by the multiset of `G.dist x s` for `s ∈ S`. -/
noncomputable def natMultisetRep (G : SimpleGraph V) (S : Finset V) (x : V) : Multiset ℕ :=
  S.val.map (G.dist x)

/-- Definitional expansion of `SimpleGraph.natMultisetRep`. -/
theorem natMultisetRep_def (G : SimpleGraph V) (S : Finset V) (x : V) :
    G.natMultisetRep S x = S.val.map (G.dist x) := by
  rw [natMultisetRep]

/-- Evaluation of `SimpleGraph.natMultisetRep` on the empty finset. -/
@[simp, grind =] theorem natMultisetRep_empty (G : SimpleGraph V) (x : V) :
    G.natMultisetRep ∅ x = 0 := by
  rw [natMultisetRep_def]; rfl

/-- Evaluation of `SimpleGraph.natMultisetRep` on a singleton finset `{s}`. -/
@[simp, grind =] theorem natMultisetRep_singleton (G : SimpleGraph V) (s x : V) :
    G.natMultisetRep {s} x = {G.dist x s} := by
  rw [natMultisetRep_def]; rfl

/-- The cardinality of `G.natMultisetRep S x` equals `S.card`. -/
@[simp, grind =] theorem card_natMultisetRep (G : SimpleGraph V) (S : Finset V) (x : V) :
    (G.natMultisetRep S x).card = S.card := by
  simp [natMultisetRep_def]

/-- Multiplicity of `d : ℕ` in `G.natMultisetRep S x` equals the cardinality of
`S.filter fun s ↦ G.dist x s = d`. -/
theorem count_natMultisetRep_eq_card_filter (G : SimpleGraph V) (S : Finset V) (x : V)
    (d : ℕ) :
    (G.natMultisetRep S x).count d = (S.filter fun s ↦ G.dist x s = d).card := by
  rw [natMultisetRep_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun s _ ↦ ?_)
  exact eq_comm

/-- On a connected graph, `G.multisetRep S x` is the image of `G.natMultisetRep S x` under the
canonical embedding `Nat.cast : ℕ → ℕ∞`. -/
theorem Connected.multisetRep_eq_map_natMultisetRep {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (x : V) :
    G.multisetRep S x = (G.natMultisetRep S x).map Nat.cast := by
  rw [multisetRep_def, natMultisetRep_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ ↦ ((hconn x s).coe_dist_eq_edist).symm

/-- On a connected graph, equality of extended multiset representations coincides with equality of
natural-number multiset representations. -/
theorem Connected.multisetRep_eq_iff_natMultisetRep {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) {x y : V} :
    G.multisetRep S x = G.multisetRep S y ↔ G.natMultisetRep S x = G.natMultisetRep S y := by
  rw [hconn.multisetRep_eq_map_natMultisetRep, hconn.multisetRep_eq_map_natMultisetRep]
  refine ⟨fun h ↦ Multiset.ext.mpr fun d ↦ ?_, fun h ↦ congrArg (Multiset.map Nat.cast) h⟩
  have hcount := congrArg (Multiset.count (d : ℕ∞)) h
  rwa [Multiset.count_map_eq_count' Nat.cast _ Nat.cast_injective,
    Multiset.count_map_eq_count' Nat.cast _ Nat.cast_injective] at hcount

end MultisetRep

/-! ### Multiset metric generators and multiset metric dimension -/

section MultisetDimension

variable {V W : Type*}

/-- A vertex subset `S : Set V` is a *multiset metric generator* (or *multiset resolving set*) of
`G` if for every pair of distinct vertices `x ≠ y`, some extended distance value `d : ℕ∞` occurs
with different cardinalities (measured in `ℕ∞` via `Set.encard`) among `{s ∈ S | G.edist x s = d}`
and `{s ∈ S | G.edist y s = d}`. -/
def IsMultisetMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y →
    ∃ d : ℕ∞, (S ∩ {s | G.edist x s = d}).encard ≠ (S ∩ {s | G.edist y s = d}).encard

/-- Definitional expansion of `SimpleGraph.IsMultisetMetricGenerator`. -/
theorem isMultisetMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsMultisetMetricGenerator S ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        ∃ d : ℕ∞, (S ∩ {s | G.edist x s = d}).encard ≠ (S ∩ {s | G.edist y s = d}).encard := by
  rw [IsMultisetMetricGenerator]

/-- Contrapositive characterization of `SimpleGraph.IsMultisetMetricGenerator`: vertices with
identical distance-fiber cardinalities on `S` for all `d : ℕ∞` must coincide. -/
theorem isMultisetMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMultisetMetricGenerator S ↔
      ∀ ⦃x y : V⦄,
        (∀ d : ℕ∞, (S ∩ {s | G.edist x s = d}).encard = (S ∩ {s | G.edist y s = d}).encard) →
          x = y := by
  rw [isMultisetMetricGenerator_def]
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨d, hd⟩ := h hne; hd (hxy d),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

private lemma encard_inter_eq_count_multisetRep (G : SimpleGraph V) (S : Finset V) (x : V)
    (d : ℕ∞) :
    ((S : Set V) ∩ {s | G.edist x s = d}).encard = ((G.multisetRep S x).count d : ℕ∞) := by
  have hset : ((S : Set V) ∩ {s | G.edist x s = d}) =
      ((S.filter fun s ↦ G.edist x s = d : Finset V) : Set V) := by
    ext s; simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard, count_multisetRep_eq_card_filter]

/-- A finite subset `S : Finset V` is a multiset metric generator if and only if
`G.multisetRep S` is injective. -/
theorem isMultisetMetricGenerator_finset_iff_injective (G : SimpleGraph V) (S : Finset V) :
    G.IsMultisetMetricGenerator (S : Set V) ↔ Function.Injective (G.multisetRep S) := by
  rw [isMultisetMetricGenerator_iff]
  refine forall₂_congr fun x y ↦ imp_congr ?_ Iff.rfl
  simp_rw [encard_inter_eq_count_multisetRep, Nat.cast_injective.eq_iff, ← Multiset.ext]

/-- On a connected graph, a finite subset `S : Finset V` is a multiset metric generator if and
only if `G.natMultisetRep S` is injective. -/
theorem Connected.isMultisetMetricGenerator_finset_iff_injective_nat {G : SimpleGraph V}
    (hconn : G.Connected) (S : Finset V) :
    G.IsMultisetMetricGenerator (S : Set V) ↔ Function.Injective (G.natMultisetRep S) := by
  rw [isMultisetMetricGenerator_finset_iff_injective]
  exact forall₂_congr fun _ _ ↦ imp_congr (hconn.multisetRep_eq_iff_natMultisetRep S) Iff.rfl

/-- Every multiset metric generator of `G` is in particular an ordinary metric generator. -/
theorem IsMultisetMetricGenerator.isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMultisetMetricGenerator S) : G.IsMetricGenerator S := by
  intro x y hxy
  obtain ⟨d, hd⟩ := hS hxy
  by_contra hnot
  push Not at hnot
  apply hd
  congr 1
  ext s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun hs ↦ by
    rw [edist_comm (u := x) (v := s), edist_comm (u := y) (v := s), hnot s hs]

/-- On a nontrivial vertex type, the empty set is never a multiset metric generator. -/
theorem not_isMultisetMetricGenerator_empty [Nontrivial V] (G : SimpleGraph V) :
    ¬ G.IsMultisetMetricGenerator (∅ : Set V) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨v, hv, -⟩ := h.isMetricGenerator hxy
  exact hv

/-- No two-element vertex set `{a, b}` (with `a ≠ b`) is ever a multiset metric generator. -/
theorem not_isMultisetMetricGenerator_pair {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    ¬ G.IsMultisetMetricGenerator ({a, b} : Set V) := by
  classical
  intro h
  have hcoe : (({a, b} : Finset V) : Set V) = ({a, b} : Set V) := by simp
  have hinj := (isMultisetMetricGenerator_finset_iff_injective G {a, b}).mp (hcoe ▸ h)
  apply hab
  apply hinj
  rw [multisetRep_def, multisetRep_def, Finset.insert_val_of_notMem (by simp [hab]),
    Finset.singleton_val]
  simp only [Multiset.map_cons, Multiset.map_singleton, edist_self,
    edist_comm (u := b) (v := a)]
  rw [← Multiset.cons_zero (G.edist a b), ← Multiset.cons_zero (0 : ℕ∞)]
  exact Multiset.cons_swap 0 (G.edist a b) 0

/-- No two-element finset `S : Finset V` is ever a multiset metric generator. -/
theorem not_isMultisetMetricGenerator_finset_card_two {G : SimpleGraph V} {S : Finset V}
    (hS : S.card = 2) : ¬ G.IsMultisetMetricGenerator (S : Set V) := by
  classical
  obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hS
  rw [hEq]
  simpa using not_isMultisetMetricGenerator_pair (G := G) hab

/-- The *multiset metric dimension* `G.multisetDim : ℕ∞` of a simple graph `G`, defined as the
infimum in `ℕ∞` of cardinalities of finite multiset metric generators of `G` (equal to `⊤` when no
finite multiset metric generator exists). -/
noncomputable def multisetDim (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ S : Finset V, (S.card : ℕ∞) = k ∧ G.IsMultisetMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.multisetDim`. -/
theorem multisetDim_def (G : SimpleGraph V) :
    G.multisetDim =
      sInf {k : ℕ∞ | ∃ S : Finset V, (S.card : ℕ∞) = k ∧
        G.IsMultisetMetricGenerator (S : Set V)} := by
  rw [multisetDim]

/-- Any finite multiset metric generator `S` yields the upper bound `G.multisetDim ≤ S.card`. -/
theorem multisetDim_le_of_isMultisetMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMultisetMetricGenerator (S : Set V)) : G.multisetDim ≤ S.card := by
  rw [multisetDim_def]
  exact sInf_le ⟨S, rfl, hS⟩

/-- Whenever `G.multisetDim ≠ ⊤`, there exists a finite multiset metric generator of cardinality
`G.multisetDim`. -/
theorem exists_finset_card_eq_multisetDim_of_ne_top {G : SimpleGraph V}
    (h : G.multisetDim ≠ ⊤) :
    ∃ S : Finset V, (S.card : ℕ∞) = G.multisetDim ∧ G.IsMultisetMetricGenerator (S : Set V) := by
  let s : Set ℕ∞ :=
    {k : ℕ∞ | ∃ S : Finset V, (S.card : ℕ∞) = k ∧ G.IsMultisetMetricGenerator (S : Set V)}
  have hsne : s.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    exact h (by rw [multisetDim_def]; change sInf s = ⊤; rw [h0, sInf_empty])
  rw [multisetDim_def]
  exact csInf_mem hsne

/-- A graph has `G.multisetDim = ⊤` if and only if it admits no finite multiset metric
generator. -/
theorem multisetDim_eq_top_iff {G : SimpleGraph V} :
    G.multisetDim = ⊤ ↔ ∀ S : Finset V, ¬ G.IsMultisetMetricGenerator (S : Set V) := by
  refine ⟨fun h S hS ↦ ?_, fun h ↦ ?_⟩
  · have hle := multisetDim_le_of_isMultisetMetricGenerator hS
    rw [h, top_le_iff] at hle
    exact ENat.natCast_ne_top S.card hle
  · rw [multisetDim_def]
    have hempty :
        {k : ℕ∞ | ∃ S : Finset V, (S.card : ℕ∞) = k ∧ G.IsMultisetMetricGenerator (S : Set V)} =
          ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S _ hS
      exact h S hS
    rw [hempty, sInf_empty]

/-- If `G.multisetDim ≠ ⊤` on a finite graph, then `G.multisetDim ≤ Fintype.card V`. -/
theorem multisetDim_le_card_of_ne_top [Fintype V] {G : SimpleGraph V}
    (h : G.multisetDim ≠ ⊤) : G.multisetDim ≤ Fintype.card V := by
  obtain ⟨S, hcard, _⟩ := G.exists_finset_card_eq_multisetDim_of_ne_top h
  rw [← hcard]
  exact Nat.cast_le.mpr (Finset.card_le_univ S)

/-- Every graph on a nontrivial vertex type satisfies `1 ≤ G.multisetDim`. -/
theorem one_le_multisetDim_of_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.multisetDim := by
  rw [multisetDim_def]
  refine le_sInf ?_
  rintro k ⟨S, rfl, hS⟩
  have hne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    exact G.not_isMultisetMetricGenerator_empty (by simpa using hS)
  exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)

/-- No graph ever has multiset metric dimension equal to `2`. -/
theorem multisetDim_ne_two (G : SimpleGraph V) : G.multisetDim ≠ 2 := by
  intro h
  have hne : G.multisetDim ≠ ⊤ := by rw [h]; simp
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_multisetDim_of_ne_top hne
  rw [h] at hcard
  have hcard2 : S.card = 2 := Nat.cast_injective hcard
  exact not_isMultisetMetricGenerator_finset_card_two hcard2 hS

/-- The ordinary metric dimension is at most the multiset metric dimension (in `ℕ∞`). -/
theorem metricDim_le_multisetDim (G : SimpleGraph V) :
    (G.metricDim : ℕ∞) ≤ G.multisetDim := by
  by_cases htop : G.multisetDim = ⊤
  · simp [htop]
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_multisetDim_of_ne_top htop
    rw [← hcard, Nat.cast_le]
    exact metricDim_le_of_isMetricGenerator hS.isMetricGenerator

/-- Graph isomorphisms preserve multiset metric generators. -/
theorem Iso.isMultisetMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {S : Set V} :
    H.IsMultisetMetricGenerator (f '' S) ↔ G.IsMultisetMetricGenerator S := by
  have himg (x : V) (d : ℕ∞) :
      ((f '' S) ∩ {t | H.edist (f x) t = d}).encard = (S ∩ {s | G.edist x s = d}).encard := by
    have hset : f '' (S ∩ {s | G.edist x s = d}) = (f '' S) ∩ {t | H.edist (f x) t = d} := by
      ext t
      constructor
      · rintro ⟨s, ⟨hs, hsd⟩, rfl⟩
        exact ⟨Set.mem_image_of_mem f hs, by simpa [f.edist_eq] using hsd⟩
      · rintro ⟨⟨s, hs, rfl⟩, htd⟩
        exact ⟨s, ⟨hs, by simpa [f.edist_eq] using htd⟩, rfl⟩
    rw [← hset, f.injective.encard_image]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨d, hd⟩ := h (f.injective.ne hxy)
    exact ⟨d, by simpa [himg] using hd⟩
  · obtain ⟨d, hd⟩ := h (f.symm.injective.ne hxy)
    refine ⟨d, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, himg, himg]
    exact hd

/-- Graph isomorphisms preserve multiset metric dimension. -/
theorem Iso.multisetDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.multisetDim = H.multisetDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, by rw [Finset.card_image_of_injective S f.injective],
      by rw [Finset.coe_image]; exact f.isMultisetMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, by rw [Finset.card_image_of_injective T f.symm.injective],
      by rw [Finset.coe_image]; exact f.symm.isMultisetMetricGenerator_iff.mpr hT⟩

end MultisetDimension

/-! ### Distance degree sequences and distance degree injectivity -/

section DistanceDegreeInjective

variable {V W : Type*}

/-- The distance-`i` count `G.distDegreeCount v i` of a vertex `v` in `G`, defined as the
extended cardinality `{w : V | G.edist v w = i}.encard`. -/
noncomputable def distDegreeCount (G : SimpleGraph V) (v : V) (i : ℕ∞) : ℕ∞ :=
  {w : V | G.edist v w = i}.encard

/-- Definitional expansion of `SimpleGraph.distDegreeCount`. -/
theorem distDegreeCount_def (G : SimpleGraph V) (v : V) (i : ℕ∞) :
    G.distDegreeCount v i = {w : V | G.edist v w = i}.encard := by
  rw [distDegreeCount]

/-- At distance `0`, every vertex has distance-degree count equal to `1`. -/
@[simp, grind =] theorem distDegreeCount_zero (G : SimpleGraph V) (v : V) :
    G.distDegreeCount v 0 = 1 := by
  have hset : {w : V | G.edist v w = 0} = {v} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, edist_eq_zero_iff, eq_comm]
  rw [distDegreeCount_def, hset, Set.encard_singleton]

/-- Graph isomorphisms preserve distance-degree counts. -/
@[simp] theorem Iso.distDegreeCount_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) (i : ℕ∞) :
    H.distDegreeCount (f v) i = G.distDegreeCount v i := by
  have hset : f '' {w : V | G.edist v w = i} = {u : W | H.edist (f v) u = i} := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [f.edist_eq] using hw
    · intro hu
      refine ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      rw [Set.mem_ofPred_eq, ← f.edist_eq v (f.symm u), f.apply_symm_apply u]
      exact hu
  rw [distDegreeCount_def, distDegreeCount_def, ← hset, f.injective.encard_image]

/-- A simple graph `G` is *distance degree injective* (`DDI`, Bloom--Kennedy--Quintas) if
distinct vertices have distinct distance degree sequences `G.distDegreeCount`. -/
def IsDistanceDegreeInjective (G : SimpleGraph V) : Prop :=
  Function.Injective G.distDegreeCount

/-- Definitional expansion of `SimpleGraph.IsDistanceDegreeInjective`. -/
theorem isDistanceDegreeInjective_def (G : SimpleGraph V) :
    G.IsDistanceDegreeInjective ↔ Function.Injective G.distDegreeCount := by
  rw [IsDistanceDegreeInjective]

/-- Elementwise characterization of `SimpleGraph.IsDistanceDegreeInjective`. -/
theorem isDistanceDegreeInjective_iff (G : SimpleGraph V) :
    G.IsDistanceDegreeInjective ↔
      ∀ ⦃u v : V⦄, (∀ i : ℕ∞, G.distDegreeCount u i = G.distDegreeCount v i) → u = v :=
  forall₂_congr fun _ _ ↦ imp_congr funext_iff Iff.rfl

/-- The full vertex set `Set.univ` is a multiset metric generator if and only if `G` is distance
degree injective. -/
theorem isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective (G : SimpleGraph V) :
    G.IsMultisetMetricGenerator (Set.univ : Set V) ↔ G.IsDistanceDegreeInjective := by
  rw [isMultisetMetricGenerator_iff, isDistanceDegreeInjective_iff]
  simp [distDegreeCount_def]

/-- On a connected graph, distance degree injectivity can be tested using natural-number
distances `G.dist` and `ℕ`-indexed fibers. -/
theorem Connected.isDistanceDegreeInjective_iff_dist {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsDistanceDegreeInjective ↔
      ∀ ⦃u v : V⦄,
        (∀ i : ℕ, {w : V | G.dist u w = i}.encard = {w : V | G.dist v w = i}.encard) →
          u = v := by
  rw [isDistanceDegreeInjective_iff]
  refine forall₂_congr fun u v ↦ imp_congr ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ Iff.rfl
  · have hEq (x : V) : {w : V | G.dist x w = i} = {w : V | G.edist x w = (i : ℕ∞)} := by
      ext w
      simp [← (hconn x w).coe_dist_eq_edist]
    simpa [distDegreeCount_def, hEq] using h (i : ℕ∞)
  · cases i with
    | top =>
      have htop (x : V) : {w : V | G.edist x w = ⊤} = ∅ := by
        ext w
        simp [← (hconn x w).coe_dist_eq_edist]
      simp [distDegreeCount_def, htop]
    | coe n =>
      have hEq (x : V) : {w : V | G.edist x w = (n : ℕ∞)} = {w : V | G.dist x w = n} := by
        ext w
        simp [← (hconn x w).coe_dist_eq_edist]
      simpa [distDegreeCount_def, hEq] using h n

/-- On a finite connected graph, distance degree injectivity holds if and only if distinct
vertices have distinct `Finset.card` distance-level profiles for `G.dist`. -/
theorem Connected.isDistanceDegreeInjective_iff_finsetCard [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsDistanceDegreeInjective ↔
      ∀ ⦃u v : V⦄,
        (∀ i : ℕ,
          (Finset.univ.filter fun w : V ↦ G.dist u w = i).card =
            (Finset.univ.filter fun w : V ↦ G.dist v w = i).card) →
          u = v := by
  rw [hconn.isDistanceDegreeInjective_iff_dist]
  refine forall₂_congr fun u v ↦ imp_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  have hcoe (x : V) :
      {w : V | G.dist x w = i} = ((Finset.univ.filter fun w : V ↦ G.dist x w = i : Finset V) :
        Set V) := by
    ext w; simp
  rw [hcoe u, hcoe v, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_inj]

/-- Graph isomorphisms preserve distance degree injectivity. -/
theorem Iso.isDistanceDegreeInjective_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.IsDistanceDegreeInjective ↔ H.IsDistanceDegreeInjective := by
  rw [← isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective,
    ← isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective,
    ← f.isMultisetMetricGenerator_iff, Set.image_univ, EquivLike.range_eq_univ]

/-- On a finite graph, `G.multisetDim = Fintype.card V` if and only if `G` is distance degree
injective and admits no strictly smaller multiset metric generator. -/
theorem multisetDim_eq_card_iff [Fintype V] (G : SimpleGraph V) :
    G.multisetDim = Fintype.card V ↔
      G.IsDistanceDegreeInjective ∧
        ∀ S : Finset V, S.card < Fintype.card V → ¬ G.IsMultisetMetricGenerator (S : Set V) := by
  constructor
  · intro h
    have hne : G.multisetDim ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top _
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_multisetDim_of_ne_top hne
    have hScard : S.card = Fintype.card V := Nat.cast_injective (hcard.trans h)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
    have hddi : G.IsDistanceDegreeInjective := by
      rw [← isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective]
      simpa [hSuniv] using hS
    refine ⟨hddi, fun T hTcard hT ↦ ?_⟩
    have hle := multisetDim_le_of_isMultisetMetricGenerator hT
    rw [h, Nat.cast_le] at hle
    omega
  · rintro ⟨hddi, hmin⟩
    have huniv : G.IsMultisetMetricGenerator ((Finset.univ : Finset V) : Set V) := by
      simpa using (isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective G).mpr hddi
    have hle : G.multisetDim ≤ Fintype.card V := by
      simpa using multisetDim_le_of_isMultisetMetricGenerator huniv
    have hne : G.multisetDim ≠ ⊤ := fun htop ↦ by
      rw [htop, top_le_iff] at hle
      exact ENat.natCast_ne_top _ hle
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_multisetDim_of_ne_top hne
    have hge : Fintype.card V ≤ S.card := by
      by_contra hlt
      exact hmin S (Nat.lt_of_not_ge hlt) hS
    have heq : S.card = Fintype.card V := le_antisymm (Finset.card_le_univ S) hge
    rw [← hcard, heq]

/-- Every distance degree injective graph has trivial automorphism group. -/
theorem IsDistanceDegreeInjective.eq_of_iso_self {G : SimpleGraph V}
    (h : G.IsDistanceDegreeInjective) (f : G ≃g G) (v : V) : f v = v :=
  h (funext fun i ↦ f.distDegreeCount_map v i)

/-- No finite nontrivial connected graph of diameter at most `2` is distance degree injective. -/
theorem not_isDistanceDegreeInjective_of_edist_le_two [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdiam : ∀ u v : V, G.dist u v ≤ 2) :
    ¬ G.IsDistanceDegreeInjective := by
  classical
  have := Fintype.ofFinite V
  intro hddi
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ u _ hadj _ =>
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj⟩
  have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := by
    intro v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G v u).mp hu).ne.symm, Finset.mem_univ u⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using Finset.card_le_card hsub
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.Icc 1 (Fintype.card V - 1) :=
    fun v _ ↦ Finset.mem_Icc.mpr ⟨hdeg_pos v, hdeg_le v⟩
  have hcardV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hlt : (Finset.Icc 1 (Fintype.card V - 1)).card < (Finset.univ : Finset V).card := by
    rw [Nat.card_Icc, Finset.card_univ]
    omega
  obtain ⟨u, _, v, _, huv, hdeg⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h0 (x : V) : (Finset.univ.filter fun w : V ↦ G.dist x w = 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun w : V ↦ G.dist x w = 0) = {x} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ w),
        (hconn x w).dist_eq_zero_iff, eq_comm]
    rw [hfilt, Finset.card_singleton]
  have h1 (x : V) : (Finset.univ.filter fun w : V ↦ G.dist x w = 1).card = G.degree x := by
    have hfilt : (Finset.univ.filter fun w : V ↦ G.dist x w = 1) = G.neighborFinset x := by
      ext w
      rw [Finset.mem_filter, mem_neighborFinset, and_iff_right (Finset.mem_univ w),
        ← Nat.cast_inj (R := ℕ∞), (hconn x w).coe_dist_eq_edist, Nat.cast_one,
        edist_eq_one_iff_adj]
    rw [hfilt, G.card_neighborFinset_eq_degree]
  have hpart (x : V) :
      (Finset.univ.filter fun w : V ↦ G.dist x w = 0).card +
        (Finset.univ.filter fun w : V ↦ G.dist x w = 1).card +
        (Finset.univ.filter fun w : V ↦ G.dist x w = 2).card = Fintype.card V := by
    let f0 := Finset.univ.filter fun w : V ↦ G.dist x w = 0
    let f1 := Finset.univ.filter fun w : V ↦ G.dist x w = 1
    let f2 := Finset.univ.filter fun w : V ↦ G.dist x w = 2
    have hd01 : Disjoint f0 f1 := Finset.disjoint_filter.mpr fun _ _ h0' h1' ↦ by omega
    have hd012 : Disjoint (f0 ∪ f1) f2 := by
      rw [Finset.disjoint_left]
      intro w hw01 hw2
      rcases Finset.mem_union.mp hw01 with hw0 | hw1
      · exact absurd ((Finset.mem_filter.mp hw0).2.symm.trans (Finset.mem_filter.mp hw2).2)
          (by decide)
      · exact absurd ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
          (by decide)
    have hunion : f0 ∪ f1 ∪ f2 = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, f0, f1, f2,
        iff_true]
      have hle := hdiam x w
      omega
    calc
      f0.card + f1.card + f2.card = (f0 ∪ f1).card + f2.card := by
        rw [Finset.card_union_of_disjoint hd01]
      _ = (f0 ∪ f1 ∪ f2).card := (Finset.card_union_of_disjoint hd012).symm
      _ = Fintype.card V := by rw [hunion, Finset.card_univ]
  have hprof : ∀ i : ℕ,
      (Finset.univ.filter fun w : V ↦ G.dist u w = i).card =
        (Finset.univ.filter fun w : V ↦ G.dist v w = i).card := by
    intro i
    rcases lt_or_ge i 3 with hi | hi
    · interval_cases i
      · rw [h0 u, h0 v]
      · rw [h1 u, h1 v, hdeg]
      · have hu := hpart u
        have hv := hpart v
        rw [h0 u, h1 u] at hu
        rw [h0 v, h1 v] at hv
        omega
    · have hemp (x : V) : (Finset.univ.filter fun w : V ↦ G.dist x w = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _
        have := hdiam x w
        omega
      rw [hemp u, hemp v]
  exact huv (hconn.isDistanceDegreeInjective_iff_finsetCard.mp hddi hprof)

end DistanceDegreeInjective

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma natAbs_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) :
    Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

private lemma edist_pathGraph_four_zero (x : Fin 4) :
    (pathGraph 4).edist 0 x = (x.val : ℕ∞) := by
  have hle : (x.val : ℕ∞) ≤ (pathGraph 4).edist 0 x := by
    rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (by simpa using natAbs_le_walk_length_pathGraph w)
  refine le_antisymm ?_ hle
  fin_cases x
  · simp
  · exact (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (.inl rfl))).le
  · have hadj01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (.inl rfl)
    have hadj12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (.inl rfl)
    exact (edist_le (Walk.cons hadj01 (Walk.cons hadj12 .nil))).trans_eq rfl
  · have hadj01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (.inl rfl)
    have hadj12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (.inl rfl)
    have hadj23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (.inl rfl)
    exact (edist_le (Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 .nil)))).trans_eq rfl

/-- Positive witness: `{0}` is a multiset metric generator of `pathGraph 2`. -/
theorem isMultisetMetricGenerator_pathGraph_two_singleton_zero :
    (pathGraph 2).IsMultisetMetricGenerator ({0} : Set (Fin 2)) := by
  have hcoe : (({0} : Finset (Fin 2)) : Set (Fin 2)) = ({0} : Set (Fin 2)) := by simp
  rw [← hcoe, isMultisetMetricGenerator_finset_iff_injective]
  intro x y hxy
  simp only [multisetRep_singleton, Multiset.singleton_inj] at hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exfalso
    have : (0 : ℕ∞) = 1 := by
      simp [pathGraph_two_eq_top, edist_top] at hxy
    exact zero_ne_one this
  · exfalso
    have : (1 : ℕ∞) = 0 := by
      simp [pathGraph_two_eq_top, edist_top] at hxy
    exact one_ne_zero this
  · rfl

/-- Exact multiset metric dimension of `pathGraph 2` ($K_2$): `(pathGraph 2).multisetDim = 1`. -/
theorem multisetDim_pathGraph_two : (pathGraph 2).multisetDim = 1 := by
  refine le_antisymm ?_ (one_le_multisetDim_of_nontrivial (pathGraph 2))
  simpa using multisetDim_le_of_isMultisetMetricGenerator (S := ({0} : Finset (Fin 2)))
    (by simpa using isMultisetMetricGenerator_pathGraph_two_singleton_zero)

/-- Negative separation witness: `Set.univ` is not a multiset metric generator of `pathGraph 2`,
demonstrating that multiset resolving sets are not upward monotone under superset inclusion. -/
theorem not_isMultisetMetricGenerator_pathGraph_two_univ :
    ¬ (pathGraph 2).IsMultisetMetricGenerator (Set.univ : Set (Fin 2)) := by
  have huniv : (Set.univ : Set (Fin 2)) = ({0, 1} : Set (Fin 2)) := by
    ext x
    fin_cases x <;> simp
  rw [huniv]
  exact not_isMultisetMetricGenerator_pair (by decide : (0 : Fin 2) ≠ 1)

/-- Non-vacuity witness for `multisetDim = ⊤`: `(completeGraph (Fin 3)).multisetDim = ⊤`. -/
theorem multisetDim_completeGraph_fin_three :
    (completeGraph (Fin 3)).multisetDim = ⊤ := by
  rw [multisetDim_eq_top_iff]
  intro S hS
  have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
  interval_cases hcard : S.card
  · rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact not_isMultisetMetricGenerator_empty (completeGraph (Fin 3)) (by simpa using hS)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hcomp : ({a}ᶜ : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcomp
    have hxa : x ≠ a := by
      have hx : x ∈ ({a}ᶜ : Finset (Fin 3)) := by rw [hpair]; simp
      simpa using hx
    have hya : y ≠ a := by
      have hy : y ∈ ({a}ᶜ : Finset (Fin 3)) := by rw [hpair]; simp
      simpa using hy
    have hinj := (isMultisetMetricGenerator_finset_iff_injective (completeGraph (Fin 3))
      {a}).mp hS
    apply hxy
    apply hinj
    simp [multisetRep_singleton, completeGraph_eq_top, edist_top, hxa, hya]
  · exact not_isMultisetMetricGenerator_finset_card_two hcard hS
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
    have huniv : (completeGraph (Fin 3)).IsMultisetMetricGenerator (Set.univ : Set (Fin 3)) := by
      simpa [hSuniv] using hS
    rw [isMultisetMetricGenerator_univ_iff_isDistanceDegreeInjective] at huniv
    have hconn : (completeGraph (Fin 3)).Connected := by
      rw [completeGraph_eq_top]
      exact connected_top
    have hdiam : ∀ u v : Fin 3, (completeGraph (Fin 3)).dist u v ≤ 2 := by
      intro u v
      rw [completeGraph_eq_top, dist_top]
      split_ifs <;> omega
    exact not_isDistanceDegreeInjective_of_edist_le_two hconn hdiam huniv

/-- Positive witness: `{0}` is a multiset metric generator of `pathGraph 4`. -/
theorem isMultisetMetricGenerator_pathGraph_four_singleton_zero :
    (pathGraph 4).IsMultisetMetricGenerator ({0} : Set (Fin 4)) := by
  have hcoe : (({0} : Finset (Fin 4)) : Set (Fin 4)) = ({0} : Set (Fin 4)) := by simp
  rw [← hcoe, isMultisetMetricGenerator_finset_iff_injective]
  intro x y hxy
  simp only [multisetRep_singleton, Multiset.singleton_inj] at hxy
  rw [edist_comm (u := x) (v := 0), edist_comm (u := y) (v := 0), edist_pathGraph_four_zero,
    edist_pathGraph_four_zero] at hxy
  exact Fin.ext (Nat.cast_injective hxy)

/-- Exact multiset metric dimension of `pathGraph 4` ($P_4$): `(pathGraph 4).multisetDim = 1`. -/
theorem multisetDim_pathGraph_four : (pathGraph 4).multisetDim = 1 := by
  refine le_antisymm ?_ (one_le_multisetDim_of_nontrivial (pathGraph 4))
  simpa using multisetDim_le_of_isMultisetMetricGenerator (S := ({0} : Finset (Fin 4)))
    (by simpa using isMultisetMetricGenerator_pathGraph_four_singleton_zero)

end Witnesses

end SimpleGraph
