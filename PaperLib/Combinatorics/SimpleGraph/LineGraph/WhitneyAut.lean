/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney
public import Mathlib.Algebra.Order.Group.End

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Whitney's Automorphism Group Theorem for Line Graphs

This module establishes the group-theoretic form of **Whitney's Line-Graph Theorem**, analyzing the
canonical homomorphism
`PaperLib.SimpleGraph.lineGraphAutHom : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph)` induced by
`SimpleGraph.Iso.lineGraph`:

1. **Functoriality and injectivity (`|V| ≥ 3`)**:
   - `PaperLib.SimpleGraph.Iso.lineGraph_refl`, `PaperLib.SimpleGraph.Iso.lineGraph_comp`,
     `PaperLib.SimpleGraph.Iso.lineGraph_symm`, and `PaperLib.SimpleGraph.lineGraphAutHom`.
   - `PaperLib.SimpleGraph.Iso.starEdges_image_lineGraph`: for every `φ : G₁ ≃g G₂` and `v : V₁`,
     `φ.lineGraph '' starEdges G₁ v = starEdges G₂ (φ v)`.
   - `PaperLib.SimpleGraph.lineGraphAutHom_injective`: if `G` is connected and `3 ≤ Nat.card V`,
     then `lineGraphAutHom G` is injective.
2. **Surjectivity and group isomorphism (`|V| ≥ 5`)**:
   - `PaperLib.SimpleGraph.lineGraphAutHom_bijective_of_five_le` and
     `PaperLib.SimpleGraph.lineGraphAutMulEquivOfFiveLe : (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph)`
     for every finite connected simple graph `G` with `5 ≤ Fintype.card V`.
3. **Sharpness and nontrivial witnesses**:
   - `PaperLib.SimpleGraph.not_injective_lineGraphAutHom_top_fin_two`: on `K₂` (`|V| = 2`),
     `lineGraphAutHom` is not injective (`|Aut(K₂)| = 2`, `|Aut(L(K₂))| = 1`).
   - `PaperLib.SimpleGraph.pawGraphFinFour`,
     `PaperLib.SimpleGraph.not_surjective_lineGraphAutHom_pawGraphFinFour`, and
     `PaperLib.SimpleGraph.isEmpty_pawGraphFinFour_aut_mulEquiv_lineGraph`: on the `4`-vertex
     connected paw graph (`|V| = 4`), `lineGraphAutHom` is injective (`3 ≤ 4`) but not surjective
     (`|Aut(G)| = 2` while `|Aut(L(G))| ≥ 3`), proving `5 ≤ Fintype.card V` is sharp.
   - `PaperLib.SimpleGraph.cycleGraph_five_aut_mulEquiv_lineGraph`: nontrivial positive witness on
     `C₅`.

## Main declarations

- `PaperLib.SimpleGraph.Iso.lineGraph_refl`, `PaperLib.SimpleGraph.Iso.lineGraph_comp`,
  `PaperLib.SimpleGraph.Iso.lineGraph_symm`,
  `PaperLib.SimpleGraph.Iso.starEdges_image_lineGraph`.
- `PaperLib.SimpleGraph.lineGraphAutHom`, `PaperLib.SimpleGraph.lineGraphAutHom_apply`,
  `PaperLib.SimpleGraph.lineGraphAutHom_injective`.
- `PaperLib.SimpleGraph.lineGraphAutHom_surjective_of_five_le`,
  `PaperLib.SimpleGraph.lineGraphAutHom_bijective_of_five_le`,
  `PaperLib.SimpleGraph.lineGraphAutMulEquivOfFiveLe`.
- `PaperLib.SimpleGraph.not_injective_lineGraphAutHom_top_fin_two`,
  `PaperLib.SimpleGraph.pawGraphFinFour`,
  `PaperLib.SimpleGraph.not_surjective_lineGraphAutHom_pawGraphFinFour`,
  `PaperLib.SimpleGraph.isEmpty_pawGraphFinFour_aut_mulEquiv_lineGraph`,
  `PaperLib.SimpleGraph.cycleGraph_five_aut_mulEquiv_lineGraph`.

## References

* Hassler Whitney, *Congruent Graphs and the Connectivity of Graphs*, American Journal of
  Mathematics (1932), DOI `10.2307/2371086`.
* Frank Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian Graphs and Line
  Graphs*, Canadian Mathematical Bulletin (1965), DOI `10.4153/cmb-1965-051-3`.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer New York
  (1998), DOI `10.1007/978-1-4612-0619-4`.
* Dragoš Cvetković, Peter Rowlinson, and Slobodan Simić, *Spectral Generalizations of Line
  Graphs*, Cambridge University Press (2004), DOI `10.1017/cbo9780511751752`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function

section FunctorialityAndInjectivity

variable {V V₁ V₂ V₃ : Type*}

/-- Underlying `Sym2` action of `SimpleGraph.Iso.lineGraph`. -/
@[simp]
theorem Iso.coe_lineGraph_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (e : G₁.edgeSet) :
    ((φ.lineGraph e : G₂.edgeSet) : Sym2 V₂) = (e : Sym2 V₁).map φ :=
  rfl

/-- `SimpleGraph.Iso.lineGraph` maps the identity isomorphism to the identity isomorphism. -/
@[simp]
theorem Iso.lineGraph_refl (G : SimpleGraph V) :
    (_root_.SimpleGraph.Iso.refl : G ≃g G).lineGraph = _root_.SimpleGraph.Iso.refl := by
  ext ⟨e, _⟩ : 2
  induction e using Sym2.ind with
  | _ _ _ => rfl

/-- `SimpleGraph.Iso.lineGraph` respects composition of graph isomorphisms. -/
@[simp]
theorem Iso.lineGraph_comp {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (φ : G₂ ≃g G₃) (ψ : G₁ ≃g G₂) :
    (φ.comp ψ).lineGraph = φ.lineGraph.comp ψ.lineGraph := by
  ext ⟨e, _⟩ : 2
  induction e using Sym2.ind with
  | _ _ _ => rfl

/-- `SimpleGraph.Iso.lineGraph` commutes with inverse graph isomorphisms. -/
@[simp]
theorem Iso.lineGraph_symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    φ.symm.lineGraph = φ.lineGraph.symm :=
  rfl

/-- `SimpleGraph.Iso.lineGraph` maps the star clique `starEdges G₁ v` onto
`starEdges G₂ (φ v)`. -/
theorem Iso.starEdges_image_lineGraph {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (v : V₁) :
    φ.lineGraph '' starEdges G₁ v = starEdges G₂ (φ v) := by
  ext f
  simp only [Set.mem_image, mem_starEdges_iff]
  constructor
  · rintro ⟨⟨e_val, he⟩, hv, rfl⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hv
      change φ v ∈ s(φ a, φ b)
      rw [Sym2.mem_iff]
      exact hv.imp (congrArg φ) (congrArg φ)
  · intro hfv
    refine ⟨φ.lineGraph.symm f, ?_, φ.lineGraph.apply_symm_apply f⟩
    rcases f with ⟨f_val, hf⟩
    induction f_val using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hfv
      change v ∈ s(φ.symm a, φ.symm b)
      rw [Sym2.mem_iff]
      rcases hfv with rfl | rfl
      · exact Or.inl (φ.symm_apply_apply v).symm
      · exact Or.inr (φ.symm_apply_apply v).symm

/-- Canonical group homomorphism `Aut(G) →* Aut(L(G))` induced by `SimpleGraph.Iso.lineGraph`. -/
def lineGraphAutHom (G : SimpleGraph V) : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph) where
  toFun φ := φ.lineGraph
  map_one' := Iso.lineGraph_refl G
  map_mul' φ ψ := Iso.lineGraph_comp φ ψ

/-- Definitional unfolding of `PaperLib.SimpleGraph.lineGraphAutHom`. -/
lemma lineGraphAutHom_def (G : SimpleGraph V) :
    lineGraphAutHom G =
      { toFun := fun φ ↦ φ.lineGraph
        map_one' := Iso.lineGraph_refl G
        map_mul' := fun φ ψ ↦ Iso.lineGraph_comp φ ψ } := by
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.lineGraphAutHom` at `φ : G ≃g G`. -/
@[simp, grind =]
theorem lineGraphAutHom_apply (G : SimpleGraph V) (φ : G ≃g G) :
    lineGraphAutHom G φ = φ.lineGraph := by
  rfl

/-- If `G` is connected and `V` has at least `3` pairwise distinct vertices, then
`lineGraphAutHom G` is injective. -/
theorem lineGraphAutHom_injective_of_exists_three {G : SimpleGraph V} (hG : G.Connected)
    (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Injective (lineGraphAutHom G) := by
  refine (injective_iff_map_eq_one (lineGraphAutHom G)).mpr fun φ hφ ↦ ?_
  ext u
  by_contra hu
  have hadj_map : ∀ {x y : V}, G.Adj x y → s(φ x, φ y) = s(x, y) := fun {x y} hxy ↦ by
    have he : φ.lineGraph ⟨s(x, y), hxy⟩ = (1 : G.lineGraph ≃g G.lineGraph) ⟨s(x, y), hxy⟩ :=
      congrArg (fun α : G.lineGraph ≃g G.lineGraph ↦ α ⟨s(x, y), hxy⟩) hφ
    simpa using congrArg Subtype.val he
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  have hnt : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  obtain ⟨v, huv⟩ := hG.preconnected.exists_adj_of_nontrivial u
  have hpair_uv : s(φ u, φ v) = s(u, v) := hadj_map huv
  have hφu_mem : φ u ∈ (s(u, v) : Sym2 V) := by
    rw [← hpair_uv]
    exact Sym2.mem_mk_left _ _
  have hφu : φ u = v := (Sym2.mem_iff.mp hφu_mem).resolve_left hu
  have hφv : φ v = u := by
    have hmem : u ∈ (s(φ u, φ v) : Sym2 V) := by
      rw [hpair_uv]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with huu | huv'
    · exact False.elim (hu huu.symm)
    · exact huv'.symm
  have hex_out : ∃ w : V, w ∉ ({u, v} : Set V) := by
    by_cases hau : a = u
    · by_cases hbv : b = v
      · exact ⟨c, by simp [← hau, ← hbv, Ne.symm hac, Ne.symm hbc]⟩
      · exact ⟨b, by simp [← hau, Ne.symm hab, hbv]⟩
    · by_cases hav : a = v
      · by_cases hbu : b = u
        · exact ⟨c, by simp [← hav, ← hbu, Ne.symm hac, Ne.symm hbc]⟩
        · exact ⟨b, by simp [← hav, hbu, Ne.symm hab]⟩
      · exact ⟨a, by simp [hau, hav]⟩
  obtain ⟨w₀, hw₀⟩ := hex_out
  have hwalk_cut : ∀ {z w : V}, G.Walk z w → z ∈ ({u, v} : Set V) → w ∉ ({u, v} : Set V) →
      ∃ x ∈ ({u, v} : Set V), ∃ y ∉ ({u, v} : Set V), G.Adj x y := by
    intro z w p hz hw
    induction p with
    | nil => exact False.elim (hw hz)
    | @cons x y _ hxy _ ih =>
      by_cases hy : y ∈ ({u, v} : Set V)
      · exact ih hy hw
      · exact ⟨x, hz, y, hy, hxy⟩
  obtain ⟨p⟩ := hG u w₀
  obtain ⟨x, hx, y, hy, hxy⟩ := hwalk_cut p (by simp) hw₀
  have hpair_xy : s(φ x, φ y) = s(x, y) := hadj_map hxy
  rcases hx with rfl | rfl
  · have hmem : v ∈ (s(x, y) : Sym2 V) := by
      rw [← hpair_xy, hφu]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact huv.ne rfl
    · exact hy (by simp)
  · have hmem : u ∈ (s(x, y) : Sym2 V) := by
      rw [← hpair_xy, hφv]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact huv.ne rfl
    · exact hy (by simp)

/-- On any finite connected graph of order at least `3`, `lineGraphAutHom G` is injective. -/
theorem lineGraphAutHom_injective [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    Injective (lineGraphAutHom G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h3 : 3 ≤ (univ : Finset V).card := by
    simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp ht
  exact lineGraphAutHom_injective_of_exists_three hG ⟨a, b, c, hab, hac, hbc⟩

end FunctorialityAndInjectivity

/-! ### 2. Surjectivity and Group Isomorphism for Connected Graphs with `|V| ≥ 5` -/

section WhitneyAutFiveLe

variable {V : Type*}

private lemma subsingleton_of_ncard_le_one {α : Type*} {s : Set α}
    (hs : s.Finite) (hle : s.ncard ≤ 1) : s.Subsingleton :=
  Set.encard_le_one_iff_subsingleton.mp (by rw [← hs.cast_ncard_eq]; exact Nat.cast_le.mpr hle)

private lemma ncard_neighborSet_pos_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) : 1 ≤ (G.neighborSet v).ncard := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩

private lemma not_adj_of_ncard_eq_one_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) {u v : V}
    (hu : (G.neighborSet u).ncard = 1) (hv : (G.neighborSet v).ncard = 1) : ¬ G.Adj u v := by
  intro hadj
  have hSu : G.neighborSet u = {v} := Set.eq_of_subset_of_ncard_le
    (fun w hw ↦ subsingleton_of_ncard_le_one (Set.toFinite _) (by omega) hw hadj)
    (by rw [hu, Set.ncard_singleton]) (Set.toFinite _)
  have hSv : G.neighborSet v = {u} := Set.eq_of_subset_of_ncard_le
    (fun w hw ↦ subsingleton_of_ncard_le_one (Set.toFinite _) (by omega) hw hadj.symm)
    (by rw [hv, Set.ncard_singleton]) (Set.toFinite _)
  have hnot : ({u, v} : Set V) ≠ Set.univ := fun heq ↦ by
    have hcard_le : ({u, v} : Set V).ncard ≤ 2 := by by_cases huv : u = v <;> simp [huv]
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_le
    omega
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem ({u, v} : Set V)).mp hnot
  have hwalk_cut : ∀ {z w' : V}, G.Walk z w' → z ∈ ({u, v} : Set V) → w' ∉ ({u, v} : Set V) →
      ∃ x ∈ ({u, v} : Set V), ∃ y ∉ ({u, v} : Set V), G.Adj x y := by
    intro z w' p hz hw'
    induction p with
    | nil => exact False.elim (hw' hz)
    | @cons a b _ hab _ ih =>
      by_cases hb : b ∈ ({u, v} : Set V)
      · exact ih hb hw'
      · exact ⟨a, hz, b, hb, hab⟩
  obtain ⟨p⟩ := hG u w
  obtain ⟨x, hx, y, hy, hxy⟩ := hwalk_cut p (by simp) hw
  rcases hx with rfl | rfl
  · have hy_mem : y ∈ G.neighborSet x := hxy
    rw [hSu, Set.mem_singleton_iff] at hy_mem
    exact hy (by simp [hy_mem])
  · have hy_mem : y ∈ G.neighborSet x := hxy
    rw [hSv, Set.mem_singleton_iff] at hy_mem
    exact hy (by simp [hy_mem])

private def isUniqueKrauszCover {α : Type*} (ℐ : Set (Set α)) (x : α) : Prop :=
  ∃! C, C ∈ ℐ ∧ x ∈ C

private lemma isUniqueKrauszCover_image_iff {α β : Type*} {K₁ : SimpleGraph α} {K₂ : SimpleGraph β}
    (φ : K₁ ≃g K₂) (ℐ : Set (Set α)) (x : α) :
    isUniqueKrauszCover ((fun C ↦ φ '' C) '' ℐ) (φ x) ↔ isUniqueKrauszCover ℐ x := by
  constructor
  · rintro ⟨_, ⟨⟨C, hC, rfl⟩, hx⟩, huniq⟩
    have hxC : x ∈ C := by
      obtain ⟨y, hy, hyx⟩ := hx
      exact (φ.injective hyx) ▸ hy
    refine ⟨C, ⟨hC, hxC⟩, fun C' ⟨hC', hx'⟩ ↦ ?_⟩
    have heq := huniq (φ '' C') ⟨⟨C', hC', rfl⟩, Set.mem_image_of_mem φ hx'⟩
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.mp heq (φ z)).mp (Set.mem_image_of_mem φ hz)
      exact (φ.injective hwz) ▸ hw
    · intro hz
      obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.mp heq (φ z)).mpr (Set.mem_image_of_mem φ hz)
      exact (φ.injective hwz) ▸ hw
  · rintro ⟨C, ⟨hC, hx⟩, huniq⟩
    refine ⟨φ '' C, ⟨⟨C, hC, rfl⟩, Set.mem_image_of_mem φ hx⟩, ?_⟩
    rintro _ ⟨⟨C', hC', rfl⟩, hx'⟩
    obtain ⟨y, hy, hyx⟩ := hx'
    rw [huniq C' ⟨hC', (φ.injective hyx) ▸ hy⟩]

private lemma isUniqueKrauszCover_canonical_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) (e : G.edgeSet) :
    isUniqueKrauszCover (canonicalKrauszPartition G.lineGraph) e ↔
      ∃ v : V, (G.neighborSet v).ncard = 1 ∧ e ∈ starEdges G v := by
  have h3 : 3 ≤ Fintype.card V := by omega
  have h2 : 2 ≤ Fintype.card V := by omega
  have hside : ∀ {x y : V} {e₀ : G.edgeSet}, G.Adj x y → (e₀ : Sym2 V) = s(x, y) →
      (∀ C ∈ canonicalKrauszPartition G.lineGraph, e₀ ∈ C → C = starEdges G y) →
      (G.neighborSet x).ncard = 1 := fun {x y e₀} hadj he₀ huniq ↦ by
    by_contra hx1
    have hx_pos := ncard_neighborSet_pos_of_connected hG h2 x
    have hx2 : 2 ≤ (G.neighborSet x).ncard := by omega
    have heq := huniq (starEdges G x)
      ((canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨x, hx2, rfl⟩) (by simp [he₀])
    exact hadj.ne (starEdges_eq_implies_eq_of_two_le hx2 heq)
  have hcov : ∀ {x y : V} {e₀ : G.edgeSet}, G.Adj x y → (e₀ : Sym2 V) = s(x, y) →
      (G.neighborSet x).ncard = 1 →
      isUniqueKrauszCover (canonicalKrauszPartition G.lineGraph) e₀ :=
    fun {x y e₀} hadj he₀ hx1 ↦ by
      have hy2 : 2 ≤ (G.neighborSet y).ncard := by
        have hy_pos := ncard_neighborSet_pos_of_connected hG h2 y
        by_contra hy1
        exact not_adj_of_ncard_eq_one_of_connected hG h3 hx1 (by omega) hadj
      refine ⟨starEdges G y,
        ⟨(canonicalKrauszPartition_lineGraph_eq hG hcard).mpr ⟨y, hy2, rfl⟩, by simp [he₀]⟩, ?_⟩
      rintro C ⟨hC, heC⟩
      obtain ⟨u, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
      simp only [mem_starEdges_iff, he₀, Sym2.mem_iff] at heC
      rcases heC with rfl | rfl
      · exact False.elim (by omega)
      · rfl
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨C, ⟨hC, heC⟩, huniq⟩
      obtain ⟨v, _, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG hcard).mp hC
      simp only [mem_starEdges_iff, Sym2.mem_iff] at heC
      rcases heC with rfl | rfl
      · exact ⟨b, hside he.symm Sym2.eq_swap fun C' hC' he' ↦ huniq C' ⟨hC', he'⟩,
          Sym2.mem_mk_right _ _⟩
      · exact ⟨a, hside he rfl fun C' hC' he' ↦ huniq C' ⟨hC', he'⟩,
          Sym2.mem_mk_left _ _⟩
    · rintro ⟨v, hv1, hev⟩
      simp only [mem_starEdges_iff, Sym2.mem_iff] at hev
      rcases hev with rfl | rfl
      · exact hcov he rfl hv1
      · exact hcov he.symm Sym2.eq_swap hv1

private noncomputable def starCliqueEquiv [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    {v : V // 2 ≤ (G.neighborSet v).ncard} ≃ ↥(canonicalKrauszPartition G.lineGraph) :=
  Equiv.ofBijective (fun v ↦ ⟨starEdges G v.1,
    (canonicalKrauszPartition_lineGraph_eq hG h5).mpr ⟨v.1, v.2, rfl⟩⟩) <| by
    refine ⟨fun u v heq ↦ Subtype.ext (starEdges_eq_implies_eq_of_two_le u.2
      (congrArg Subtype.val heq)), fun ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := (canonicalKrauszPartition_lineGraph_eq hG h5).mp hC
    exact ⟨⟨v, hv⟩, rfl⟩

private lemma exists_unique_leaf_edge [Finite V] (G : SimpleGraph V)
    (v : {v : V // (G.neighborSet v).ncard = 1}) :
    ∃ e : G.edgeSet, e ∈ starEdges G v.1 := by
  have hne : (starEdges G v.1).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ncard_starEdges, v.2]
    exact Nat.zero_lt_one
  exact hne

private noncomputable def leafEdgeEquiv [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    {v : V // (G.neighborSet v).ncard = 1} ≃
      {e : G.edgeSet // isUniqueKrauszCover (canonicalKrauszPartition G.lineGraph) e} :=
  Equiv.ofBijective (fun v ↦ ⟨(exists_unique_leaf_edge G v).choose,
    (isUniqueKrauszCover_canonical_iff hG h5 _).mpr
      ⟨v.1, v.2, (exists_unique_leaf_edge G v).choose_spec⟩⟩) <| by
    refine ⟨fun u v heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hu_mem := (exists_unique_leaf_edge G u).choose_spec
      have hv_mem : (exists_unique_leaf_edge G u).choose ∈ starEdges G v.1 := by
        have h := congrArg Subtype.val heq
        dsimp only at h
        rw [h]
        exact (exists_unique_leaf_edge G v).choose_spec
      by_contra huv
      have hsub : ((exists_unique_leaf_edge G u).choose : Sym2 V) = s(u.1, v.1) :=
        starEdges_inter_subset (fun h ↦ huv (Subtype.ext h)) ⟨hu_mem, hv_mem⟩
      exact not_adj_of_ncard_eq_one_of_connected hG (by omega) u.2 v.2
        (by simpa [hsub] using (exists_unique_leaf_edge G u).choose.2)
    · obtain ⟨v, hv1, hev⟩ := (isUniqueKrauszCover_canonical_iff hG h5 e).mp he
      exact ⟨⟨v, hv1⟩, Subtype.ext (subsingleton_of_ncard_le_one (Set.toFinite _)
        (by rw [ncard_starEdges, hv1]) (exists_unique_leaf_edge G ⟨v, hv1⟩).choose_spec hev)⟩

private lemma leafEdge_mem_starEdges_iff [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) {x y : V}
    (hx : 2 ≤ (G.neighborSet x).ncard) (hy1 : (G.neighborSet y).ncard = 1) :
    G.Adj x y ↔ (leafEdgeEquiv G hG h5 ⟨y, hy1⟩).1 ∈ starEdges G x := by
  have hxy : x ≠ y := fun h ↦ by subst h; omega
  have he_mem : (leafEdgeEquiv G hG h5 ⟨y, hy1⟩).1 ∈ starEdges G y :=
    (exists_unique_leaf_edge G ⟨y, hy1⟩).choose_spec
  constructor
  · intro hadj
    have hsub : starEdges G y = {⟨s(x, y), hadj⟩} := by
      refine Set.eq_of_subset_of_ncard_le (fun e he ↦ ?_)
        (by rw [ncard_starEdges, hy1, Set.ncard_singleton]) (Set.toFinite _)
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he
      have hwx : w = x := subsingleton_of_ncard_le_one (Set.toFinite _) (le_of_eq hy1)
        (by simpa [hw] using e.2) hadj.symm
      exact Subtype.ext (by rw [hw, hwx, Sym2.eq_swap])
    have he_eq : (leafEdgeEquiv G hG h5 ⟨y, hy1⟩).1 = ⟨s(x, y), hadj⟩ := by
      simpa [hsub] using he_mem
    rw [he_eq]
    exact Sym2.mem_mk_left x y
  · intro hx_mem
    have hadj := (leafEdgeEquiv G hG h5 ⟨y, hy1⟩).1.2
    rw [starEdges_inter_subset hxy ⟨hx_mem, he_mem⟩] at hadj
    exact hadj

private noncomputable def starOrLeafEquiv [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    V ≃ {v : V // 2 ≤ (G.neighborSet v).ncard} ⊕ {v : V // (G.neighborSet v).ncard = 1} where
  toFun x :=
    if hx : 2 ≤ (G.neighborSet x).ncard then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨x, by have := ncard_neighborSet_pos_of_connected hG (by omega) x; omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨x, hx⟩ | ⟨x, hx⟩ <;> dsimp only [Sum.elim] <;> split_ifs <;> first | rfl | omega

/-- For any finite connected simple graph `G` with `5 ≤ Fintype.card V`, every automorphism of
`G.lineGraph` is induced by an automorphism of `G`. -/
theorem lineGraphAutHom_surjective_of_five_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h5 : 5 ≤ Fintype.card V) :
    Surjective (lineGraphAutHom G) := by
  classical
  intro φ
  let sG := starCliqueEquiv G hG h5
  let lG := leafEdgeEquiv G hG h5
  have himg_eq := Iso.canonicalKrauszPartition_image φ
  have himg_symm := Iso.canonicalKrauszPartition_image φ.symm
  have himg_inv : ∀ C : Set G.edgeSet, φ.symm '' (φ '' C) = C := fun C ↦ by
    ext e
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; simpa using he',
      fun he ↦ ⟨φ e, ⟨e, he, rfl⟩, φ.symm_apply_apply e⟩⟩
  let mapStar : ↥(canonicalKrauszPartition G.lineGraph) ≃
      ↥(canonicalKrauszPartition G.lineGraph) :=
    { toFun := fun C ↦ ⟨φ '' C.1, by
        have hmem : φ '' C.1 ∈ (fun D ↦ φ '' D) '' canonicalKrauszPartition G.lineGraph :=
          Set.mem_image_of_mem _ C.2
        rwa [← himg_eq] at hmem⟩
      invFun := fun D ↦ ⟨φ.symm '' D.1, by
        have hmem : φ.symm '' D.1 ∈
            (fun C ↦ φ.symm '' C) '' canonicalKrauszPartition G.lineGraph :=
          Set.mem_image_of_mem _ D.2
        rwa [← himg_symm] at hmem⟩
      left_inv := fun C ↦ Subtype.ext (himg_inv C.1)
      right_inv := fun D ↦ Subtype.ext (by
        ext f
        simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨f', hf', rfl⟩, rfl⟩; simpa using hf',
          fun hf ↦ ⟨φ.symm f, ⟨f, hf, rfl⟩, φ.apply_symm_apply f⟩⟩) }
  let mapLeaf : {e : G.edgeSet // isUniqueKrauszCover (canonicalKrauszPartition G.lineGraph) e} ≃
      {f : G.edgeSet // isUniqueKrauszCover (canonicalKrauszPartition G.lineGraph) f} :=
    { toFun := fun e ↦ ⟨φ e.1, by
        have hcov : isUniqueKrauszCover ((fun C ↦ φ '' C) '' canonicalKrauszPartition G.lineGraph)
            (φ e.1) := (isUniqueKrauszCover_image_iff φ _ e.1).mpr e.2
        rwa [← himg_eq] at hcov⟩
      invFun := fun f ↦ ⟨φ.symm f.1, by
        have hcov : isUniqueKrauszCover
            ((fun C ↦ φ.symm '' C) '' canonicalKrauszPartition G.lineGraph) (φ.symm f.1) :=
          (isUniqueKrauszCover_image_iff φ.symm _ f.1).mpr f.2
        rwa [← himg_symm] at hcov⟩
      left_inv := fun e ↦ Subtype.ext (φ.symm_apply_apply e.1)
      right_inv := fun f ↦ Subtype.ext (φ.apply_symm_apply f.1) }
  let eStar := (sG.trans mapStar).trans sG.symm
  let eLeaf := (lG.trans mapLeaf).trans lG.symm
  let eqv : V ≃ V :=
    ((starOrLeafEquiv G hG h5).trans (Equiv.sumCongr eStar eLeaf)).trans
      (starOrLeafEquiv G hG h5).symm
  have hstar_eq : ∀ (x : V) (hx : 2 ≤ (G.neighborSet x).ncard),
      eqv x = (eStar ⟨x, hx⟩).1 ∧ starEdges G (eqv x) = φ '' starEdges G x := fun x hx ↦ by
    have heqv : eqv x = (eStar ⟨x, hx⟩).1 := by
      dsimp only [eqv, starOrLeafEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      split_ifs
      rfl
    exact ⟨heqv, heqv ▸ congrArg Subtype.val (sG.apply_symm_apply (mapStar (sG ⟨x, hx⟩)))⟩
  have hleaf_eq : ∀ (x : V) (hx : (G.neighborSet x).ncard = 1),
      eqv x = (eLeaf ⟨x, hx⟩).1 ∧ (lG (eLeaf ⟨x, hx⟩)).1 = φ (lG ⟨x, hx⟩).1 := fun x hx ↦ by
    have heqv : eqv x = (eLeaf ⟨x, hx⟩).1 := by
      dsimp only [eqv, starOrLeafEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      split_ifs <;> first | omega | rfl
    exact ⟨heqv, congrArg Subtype.val (lG.apply_symm_apply (mapLeaf (lG ⟨x, hx⟩)))⟩
  let ψ : G ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ by
        by_cases hxy : x = y
        · subst hxy; simp
        · by_cases hx : 2 ≤ (G.neighborSet x).ncard <;> by_cases hy : 2 ≤ (G.neighborSet y).ncard
          · obtain ⟨_, hx_star⟩ := hstar_eq x hx
            obtain ⟨_, hy_star⟩ := hstar_eq y hy
            rw [← starEdges_inter_nonempty_iff (eqv.injective.ne hxy),
              ← starEdges_inter_nonempty_iff hxy, hx_star, hy_star,
              ← Set.image_inter φ.injective, Set.image_nonempty]
          · have hy1 : (G.neighborSet y).ncard = 1 := by
              have := ncard_neighborSet_pos_of_connected hG (by omega) y
              omega
            obtain ⟨hx_eqv, hx_star⟩ := hstar_eq x hx
            obtain ⟨hy_eqv, hy_leaf⟩ := hleaf_eq y hy1
            rw [hx_eqv, hy_eqv, leafEdge_mem_starEdges_iff G hG h5 (eStar ⟨x, hx⟩).2
              (eLeaf ⟨y, hy1⟩).2, leafEdge_mem_starEdges_iff G hG h5 hx hy1]
            have hmem_eq : (lG (eLeaf ⟨y, hy1⟩)).1 ∈ starEdges G (eStar ⟨x, hx⟩).1 ↔
                φ (lG ⟨y, hy1⟩).1 ∈ φ '' starEdges G x := by
              rw [← hx_eqv, hx_star, hy_leaf]
            simpa [Set.mem_image, φ.injective.eq_iff] using hmem_eq
          · have hx1 : (G.neighborSet x).ncard = 1 := by
              have := ncard_neighborSet_pos_of_connected hG (by omega) x
              omega
            obtain ⟨hx_eqv, hx_leaf⟩ := hleaf_eq x hx1
            obtain ⟨hy_eqv, hy_star⟩ := hstar_eq y hy
            rw [hx_eqv, hy_eqv, adj_comm G (eLeaf ⟨x, hx1⟩).1 (eStar ⟨y, hy⟩).1, adj_comm G x y,
              leafEdge_mem_starEdges_iff G hG h5 (eStar ⟨y, hy⟩).2 (eLeaf ⟨x, hx1⟩).2,
              leafEdge_mem_starEdges_iff G hG h5 hy hx1]
            have hmem_eq : (lG (eLeaf ⟨x, hx1⟩)).1 ∈ starEdges G (eStar ⟨y, hy⟩).1 ↔
                φ (lG ⟨x, hx1⟩).1 ∈ φ '' starEdges G y := by
              rw [← hy_eqv, hy_star, hx_leaf]
            simpa [Set.mem_image, φ.injective.eq_iff] using hmem_eq
          · have hx1 : (G.neighborSet x).ncard = 1 := by
              have := ncard_neighborSet_pos_of_connected hG (by omega) x
              omega
            have hy1 : (G.neighborSet y).ncard = 1 := by
              have := ncard_neighborSet_pos_of_connected hG (by omega) y
              omega
            exact ⟨fun h' ↦ False.elim (not_adj_of_ncard_eq_one_of_connected hG (by omega)
              (by obtain ⟨heqv, _⟩ := hleaf_eq x hx1; rw [heqv]; exact (eLeaf ⟨x, hx1⟩).2)
              (by obtain ⟨heqv, _⟩ := hleaf_eq y hy1; rw [heqv]; exact (eLeaf ⟨y, hy1⟩).2) h'),
              fun h' ↦ False.elim (not_adj_of_ncard_eq_one_of_connected hG (by omega) hx1 hy1 h')⟩ }
  refine ⟨ψ, ?_⟩
  ext e : 1
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := he.ne
    have hψ_eq : (ψ : V → V) = eqv := rfl
    by_cases hx : 2 ≤ (G.neighborSet x).ncard <;> by_cases hy : 2 ≤ (G.neighborSet y).ncard
    · obtain ⟨_, hx_star⟩ := hstar_eq x hx
      obtain ⟨_, hy_star⟩ := hstar_eq y hy
      have hmem_inter : φ ⟨s(x, y), he⟩ ∈ starEdges G (ψ x) ∩ starEdges G (ψ y) := by
        rw [hψ_eq, hx_star, hy_star]
        exact ⟨⟨⟨s(x, y), he⟩, Sym2.mem_mk_left x y, rfl⟩,
          ⟨⟨s(x, y), he⟩, Sym2.mem_mk_right x y, rfl⟩⟩
      have hval := starEdges_inter_subset (ψ.injective.ne hxy) hmem_inter
      exact Subtype.ext hval.symm
    · have hy1 : (G.neighborSet y).ncard = 1 := by
        have := ncard_neighborSet_pos_of_connected hG (by omega) y
        omega
      obtain ⟨hy_eqv, hy_leaf⟩ := hleaf_eq y hy1
      have he_leaf : (lG ⟨y, hy1⟩).1 = ⟨s(x, y), he⟩ :=
        subsingleton_of_ncard_le_one (Set.toFinite _) (by rw [ncard_starEdges, hy1])
          (exists_unique_leaf_edge G ⟨y, hy1⟩).choose_spec (Sym2.mem_mk_right x y)
      have hψy1 : (G.neighborSet (ψ y)).ncard = 1 := by
        rw [hψ_eq, hy_eqv]
        exact (eLeaf ⟨y, hy1⟩).2
      have hmem1 : ψ.lineGraph ⟨s(x, y), he⟩ ∈ starEdges G (ψ y) := by
        rw [← Iso.starEdges_image_lineGraph ψ y]
        exact Set.mem_image_of_mem _ (Sym2.mem_mk_right x y)
      have hmem2 : φ ⟨s(x, y), he⟩ ∈ starEdges G (ψ y) := by
        rw [← he_leaf, ← hy_leaf, hψ_eq, hy_eqv]
        exact (exists_unique_leaf_edge G (eLeaf ⟨y, hy1⟩)).choose_spec
      exact subsingleton_of_ncard_le_one (Set.toFinite _) (by rw [ncard_starEdges, hψy1])
        hmem1 hmem2
    · have hx1 : (G.neighborSet x).ncard = 1 := by
        have := ncard_neighborSet_pos_of_connected hG (by omega) x
        omega
      obtain ⟨hx_eqv, hx_leaf⟩ := hleaf_eq x hx1
      have he_leaf : (lG ⟨x, hx1⟩).1 = ⟨s(x, y), he⟩ :=
        subsingleton_of_ncard_le_one (Set.toFinite _) (by rw [ncard_starEdges, hx1])
          (exists_unique_leaf_edge G ⟨x, hx1⟩).choose_spec (Sym2.mem_mk_left x y)
      have hψx1 : (G.neighborSet (ψ x)).ncard = 1 := by
        rw [hψ_eq, hx_eqv]
        exact (eLeaf ⟨x, hx1⟩).2
      have hmem1 : ψ.lineGraph ⟨s(x, y), he⟩ ∈ starEdges G (ψ x) := by
        rw [← Iso.starEdges_image_lineGraph ψ x]
        exact Set.mem_image_of_mem _ (Sym2.mem_mk_left x y)
      have hmem2 : φ ⟨s(x, y), he⟩ ∈ starEdges G (ψ x) := by
        rw [← he_leaf, ← hx_leaf, hψ_eq, hx_eqv]
        exact (exists_unique_leaf_edge G (eLeaf ⟨x, hx1⟩)).choose_spec
      exact subsingleton_of_ncard_le_one (Set.toFinite _) (by rw [ncard_starEdges, hψx1])
        hmem1 hmem2
    · have hx1 : (G.neighborSet x).ncard = 1 := by
        have := ncard_neighborSet_pos_of_connected hG (by omega) x
        omega
      have hy1 : (G.neighborSet y).ncard = 1 := by
        have := ncard_neighborSet_pos_of_connected hG (by omega) y
        omega
      exact False.elim (not_adj_of_ncard_eq_one_of_connected hG (by omega) hx1 hy1 he)

/-- **Bijectivity in Whitney's Automorphism Theorem**: for a finite connected simple graph `G` with
`5 ≤ Fintype.card V`, `lineGraphAutHom G` is bijective. -/
theorem lineGraphAutHom_bijective_of_five_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h5 : 5 ≤ Fintype.card V) :
    Bijective (lineGraphAutHom G) :=
  ⟨lineGraphAutHom_injective hG (by rw [Nat.card_eq_fintype_card]; omega),
    lineGraphAutHom_surjective_of_five_le hG h5⟩

/-- **Whitney's Automorphism Group Theorem (`|V| ≥ 5`)**: for every finite connected simple graph
`G` on at least `5` vertices, `SimpleGraph.Iso.lineGraph` induces a canonical group isomorphism
`(G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph)`. -/
noncomputable def lineGraphAutMulEquivOfFiveLe [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h5 : 5 ≤ Fintype.card V) :
    (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph) :=
  MulEquiv.ofBijective (lineGraphAutHom G) (lineGraphAutHom_bijective_of_five_le hG h5)

/-- Evaluation of `PaperLib.SimpleGraph.lineGraphAutMulEquivOfFiveLe` at `φ : G ≃g G`. -/
@[simp]
theorem lineGraphAutMulEquivOfFiveLe_apply [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h5 : 5 ≤ Fintype.card V) (φ : G ≃g G) :
    lineGraphAutMulEquivOfFiveLe hG h5 φ = φ.lineGraph := by
  rfl

end WhitneyAutFiveLe

/-! ### 3. Sharpness at `|V| = 2` and `|V| = 4`, plus Nontrivial Witness at `|V| = 5` -/

section SharpnessWitnesses

/-- Sharpness of `3 ≤ Nat.card V` for injectivity: on `K₂` (`⊤ : SimpleGraph (Fin 2)`), which is
connected of order `2`, `lineGraphAutHom` is not injective because swapping `0` and `1` fixes the
unique edge `s(0, 1)`. -/
theorem not_injective_lineGraphAutHom_top_fin_two :
    ¬ Injective (lineGraphAutHom (⊤ : SimpleGraph (Fin 2))) := by
  intro hinj
  let τ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1
      map_rel_iff' := by simp }
  have h1 : lineGraphAutHom (⊤ : SimpleGraph (Fin 2)) τ = 1 := by
    ext ⟨e, he⟩ : 2
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b
      · exact False.elim (he rfl)
      · exact Sym2.eq_swap
      · exact Sym2.eq_swap
      · exact False.elim (he rfl)
  have hτ : τ = 1 := (injective_iff_map_eq_one _).mp hinj τ h1
  have h01 : τ 0 = (1 : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) 0 :=
    congrArg (fun φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) ↦ φ 0) hτ
  exact absurd h01 (by decide)

/-- Explicit edge predicate of the `4`-vertex paw graph on `Fin 4` (triangle `{0, 1, 2}` plus
pendant edge `{0, 3}`). -/
abbrev pawGraphFinFourAdj (a b : Fin 4) : Prop :=
  a ≠ b ∧ ((a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) ∨
    (a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) ∨
    (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
    (a = 0 ∧ b = 3) ∨ (b = 0 ∧ a = 3))

/-- The **paw graph** on `Fin 4`: triangle `{0, 1, 2}` together with pendant edge `{0, 3}`. -/
@[expose]
def pawGraphFinFour : SimpleGraph (Fin 4) where
  Adj := pawGraphFinFourAdj
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by dsimp [pawGraphFinFourAdj] at h ⊢; tauto⟩⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

/-- Decidable adjacency for `PaperLib.SimpleGraph.pawGraphFinFour`. -/
instance instDecidableRelPawGraphFinFourAdj : DecidableRel pawGraphFinFour.Adj := fun a b ↦
  inferInstanceAs (Decidable (pawGraphFinFourAdj a b))

/-- `PaperLib.SimpleGraph.pawGraphFinFour` is connected. -/
theorem connected_pawGraphFinFour : pawGraphFinFour.Connected where
  preconnected u v := by
    have h0 : ∀ x : Fin 4, pawGraphFinFour.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact .refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact (h0 u).symm.trans (h0 v)

/-- Every automorphism of `PaperLib.SimpleGraph.pawGraphFinFour` fixes `0` and `3`, hence is either
`1` or the transposition swapping `1` and `2`; in particular
`Nat.card (pawGraphFinFour ≃g pawGraphFinFour) = 2`. -/
theorem card_pawGraphFinFour_aut :
    Nat.card (pawGraphFinFour ≃g pawGraphFinFour) = 2 := by
  let toPermHom : (pawGraphFinFour ≃g pawGraphFinFour) →* Equiv.Perm (Fin 4) :=
    { toFun := fun φ ↦ φ.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hinj : Injective toPermHom := fun φ ψ h ↦ RelIso.ext fun x ↦ Equiv.congr_fun h x
  have hrange : Set.range toPermHom = {1, Equiv.swap (1 : Fin 4) 2} := by
    ext σ
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, rfl⟩
      have h0 : ∀ x : Fin 4,
          pawGraphFinFour.Adj (φ.toEquiv 0) (φ.toEquiv x) ↔ pawGraphFinFour.Adj 0 x :=
        fun x ↦ φ.map_rel_iff
      have h12 : pawGraphFinFour.Adj (φ.toEquiv 1) (φ.toEquiv 2) :=
        φ.map_rel_iff.mpr (by decide)
      have hmem : ∀ τ : Equiv.Perm (Fin 4),
          (∀ x : Fin 4, pawGraphFinFour.Adj (τ 0) (τ x) ↔ pawGraphFinFour.Adj 0 x) →
          pawGraphFinFour.Adj (τ 1) (τ 2) → τ = 1 ∨ τ = Equiv.swap 1 2 := by decide
      exact hmem φ.toEquiv h0 h12
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · refine ⟨{ toEquiv := Equiv.swap 1 2, map_rel_iff' := ?_ }, rfl⟩
        intro a b
        revert a b
        decide
  rw [← Nat.card_range_of_injective hinj, hrange, Nat.card_coe_set_eq,
    Set.ncard_pair (by decide : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 1 2)]

/-- Sharpness of `5 ≤ Fintype.card V`: on the connected `4`-vertex paw graph `pawGraphFinFour`,
`lineGraphAutHom` is not surjective (`L(pawGraphFinFour)` is the `4`-vertex diamond graph, which
admits an extra automorphism swapping the triangle edge `s(1, 2)` with the pendant edge `s(0, 3)`).
-/
theorem not_surjective_lineGraphAutHom_pawGraphFinFour :
    ¬ Surjective (lineGraphAutHom pawGraphFinFour) := by
  intro hsurj
  have hbij : Bijective (lineGraphAutHom pawGraphFinFour) :=
    ⟨lineGraphAutHom_injective connected_pawGraphFinFour (by rw [Nat.card_fin]; decide), hsurj⟩
  let e12 : pawGraphFinFour.edgeSet := ⟨s(1, 2), by decide⟩
  let e03 : pawGraphFinFour.edgeSet := ⟨s(0, 3), by decide⟩
  let e01 : pawGraphFinFour.edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : pawGraphFinFour.edgeSet := ⟨s(0, 2), by decide⟩
  have he_ne12_03 : e12 ≠ e03 := by decide
  have he_ne01_02 : e01 ≠ e02 := by decide
  have hmem : ∀ e : pawGraphFinFour.edgeSet, e = e01 ∨ e = e02 ∨ e = e12 ∨ e = e03 := by
    rintro ⟨c, hc⟩
    induction c using Sym2.ind with
    | _ x y =>
      fin_cases x <;> fin_cases y <;> revert hc <;> decide
  let α : pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph :=
    { toEquiv := Equiv.swap e12 e03
      map_rel_iff' := by
        intro a b
        simp only [lineGraph_adj_iff_exists]
        rcases hmem a with h1 | h1 | h1 | h1 <;>
          rcases hmem b with h2 | h2 | h2 | h2 <;>
          rw [h1, h2] <;> decide }
  let β : pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph :=
    { toEquiv := Equiv.swap e01 e02
      map_rel_iff' := by
        intro a b
        simp only [lineGraph_adj_iff_exists]
        rcases hmem a with h1 | h1 | h1 | h1 <;>
          rcases hmem b with h2 | h2 | h2 | h2 <;>
          rw [h1, h2] <;> decide }
  let S : Finset (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) := {1, α, β}
  have h1α : (1 : pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) ≠ α := fun h ↦
    he_ne12_03 (by simpa [α] using congrArg (fun γ ↦ γ e12) h)
  have h1β : (1 : pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) ≠ β := fun h ↦
    he_ne01_02 (by simpa [β] using congrArg (fun γ ↦ γ e01) h)
  have hαβ : α ≠ β := by
    intro h
    have hev := congrArg (fun γ ↦ γ e12) h
    have hα_e12 : α e12 = e03 := Equiv.swap_apply_left e12 e03
    have hβ_e12 : β e12 = e12 :=
      Equiv.swap_apply_of_ne_of_ne (by decide : e12 ≠ e01) (by decide : e12 ≠ e02)
    rw [hα_e12, hβ_e12] at hev
    exact he_ne12_03 hev.symm
  have hScard : S.card = 3 := by simp [S, h1α, h1β, hαβ]
  have : Finite (pawGraphFinFour ≃g pawGraphFinFour) :=
    Nat.finite_of_card_ne_zero (by rw [card_pawGraphFinFour_aut]; decide)
  have : Finite (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) :=
    Finite.of_surjective _ hsurj
  let _ : Fintype (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) := Fintype.ofFinite _
  have hle : 3 ≤ Nat.card (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) := by
    rw [Nat.card_eq_fintype_card, ← hScard]
    exact Finset.card_le_univ S
  have heq : Nat.card (pawGraphFinFour ≃g pawGraphFinFour) =
      Nat.card (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [card_pawGraphFinFour_aut] at heq
  omega

/-- No group isomorphism exists between `Aut(pawGraphFinFour)` and `Aut(L(pawGraphFinFour))`. -/
theorem isEmpty_pawGraphFinFour_aut_mulEquiv_lineGraph :
    IsEmpty ((pawGraphFinFour ≃g pawGraphFinFour) ≃*
      (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph)) := by
  refine ⟨fun e ↦ not_surjective_lineGraphAutHom_pawGraphFinFour ?_⟩
  have : Finite (pawGraphFinFour ≃g pawGraphFinFour) :=
    Nat.finite_of_card_ne_zero (by rw [card_pawGraphFinFour_aut]; decide)
  have : Finite (pawGraphFinFour.lineGraph ≃g pawGraphFinFour.lineGraph) :=
    Finite.of_equiv _ e.toEquiv
  exact (Finite.injective_iff_surjective_of_equiv e.toEquiv).mp
    (lineGraphAutHom_injective connected_pawGraphFinFour (by rw [Nat.card_fin]; decide))

/-- Nontrivial positive witness at `|V| = 5`: the `5`-cycle `cycleGraph 5` satisfies
`Nonempty ((cycleGraph 5 ≃g cycleGraph 5) ≃*
((cycleGraph 5).lineGraph ≃g (cycleGraph 5).lineGraph))` with nontrivial automorphism group. -/
theorem cycleGraph_five_aut_mulEquiv_lineGraph :
    Nonempty (((cycleGraph 5) ≃g (cycleGraph 5)) ≃*
      ((cycleGraph 5).lineGraph ≃g (cycleGraph 5).lineGraph)) ∧
      Nontrivial ((cycleGraph 5) ≃g (cycleGraph 5)) := by
  refine ⟨⟨lineGraphAutMulEquivOfFiveLe connected_cycleGraph_add_one (by decide)⟩, ?_⟩
  let rot : (cycleGraph 5) ≃g (cycleGraph 5) :=
    { toEquiv := Equiv.addRight (1 : Fin 5)
      map_rel_iff' := by
        intro a b
        revert a b
        decide }
  refine ⟨⟨1, rot, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun φ : (cycleGraph 5) ≃g (cycleGraph 5) ↦ φ 0) h
  exact absurd h0 (by decide)

end SharpnessWitnesses

end PaperLib.SimpleGraph
