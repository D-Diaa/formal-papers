/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.ProjectiveSteiner
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

/-!
# High-Girth and High-Cogirth Steiner Triple Systems

Erdős girth (`PaperLib.SteinerTriple.HasErdosGirthAtLeast`) of triple families, labelled disjoint
unions (`PaperLib.SteinerTriple.labelledBlocks`) and pair cogirth
(`PaperLib.SteinerTriple.HasPairCogirthAtLeast`) of pairs of triple families, unconditional
low-girth and low-cogirth theorems under standard Lean axioms (Erdős girth `4` of every Steiner
triple system, equivalence of Erdős girth `5` with `SteinerTriple.IsAntiPasch`, equivalence of pair
cogirth `3` and `4` with edge-disjointness), explicit order-`7` edge-disjoint cyclic Fano witnesses
(`PaperLib.SteinerTriple.dualFanoBlocks`,
`PaperLib.SteinerTriple.exists_disjoint_isSteinerTriple_girth_cogirth_four_fin_seven`,
`PaperLib.SteinerTriple.exists_disjoint_isSteinerTriple_girth_cogirth_four_of_card_eq_seven`),
small-order and non-admissible hypothesis-sharpness counterexamples (`Fin 3`, `Fin 7` at girth `5`,
and non-admissible orders), and union `3`-uniform hypergraphs
(`PaperLib.SteinerTriple.unionUniformHypergraph`) with exact edge count, pair codegree `≤ 2`, and
cogirth-to-local-sparsity transfer under standard Lean axioms.

## Main declarations

- `PaperLib.SteinerTriple.HasErdosGirthAtLeast`, `PaperLib.SteinerTriple.hasErdosGirthAtLeast_def`,
  `PaperLib.SteinerTriple.hasErdosGirthAtLeast_iff`,
  `PaperLib.SteinerTriple.HasErdosGirthAtLeast.mono_g`,
  `PaperLib.SteinerTriple.HasErdosGirthAtLeast.subset`,
  `PaperLib.SteinerTriple.hasErdosGirthAtLeast_map_iff`,
  `PaperLib.SteinerTriple.Iso.hasErdosGirthAtLeast_iff`:
  Erdős girth predicate, monotonicity, and isomorphism invariance.
- `PaperLib.SteinerTriple.hasErdosGirthAtLeast_three`,
  `PaperLib.SteinerTriple.hasErdosGirthAtLeast_four`,
  `PaperLib.SteinerTriple.hasErdosGirthAtLeast_five_iff_isAntiPasch`: unconditional Erdős girth `3`
  and `4` for Steiner triple systems, and equivalence between Erdős girth `5` and `IsAntiPasch`.
- `PaperLib.SteinerTriple.labelledBlocks`, `PaperLib.SteinerTriple.mem_labelledBlocks_iff`,
  `PaperLib.SteinerTriple.card_labelledBlocks`, `PaperLib.SteinerTriple.HasPairCogirthAtLeast`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_def`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_iff`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_iff_subfamilies`,
  `PaperLib.SteinerTriple.HasPairCogirthAtLeast.symm`,
  `PaperLib.SteinerTriple.HasPairCogirthAtLeast.mono_g`,
  `PaperLib.SteinerTriple.HasPairCogirthAtLeast.subset`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_map_iff`,
  `PaperLib.SteinerTriple.Iso.hasPairCogirthAtLeast_iff`: labelled disjoint union and pair cogirth
  calculus.
- `PaperLib.SteinerTriple.hasPairCogirthAtLeast_three_iff_disjoint`,
  `PaperLib.SteinerTriple.disjoint_of_hasPairCogirthAtLeast`,
  `PaperLib.SteinerTriple.HasPairCogirthAtLeast.disjoint`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_four_of_disjoint`,
  `PaperLib.SteinerTriple.hasPairCogirthAtLeast_four_iff_disjoint`: equivalence of cogirth `3` and
  `4` with edge-disjointness under standard Lean axioms.
- `PaperLib.SteinerTriple.dualFanoBlocks`,
  `PaperLib.SteinerTriple.instIsSteinerTripleDualFanoBlocks`,
  `PaperLib.SteinerTriple.disjoint_fanoBlocks_dualFanoBlocks`,
  `PaperLib.SteinerTriple.exists_disjoint_isSteinerTriple_girth_cogirth_four_fin_seven`,
  `PaperLib.SteinerTriple.exists_disjoint_isSteinerTriple_girth_cogirth_four_of_card_eq_seven`,
  `PaperLib.SteinerTriple.not_exists_disjoint_isSteinerTriple_fin_three`,
  `PaperLib.SteinerTriple.not_exists_isSteinerTriple_hasPairCogirthAtLeast_three_fin_three`,
  `PaperLib.SteinerTriple.not_exists_isSteinerTriple_hasErdosGirthAtLeast_five_fin_seven`,
  `PaperLib.SteinerTriple.not_exists_isSteinerTriple_of_not_isAdmissibleOrder`: explicit
  `(t, g) = (7, 4)` base case and sharpness counterexamples under standard Lean axioms.
- `PaperLib.SteinerTriple.unionUniformHypergraph`,
  `PaperLib.SteinerTriple.three_mul_card_edges_unionUniformHypergraph`,
  `PaperLib.SteinerTriple.card_edges_unionUniformHypergraph`,
  `PaperLib.SteinerTriple.maxCodegree_two_unionUniformHypergraph_le`,
  `PaperLib.SteinerTriple.maxCodegree_two_unionUniformHypergraph_eq_two`,
  `PaperLib.SteinerTriple.card_edges_induce_unionUniformHypergraph_le`: union `3`-uniform
  hypergraph, exact edge counts, codegree `2` bounds, and local sparsity from pair cogirth.
-/

public section

open Finset
open _root_.SteinerTriple hiding map card_map

namespace PaperLib.SteinerTriple

/-! ### Erdős girth of triple families -/

section ErdosGirth

variable {V W : Type*}

/-- A block family `blocks : Finset (Finset V)` has *Erdős girth at least `g`*
(`PaperLib.SteinerTriple.HasErdosGirthAtLeast g blocks`) if no subfamily `F ⊆ blocks` of
cardinality `2 ≤ #F < g` spans at most `#F + 2` vertices, i.e., `#F + 3 ≤ #(F.biUnion id)`. -/
@[expose] def HasErdosGirthAtLeast (g : ℕ) (blocks : Finset (Finset V)) : Prop :=
  ∀ F ⊆ blocks, 2 ≤ #F → #F < g → #F + 3 ≤ (by classical exact #(F.biUnion id))

/-- Definitional unfolding of `PaperLib.SteinerTriple.HasErdosGirthAtLeast`. -/
lemma hasErdosGirthAtLeast_def (g : ℕ) (blocks : Finset (Finset V)) :
    HasErdosGirthAtLeast g blocks =
      (∀ F ⊆ blocks, 2 ≤ #F → #F < g → #F + 3 ≤ (by classical exact #(F.biUnion id))) := rfl

/-- Explicit characterization of `PaperLib.SteinerTriple.HasErdosGirthAtLeast` under
`[DecidableEq V]`. -/
lemma hasErdosGirthAtLeast_iff [DecidableEq V] {g : ℕ}
    {blocks : Finset (Finset V)} :
    HasErdosGirthAtLeast g blocks ↔
      ∀ F ⊆ blocks, 2 ≤ #F → #F < g → #F + 3 ≤ #(F.biUnion id) := by
  rw [hasErdosGirthAtLeast_def]
  convert Iff.rfl

/-- Every block family vacuously satisfies `HasErdosGirthAtLeast g` when `g ≤ 2`. -/
lemma hasErdosGirthAtLeast_of_le_two {g : ℕ} (hg : g ≤ 2) (blocks : Finset (Finset V)) :
    HasErdosGirthAtLeast g blocks := fun _ _ h2 hlt ↦ absurd (h2.trans_lt hlt) (by omega)

/-- Every block family vacuously satisfies `HasErdosGirthAtLeast 0`. -/
@[simp] lemma hasErdosGirthAtLeast_zero (blocks : Finset (Finset V)) :
    HasErdosGirthAtLeast 0 blocks := hasErdosGirthAtLeast_of_le_two (by decide) blocks

/-- Every block family vacuously satisfies `HasErdosGirthAtLeast 1`. -/
@[simp] lemma hasErdosGirthAtLeast_one (blocks : Finset (Finset V)) :
    HasErdosGirthAtLeast 1 blocks := hasErdosGirthAtLeast_of_le_two (by decide) blocks

/-- Every block family vacuously satisfies `HasErdosGirthAtLeast 2`. -/
@[simp] lemma hasErdosGirthAtLeast_two (blocks : Finset (Finset V)) :
    HasErdosGirthAtLeast 2 blocks := hasErdosGirthAtLeast_of_le_two le_rfl blocks

/-- Downward monotonicity of `PaperLib.SteinerTriple.HasErdosGirthAtLeast` in the girth parameter
`g`. -/
lemma HasErdosGirthAtLeast.mono_g {g₁ g₂ : ℕ} {blocks : Finset (Finset V)}
    (h : HasErdosGirthAtLeast g₂ blocks) (hg : g₁ ≤ g₂) :
    HasErdosGirthAtLeast g₁ blocks :=
  fun F hF h2 hlt ↦ h F hF h2 (hlt.trans_le hg)

/-- Subset monotonicity of `PaperLib.SteinerTriple.HasErdosGirthAtLeast` in the block family. -/
lemma HasErdosGirthAtLeast.subset {g : ℕ} {blocks₁ blocks₂ : Finset (Finset V)}
    (h : HasErdosGirthAtLeast g blocks₂) (hsub : blocks₁ ⊆ blocks₂) :
    HasErdosGirthAtLeast g blocks₁ :=
  fun F hF ↦ h F (hF.trans hsub)

private lemma biUnion_id_map [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (G : Finset (Finset V)) :
    (_root_.SteinerTriple.map e G).biUnion id = (G.biUnion id).map e.toEmbedding := by
  ext y
  simp only [mem_biUnion, mem_map_iff, id_eq, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨B, hB, hy⟩ ↦ ⟨e.symm y, ⟨B.map e.symm.toEmbedding, hB,
      mem_map.mpr ⟨y, hy, rfl⟩⟩, e.apply_symm_apply y⟩,
    fun ⟨x, ⟨A, hA, hx⟩, hxy⟩ ↦ ⟨A.map e.toEmbedding, mem_map_iff.mp (map_mem_map_iff.mpr hA),
      hxy ▸ mem_map.mpr ⟨x, hx, rfl⟩⟩⟩

private lemma hasErdosGirthAtLeast_map_imp (e : V ≃ W) {g : ℕ} {blocks : Finset (Finset V)}
    (h : HasErdosGirthAtLeast g blocks) :
    HasErdosGirthAtLeast g (_root_.SteinerTriple.map e blocks) := by
  classical
  rw [hasErdosGirthAtLeast_iff] at h ⊢
  intro F hF h2 hlt
  let F' : Finset (Finset V) := _root_.SteinerTriple.map e.symm F
  have hF'sub : F' ⊆ blocks := fun A hA ↦
    map_mem_map_iff.mp (hF (mem_map_iff.mp hA))
  have hcardF : #F' = #F := _root_.SteinerTriple.card_map _ _
  have hbound := h F' hF'sub (hcardF.symm ▸ h2) (hcardF.symm ▸ hlt)
  rwa [hcardF, biUnion_id_map e.symm F, Finset.card_map] at hbound

/-- Transport along an equivalence `e : V ≃ W` preserves and reflects `HasErdosGirthAtLeast`. -/
@[simp] lemma hasErdosGirthAtLeast_map_iff (e : V ≃ W) {g : ℕ} {blocks : Finset (Finset V)} :
    HasErdosGirthAtLeast g (_root_.SteinerTriple.map e blocks) ↔
      HasErdosGirthAtLeast g blocks := by
  refine ⟨fun h ↦ ?_, hasErdosGirthAtLeast_map_imp e⟩
  have hback : _root_.SteinerTriple.map e.symm (_root_.SteinerTriple.map e blocks) = blocks := by
    ext B; rw [mem_map_iff]; exact map_mem_map_iff
  exact hback ▸ hasErdosGirthAtLeast_map_imp e.symm h

/-- Bundled block-family isomorphisms preserve and reflect `HasErdosGirthAtLeast`. -/
lemma Iso.hasErdosGirthAtLeast_iff {blocks₁ : Finset (Finset V)} {blocks₂ : Finset (Finset W)}
    (f : Iso blocks₁ blocks₂) {g : ℕ} :
    HasErdosGirthAtLeast g blocks₁ ↔ HasErdosGirthAtLeast g blocks₂ := by
  have hmap : blocks₂ = _root_.SteinerTriple.map f.toEquiv blocks₁ := by
    ext B; rw [mem_map_iff, f.symm_map_mem]
  rw [hmap, hasErdosGirthAtLeast_map_iff]

private lemma card_inter_le_one_of_ne [DecidableEq V] {blocks : Finset (Finset V)}
    [IsSteinerTriple blocks] {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocks) (hB₂ : B₂ ∈ blocks)
    (hne : B₁ ≠ B₂) : #(B₁ ∩ B₂) ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #(B₁ ∩ B₂))
  rw [mem_inter] at hx hy
  exact hne (eq_of_mem_of_mem hB₁ hB₂ hxy hx.1 hy.1 hx.2 hy.2)

private lemma five_le_card_union_of_ne [DecidableEq V] {blocks : Finset (Finset V)}
    [IsSteinerTriple blocks] {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocks) (hB₂ : B₂ ∈ blocks)
    (hne : B₁ ≠ B₂) : 5 ≤ #(B₁ ∪ B₂) := by
  have hinter := card_inter_le_one_of_ne hB₁ hB₂ hne
  have hunion := card_union_add_card_inter B₁ B₂
  rw [card_of_mem hB₁, card_of_mem hB₂] at hunion
  omega

/-- Every Steiner triple design unconditionally satisfies `HasErdosGirthAtLeast 3`. -/
theorem hasErdosGirthAtLeast_three (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    HasErdosGirthAtLeast 3 blocks := by
  classical
  rw [hasErdosGirthAtLeast_iff]
  intro F hF h2 hlt
  have hF2 : #F = 2 := by omega
  obtain ⟨B₁, B₂, hne, rfl⟩ := card_eq_two.mp hF2
  have hB₁ : B₁ ∈ blocks := hF (mem_insert_self _ _)
  have hB₂ : B₂ ∈ blocks := hF (mem_insert_of_mem (mem_singleton_self _))
  have hspan : ({B₁, B₂} : Finset (Finset V)).biUnion id = B₁ ∪ B₂ := by ext x; simp
  rw [hF2, hspan]
  exact five_le_card_union_of_ne hB₁ hB₂ hne

/-- Every Steiner triple design unconditionally satisfies `HasErdosGirthAtLeast 4`. -/
theorem hasErdosGirthAtLeast_four (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    HasErdosGirthAtLeast 4 blocks := by
  classical
  have hg3 := (hasErdosGirthAtLeast_three blocks)
  rw [hasErdosGirthAtLeast_iff] at hg3 ⊢
  intro F hF h2 hlt
  rcases (by omega : #F = 2 ∨ #F = 3) with hF2 | hF3
  · exact hg3 F hF h2 (by omega)
  · obtain ⟨B₁, B₂, B₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hF3
    have hB₁ : B₁ ∈ blocks := hF (by simp)
    have hB₂ : B₂ ∈ blocks := hF (by simp)
    have hB₃ : B₃ ∈ blocks := hF (by simp)
    have hspan : ({B₁, B₂, B₃} : Finset (Finset V)).biUnion id = B₁ ∪ B₂ ∪ B₃ := by ext x; simp
    rw [hF3, hspan]
    by_contra hle
    have h5 : 5 ≤ #(B₁ ∪ B₂) := five_le_card_union_of_ne hB₁ hB₂ h12
    have heq : B₁ ∪ B₂ = B₁ ∪ B₂ ∪ B₃ :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have hB₃sub : B₃ ⊆ B₁ ∪ B₂ := subset_union_right.trans heq.symm.subset
    have hdecomp : B₃ = B₃ ∩ B₁ ∪ B₃ ∩ B₂ := by
      ext x
      simp only [mem_union, mem_inter]
      exact ⟨fun hx ↦ (mem_union.mp (hB₃sub hx)).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩)
        (fun h2 ↦ Or.inr ⟨hx, h2⟩), fun h ↦ h.elim And.left And.left⟩
    have hc1 : #(B₃ ∩ B₁) ≤ 1 := card_inter_le_one_of_ne hB₃ hB₁ h13.symm
    have hc2 : #(B₃ ∩ B₂) ≤ 1 := card_inter_le_one_of_ne hB₃ hB₂ h23.symm
    have hc3 : #B₃ ≤ #(B₃ ∩ B₁) + #(B₃ ∩ B₂) := by
      conv_lhs => rw [hdecomp]
      exact card_union_le _ _
    have hB₃card := card_of_mem hB₃
    omega

/-- In a Steiner triple design, `HasErdosGirthAtLeast 5 blocks` holds if and only if `blocks` is
anti-Pasch (`SteinerTriple.IsAntiPasch blocks`). -/
theorem hasErdosGirthAtLeast_five_iff_isAntiPasch (blocks : Finset (Finset V))
    [IsSteinerTriple blocks] :
    HasErdosGirthAtLeast 5 blocks ↔ IsAntiPasch blocks := by
  classical
  rw [hasErdosGirthAtLeast_iff, isAntiPasch_iff]
  constructor
  · intro hg5 P hP hPsub
    have hcardP : Nat.card P = 4 := hP.card_eq_four
    rcases hP with ⟨a, b, c, d, e, f, _, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
    let F : Finset (Finset V) := {B₁, B₂, B₃, B₄}
    have hcoeF : (F : Set (Finset V)) = {B₁, B₂, B₃, B₄} := by simp [F]
    have hFcard : #F = 4 := by
      rw [← hcoeF] at hcardP
      exact (Nat.card_eq_finsetCard F).symm.trans hcardP
    have hFsub : F ⊆ blocks := fun B hB ↦ hPsub (hcoeF ▸ mem_coe.mpr hB)
    have hspan_sub : F.biUnion id ⊆ ({a, b, c, d, e, f} : Finset V) := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨B, hBF, hxB⟩
      have hxcoe : x ∈ (B : Set V) := mem_coe.mpr hxB
      simp only [F, mem_insert, mem_singleton] at hBF
      rcases hBF with rfl | rfl | rfl | rfl
      · rw [h₁] at hxcoe; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxcoe
        rcases hxcoe with rfl | rfl | rfl <;> simp
      · rw [h₂] at hxcoe; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxcoe
        rcases hxcoe with rfl | rfl | rfl <;> simp
      · rw [h₃] at hxcoe; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxcoe
        rcases hxcoe with rfl | rfl | rfl <;> simp
      · rw [h₄] at hxcoe; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxcoe
        rcases hxcoe with rfl | rfl | rfl <;> simp
    have hcard_six : #({a, b, c, d, e, f} : Finset V) ≤ 6 :=
      (card_insert_le _ _).trans <| Nat.add_le_add_right
        ((card_insert_le _ _).trans <| Nat.add_le_add_right
          ((card_insert_le _ _).trans <| Nat.add_le_add_right
            ((card_insert_le _ _).trans <| Nat.add_le_add_right
              ((card_insert_le _ _).trans (by simp)) 1) 1) 1) 1
    have hle6 : #(F.biUnion id) ≤ 6 := (card_le_card hspan_sub).trans hcard_six
    have hge7 : 7 ≤ #(F.biUnion id) := by
      simpa [hFcard] using hg5 F hFsub (by omega) (by omega)
    omega
  · intro hAP F hF h2 hlt
    have hg4 := (hasErdosGirthAtLeast_iff.mp (hasErdosGirthAtLeast_four blocks))
    rcases (by omega : #F < 4 ∨ #F = 4) with hlt4 | hF4
    · exact hg4 F hF h2 hlt4
    · rw [hF4]
      by_contra hle
      set U := F.biUnion id
      have hUle : #U ≤ 6 := by omega
      have herase_span : ∀ B ∈ F, (F.erase B).biUnion id = U := fun B hBF ↦ by
        have hcF' : #(F.erase B) = 3 := by rw [card_erase_of_mem hBF, hF4]
        have h6 : 6 ≤ #((F.erase B).biUnion id) := by
          simpa [hcF'] using hg4 (F.erase B) ((erase_subset B F).trans hF) (by omega) (by omega)
        have hsub : (F.erase B).biUnion id ⊆ U := biUnion_subset_biUnion_of_subset_left _
          (erase_subset B F)
        exact eq_of_subset_of_card_le hsub (hUle.trans h6)
      obtain ⟨B₁, hB₁F⟩ := card_pos.mp (by omega : 0 < #F)
      have hdeg_ge : ∀ x ∈ U, 2 ≤ #(F.filter (x ∈ ·)) := fun x hxU ↦ by
        rcases mem_biUnion.mp hxU with ⟨C₁, hC₁F, hxC₁⟩
        have hxU' : x ∈ (F.erase C₁).biUnion id := by rwa [herase_span C₁ hC₁F]
        rcases mem_biUnion.mp hxU' with ⟨C₂, hC₂E, hxC₂⟩
        have hne : C₂ ≠ C₁ := (mem_erase.mp hC₂E).1
        have hpair : ({C₂, C₁} : Finset (Finset V)) ⊆ F.filter (x ∈ ·) := by
          intro C hC
          rcases mem_insert.mp hC with rfl | hC'
          · exact mem_filter.mpr ⟨mem_of_mem_erase hC₂E, hxC₂⟩
          · rw [mem_singleton.mp hC']; exact mem_filter.mpr ⟨hC₁F, hxC₁⟩
        exact (card_pair hne).symm ▸ card_le_card hpair
      have hsum_inc : ∑ x ∈ U, #(F.filter (x ∈ ·)) = 12 := by
        have h1 : ∀ x ∈ U, #(F.filter (x ∈ ·)) = ∑ B ∈ F, if x ∈ B then 1 else 0 := fun x _ ↦ by
          rw [card_eq_sum_ones, sum_filter]
        rw [sum_congr rfl h1, sum_comm]
        have h2' : ∀ B ∈ F, (∑ x ∈ U, if x ∈ B then 1 else 0) = 3 := fun B hBF ↦ by
          have hBU : B ⊆ U := subset_biUnion_of_mem id hBF
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBU, ← card_eq_sum_ones,
            card_of_mem (hF hBF)]
        rw [sum_congr rfl h2', sum_const, hF4, smul_eq_mul]
      have hU6 : #U = 6 := by
        have hcF' : #(F.erase B₁) = 3 := by rw [card_erase_of_mem hB₁F, hF4]
        have h6 : 6 ≤ #((F.erase B₁).biUnion id) := by
          simpa [hcF'] using hg4 (F.erase B₁) ((erase_subset B₁ F).trans hF) (by omega) (by omega)
        rw [herase_span B₁ hB₁F] at h6
        omega
      have hdeg_eq : ∀ x ∈ U, #(F.filter (x ∈ ·)) = 2 := by
        have hsum_eq : ∑ x ∈ U, 2 = ∑ x ∈ U, #(F.filter (x ∈ ·)) := by
          rw [sum_const, hU6, smul_eq_mul, hsum_inc]
        exact fun x hx ↦ ((sum_eq_sum_iff_of_le hdeg_ge).mp hsum_eq x hx).symm
      -- Extract the four blocks of `F` and show `F` forms a Pasch configuration.
      obtain ⟨a, haB₁⟩ := nonempty_of_mem (hF hB₁F)
      have haU : a ∈ U := mem_biUnion.mpr ⟨B₁, hB₁F, haB₁⟩
      have ha_erase : #( (F.erase B₁).filter (a ∈ ·) ) = 1 := by
        have hfilt : (F.erase B₁).filter (a ∈ ·) = (F.filter (a ∈ ·)).erase B₁ := filter_erase _ _ _
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨hB₁F, haB₁⟩), hdeg_eq a haU]
      obtain ⟨B₂, hB₂_eq⟩ := card_eq_one.mp ha_erase
      have hB₂_mem : B₂ ∈ (F.erase B₁).filter (a ∈ ·) := hB₂_eq ▸ mem_singleton_self B₂
      have hB₂E : B₂ ∈ F.erase B₁ := (mem_filter.mp hB₂_mem).1
      have haB₂ : a ∈ B₂ := (mem_filter.mp hB₂_mem).2
      have hB₂F : B₂ ∈ F := mem_of_mem_erase hB₂E
      have hB₂neB₁ : B₂ ≠ B₁ := (mem_erase.mp hB₂E).1
      have hrem_card : #((F.erase B₁).erase B₂) = 2 := by
        rw [card_erase_of_mem hB₂E, card_erase_of_mem hB₁F, hF4]
      obtain ⟨B₃, B₄, hB₃neB₄, hrem_eq⟩ := card_eq_two.mp hrem_card
      have hB₃rem : B₃ ∈ (F.erase B₁).erase B₂ := hrem_eq ▸ mem_insert_self _ _
      have hB₄rem : B₄ ∈ (F.erase B₁).erase B₂ :=
        hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hB₃F : B₃ ∈ F := mem_of_mem_erase (mem_of_mem_erase hB₃rem)
      have hB₄F : B₄ ∈ F := mem_of_mem_erase (mem_of_mem_erase hB₄rem)
      have hB₃neB₂ : B₃ ≠ B₂ := (mem_erase.mp hB₃rem).1
      have hB₃neB₁ : B₃ ≠ B₁ := (mem_erase.mp (mem_of_mem_erase hB₃rem)).1
      have hB₄neB₂ : B₄ ≠ B₂ := (mem_erase.mp hB₄rem).1
      have hB₄neB₁ : B₄ ≠ B₁ := (mem_erase.mp (mem_of_mem_erase hB₄rem)).1
      have hFeq : F = {B₁, B₂, B₃, B₄} := by
        ext B
        constructor
        · intro hBF
          by_cases h1 : B = B₁
          · simp [h1]
          · by_cases h2 : B = B₂
            · simp [h2]
            · have hrem : B ∈ (F.erase B₁).erase B₂ :=
                mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hBF⟩⟩
              rw [hrem_eq] at hrem
              rcases mem_insert.mp hrem with rfl | h4
              · simp
              · simp [mem_singleton.mp h4]
        · intro hB
          simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl <;> assumption
      have ha_not_B₃ : a ∉ B₃ := fun ha3 ↦ by
        have hm : B₃ ∈ (F.erase B₁).filter (a ∈ ·) :=
          mem_filter.mpr ⟨mem_of_mem_erase hB₃rem, ha3⟩
        rw [hB₂_eq, mem_singleton] at hm
        exact hB₃neB₂ hm
      -- Every point in `U` lies in exactly two of `{B₁, B₂, B₃, B₄}`.
      have hmem_two : ∀ x ∈ U, ∀ C₁ C₂ : Finset V, C₁ ∈ F → C₂ ∈ F → C₁ ≠ C₂ →
          x ∈ C₁ → x ∈ C₂ → ∀ C₃ ∈ F, C₃ ≠ C₁ → C₃ ≠ C₂ → x ∉ C₃ := by
        intro x hxU C₁ C₂ hC₁ hC₂ h12 hx1 hx2 C₃ hC₃ h31 h32 hx3
        have hsub3 : ({C₁, C₂, C₃} : Finset (Finset V)) ⊆ F.filter (x ∈ ·) := by
          intro C hC
          simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hC₁, hx1⟩
          · exact mem_filter.mpr ⟨hC₂, hx2⟩
          · exact mem_filter.mpr ⟨hC₃, hx3⟩
        have hc3 : #({C₁, C₂, C₃} : Finset (Finset V)) = 3 :=
          card_eq_three.mpr ⟨C₁, C₂, C₃, h12, h31.symm, h32.symm, rfl⟩
        have hle2 := (hc3 ▸ card_le_card hsub3).trans_eq (hdeg_eq x hxU)
        omega
      -- Every point in `U` missing two blocks of `{B₁, B₂, B₃, B₄}` must lie in the other two.
      have hmem_other : ∀ x ∈ U, (x ∈ B₁ ∨ x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄) ∧
          (x ∈ B₁ → x ∉ B₂ → x ∉ B₃ → x ∈ B₄) := by
        intro x hxU
        refine ⟨by rcases mem_biUnion.mp hxU with ⟨B, hBF, hxB⟩; rw [hFeq] at hBF
                   simp only [mem_insert, mem_singleton] at hBF
                   rcases hBF with rfl | rfl | rfl | rfl <;> tauto, fun hx1 hn2 hn3 ↦ ?_⟩
        by_contra hn4
        have hsub1 : F.filter (x ∈ ·) ⊆ {B₁} := fun B hB ↦ by
          rcases mem_filter.mp hB with ⟨hBF, hxB⟩
          rw [hFeq] at hBF
          simp only [mem_insert, mem_singleton] at hBF
          rcases hBF with rfl | rfl | rfl | rfl
          · exact mem_singleton_self _
          · exact absurd hxB hn2
          · exact absurd hxB hn3
          · exact absurd hxB hn4
        have hle1 := (card_le_card hsub1).trans_eq (card_singleton B₁)
        have heq2 := hdeg_eq x hxU
        omega
      -- Look at `B₁ \ {a}`: `#(B₁.erase a) = 2`, one point lies in `B₃` and one in `B₄`.
      have ha_not_B₄ : a ∉ B₄ :=
        hmem_two a haU B₁ B₂ hB₁F hB₂F hB₂neB₁.symm haB₁ haB₂ B₄ hB₄F hB₄neB₁ hB₄neB₂
      obtain ⟨p₁, p₂, hp12, hp_eq⟩ :=
        card_eq_two.mp (by rw [card_erase_of_mem haB₁, card_of_mem (hF hB₁F)] : #(B₁.erase a) = 2)
      have hp₁B₁ : p₁ ∈ B₁ := mem_of_mem_erase (hp_eq ▸ mem_insert_self _ _)
      have hp₁nea : p₁ ≠ a := (mem_erase.mp (hp_eq ▸ mem_insert_self _ _)).1
      have hp₂B₁ : p₂ ∈ B₁ :=
        mem_of_mem_erase (hp_eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hp₂nea : p₂ ≠ a :=
        (mem_erase.mp (hp_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hp₁_not_B₂ : p₁ ∉ B₂ := fun hp ↦
        hB₂neB₁.symm (eq_of_mem_of_mem (hF hB₁F) (hF hB₂F) hp₁nea hp₁B₁ haB₁ hp haB₂)
      have hp₂_not_B₂ : p₂ ∉ B₂ := fun hp ↦
        hB₂neB₁.symm (eq_of_mem_of_mem (hF hB₁F) (hF hB₂F) hp₂nea hp₂B₁ haB₁ hp haB₂)
      -- Exactly one of `p₁, p₂` lies in `B₃`, and the other lies in `B₄`.
      have hex_b : ∃ b ∈ B₁, b ≠ a ∧ b ∈ B₃ ∧ b ∉ B₂ := by
        by_cases hp₁3 : p₁ ∈ B₃
        · exact ⟨p₁, hp₁B₁, hp₁nea, hp₁3, hp₁_not_B₂⟩
        · have hp₁U : p₁ ∈ U := mem_biUnion.mpr ⟨B₁, hB₁F, hp₁B₁⟩
          have hp₁4 : p₁ ∈ B₄ := (hmem_other p₁ hp₁U).2 hp₁B₁ hp₁_not_B₂ hp₁3
          by_cases hp₂3 : p₂ ∈ B₃
          · exact ⟨p₂, hp₂B₁, hp₂nea, hp₂3, hp₂_not_B₂⟩
          · have hp₂U : p₂ ∈ U := mem_biUnion.mpr ⟨B₁, hB₁F, hp₂B₁⟩
            have hp₂4 : p₂ ∈ B₄ := (hmem_other p₂ hp₂U).2 hp₂B₁ hp₂_not_B₂ hp₂3
            exact False.elim (hB₄neB₁.symm
              (eq_of_mem_of_mem (hF hB₁F) (hF hB₄F) hp12 hp₁B₁ hp₂B₁ hp₁4 hp₂4))
      obtain ⟨b, hbB₁, hbnea, hbB₃, hb_not_B₂⟩ := hex_b
      -- Symmetrically, find `c ∈ B₂` with `c ≠ a`, `c ∈ B₃`, `c ∉ B₁`.
      obtain ⟨q₁, q₂, hq12, hq_eq⟩ :=
        card_eq_two.mp (by rw [card_erase_of_mem haB₂, card_of_mem (hF hB₂F)] : #(B₂.erase a) = 2)
      have hq₁B₂ : q₁ ∈ B₂ := mem_of_mem_erase (hq_eq ▸ mem_insert_self _ _)
      have hq₁nea : q₁ ≠ a := (mem_erase.mp (hq_eq ▸ mem_insert_self _ _)).1
      have hq₂B₂ : q₂ ∈ B₂ :=
        mem_of_mem_erase (hq_eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hq₂nea : q₂ ≠ a :=
        (mem_erase.mp (hq_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hq₁_not_B₁ : q₁ ∉ B₁ := fun hq ↦
        hB₂neB₁ (eq_of_mem_of_mem (hF hB₂F) (hF hB₁F) hq₁nea hq₁B₂ haB₂ hq haB₁)
      have hq₂_not_B₁ : q₂ ∉ B₁ := fun hq ↦
        hB₂neB₁ (eq_of_mem_of_mem (hF hB₂F) (hF hB₁F) hq₂nea hq₂B₂ haB₂ hq haB₁)
      have hmem_other2 : ∀ x ∈ U, x ∈ B₂ → x ∉ B₁ → x ∉ B₃ → x ∈ B₄ := by
        intro x hxU hx2 hn1 hn3
        by_contra hn4
        have hsub2 : F.filter (x ∈ ·) ⊆ {B₂} := fun B hB ↦ by
          rcases mem_filter.mp hB with ⟨hBF, hxB⟩
          rw [hFeq] at hBF
          simp only [mem_insert, mem_singleton] at hBF
          rcases hBF with rfl | rfl | rfl | rfl
          · exact absurd hxB hn1
          · exact mem_singleton_self _
          · exact absurd hxB hn3
          · exact absurd hxB hn4
        have hle1 := (card_le_card hsub2).trans_eq (card_singleton B₂)
        have heq2 := hdeg_eq x hxU
        omega
      have hex_c : ∃ c ∈ B₂, c ≠ a ∧ c ∈ B₃ ∧ c ∉ B₁ := by
        by_cases hq₁3 : q₁ ∈ B₃
        · exact ⟨q₁, hq₁B₂, hq₁nea, hq₁3, hq₁_not_B₁⟩
        · have hq₁U : q₁ ∈ U := mem_biUnion.mpr ⟨B₂, hB₂F, hq₁B₂⟩
          have hq₁4 : q₁ ∈ B₄ := hmem_other2 q₁ hq₁U hq₁B₂ hq₁_not_B₁ hq₁3
          by_cases hq₂3 : q₂ ∈ B₃
          · exact ⟨q₂, hq₂B₂, hq₂nea, hq₂3, hq₂_not_B₁⟩
          · have hq₂U : q₂ ∈ U := mem_biUnion.mpr ⟨B₂, hB₂F, hq₂B₂⟩
            have hq₂4 : q₂ ∈ B₄ := hmem_other2 q₂ hq₂U hq₂B₂ hq₂_not_B₁ hq₂3
            exact False.elim (hB₄neB₂.symm
              (eq_of_mem_of_mem (hF hB₂F) (hF hB₄F) hq12 hq₁B₂ hq₂B₂ hq₁4 hq₂4))
      obtain ⟨c, hcB₂, hcnea, hcB₃, hc_not_B₁⟩ := hex_c
      have hab : a ≠ b := hbnea.symm
      have hca : c ≠ a := hcnea
      have hbc : b ≠ c := fun h ↦ hc_not_B₁ (h ▸ hbB₁)
      have hB₁eq : B₁ = blockOfPair blocks hab := eq_blockOfPair hab (hF hB₁F) haB₁ hbB₁
      have hB₂eq : B₂ = blockOfPair blocks hca := eq_blockOfPair hca (hF hB₂F) hcB₂ haB₂
      have hB₃eq : B₃ = blockOfPair blocks hbc := eq_blockOfPair hbc (hF hB₃F) hbB₃ hcB₃
      have hop : third blocks a b ≠ c := fun h ↦ hc_not_B₁ (by
        have hm : third blocks a b ∈ (blockOfPair blocks hab : Set V) := by
          rw [coe_blockOfPair_eq_insert_third blocks hab]; simp
        exact h ▸ hB₁eq ▸ mem_coe.mp hm)
      -- Show `third blocks a b`, `third blocks b c`, `third blocks c a` all lie in `B₄`.
      have htab_B₁ : third blocks a b ∈ B₁ := by
        rw [hB₁eq]; exact mem_coe.mp (by rw [coe_blockOfPair_eq_insert_third]; simp)
      have htab_ne_a : third blocks a b ≠ a := SteinerQuasigroup.op_ne_left_of_ne (third blocks) hab
      have htab_ne_b : third blocks a b ≠ b :=
        SteinerQuasigroup.op_ne_right_of_ne (third blocks) hab
      have htab_not_B₂ : third blocks a b ∉ B₂ := fun hm ↦
        hB₂neB₁.symm (eq_of_mem_of_mem (hF hB₁F) (hF hB₂F) htab_ne_a htab_B₁ haB₁ hm haB₂)
      have htab_not_B₃ : third blocks a b ∉ B₃ := fun hm ↦
        hB₃neB₁.symm (eq_of_mem_of_mem (hF hB₁F) (hF hB₃F) htab_ne_b htab_B₁ hbB₁ hm hbB₃)
      have htab_B₄ : third blocks a b ∈ B₄ :=
        (hmem_other _ (mem_biUnion.mpr ⟨B₁, hB₁F, htab_B₁⟩)).2 htab_B₁ htab_not_B₂ htab_not_B₃
      have htca_B₂ : third blocks c a ∈ B₂ := by
        rw [hB₂eq]; exact mem_coe.mp (by rw [coe_blockOfPair_eq_insert_third]; simp)
      have htca_ne_a : third blocks c a ≠ a :=
        SteinerQuasigroup.op_ne_right_of_ne (third blocks) hca
      have htca_ne_c : third blocks c a ≠ c := SteinerQuasigroup.op_ne_left_of_ne (third blocks) hca
      have htca_not_B₁ : third blocks c a ∉ B₁ := fun hm ↦
        hB₂neB₁ (eq_of_mem_of_mem (hF hB₂F) (hF hB₁F) htca_ne_a htca_B₂ haB₂ hm haB₁)
      have htca_not_B₃ : third blocks c a ∉ B₃ := fun hm ↦
        hB₃neB₂.symm (eq_of_mem_of_mem (hF hB₂F) (hF hB₃F) htca_ne_c htca_B₂ hcB₂ hm hcB₃)
      have htca_B₄ : third blocks c a ∈ B₄ :=
        hmem_other2 _ (mem_biUnion.mpr ⟨B₂, hB₂F, htca_B₂⟩) htca_B₂ htca_not_B₁ htca_not_B₃
      have htbc_B₃ : third blocks b c ∈ B₃ := by
        rw [hB₃eq]; exact mem_coe.mp (by rw [coe_blockOfPair_eq_insert_third]; simp)
      have htbc_ne_b : third blocks b c ≠ b := SteinerQuasigroup.op_ne_left_of_ne (third blocks) hbc
      have htbc_ne_c : third blocks b c ≠ c :=
        SteinerQuasigroup.op_ne_right_of_ne (third blocks) hbc
      have htbc_not_B₁ : third blocks b c ∉ B₁ := fun hm ↦
        hB₃neB₁ (eq_of_mem_of_mem (hF hB₃F) (hF hB₁F) htbc_ne_b htbc_B₃ hbB₃ hm hbB₁)
      have htbc_not_B₂ : third blocks b c ∉ B₂ := fun hm ↦
        hB₃neB₂ (eq_of_mem_of_mem (hF hB₃F) (hF hB₂F) htbc_ne_c htbc_B₃ hcB₃ hm hcB₂)
      have htbc_B₄ : third blocks b c ∈ B₄ := by
        have htbcU : third blocks b c ∈ U := mem_biUnion.mpr ⟨B₃, hB₃F, htbc_B₃⟩
        by_contra hn4
        have hsub3 : F.filter (third blocks b c ∈ ·) ⊆ {B₃} := fun B hB ↦ by
          rcases mem_filter.mp hB with ⟨hBF, hxB⟩
          rw [hFeq] at hBF
          simp only [mem_insert, mem_singleton] at hBF
          rcases hBF with rfl | rfl | rfl | rfl
          · exact absurd hxB htbc_not_B₁
          · exact absurd hxB htbc_not_B₂
          · exact mem_singleton_self _
          · exact absurd hxB hn4
        have hle1 := (card_le_card hsub3).trans_eq (card_singleton B₃)
        have heq2 := hdeg_eq _ htbcU
        omega
      have hne_ab_bc : third blocks a b ≠ third blocks b c :=
        SteinerQuasigroup.op_ne_op_right_left (third blocks) hca.symm
      have hne_ab_ca : third blocks a b ≠ third blocks c a := by
        rw [third_comm blocks a b, third_comm blocks c a]
        exact SteinerQuasigroup.op_ne_op_right_left (third blocks) hbc
      have hne_bc_ca : third blocks b c ≠ third blocks c a :=
        SteinerQuasigroup.op_ne_op_right_left (third blocks) hab.symm
      have hB₄_eq : B₄ = {third blocks a b, third blocks b c, third blocks c a} := by
        symm
        refine eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [card_of_mem (hF hB₄F)]
          exact le_of_eq (card_eq_three.mpr
            ⟨_, _, _, hne_ab_bc, hne_ab_ca, hne_bc_ca, rfl⟩).symm
      obtain ⟨P, hP, hPsub, _⟩ :=
        exists_paschConfig_of_third_ne (blocks := blocks) hab hbc hca hop
          (B := B₄) (by simp [hB₄_eq])
      have hins : insert B₄ (blocks : Set (Finset V)) = (blocks : Set (Finset V)) :=
        Set.insert_eq_of_mem (hF hB₄F)
      exact hAP P hP (hins ▸ hPsub)

end ErdosGirth

/-! ### Labelled disjoint union and pair cogirth -/

section PairCogirth

variable {V W : Type*}

/-- Disjointness of `(false, ·)`-tagged and `(true, ·)`-tagged block families. -/
lemma disjoint_map_false_true (S₁ S₂ : Finset (Finset V)) :
    Disjoint
      (S₁.map ⟨fun B ↦ (false, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
      (S₂.map ⟨fun B ↦ (true, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩) :=
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    rcases mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hp₂ with ⟨_, _, h⟩
    exact Bool.false_ne_true (Prod.mk.inj h).1.symm

/-- Labelled disjoint union `(false × S₁) ⊔ (true × S₂)` of two block families `S₁, S₂` on `V`,
defined without `[DecidableEq V]`. -/
@[expose] def labelledBlocks (S₁ S₂ : Finset (Finset V)) : Finset (Bool × Finset V) :=
  (S₁.map ⟨fun B ↦ (false, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩).disjUnion
    (S₂.map ⟨fun B ↦ (true, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
    (disjoint_map_false_true S₁ S₂)

/-- Definitional unfolding of `PaperLib.SteinerTriple.labelledBlocks`. -/
lemma labelledBlocks_def (S₁ S₂ : Finset (Finset V)) :
    labelledBlocks S₁ S₂ =
      (S₁.map ⟨fun B ↦ (false, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩).disjUnion
        (S₂.map ⟨fun B ↦ (true, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
        (disjoint_map_false_true S₁ S₂) := rfl

/-- Membership characterization for `PaperLib.SteinerTriple.labelledBlocks`. -/
@[simp, grind =] lemma mem_labelledBlocks_iff {S₁ S₂ : Finset (Finset V)} {p : Bool × Finset V} :
    p ∈ labelledBlocks S₁ S₂ ↔ (p.1 = false ∧ p.2 ∈ S₁) ∨ (p.1 = true ∧ p.2 ∈ S₂) := by
  rcases p with ⟨b, B⟩
  rw [labelledBlocks_def, mem_disjUnion, mem_map, mem_map]
  constructor
  · rintro (⟨A, hA, hEq⟩ | ⟨A, hA, hEq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact Or.inl ⟨rfl, hA⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact Or.inr ⟨rfl, hA⟩
  · rintro (⟨rfl, hB⟩ | ⟨rfl, hB⟩)
    · exact Or.inl ⟨B, hB, rfl⟩
    · exact Or.inr ⟨B, hB, rfl⟩

/-- Exact cardinality `#(labelledBlocks S₁ S₂) = #S₁ + #S₂`. -/
@[simp, grind =] lemma card_labelledBlocks (S₁ S₂ : Finset (Finset V)) :
    #(labelledBlocks S₁ S₂) = #S₁ + #S₂ := by
  rw [labelledBlocks_def, card_disjUnion, Finset.card_map, Finset.card_map]

/-- Two block families `S₁, S₂ : Finset (Finset V)` have *pair cogirth at least `g`*
(`PaperLib.SteinerTriple.HasPairCogirthAtLeast g S₁ S₂`) if no labelled subfamily
`F ⊆ labelledBlocks S₁ S₂` with `2 ≤ #F < g` spans at most `#F + 1` vertices, i.e.,
`#F + 2 ≤ #(F.biUnion Prod.snd)`. -/
@[expose] def HasPairCogirthAtLeast (g : ℕ) (S₁ S₂ : Finset (Finset V)) : Prop :=
  ∀ F ⊆ labelledBlocks S₁ S₂, 2 ≤ #F → #F < g →
    #F + 2 ≤ (by classical exact #(F.biUnion Prod.snd))

/-- Definitional unfolding of `PaperLib.SteinerTriple.HasPairCogirthAtLeast`. -/
lemma hasPairCogirthAtLeast_def (g : ℕ) (S₁ S₂ : Finset (Finset V)) :
    HasPairCogirthAtLeast g S₁ S₂ =
      (∀ F ⊆ labelledBlocks S₁ S₂, 2 ≤ #F → #F < g →
        #F + 2 ≤ (by classical exact #(F.biUnion Prod.snd))) := rfl

/-- Explicit characterization of `PaperLib.SteinerTriple.HasPairCogirthAtLeast` under
`[DecidableEq V]`. -/
lemma hasPairCogirthAtLeast_iff [DecidableEq V] {g : ℕ}
    {S₁ S₂ : Finset (Finset V)} :
    HasPairCogirthAtLeast g S₁ S₂ ↔
      ∀ F ⊆ labelledBlocks S₁ S₂, 2 ≤ #F → #F < g → #F + 2 ≤ #(F.biUnion Prod.snd) := by
  rw [hasPairCogirthAtLeast_def]
  convert Iff.rfl

/-- Equivalent two-subfamily characterization of
`PaperLib.SteinerTriple.HasPairCogirthAtLeast`. -/
lemma hasPairCogirthAtLeast_iff_subfamilies [DecidableEq V] {g : ℕ}
    {S₁ S₂ : Finset (Finset V)} :
    HasPairCogirthAtLeast g S₁ S₂ ↔
      ∀ F₁ ⊆ S₁, ∀ F₂ ⊆ S₂, 2 ≤ #F₁ + #F₂ → #F₁ + #F₂ < g →
        #F₁ + #F₂ + 2 ≤ #(F₁.biUnion id ∪ F₂.biUnion id) := by
  rw [hasPairCogirthAtLeast_iff]
  constructor
  · intro h F₁ hF₁ F₂ hF₂ h2 hlt
    let F := labelledBlocks F₁ F₂
    have hFsub : F ⊆ labelledBlocks S₁ S₂ := fun p hp ↦ by
      rw [mem_labelledBlocks_iff] at hp ⊢
      exact hp.elim (fun h1 ↦ Or.inl ⟨h1.1, hF₁ h1.2⟩) (fun h2' ↦ Or.inr ⟨h2'.1, hF₂ h2'.2⟩)
    have hcard : #F = #F₁ + #F₂ := card_labelledBlocks F₁ F₂
    have hspan : F.biUnion Prod.snd = F₁.biUnion id ∪ F₂.biUnion id := by
      ext x
      simp only [F, mem_biUnion, mem_labelledBlocks_iff, mem_union, id_eq, Prod.exists]
      constructor
      · rintro ⟨b, B, (⟨rfl, hB⟩ | ⟨rfl, hB⟩), hx⟩
        · exact Or.inl ⟨B, hB, hx⟩
        · exact Or.inr ⟨B, hB, hx⟩
      · rintro (⟨B, hB, hx⟩ | ⟨B, hB, hx⟩)
        · exact ⟨false, B, Or.inl ⟨rfl, hB⟩, hx⟩
        · exact ⟨true, B, Or.inr ⟨rfl, hB⟩, hx⟩
    have hbound := h F hFsub (hcard.symm ▸ h2) (hcard.symm ▸ hlt)
    rwa [hcard, hspan] at hbound
  · intro h F hF h2 hlt
    let F₁ : Finset (Finset V) := (F.filter fun p ↦ p.1 = false).image Prod.snd
    let F₂ : Finset (Finset V) := (F.filter fun p ↦ p.1 = true).image Prod.snd
    have hF₁sub : F₁ ⊆ S₁ := fun B hB ↦ by
      rcases mem_image.mp hB with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hpF, hp1⟩
      exact (mem_labelledBlocks_iff.mp (hF hpF)).elim And.right
        (fun h2 ↦ absurd (hp1.symm.trans h2.1) Bool.false_ne_true)
    have hF₂sub : F₂ ⊆ S₂ := fun B hB ↦ by
      rcases mem_image.mp hB with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hpF, hp1⟩
      exact (mem_labelledBlocks_iff.mp (hF hpF)).elim
        (fun h1 ↦ absurd (h1.1.symm.trans hp1) Bool.false_ne_true) And.right
    have hc1 : #F₁ = #(F.filter fun p ↦ p.1 = false) :=
      card_image_of_injOn fun _ hp₁ _ hp₂ hEq ↦
        Prod.ext ((mem_filter.mp (mem_coe.mp hp₁)).2.trans
          (mem_filter.mp (mem_coe.mp hp₂)).2.symm) hEq
    have hc2 : #F₂ = #(F.filter fun p ↦ p.1 = true) :=
      card_image_of_injOn fun _ hp₁ _ hp₂ hEq ↦
        Prod.ext ((mem_filter.mp (mem_coe.mp hp₁)).2.trans
          (mem_filter.mp (mem_coe.mp hp₂)).2.symm) hEq
    have hsum : #F₁ + #F₂ = #F := by
      rw [hc1, hc2]
      have hnot : (F.filter fun p ↦ p.1 = true) = F.filter fun p ↦ ¬(p.1 = false) := by
        ext ⟨b, _⟩; cases b <;> simp
      rw [hnot, card_filter_add_card_filter_not]
    have hspan : F₁.biUnion id ∪ F₂.biUnion id = F.biUnion Prod.snd := by
      ext x
      simp only [F₁, F₂, mem_union, mem_biUnion, mem_image, mem_filter, id_eq, Prod.exists]
      constructor
      · rintro (⟨B, ⟨b, B', ⟨hpF, rfl⟩, rfl⟩, hx⟩ | ⟨B, ⟨b, B', ⟨hpF, rfl⟩, rfl⟩, hx⟩)
        · exact ⟨false, B', hpF, hx⟩
        · exact ⟨true, B', hpF, hx⟩
      · rintro ⟨b, B, hpF, hx⟩
        cases b
        · exact Or.inl ⟨B, ⟨false, B, ⟨hpF, rfl⟩, rfl⟩, hx⟩
        · exact Or.inr ⟨B, ⟨true, B, ⟨hpF, rfl⟩, rfl⟩, hx⟩
    have hbound := h F₁ hF₁sub F₂ hF₂sub (hsum.symm ▸ h2) (hsum.symm ▸ hlt)
    rwa [hsum, hspan] at hbound

/-- Every pair of block families vacuously satisfies `HasPairCogirthAtLeast g` when `g ≤ 2`. -/
lemma hasPairCogirthAtLeast_of_le_two {g : ℕ} (hg : g ≤ 2) (S₁ S₂ : Finset (Finset V)) :
    HasPairCogirthAtLeast g S₁ S₂ := fun _ _ h2 hlt ↦ absurd (h2.trans_lt hlt) (by omega)

/-- Every pair of block families vacuously satisfies `HasPairCogirthAtLeast 0`. -/
@[simp] lemma hasPairCogirthAtLeast_zero (S₁ S₂ : Finset (Finset V)) :
    HasPairCogirthAtLeast 0 S₁ S₂ := hasPairCogirthAtLeast_of_le_two (by decide) S₁ S₂

/-- Every pair of block families vacuously satisfies `HasPairCogirthAtLeast 1`. -/
@[simp] lemma hasPairCogirthAtLeast_one (S₁ S₂ : Finset (Finset V)) :
    HasPairCogirthAtLeast 1 S₁ S₂ := hasPairCogirthAtLeast_of_le_two (by decide) S₁ S₂

/-- Every pair of block families vacuously satisfies `HasPairCogirthAtLeast 2`. -/
@[simp] lemma hasPairCogirthAtLeast_two (S₁ S₂ : Finset (Finset V)) :
    HasPairCogirthAtLeast 2 S₁ S₂ := hasPairCogirthAtLeast_of_le_two le_rfl S₁ S₂

/-- Symmetry of `PaperLib.SteinerTriple.HasPairCogirthAtLeast` in `(S₁, S₂)`. -/
lemma HasPairCogirthAtLeast.symm {g : ℕ} {S₁ S₂ : Finset (Finset V)}
    (h : HasPairCogirthAtLeast g S₁ S₂) : HasPairCogirthAtLeast g S₂ S₁ := by
  classical
  rw [hasPairCogirthAtLeast_iff_subfamilies] at h ⊢
  intro F₁ hF₁ F₂ hF₂ h2 hlt
  rw [add_comm #F₁ #F₂, union_comm]
  exact h F₂ hF₂ F₁ hF₁ (by omega) (by omega)

/-- Commutativity equivalence for `PaperLib.SteinerTriple.HasPairCogirthAtLeast`. -/
lemma hasPairCogirthAtLeast_comm {g : ℕ} {S₁ S₂ : Finset (Finset V)} :
    HasPairCogirthAtLeast g S₁ S₂ ↔ HasPairCogirthAtLeast g S₂ S₁ :=
  ⟨HasPairCogirthAtLeast.symm, HasPairCogirthAtLeast.symm⟩

/-- Downward monotonicity of `PaperLib.SteinerTriple.HasPairCogirthAtLeast` in `g`. -/
lemma HasPairCogirthAtLeast.mono_g {g₁ g₂ : ℕ} {S₁ S₂ : Finset (Finset V)}
    (h : HasPairCogirthAtLeast g₂ S₁ S₂) (hg : g₁ ≤ g₂) :
    HasPairCogirthAtLeast g₁ S₁ S₂ :=
  fun F hF h2 hlt ↦ h F hF h2 (hlt.trans_le hg)

/-- Subset monotonicity of `PaperLib.SteinerTriple.HasPairCogirthAtLeast` in both block families.
-/
lemma HasPairCogirthAtLeast.subset {g : ℕ} {S₁' S₂' S₁ S₂ : Finset (Finset V)}
    (h : HasPairCogirthAtLeast g S₁ S₂) (h₁ : S₁' ⊆ S₁) (h₂ : S₂' ⊆ S₂) :
    HasPairCogirthAtLeast g S₁' S₂' := by
  refine fun F hF ↦ h F (hF.trans fun p hp ↦ ?_)
  rw [mem_labelledBlocks_iff] at hp ⊢
  exact hp.elim (fun hp1 ↦ Or.inl ⟨hp1.1, h₁ hp1.2⟩) (fun hp2 ↦ Or.inr ⟨hp2.1, h₂ hp2.2⟩)

private lemma hasPairCogirthAtLeast_map_imp (e : V ≃ W) {g : ℕ} {S₁ S₂ : Finset (Finset V)}
    (h : HasPairCogirthAtLeast g S₁ S₂) :
    HasPairCogirthAtLeast g (_root_.SteinerTriple.map e S₁) (_root_.SteinerTriple.map e S₂) := by
  classical
  rw [hasPairCogirthAtLeast_iff_subfamilies] at h ⊢
  intro F₁ hF₁ F₂ hF₂ h2 hlt
  let F₁' := _root_.SteinerTriple.map e.symm F₁
  let F₂' := _root_.SteinerTriple.map e.symm F₂
  have hF₁'sub : F₁' ⊆ S₁ := fun A hA ↦
    map_mem_map_iff.mp (hF₁ (mem_map_iff.mp hA))
  have hF₂'sub : F₂' ⊆ S₂ := fun A hA ↦
    map_mem_map_iff.mp (hF₂ (mem_map_iff.mp hA))
  have hc1 : #F₁' = #F₁ := _root_.SteinerTriple.card_map _ _
  have hc2 : #F₂' = #F₂ := _root_.SteinerTriple.card_map _ _
  have hunion : F₁'.biUnion id ∪ F₂'.biUnion id =
      (F₁.biUnion id ∪ F₂.biUnion id).map e.symm.toEmbedding := by
    rw [biUnion_id_map, biUnion_id_map, map_union]
  have hbound := h F₁' hF₁'sub F₂' hF₂'sub (by omega) (by omega)
  rwa [hc1, hc2, hunion, Finset.card_map] at hbound

/-- Simultaneous transport along an equivalence `e : V ≃ W` preserves and reflects
`HasPairCogirthAtLeast`. -/
@[simp] lemma hasPairCogirthAtLeast_map_iff (e : V ≃ W) {g : ℕ} {S₁ S₂ : Finset (Finset V)} :
    HasPairCogirthAtLeast g (_root_.SteinerTriple.map e S₁) (_root_.SteinerTriple.map e S₂) ↔
      HasPairCogirthAtLeast g S₁ S₂ := by
  refine ⟨fun h ↦ ?_, hasPairCogirthAtLeast_map_imp e⟩
  have h1 : _root_.SteinerTriple.map e.symm (_root_.SteinerTriple.map e S₁) = S₁ := by
    ext B; rw [mem_map_iff]; exact map_mem_map_iff
  have h2 : _root_.SteinerTriple.map e.symm (_root_.SteinerTriple.map e S₂) = S₂ := by
    ext B; rw [mem_map_iff]; exact map_mem_map_iff
  exact h1 ▸ h2 ▸ hasPairCogirthAtLeast_map_imp e.symm h

/-- Block-family isomorphisms sharing the same underlying point equivalence preserve and reflect
`HasPairCogirthAtLeast`. -/
lemma Iso.hasPairCogirthAtLeast_iff {S₁ S₂ : Finset (Finset V)} {T₁ T₂ : Finset (Finset W)}
    (f₁ : Iso S₁ T₁) (f₂ : Iso S₂ T₂) (heq : f₁.toEquiv = f₂.toEquiv) {g : ℕ} :
    HasPairCogirthAtLeast g S₁ S₂ ↔ HasPairCogirthAtLeast g T₁ T₂ := by
  have hT₁ : T₁ = _root_.SteinerTriple.map f₁.toEquiv S₁ := by
    ext B; rw [mem_map_iff, f₁.symm_map_mem]
  have hT₂ : T₂ = _root_.SteinerTriple.map f₁.toEquiv S₂ := by
    ext B; rw [mem_map_iff, heq, f₂.symm_map_mem]
  rw [hT₁, hT₂, hasPairCogirthAtLeast_map_iff]

end PairCogirth

/-! ### Unconditional cogirth-disjointness equivalences, base case, and sharpness -/

section DisjointnessBaseAndSharpness

variable {V : Type*}

private lemma four_le_card_union_of_ne_of_card_three [DecidableEq V] {B₁ B₂ : Finset V}
    (hc₁ : #B₁ = 3) (hc₂ : #B₂ = 3) (hne : B₁ ≠ B₂) : 4 ≤ #(B₁ ∪ B₂) := by
  by_contra hlt
  have heq₁ : B₁ = B₁ ∪ B₂ := eq_of_subset_of_card_le subset_union_left (by omega)
  have heq₂ : B₂ = B₁ ∪ B₂ := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (heq₁.trans heq₂.symm)

/-- For `3`-uniform families `S₁` and `S₂`, `HasPairCogirthAtLeast 3 S₁ S₂` holds if and only if
`Disjoint S₁ S₂`. -/
theorem hasPairCogirthAtLeast_three_iff_disjoint {S₁ S₂ : Finset (Finset V)}
    (h₁ : ∀ B ∈ S₁, #B = 3) (h₂ : ∀ B ∈ S₂, #B = 3) :
    HasPairCogirthAtLeast 3 S₁ S₂ ↔ Disjoint S₁ S₂ := by
  classical
  rw [hasPairCogirthAtLeast_iff_subfamilies, Finset.disjoint_left]
  constructor
  · intro hg B hBS₁ hBS₂
    have h4 :
        4 ≤ #(({B} : Finset (Finset V)).biUnion id ∪ ({B} : Finset (Finset V)).biUnion id) := by
      simpa using hg {B} (singleton_subset_iff.mpr hBS₁) {B} (singleton_subset_iff.mpr hBS₂)
        (by simp) (by simp)
    have hspan :
        ({B} : Finset (Finset V)).biUnion id ∪ ({B} : Finset (Finset V)).biUnion id = B := by
      ext x; simp
    rw [hspan, h₁ B hBS₁] at h4
    omega
  · intro hdisj F₁ hF₁ F₂ hF₂ h2 hlt
    have hsum : #F₁ + #F₂ = 2 := by omega
    rw [hsum]
    rcases (by omega : (#F₁ = 2 ∧ #F₂ = 0) ∨ (#F₁ = 0 ∧ #F₂ = 2) ∨ (#F₁ = 1 ∧ #F₂ = 1)) with
      ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
    · obtain ⟨B₁, B₂, hne, rfl⟩ := card_eq_two.mp hc₁
      rw [card_eq_zero.mp hc₂]
      have hspan : ({B₁, B₂} : Finset (Finset V)).biUnion id ∪ (∅ : Finset (Finset V)).biUnion id =
          B₁ ∪ B₂ := by simp
      rw [hspan]
      exact four_le_card_union_of_ne_of_card_three (h₁ B₁ (hF₁ (by simp)))
        (h₁ B₂ (hF₁ (by simp))) hne
    · obtain ⟨B₁, B₂, hne, rfl⟩ := card_eq_two.mp hc₂
      rw [card_eq_zero.mp hc₁]
      have hspan : (∅ : Finset (Finset V)).biUnion id ∪ ({B₁, B₂} : Finset (Finset V)).biUnion id =
          B₁ ∪ B₂ := by simp
      rw [hspan]
      exact four_le_card_union_of_ne_of_card_three (h₂ B₁ (hF₂ (by simp)))
        (h₂ B₂ (hF₂ (by simp))) hne
    · obtain ⟨B₁, rfl⟩ := card_eq_one.mp hc₁
      obtain ⟨B₂, rfl⟩ := card_eq_one.mp hc₂
      have hBS₁ : B₁ ∈ S₁ := hF₁ (mem_singleton_self _)
      have hBS₂ : B₂ ∈ S₂ := hF₂ (mem_singleton_self _)
      have hne : B₁ ≠ B₂ := fun h ↦ hdisj hBS₁ (h ▸ hBS₂)
      have hspan : ({B₁} : Finset (Finset V)).biUnion id ∪ ({B₂} : Finset (Finset V)).biUnion id =
          B₁ ∪ B₂ := by simp
      rw [hspan]
      exact four_le_card_union_of_ne_of_card_three (h₁ B₁ hBS₁) (h₂ B₂ hBS₂) hne

/-- Whenever `3 ≤ g` and `S₁, S₂` are `3`-uniform families satisfying
`HasPairCogirthAtLeast g S₁ S₂`, `S₁` and `S₂` are edge-disjoint. -/
theorem disjoint_of_hasPairCogirthAtLeast {g : ℕ} {S₁ S₂ : Finset (Finset V)}
    (hg : 3 ≤ g) (h₁ : ∀ B ∈ S₁, #B = 3) (h₂ : ∀ B ∈ S₂, #B = 3)
    (hcog : HasPairCogirthAtLeast g S₁ S₂) : Disjoint S₁ S₂ :=
  (hasPairCogirthAtLeast_three_iff_disjoint h₁ h₂).mp (hcog.mono_g hg)

/-- Specialization of `disjoint_of_hasPairCogirthAtLeast` to Steiner triple designs. -/
theorem HasPairCogirthAtLeast.disjoint {g : ℕ} {S₁ S₂ : Finset (Finset V)}
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hcog : HasPairCogirthAtLeast g S₁ S₂)
    (hg : 3 ≤ g) : Disjoint S₁ S₂ :=
  disjoint_of_hasPairCogirthAtLeast hg (fun _ hB ↦ card_of_mem hB) (fun _ hB ↦ card_of_mem hB) hcog

/-- Any two edge-disjoint Steiner triple designs automatically satisfy `HasPairCogirthAtLeast 4`. -/
theorem hasPairCogirthAtLeast_four_of_disjoint {S₁ S₂ : Finset (Finset V)}
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hdisj : Disjoint S₁ S₂) :
    HasPairCogirthAtLeast 4 S₁ S₂ := by
  classical
  have hg3 := hasPairCogirthAtLeast_iff_subfamilies.mp <|
    (hasPairCogirthAtLeast_three_iff_disjoint (fun _ hB ↦ card_of_mem hB)
      (fun _ hB ↦ card_of_mem hB)).mpr hdisj
  rw [hasPairCogirthAtLeast_iff_subfamilies]
  intro F₁ hF₁ F₂ hF₂ h2 hlt
  rcases (by omega : #F₁ + #F₂ = 2 ∨ #F₁ + #F₂ = 3) with hsum2 | hsum3
  · exact hg3 F₁ hF₁ F₂ hF₂ h2 (by omega)
  · rw [hsum3]
    rcases (by omega : 2 ≤ #F₁ ∨ 2 ≤ #F₂) with hc₁ | hc₂
    · obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := one_lt_card.mp (by omega : 1 < #F₁)
      have hsub : B₁ ∪ B₂ ⊆ F₁.biUnion id ∪ F₂.biUnion id :=
        (union_subset (subset_biUnion_of_mem id hB₁) (subset_biUnion_of_mem id hB₂)).trans
          subset_union_left
      exact (five_le_card_union_of_ne (hF₁ hB₁) (hF₁ hB₂) hne).trans (card_le_card hsub)
    · obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := one_lt_card.mp (by omega : 1 < #F₂)
      have hsub : B₁ ∪ B₂ ⊆ F₁.biUnion id ∪ F₂.biUnion id :=
        (union_subset (subset_biUnion_of_mem id hB₁) (subset_biUnion_of_mem id hB₂)).trans
          subset_union_right
      exact (five_le_card_union_of_ne (hF₂ hB₁) (hF₂ hB₂) hne).trans (card_le_card hsub)

/-- For Steiner triple designs `S₁` and `S₂`, `HasPairCogirthAtLeast 4 S₁ S₂` holds if and only if
`Disjoint S₁ S₂`. -/
theorem hasPairCogirthAtLeast_four_iff_disjoint (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] :
    HasPairCogirthAtLeast 4 S₁ S₂ ↔ Disjoint S₁ S₂ :=
  ⟨fun h ↦ h.disjoint (by decide), hasPairCogirthAtLeast_four_of_disjoint⟩

/-- The `7`-block dual cyclic Fano plane family `{x, x + 2, x + 3}` on `Fin 7`. -/
@[expose] def dualFanoBlocks : Finset (Finset (Fin 7)) :=
  {{0, 2, 3}, {1, 3, 4}, {2, 4, 5}, {3, 5, 6}, {4, 6, 0}, {5, 0, 1}, {6, 1, 2}}

/-- Definitional unfolding of `PaperLib.SteinerTriple.dualFanoBlocks`. -/
lemma dualFanoBlocks_def :
    dualFanoBlocks =
      {{0, 2, 3}, {1, 3, 4}, {2, 4, 5}, {3, 5, 6}, {4, 6, 0}, {5, 0, 1}, {6, 1, 2}} := rfl

/-- `PaperLib.SteinerTriple.dualFanoBlocks` has cardinality `7`. -/
@[simp, grind =] lemma card_dualFanoBlocks : #dualFanoBlocks = 7 := by decide

/-- Cyclic difference-set description `{x, x + 1, x + 3}` of `SteinerTriple.fanoBlocks` on `Fin 7`.
-/
lemma fanoBlocks_eq_image_cyclic :
    fanoBlocks = (univ : Finset (Fin 7)).image (fun x ↦ ({x, x + 1, x + 3} : Finset (Fin 7))) := by
  decide

/-- Cyclic difference-set description `{x, x + 2, x + 3}` of
`PaperLib.SteinerTriple.dualFanoBlocks` on `Fin 7`. -/
lemma dualFanoBlocks_eq_image_cyclic :
    dualFanoBlocks =
      (univ : Finset (Fin 7)).image (fun x ↦ ({x, x + 2, x + 3} : Finset (Fin 7))) := by
  decide

/-- `PaperLib.SteinerTriple.dualFanoBlocks` is the transport of `SteinerTriple.fanoBlocks` under
group negation on `Fin 7`. -/
lemma dualFanoBlocks_eq_map_neg :
    dualFanoBlocks = _root_.SteinerTriple.map (Equiv.neg (Fin 7)) fanoBlocks := by
  decide

/-- `PaperLib.SteinerTriple.dualFanoBlocks` is a Steiner triple design of order `7`. -/
instance instIsSteinerTripleDualFanoBlocks : IsSteinerTriple dualFanoBlocks := by
  rw [dualFanoBlocks_eq_map_neg]
  infer_instance

/-- `SteinerTriple.fanoBlocks` and `PaperLib.SteinerTriple.dualFanoBlocks` are edge-disjoint on
`Fin 7`. -/
theorem disjoint_fanoBlocks_dualFanoBlocks : Disjoint fanoBlocks dualFanoBlocks := by decide

/-- Explicit nontrivial base case (`t = 7`, `g = 4`) under standard Lean axioms: there exist two
edge-disjoint Steiner triple systems on `Fin 7`, each of Erdős girth at least `4` and with pair
cogirth at least `4`. -/
theorem exists_disjoint_isSteinerTriple_girth_cogirth_four_fin_seven :
    ∃ S₁ S₂ : Finset (Finset (Fin 7)),
      IsSteinerTriple S₁ ∧ IsSteinerTriple S₂ ∧ Disjoint S₁ S₂ ∧
        HasErdosGirthAtLeast 4 S₁ ∧ HasErdosGirthAtLeast 4 S₂ ∧
        HasPairCogirthAtLeast 4 S₁ S₂ :=
  ⟨fanoBlocks, dualFanoBlocks, inferInstance, inferInstance, disjoint_fanoBlocks_dualFanoBlocks,
    hasErdosGirthAtLeast_four fanoBlocks, hasErdosGirthAtLeast_four dualFanoBlocks,
    hasPairCogirthAtLeast_four_of_disjoint disjoint_fanoBlocks_dualFanoBlocks⟩

/-- Unconditional finite-type transport of the order-`7` base case: every finite type `V` of
cardinality `7` admits two edge-disjoint Steiner triple designs each of Erdős girth at least `4`
and with pair cogirth at least `4`. -/
theorem exists_disjoint_isSteinerTriple_girth_cogirth_four_of_card_eq_seven {V : Type*}
    [Fintype V] (hcard : Fintype.card V = 7) :
    ∃ S₁ S₂ : Finset (Finset V),
      IsSteinerTriple S₁ ∧ IsSteinerTriple S₂ ∧ Disjoint S₁ S₂ ∧
        HasErdosGirthAtLeast 4 S₁ ∧ HasErdosGirthAtLeast 4 S₂ ∧
        HasPairCogirthAtLeast 4 S₁ S₂ := by
  let e : Fin 7 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨_root_.SteinerTriple.map e fanoBlocks, _root_.SteinerTriple.map e dualFanoBlocks,
    inferInstance, inferInstance, ?_,
    (hasErdosGirthAtLeast_map_iff e).mpr (hasErdosGirthAtLeast_four fanoBlocks),
    (hasErdosGirthAtLeast_map_iff e).mpr (hasErdosGirthAtLeast_four dualFanoBlocks),
    (hasPairCogirthAtLeast_map_iff e).mpr
      (hasPairCogirthAtLeast_four_of_disjoint disjoint_fanoBlocks_dualFanoBlocks)⟩
  rw [_root_.SteinerTriple.map_def, _root_.SteinerTriple.map_def, Finset.disjoint_map]
  exact disjoint_fanoBlocks_dualFanoBlocks

/-- Order `3` is admissible (`3 % 6 = 3`). -/
lemma isAdmissibleOrder_three : IsAdmissibleOrder 3 := by rw [isAdmissibleOrder_iff]; decide

/-- Order `7` is admissible (`7 % 6 = 1`). -/
lemma isAdmissibleOrder_seven : IsAdmissibleOrder 7 := by rw [isAdmissibleOrder_iff]; decide

/-- Threshold-sharpness counterexample at `t = 3`: although `IsAdmissibleOrder 3` holds, no two
Steiner triple designs on `Fin 3` are edge-disjoint. -/
theorem not_exists_disjoint_isSteinerTriple_fin_three :
    ¬ ∃ S₁ S₂ : Finset (Finset (Fin 3)),
      IsSteinerTriple S₁ ∧ IsSteinerTriple S₂ ∧ Disjoint S₁ S₂ := by
  rintro ⟨S₁, S₂, hS₁, hS₂, hdisj⟩
  have := hS₁; have := hS₂
  have h1 := blocks_eq_singleton_univ_of_card_eq_three S₁ (Fintype.card_fin 3)
  have h2 := blocks_eq_singleton_univ_of_card_eq_three S₂ (Fintype.card_fin 3)
  rw [h1, h2, disjoint_singleton] at hdisj
  exact hdisj rfl

/-- Threshold-sharpness counterexample at `t = 3` for pair cogirth `3`: no two Steiner triple
designs on `Fin 3` satisfy `HasPairCogirthAtLeast 3`. -/
theorem not_exists_isSteinerTriple_hasPairCogirthAtLeast_three_fin_three :
    ¬ ∃ S₁ S₂ : Finset (Finset (Fin 3)),
      IsSteinerTriple S₁ ∧ IsSteinerTriple S₂ ∧ HasPairCogirthAtLeast 3 S₁ S₂ := by
  rintro ⟨S₁, S₂, hS₁, hS₂, hcog⟩
  have := hS₁; have := hS₂
  exact not_exists_disjoint_isSteinerTriple_fin_three ⟨S₁, S₂, hS₁, hS₂, hcog.disjoint le_rfl⟩

/-- Threshold-sharpness counterexample at `t = 7`, `g = 5`: although `IsAdmissibleOrder 7` holds,
no Steiner triple design on `Fin 7` satisfies `HasErdosGirthAtLeast 5`. -/
theorem not_exists_isSteinerTriple_hasErdosGirthAtLeast_five_fin_seven :
    ¬ ∃ S : Finset (Finset (Fin 7)), IsSteinerTriple S ∧ HasErdosGirthAtLeast 5 S := by
  rintro ⟨S, hS, hg5⟩
  have := hS
  have hAP : IsAntiPasch S := (hasErdosGirthAtLeast_five_iff_isAntiPasch S).mp hg5
  obtain ⟨f⟩ := nonempty_iso_fanoBlocks_of_card_eq_seven S (Fintype.card_fin 7)
  exact not_isAntiPasch_fanoBlocks (f.isAntiPasch_iff.mp hAP)

/-- Admissibility-necessity counterexample: for `1 < t` and `¬ IsAdmissibleOrder t`, no Steiner
triple design exists on `Fin t`. -/
theorem not_exists_isSteinerTriple_of_not_isAdmissibleOrder {t : ℕ} (ht : 1 < t)
    (hadm : ¬ IsAdmissibleOrder t) :
    ¬ ∃ S : Finset (Finset (Fin t)), IsSteinerTriple S := by
  rintro ⟨S, hS⟩
  have := hS
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp (by omega)
  exact hadm (Fintype.card_fin t ▸ isAdmissibleOrder_card S)

end DisjointnessBaseAndSharpness

/-! ### Union `3`-uniform hypergraph and local sparsity bridge -/

section UnionUniformHypergraph

variable {V : Type*} [DecidableEq V]

/-- The `3`-uniform hypergraph on `V` whose edge family `S₁ ∪ S₂` is the union of two Steiner triple
designs `S₁` and `S₂`. -/
@[expose] def unionUniformHypergraph (S₁ S₂ : Finset (Finset V)) [IsSteinerTriple S₁]
    [IsSteinerTriple S₂] : TauCeti.UniformHypergraph 3 V where
  edges := S₁ ∪ S₂
  edge_card _ he := (mem_union.mp he).elim card_of_mem card_of_mem

/-- Definitional unfolding of `PaperLib.SteinerTriple.unionUniformHypergraph`. -/
lemma unionUniformHypergraph_def (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] :
    unionUniformHypergraph S₁ S₂ =
      ⟨S₁ ∪ S₂, fun _ he ↦ (mem_union.mp he).elim card_of_mem card_of_mem⟩ := rfl

/-- The hyperedge finset of `PaperLib.SteinerTriple.unionUniformHypergraph S₁ S₂` is `S₁ ∪ S₂`.
-/
@[simp, grind =] lemma edges_unionUniformHypergraph (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] :
    (unionUniformHypergraph S₁ S₂).edges = S₁ ∪ S₂ := rfl

/-- Membership characterization for
`(PaperLib.SteinerTriple.unionUniformHypergraph S₁ S₂).edges`. -/
@[grind =] lemma mem_edges_unionUniformHypergraph_iff {S₁ S₂ : Finset (Finset V)}
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] {e : Finset V} :
    e ∈ (unionUniformHypergraph S₁ S₂).edges ↔ e ∈ S₁ ∨ e ∈ S₂ := mem_union

/-- Exact triple-edge count `3 * #(unionUniformHypergraph S₁ S₂).edges = |V| * (|V| - 1)` when
`S₁` and `S₂` are edge-disjoint Steiner triple designs on `[Fintype V]`. -/
theorem three_mul_card_edges_unionUniformHypergraph [Fintype V] (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hdisj : Disjoint S₁ S₂) :
    3 * #(unionUniformHypergraph S₁ S₂).edges = Fintype.card V * (Fintype.card V - 1) := by
  rw [edges_unionUniformHypergraph, card_union_of_disjoint hdisj, Nat.mul_add,
    three_mul_card_blocks S₁, three_mul_card_blocks S₂, Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (Fintype.card V)
  have hk' : Fintype.card V * (Fintype.card V - 1) = 2 * k := by omega
  rw [hk', Nat.mul_div_cancel_left _ (by decide)]
  omega

/-- Exact edge count `#(unionUniformHypergraph S₁ S₂).edges = |V| * (|V| - 1) / 3` when `S₁` and
`S₂` are edge-disjoint Steiner triple designs on `[Fintype V]`. -/
theorem card_edges_unionUniformHypergraph [Fintype V] (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hdisj : Disjoint S₁ S₂) :
    #(unionUniformHypergraph S₁ S₂).edges = Fintype.card V * (Fintype.card V - 1) / 3 := by
  have h3 := three_mul_card_edges_unionUniformHypergraph S₁ S₂ hdisj
  omega

private lemma codegree_pair_unionUniformHypergraph_subset (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] {x y : V} (hxy : x ≠ y) :
    (unionUniformHypergraph S₁ S₂).edges.filter ({x, y} ⊆ ·) =
      {blockOfPair S₁ hxy, blockOfPair S₂ hxy} := by
  ext B
  simp only [mem_filter, mem_edges_unionUniformHypergraph_iff, insert_subset_iff,
    singleton_subset_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hBS₁ | hBS₂, hx, hy⟩
    · exact Or.inl (eq_blockOfPair hxy hBS₁ hx hy)
    · exact Or.inr (eq_blockOfPair hxy hBS₂ hx hy)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (blockOfPair_mem S₁ hxy), fst_mem_blockOfPair S₁ hxy,
        snd_mem_blockOfPair S₁ hxy⟩
    · exact ⟨Or.inr (blockOfPair_mem S₂ hxy), fst_mem_blockOfPair S₂ hxy,
        snd_mem_blockOfPair S₂ hxy⟩

/-- The maximum `2`-codegree of `unionUniformHypergraph S₁ S₂` on `[Fintype V]` is at most `2`. -/
theorem maxCodegree_two_unionUniformHypergraph_le [Fintype V] (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] :
    (unionUniformHypergraph S₁ S₂).maxCodegree 2 ≤ 2 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
  rw [TauCeti.UniformHypergraph.codegree_def,
    codegree_pair_unionUniformHypergraph_subset S₁ S₂ hxy]
  exact (card_insert_le _ _).trans (by simp)

/-- When `Disjoint S₁ S₂` and `2 ≤ Fintype.card V`, the maximum `2`-codegree of
`unionUniformHypergraph S₁ S₂` equals `2`. -/
theorem maxCodegree_two_unionUniformHypergraph_eq_two [Fintype V] (S₁ S₂ : Finset (Finset V))
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hdisj : Disjoint S₁ S₂)
    (hcard : 2 ≤ Fintype.card V) :
    (unionUniformHypergraph S₁ S₂).maxCodegree 2 = 2 := by
  apply le_antisymm (maxCodegree_two_unionUniformHypergraph_le S₁ S₂)
  obtain ⟨x, -, y, -, hxy⟩ := one_lt_card.mp (by rwa [card_univ] : 1 < #(univ : Finset V))
  have hle := (unionUniformHypergraph S₁ S₂).codegree_le_maxCodegree (card_pair hxy)
  have hne : blockOfPair S₁ hxy ≠ blockOfPair S₂ hxy := fun h ↦
    Finset.disjoint_left.mp hdisj (blockOfPair_mem S₁ hxy) (h ▸ blockOfPair_mem S₂ hxy)
  rw [TauCeti.UniformHypergraph.codegree_def,
    codegree_pair_unionUniformHypergraph_subset S₁ S₂ hxy, card_pair hne] at hle
  exact hle

/-- **Local sparsity from pair cogirth**: if `HasPairCogirthAtLeast g S₁ S₂`, then every vertex
subset `U : Finset V` with `2 ≤ #U` and `(#U).choose 3 < g` induces at most `#U - 2` hyperedges in
`unionUniformHypergraph S₁ S₂`. -/
theorem card_edges_induce_unionUniformHypergraph_le {g : ℕ} {S₁ S₂ : Finset (Finset V)}
    [IsSteinerTriple S₁] [IsSteinerTriple S₂] (hcog : HasPairCogirthAtLeast g S₁ S₂)
    {U : Finset V} (hU2 : 2 ≤ #U) (hUg : (#U).choose 3 < g) :
    #((unionUniformHypergraph S₁ S₂).induce U).edges ≤ #U - 2 := by
  set H := unionUniformHypergraph S₁ S₂
  set E := (H.induce U).edges
  rcases (by omega : #E = 0 ∨ #E = 1 ∨ 2 ≤ #E) with hE0 | hE1 | hE2
  · omega
  · obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #E)
    rcases H.mem_induce_edges_iff.mp he with ⟨heH, heU⟩
    have h3 : 3 ≤ #U := (H.edge_card e heH) ▸ card_le_card heU
    omega
  · have hEsub_pow : E ⊆ U.powersetCard 3 := fun e he ↦ by
      rcases H.mem_induce_edges_iff.mp he with ⟨heH, heU⟩
      exact mem_powersetCard.mpr ⟨heU, H.edge_card e heH⟩
    have hE_lt_g : #E < g :=
      ((card_le_card hEsub_pow).trans_eq (card_powersetCard 3 U)).trans_lt hUg
    let emb : Finset V ↪ Bool × Finset V :=
      ⟨fun e ↦ (if e ∈ S₁ then false else true, e), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let F := E.map emb
    have hFsub : F ⊆ labelledBlocks S₁ S₂ := fun p hp ↦ by
      rcases mem_map.mp hp with ⟨e, heE, rfl⟩
      rcases mem_edges_unionUniformHypergraph_iff.mp (H.mem_induce_edges_iff.mp heE).1 with
        heS₁ | heS₂
      · simp [emb, heS₁]
      · by_cases heS₁ : e ∈ S₁ <;> simp [emb, heS₁, heS₂]
    have hcF : #F = #E := Finset.card_map emb
    have hspan_sub : F.biUnion Prod.snd ⊆ U := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨p, hpF, hxp⟩
      rcases mem_map.mp hpF with ⟨e, heE, rfl⟩
      exact (H.mem_induce_edges_iff.mp heE).2 hxp
    have hbound := (hasPairCogirthAtLeast_iff.mp hcog) F hFsub (hcF.symm ▸ hE2)
      (hcF.symm ▸ hE_lt_g)
    have hleU : #E + 2 ≤ #U := (hcF ▸ hbound).trans (card_le_card hspan_sub)
    omega

end UnionUniformHypergraph

end PaperLib.SteinerTriple
