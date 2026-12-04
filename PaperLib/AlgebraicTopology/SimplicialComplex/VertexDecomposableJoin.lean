/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceDeletion

/-!
# Stability of Vertex Decomposability under Links and Joins

This module establishes under standard Lean axioms that vertex decomposability is preserved by
taking arbitrary links (`PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.link`,
Provan–Billera Proposition 2.4) and that the join of two simplicial precomplexes or abstract
simplicial complexes is vertex decomposable if and only if both factors are vertex decomposable
(`PaperLib.PreAbstractSimplicialComplex.isVertexDecomposable_join_iff` and
`PaperLib.AbstractSimplicialComplex.isVertexDecomposable_join_iff`, Jonsson Theorem 3.30).

## Main results

* `PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.map_of_injective`,
  `PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.of_map_of_injective`: injective
  vertex-relabeling invariance and reflection for vertex decomposability.
* `PaperLib.PreAbstractSimplicialComplex.join_simplex_eq_disjSum`: join of two simplices as
  the simplex on the disjoint sum of their vertex sets.
* `PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.join_simplex_left`,
  `PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.join`: preservation of vertex
  decomposability under joins.
* `PaperLib.PreAbstractSimplicialComplex.IsVertexDecomposable.link`: link stability of vertex
  decomposability.
* `PaperLib.PreAbstractSimplicialComplex.isVertexDecomposable_join_iff`,
  `PaperLib.AbstractSimplicialComplex.isVertexDecomposable_join_iff`: characterization of vertex
  decomposability for joins of simplicial precomplexes and abstract simplicial complexes.

## References

* J. S. Provan and L. J. Billera, *Decompositions of simplicial complexes related to diameters of
  convex polyhedra*, Math. Oper. Res. **5** (1980), no. 4, 576–594,
  doi:10.1287/moor.5.4.576.
* A. Björner and M. L. Wachs, *Shellable nonpure complexes and posets. II*, Trans. Amer. Math.
  Soc. **349** (1997), no. 10, 3945–3975, doi:10.1090/s0002-9947-97-01838-2.
* J. Jonsson, *Simplicial Complexes of Graphs*, Lecture Notes in Mathematics, vol. 1928,
  Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-75859-4.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics,
  vol. 41, Birkhäuser Boston, 1996, doi:10.1007/b139094.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  vol. 21, Springer-Verlag, Berlin, 2007, doi:10.1007/978-3-540-71962-5.
-/

public section

open Finset

section
open PreAbstractSimplicialComplex

namespace PaperLib

namespace PreAbstractSimplicialComplex

/-! ### 1. Injective relabeling corollaries -/

section MapCorollaries

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Injective relabeling of vertices preserves vertex decomposability. -/
theorem IsVertexDecomposable.map_of_injective {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Function.Injective f) (hK : K.IsVertexDecomposable) :
    (K.map f).IsVertexDecomposable :=
  hK.map ⟨f, hf⟩

/-- Injective relabeling of vertices reflects vertex decomposability. -/
theorem IsVertexDecomposable.of_map_of_injective {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Function.Injective f) (hKf : (K.map f).IsVertexDecomposable) :
    K.IsVertexDecomposable :=
  (isVertexDecomposable_map_iff ⟨f, hf⟩).mp hKf

end MapCorollaries

/-! ### 2. Join identities and cone decomposition -/

section JoinHelpers

/-- The join of two simplices is the simplex on the disjoint sum of their vertex sets. -/
@[simp]
theorem join_simplex_eq_disjSum {α β : Type*} (V : Finset α) (W : Finset β) :
    join (simplex V) (simplex W) = simplex (V.disjSum W) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_join_iff, mem_simplex]
  constructor
  · rintro ⟨hne, hV, hW⟩
    refine ⟨hne, fun x hx ↦ ?_⟩
    cases x with
    | inl a =>
      have ha : a ∈ σ.toLeft := Finset.mem_toLeft.mpr hx
      have hL : σ.toLeft ⊆ V := hV.elim (fun h ↦ by simp [h] at ha) And.right
      exact Finset.inl_mem_disjSum.mpr (hL ha)
    | inr b =>
      have hb : b ∈ σ.toRight := Finset.mem_toRight.mpr hx
      have hR : σ.toRight ⊆ W := hW.elim (fun h ↦ by simp [h] at hb) And.right
      exact Finset.inr_mem_disjSum.mpr (hR hb)
  · rintro ⟨hne, hsub⟩
    refine ⟨hne, ?_, ?_⟩
    · rcases σ.toLeft.eq_empty_or_nonempty with hL | hL
      · exact Or.inl hL
      · exact Or.inr ⟨hL, fun a ha ↦
          Finset.inl_mem_disjSum.mp (hsub (Finset.mem_toLeft.mp ha))⟩
    · rcases σ.toRight.eq_empty_or_nonempty with hR | hR
      · exact Or.inl hR
      · exact Or.inr ⟨hR, fun b hb ↦
          Finset.inr_mem_disjSum.mp (hsub (Finset.mem_toRight.mp hb))⟩

private theorem exists_mem_of_ne_bot {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : K ≠ ⊥) : ∃ s, s ∈ K := by
  by_contra h
  exact hK (eq_bot_iff.mpr fun s hs ↦ h ⟨s, hs⟩)

private theorem join_ne_bot {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K ≠ ⊥) (hL : L ≠ ⊥) :
    join K L ≠ ⊥ := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
  obtain ⟨t, ht⟩ := exists_mem_of_ne_bot hL
  intro hbot
  have hmem : s.disjSum t ∈ join K L := disjSum_mem_join hs ht
  rw [hbot] at hmem
  exact hmem

private theorem deletion_join_inl {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (v : α) :
    deletion (join K L) {Sum.inl v} = join (deletion K {v}) L := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_deletion, mem_join_iff, Finset.singleton_subset_iff, ← Finset.mem_toLeft]
  grind

private theorem deletion_join_inr {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (w : β) :
    deletion (join K L) {Sum.inr w} = join K (deletion L {w}) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_deletion, mem_join_iff, Finset.singleton_subset_iff, ← Finset.mem_toRight]
  grind

private theorem link_join_inl_of_singleton_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} (L : PreAbstractSimplicialComplex β) {v : α}
    (hv : ({v} : Finset α) ∈ K) :
    link (join K L) {Sum.inl v} = join (link K {v}) L := by
  have hsing : ({Sum.inl v} : Finset (α ⊕ β)) = ({v} : Finset α).disjSum (∅ : Finset β) := by
    ext (x | x) <;> simp
  rw [hsing, link_join (Or.inr hv) (Or.inl rfl), link_empty]

private theorem link_join_inl_of_singleton_notMem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} (L : PreAbstractSimplicialComplex β) {v : α}
    (hv : ({v} : Finset α) ∉ K) :
    link (join K L) {Sum.inl v} = ⊥ := by
  refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨-, -, hρv⟩ := mem_link.mp hρ
  obtain ⟨-, hL, -⟩ := mem_join_iff.mp hρv
  have hvL : v ∈ (ρ ∪ {Sum.inl v}).toLeft := by simp
  rcases hL with h0 | hmem
  · rw [h0] at hvL
    simp at hvL
  · exact hv (singleton_mem_of_mem hmem hvL)

private theorem link_join_inr_of_singleton_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) {L : PreAbstractSimplicialComplex β} {w : β}
    (hw : ({w} : Finset β) ∈ L) :
    link (join K L) {Sum.inr w} = join K (link L {w}) := by
  have hsing : ({Sum.inr w} : Finset (α ⊕ β)) = (∅ : Finset α).disjSum {w} := by
    ext (x | x) <;> simp
  rw [hsing, link_join (Or.inl rfl) (Or.inr hw), link_empty]

private theorem link_join_inr_of_singleton_notMem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) {L : PreAbstractSimplicialComplex β} {w : β}
    (hw : ({w} : Finset β) ∉ L) :
    link (join K L) {Sum.inr w} = ⊥ := by
  refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨-, -, hρw⟩ := mem_link.mp hρ
  obtain ⟨-, -, hR⟩ := mem_join_iff.mp hρw
  have hwR : w ∈ (ρ ∪ {Sum.inr w}).toRight := by simp
  rcases hR with h0 | hmem
  · rw [h0] at hwR
    simp at hwR
  · exact hw (singleton_mem_of_mem hmem hwR)

private theorem isFacet_join_iff {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hKne : K ≠ ⊥) (hLne : L ≠ ⊥) {F : Finset (α ⊕ β)} :
    IsFacet (join K L) F ↔ IsFacet K F.toLeft ∧ IsFacet L F.toRight := by
  obtain ⟨s₀, hs₀⟩ := exists_mem_of_ne_bot hKne
  obtain ⟨t₀, ht₀⟩ := exists_mem_of_ne_bot hLne
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨_, hFL, hFR⟩ := mem_join_iff.mp hF
    have hFL_mem : F.toLeft ∈ K := by
      refine hFL.resolve_left fun hL0 ↦ ?_
      have hmem : s₀.disjSum F.toRight ∈ join K L :=
        disjSum_mem_join_iff.mpr ⟨Or.inl (K.isRelLowerSet_faces hs₀).1, Or.inr hs₀, hFR⟩
      have hsub : F ⊆ s₀.disjSum F.toRight := fun x hx ↦ by
        cases x with
        | inl a =>
          have : a ∈ F.toLeft := Finset.mem_toLeft.mpr hx
          simp [hL0] at this
        | inr b => exact Finset.inr_mem_disjSum.mpr (Finset.mem_toRight.mpr hx)
      have hL_eq : s₀ = F.toLeft := by
        simpa using congrArg Finset.toLeft (hmax hmem hsub)
      rw [hL0] at hL_eq
      exact (K.isRelLowerSet_faces hs₀).1.ne_empty hL_eq
    have hFR_mem : F.toRight ∈ L := by
      refine hFR.resolve_left fun hR0 ↦ ?_
      have hmem : F.toLeft.disjSum t₀ ∈ join K L :=
        disjSum_mem_join_iff.mpr ⟨Or.inr (L.isRelLowerSet_faces ht₀).1, hFL, Or.inr ht₀⟩
      have hsub : F ⊆ F.toLeft.disjSum t₀ := fun x hx ↦ by
        cases x with
        | inl a => exact Finset.inl_mem_disjSum.mpr (Finset.mem_toLeft.mpr hx)
        | inr b =>
          have : b ∈ F.toRight := Finset.mem_toRight.mpr hx
          simp [hR0] at this
      have hR_eq : t₀ = F.toRight := by
        simpa using congrArg Finset.toRight (hmax hmem hsub)
      rw [hR0] at hR_eq
      exact (L.isRelLowerSet_faces ht₀).1.ne_empty hR_eq
    refine ⟨⟨hFL_mem, fun s' hs' hsub ↦ ?_⟩, ⟨hFR_mem, fun t' ht' hsub ↦ ?_⟩⟩
    · have hsub' : F ⊆ s'.disjSum F.toRight := fun x hx ↦ by
        cases x with
        | inl a => exact Finset.inl_mem_disjSum.mpr (hsub (Finset.mem_toLeft.mpr hx))
        | inr b => exact Finset.inr_mem_disjSum.mpr (Finset.mem_toRight.mpr hx)
      simpa using congrArg Finset.toLeft (hmax (disjSum_mem_join hs' hFR_mem) hsub')
    · have hsub' : F ⊆ F.toLeft.disjSum t' := fun x hx ↦ by
        cases x with
        | inl a => exact Finset.inl_mem_disjSum.mpr (Finset.mem_toLeft.mpr hx)
        | inr b => exact Finset.inr_mem_disjSum.mpr (hsub (Finset.mem_toRight.mpr hx))
      simpa using congrArg Finset.toRight (hmax (disjSum_mem_join hFL_mem ht') hsub')
  · rintro ⟨⟨hFL, hmaxL⟩, ⟨hFR, hmaxR⟩⟩
    have hF : F ∈ join K L := by
      rw [← Finset.toLeft_disjSum_toRight (u := F)]
      exact disjSum_mem_join hFL hFR
    refine ⟨hF, fun F' hF' hsub ↦ ?_⟩
    obtain ⟨_, hF'L, hF'R⟩ := mem_join_iff.mp hF'
    have hsubL : F.toLeft ⊆ F'.toLeft := Finset.toLeft_subset_toLeft hsub
    have hsubR : F.toRight ⊆ F'.toRight := Finset.toRight_subset_toRight hsub
    have hF'L_mem : F'.toLeft ∈ K := hF'L.resolve_left fun h0 ↦
      ((K.isRelLowerSet_faces hFL).1.mono hsubL).ne_empty h0
    have hF'R_mem : F'.toRight ∈ L := hF'R.resolve_left fun h0 ↦
      ((L.isRelLowerSet_faces hFR).1.mono hsubR).ne_empty h0
    rw [← Finset.toLeft_disjSum_toRight (u := F'), ← Finset.toLeft_disjSum_toRight (u := F),
      hmaxL hF'L_mem hsubL, hmaxR hF'R_mem hsubR]

private theorem isSheddingVertex_join_inl {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {v : α}
    (hshed : K.IsSheddingVertex v) (hLne : L ≠ ⊥) :
    (join K L).IsSheddingVertex (Sum.inl v) := by
  have hv_mem : ({Sum.inl v} : Finset (α ⊕ β)) ∈ join K L := by
    have hsing : ({Sum.inl v} : Finset (α ⊕ β)) = ({v} : Finset α).disjSum (∅ : Finset β) := by
      ext (x | x) <;> simp
    rw [hsing]
    exact disjSum_mem_join_iff.mpr ⟨Or.inl (Finset.singleton_nonempty v),
      Or.inr (mem_vertices.mp hshed.mem_vertices), Or.inl rfl⟩
  have hdel_join_ne : deletion (join K L) {Sum.inl v} ≠ ⊥ := by
    rw [deletion_join_inl]
    exact join_ne_bot hshed.deletion_ne_bot hLne
  refine isSheddingVertex_iff_isFacet.mpr ⟨mem_vertices.mpr hv_mem, hdel_join_ne, fun F hF ↦ ?_⟩
  rw [deletion_join_inl, isFacet_join_iff hshed.deletion_ne_bot hLne] at hF
  have hFL : IsFacet K F.toLeft := isFacet_iff_maximal.mpr
    (hshed.maximal_of_maximal_deletion (isFacet_iff_maximal.mp hF.1))
  have hKne : K ≠ ⊥ := fun h ↦ by
    have := hFL.mem; rw [h] at this; exact this
  exact (isFacet_join_iff hKne hLne).mpr ⟨hFL, hF.2⟩

private theorem isSheddingVertex_join_inr {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {w : β}
    (hshed : L.IsSheddingVertex w) (hKne : K ≠ ⊥) :
    (join K L).IsSheddingVertex (Sum.inr w) := by
  have hw_mem : ({Sum.inr w} : Finset (α ⊕ β)) ∈ join K L := by
    have hsing : ({Sum.inr w} : Finset (α ⊕ β)) = (∅ : Finset α).disjSum {w} := by
      ext (x | x) <;> simp
    rw [hsing]
    exact disjSum_mem_join_iff.mpr ⟨Or.inr (Finset.singleton_nonempty w), Or.inl rfl,
      Or.inr (mem_vertices.mp hshed.mem_vertices)⟩
  have hdel_join_ne : deletion (join K L) {Sum.inr w} ≠ ⊥ := by
    rw [deletion_join_inr]
    exact join_ne_bot hKne hshed.deletion_ne_bot
  refine isSheddingVertex_iff_isFacet.mpr ⟨mem_vertices.mpr hw_mem, hdel_join_ne, fun F hF ↦ ?_⟩
  rw [deletion_join_inr, isFacet_join_iff hKne hshed.deletion_ne_bot] at hF
  have hFR : IsFacet L F.toRight := isFacet_iff_maximal.mpr
    (hshed.maximal_of_maximal_deletion (isFacet_iff_maximal.mp hF.2))
  have hLne : L ≠ ⊥ := fun h ↦ by
    have := hFR.mem; rw [h] at this; exact this
  exact (isFacet_join_iff hKne hLne).mpr ⟨hF.1, hFR⟩

private def linkSubtype {α : Type*} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (v : α) :
    PreAbstractSimplicialComplex {a : α // a ≠ v} where
  faces := {τ | τ.map (Function.Embedding.subtype (· ≠ v)) ∈ link K {v}}
  isRelLowerSet_faces := by
    rintro a ha
    have hrel := ((link K {v}).isRelLowerSet_faces ha).2
    refine ⟨Finset.map_nonempty.mp ((link K {v}).isRelLowerSet_faces ha).1,
      fun {b} hba hbne ↦ ?_⟩
    exact hrel (Finset.map_subset_map.mpr hba) hbne.map

private theorem map_linkSubtype {α : Type*} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (v : α) :
    (linkSubtype K v).map Subtype.val = link K {v} := by
  refine SetLike.ext fun ρ ↦ ?_
  simp only [mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    change τ.map (Function.Embedding.subtype (· ≠ v)) ∈ link K {v} at hτ
    rwa [Finset.map_eq_image] at hτ
  · intro hρ
    obtain ⟨_, hdis, _⟩ := mem_link.mp hρ
    have hne : ∀ x ∈ ρ, x ≠ v := fun x hx hxv ↦
      Finset.disjoint_singleton_right.mp hdis (hxv ▸ hx)
    have hsub : (ρ.subtype (· ≠ v)).map (Function.Embedding.subtype (· ≠ v)) = ρ :=
      Finset.subtype_map_of_mem hne
    refine ⟨ρ.subtype (· ≠ v), ?_, ?_⟩
    · change (ρ.subtype (· ≠ v)).map (Function.Embedding.subtype (· ≠ v)) ∈ link K {v}
      rwa [hsub]
    · rwa [Finset.map_eq_image] at hsub

private def coneDecompEquiv {α : Type*} [DecidableEq α] (v : α) :
    ({a : α // a ≠ v} ⊕ Unit) ≃ α where
  toFun
    | Sum.inl a => a.1
    | Sum.inr () => v
  invFun x := if hx : x = v then Sum.inr () else Sum.inl ⟨x, hx⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.2]
    | inr u => cases u; simp
  right_inv x := by
    by_cases hx : x = v <;> simp [hx]

private theorem eq_map_join_linkSubtype_of_deletion_eq_bot {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v : α}
    (hKne : K ≠ ⊥) (hdel : deletion K {v} = ⊥) :
    K = (join (linkSubtype K v) (simplex ({()} : Finset Unit))).map ⇑(coneDecompEquiv v) := by
  have hv_mem : ∀ σ ∈ K, v ∈ σ := by
    intro σ hσ
    by_contra hvσ
    have : σ ∈ deletion K {v} := mem_deletion.mpr ⟨hσ, by simp [hvσ]⟩
    rw [hdel] at this
    exact this
  have hv_sing : ({v} : Finset α) ∈ K := by
    by_contra hns
    exact hKne (eq_bot_iff.mpr fun σ hσ ↦ hns (singleton_mem_of_mem hσ (hv_mem σ hσ)))
  refine SetLike.ext fun σ ↦ ?_
  constructor
  · intro hσ
    have hvσ : v ∈ σ := hv_mem σ hσ
    let s : Finset {a : α // a ≠ v} := (σ.erase v).subtype (· ≠ v)
    have hs_map : s.map (Function.Embedding.subtype (· ≠ v)) = σ.erase v :=
      Finset.subtype_map_of_mem fun x hx ↦ (Finset.mem_erase.mp hx).1
    have hs_img : s.image Subtype.val = σ.erase v := by
      simpa [Finset.map_eq_image] using hs_map
    have himg : (s.disjSum ({()} : Finset Unit)).image ⇑(coneDecompEquiv v) = σ := by
      ext x
      simp only [Finset.mem_image, coneDecompEquiv, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases y with a | ⟨⟩
        · have ha : a ∈ s := Finset.inl_mem_disjSum.mp hy
          have : a.1 ∈ σ.erase v := hs_img ▸ Finset.mem_image_of_mem _ ha
          exact (Finset.mem_erase.mp this).2
        · exact hvσ
      · intro hx
        by_cases hxv : x = v
        · subst hxv
          exact ⟨Sum.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()), rfl⟩
        · have hxer : x ∈ σ.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          rw [← hs_img, Finset.mem_image] at hxer
          obtain ⟨a, ha, rfl⟩ := hxer
          exact ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr ha, rfl⟩
    refine mem_map_iff.mpr ⟨s.disjSum ({()} : Finset Unit), ?_, himg⟩
    refine disjSum_mem_join_iff.mpr ⟨Or.inr (Finset.singleton_nonempty ()), ?_,
      Or.inr (self_mem_simplex.mpr (Finset.singleton_nonempty ()))⟩
    rcases s.eq_empty_or_nonempty with hs0 | hsne
    · exact Or.inl hs0
    · right
      change s.map (Function.Embedding.subtype (· ≠ v)) ∈ link K {v}
      rw [hs_map]
      refine mem_link_nonempty.mpr ⟨hs_map ▸ hsne.map,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), ?_⟩
      rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hvσ]
      exact hσ
  · rintro ⟨τ, hτ, rfl⟩
    dsimp only
    obtain ⟨hne, hL, hR⟩ := mem_join_iff.mp hτ
    have hR_cases : τ.toRight = ∅ ∨ τ.toRight = {()} := by
      rcases hR with h0 | hmem
      · exact Or.inl h0
      · exact Or.inr (Finset.subset_singleton_iff.mp (mem_simplex.mp hmem).2 |>.resolve_left
          (mem_simplex.mp hmem).1.ne_empty)
    have hL_cases : τ.toLeft = ∅ ∨ τ.toLeft.image Subtype.val ∈ link K {v} := by
      rcases hL with h0 | hmem
      · exact Or.inl h0
      · right
        change τ.toLeft.map (Function.Embedding.subtype (· ≠ v)) ∈ link K {v} at hmem
        rwa [Finset.map_eq_image] at hmem
    have himg_eq : τ.image ⇑(coneDecompEquiv v) =
        τ.toLeft.image Subtype.val ∪ (if τ.toRight = {()} then {v} else ∅) := by
      ext x
      simp only [Finset.mem_image, coneDecompEquiv, Equiv.coe_fn_mk, Finset.mem_union]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases y with a | ⟨⟩
        · exact Or.inl ⟨a, Finset.mem_toLeft.mpr hy, rfl⟩
        · have hR1 : τ.toRight = {()} := hR_cases.resolve_left fun h0 ↦ by
            have := Finset.mem_toRight.mpr hy
            simp [h0] at this
          exact Or.inr (by simp [hR1])
      · rintro (⟨a, ha, rfl⟩ | hx)
        · exact ⟨Sum.inl a, Finset.mem_toLeft.mp ha, rfl⟩
        · split_ifs at hx with hR1
          · rw [Finset.mem_singleton] at hx
            subst hx
            have hu : () ∈ τ.toRight := hR1 ▸ Finset.mem_singleton_self ()
            exact ⟨Sum.inr (), Finset.mem_toRight.mp hu, rfl⟩
          · simp at hx
    rw [himg_eq]
    rcases hL_cases with hL0 | hLmem <;> rcases hR_cases with hR0 | hR1
    · exfalso
      apply hne.ne_empty
      rw [← Finset.toLeft_disjSum_toRight (u := τ), hL0, hR0]
      simp
    · simpa [hL0, hR1] using hv_sing
    · have hmem : τ.toLeft.image Subtype.val ∈ K := link_le hLmem
      simpa [hR0] using hmem
    · simp only [hR1, ↓reduceIte]
      exact (mem_link.mp hLmem).2.2

end JoinHelpers

/-! ### 3. Join characterization of vertex decomposability -/

section JoinTheorem

universe u

/-- Joining a simplex with any vertex decomposable complex produces a vertex decomposable
complex (Jonsson Theorem 3.30). -/
theorem IsVertexDecomposable.join_simplex_left {α : Type u} {β : Type*}
    [DecidableEq α] [DecidableEq β]
    (V : Finset α) {L : PreAbstractSimplicialComplex β} (hL : L.IsVertexDecomposable) :
    (join (simplex V) L).IsVertexDecomposable := by
  classical
  have hmain : ∀ {γ : Type u} [DecidableEq γ] (U : Finset γ),
      (join (simplex U) L).IsVertexDecomposable := by
    induction hL with
    | simplex W =>
      intro γ _ U
      rw [join_simplex_eq_disjSum]
      exact .simplex (U.disjSum W)
    | step L w hw hdel hlk ih_del ih_lk =>
      intro γ _ U
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · rw [simplex_empty, bot_join]
        have hL_vd : L.IsVertexDecomposable := .step L w hw hdel hlk
        exact IsVertexDecomposable.map_of_injective Sum.inr_injective hL_vd
      · have hU_ne_bot : simplex U ≠ ⊥ := fun h ↦ by
          have := self_mem_simplex.mpr hUne
          rw [h] at this
          exact this
        refine .step _ (Sum.inr w) (isSheddingVertex_join_inr hw hU_ne_bot) ?_ ?_
        · rw [deletion_join_inr]
          exact ih_del U
        · by_cases hw_sing : ({w} : Finset β) ∈ L
          · rw [link_join_inr_of_singleton_mem (simplex U) hw_sing]
            exact ih_lk U
          · rw [link_join_inr_of_singleton_notMem (simplex U) hw_sing]
            exact isVertexDecomposable_bot
  exact hmain V

/-- The join of two vertex decomposable simplicial precomplexes is vertex decomposable
(Jonsson Theorem 3.30). -/
theorem IsVertexDecomposable.join {α : Type*} {β : Type u} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.IsVertexDecomposable) (hL : L.IsVertexDecomposable) :
    (join K L).IsVertexDecomposable := by
  classical
  have hmain : ∀ {γ : Type u} [DecidableEq γ] {M : PreAbstractSimplicialComplex γ},
      M.IsVertexDecomposable → (K.join M).IsVertexDecomposable := by
    induction hK with
    | simplex V =>
      intro γ _ M hM
      exact IsVertexDecomposable.join_simplex_left V hM
    | step K v hv hdel hlk ih_del ih_lk =>
      intro γ _ M hM
      by_cases hMne : M = ⊥
      · rw [hMne, join_bot]
        have hK_vd : K.IsVertexDecomposable := .step K v hv hdel hlk
        exact IsVertexDecomposable.map_of_injective Sum.inl_injective hK_vd
      · refine .step _ (Sum.inl v) (isSheddingVertex_join_inl hv hMne) ?_ ?_
        · rw [deletion_join_inl]
          exact ih_del hM
        · by_cases hv_sing : ({v} : Finset α) ∈ K
          · rw [link_join_inl_of_singleton_mem M hv_sing]
            exact ih_lk hM
          · rw [link_join_inl_of_singleton_notMem M hv_sing]
            exact isVertexDecomposable_bot
  exact hmain hL

end JoinTheorem

/-! ### 4. Link stability and join equivalence -/

section LinkAndJoinEquiv

private theorem isSheddingVertex_link_of_notMem {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} {σ : Finset ι}
    (hvσ : v ∉ σ) (hv_vert : v ∈ (link K σ).vertices)
    (hdel_ne : deletion (link K σ) {v} ≠ ⊥)
    (hshed : K.IsSheddingVertex v)
    (hdel_fin : (deletion K {v}).faces.Finite) :
    (link K σ).IsSheddingVertex v := by
  refine isSheddingVertex_iff_insert_notMem.mpr ⟨hv_vert, hdel_ne, fun F hF hvF ↦ ?_⟩
  obtain ⟨hFdel, hFmax⟩ := hF
  obtain ⟨hFlink, hvF_not⟩ := mem_deletion.mp hFdel
  rw [Finset.singleton_subset_iff] at hvF_not
  obtain ⟨hFK, hFσ_dis, hFσK⟩ := mem_link.mp hFlink
  obtain ⟨-, -, hvFσK⟩ := mem_link.mp hvF
  have hv_not_Fσ : v ∉ F ∪ σ := by
    simp [hvF_not, hvσ]
  have hFσ_del : F ∪ σ ∈ deletion K {v} :=
    mem_deletion.mpr ⟨hFσK, by simp [hv_not_Fσ]⟩
  obtain ⟨M', hM'del, hFσM'⟩ := exists_isFacet_superset hdel_fin hFσ_del
  have hM'K : IsFacet K M' :=
    isFacet_iff_maximal.mpr (hshed.maximal_of_maximal_deletion (isFacet_iff_maximal.mp hM'del))
  have hvM' : v ∉ M' := by
    simpa [mem_deletion] using (mem_deletion.mp hM'del.mem).2
  have hFM'_sdiff : F ⊆ M' \ σ :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hFσM', hFσ_dis⟩
  have hσM' : σ ⊆ M' := Finset.subset_union_right.trans hFσM'
  have hM'sdiff_union : (M' \ σ) ∪ σ = M' := Finset.sdiff_union_of_subset hσM'
  have hM'sdiff_link : M' \ σ ∈ link K σ :=
    mem_link_nonempty.mpr ⟨(K.isRelLowerSet_faces hFK).1.mono hFM'_sdiff,
      Finset.sdiff_disjoint, by rw [hM'sdiff_union]; exact hM'K.mem⟩
  have hM'sdiff_del : M' \ σ ∈ deletion (link K σ) {v} :=
    mem_deletion.mpr ⟨hM'sdiff_link, by simp [hvM']⟩
  have hF_eq : M' \ σ = F := hFmax hM'sdiff_del hFM'_sdiff
  have hM'_eq : M' = F ∪ σ := by
    rw [← hM'sdiff_union, hF_eq]
  have hinsM' : insert v M' ∈ K := by
    rw [hM'_eq, ← Finset.insert_union]
    exact hvFσK
  have heq : insert v M' = M' := hM'K.eq_of_subset hinsM' (Finset.subset_insert v M')
  exact hvM' (heq ▸ Finset.mem_insert_self v M')

/-- Taking the link of any vertex set preserves vertex decomposability (Provan–Billera Prop. 2.4;
Jonsson Theorem 3.30). -/
theorem IsVertexDecomposable.link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsVertexDecomposable) (σ : Finset ι) :
    (K.link σ).IsVertexDecomposable := by
  induction hK generalizing σ with
  | simplex V =>
    rw [link_simplex_eq]
    split_ifs
    · exact .simplex (V \ σ)
    · exact isVertexDecomposable_bot
  | step K v hv hdel _hlk ih_del ih_lk =>
    by_cases hvσ : v ∈ σ
    · -- Step 1: `v ∈ σ`, so `K.link σ = (K.link {v}).link (σ.erase v)`.
      have hσ_eq : {v} ∪ σ.erase v = σ := by
        rw [Finset.singleton_union, Finset.insert_erase hvσ]
      have hdis : Disjoint ({v} : Finset ι) (σ.erase v) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v σ)
      rw [← hσ_eq, ← link_link hdis]
      exact ih_lk (σ.erase v)
    · -- Step 2: `v ∉ σ`; split on whether `v` is an active vertex of `K.link σ`.
      by_cases hv_vert : v ∈ (K.link σ).vertices
      · by_cases hdel_bot : deletion (K.link σ) {v} = ⊥
        · -- Step 2a: `v` is a cone apex of `K.link σ`.
          have hMne : K.link σ ≠ ⊥ := fun hbot ↦ by
            have := mem_vertices.mp hv_vert
            rw [hbot] at this
            exact this
          have hdis : Disjoint σ {v} := Finset.disjoint_singleton_right.mpr hvσ
          have hlk_comm : (K.link σ).link {v} = (K.link {v}).link σ := by
            rw [link_link hdis, Finset.union_comm, ← link_link hdis.symm]
          have hsub_vd : (linkSubtype (K.link σ) v).IsVertexDecomposable := by
            refine IsVertexDecomposable.of_map_of_injective Subtype.val_injective ?_
            rw [map_linkSubtype, hlk_comm]
            exact ih_lk σ
          have hcone_vd :
              ((linkSubtype (K.link σ) v).join
                (simplex ({()} : Finset Unit))).IsVertexDecomposable :=
            IsVertexDecomposable.join hsub_vd (isVertexDecomposable_simplex ({()} : Finset Unit))
          rw [eq_map_join_linkSubtype_of_deletion_eq_bot hMne hdel_bot]
          exact IsVertexDecomposable.map_of_injective (coneDecompEquiv v).injective hcone_vd
        · -- Step 2b: `v` is a shedding vertex of `K.link σ`.
          have hdis : Disjoint σ {v} := Finset.disjoint_singleton_right.mpr hvσ
          refine .step (K.link σ) v
            (isSheddingVertex_link_of_notMem hvσ hv_vert hdel_bot hv hdel.finite_faces) ?_ ?_
          · rw [deletion_singleton_link_comm hvσ]
            exact ih_del σ
          · rw [link_link hdis, Finset.union_comm, ← link_link hdis.symm]
            exact ih_lk σ
      · -- Step 2c: `v` is inactive in `K.link σ`, so `K.link σ = (deletion K {v}).link σ`.
        have hdel_eq : deletion (K.link σ) {v} = K.link σ := by
          refine SetLike.ext fun ρ ↦ ?_
          simp only [mem_deletion, Finset.singleton_subset_iff]
          exact ⟨And.left, fun hρ ↦ ⟨hρ, fun hvρ ↦
            hv_vert (mem_vertices.mpr (singleton_mem_of_mem hρ hvρ))⟩⟩
        rw [← hdel_eq, deletion_singleton_link_comm hvσ]
        exact ih_del σ

private theorem isVertexDecomposable_left_of_join {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hKL : (join K L).IsVertexDecomposable) :
    K.IsVertexDecomposable := by
  by_cases hLne : L = ⊥
  · rw [hLne, join_bot] at hKL
    exact IsVertexDecomposable.of_map_of_injective Sum.inl_injective hKL
  · obtain ⟨t₀, ht₀⟩ := exists_mem_of_ne_bot hLne
    have hL_fin : L.faces.Finite := by
      have hsub : (L.map Function.Embedding.inr).faces ⊆ (join K L).faces := by
        rintro _ ⟨t, ht, rfl⟩
        change t.image (Function.Embedding.inr : β ↪ α ⊕ β) ∈ join K L
        refine mem_join_iff.mpr ⟨(L.isRelLowerSet_faces ht).1.image _, Or.inl ?_, Or.inr ?_⟩
        · ext (x : α); simp [Finset.mem_toLeft]
        · have : (t.image (Function.Embedding.inr : β ↪ α ⊕ β)).toRight = t := by
            ext x; simp
          rwa [this]
      exact (hKL.finite_faces.subset hsub).of_finite_image fun s _ t _ hst ↦
        Finset.image_injective Function.Embedding.inr.injective hst
    obtain ⟨M, hM, _⟩ := exists_isFacet_superset hL_fin ht₀
    have hlink_vd := IsVertexDecomposable.link hKL ((∅ : Finset α).disjSum M)
    rw [link_join (Or.inl rfl) (Or.inr hM.mem), link_empty,
      link_eq_bot_of_isFacet hM, join_bot] at hlink_vd
    exact IsVertexDecomposable.of_map_of_injective Sum.inl_injective hlink_vd

/-- A join `join K L` is vertex decomposable if and only if both factors `K` and `L` are
vertex decomposable (Jonsson Theorem 3.30). -/
theorem isVertexDecomposable_join_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} :
    (join K L).IsVertexDecomposable ↔ K.IsVertexDecomposable ∧ L.IsVertexDecomposable := by
  refine ⟨fun hKL ↦ ⟨isVertexDecomposable_left_of_join hKL, ?_⟩,
    fun ⟨hK, hL⟩ ↦ IsVertexDecomposable.join hK hL⟩
  have hLK : (join L K).IsVertexDecomposable := by
    rw [← map_join_swap]
    exact IsVertexDecomposable.map_of_injective (Equiv.sumComm α β).injective hKL
  exact isVertexDecomposable_left_of_join hLK

end LinkAndJoinEquiv

end PreAbstractSimplicialComplex

end PaperLib

end

/-! ### 5. Lift to `AbstractSimplicialComplex` -/

section
open AbstractSimplicialComplex

namespace PaperLib

namespace AbstractSimplicialComplex

/-- The join of two abstract simplicial complexes is vertex decomposable if and only if both
factors are vertex decomposable. -/
theorem isVertexDecomposable_join_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} :
    (K.join L).IsVertexDecomposable ↔ K.IsVertexDecomposable ∧ L.IsVertexDecomposable := by
  simp only [isVertexDecomposable_def,
    join_toPreAbstractSimplicialComplex,
    PaperLib.PreAbstractSimplicialComplex.isVertexDecomposable_join_iff]

end AbstractSimplicialComplex

end PaperLib

end
