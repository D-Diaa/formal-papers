/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.NetworkCoding.Basic

/-!
# Region Decompositions, Basic Region Graphs, and Solvability Equivalence

This module (`PaperLib.InformationTheory.Coding.NetworkCoding.RegionDecomposition`) develops region
decompositions (`PaperLib.InformationTheory.SumNetwork.IsRegionDecomp`), region graphs
(`PaperLib.InformationTheory.SumNetwork.regionGraph`), basic region decompositions
(`PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp`), and solvability equivalence
with `PaperLib.Digraph.IsFeasibleOver` and `PaperLib.Digraph.IsFeasible` for acyclic finite sum
networks:

1. **Regions and leaders** (`PaperLib.InformationTheory.SumNetwork.IsLeader`,
   `PaperLib.InformationTheory.SumNetwork.IsRegion`,
   `PaperLib.InformationTheory.SumNetwork.regionLeader`): existence of intra-region directed paths
   from a leader (`SumNetwork.IsLeader.reflTransGen_in_region`), leader uniqueness on finite
   acyclic regions (`SumNetwork.IsLeader.eq_of_isLeader`,
   `SumNetwork.IsRegion.isLeader_iff_eq_regionLeader`), and source-leader identification
   (`SumNetwork.IsRegion.regionLeader_eq_source`).
2. **Region decompositions and region graphs** (`SumNetwork.IsRegionDecomp`,
   `SumNetwork.linkRegion`, `SumNetwork.srcRegion`, `SumNetwork.termRegion`,
   `SumNetwork.regionGraph`): finiteness, source-region injectivity and zero in-degree, census of
   source and terminal regions, directed acyclicity of `N.regionGraph D`
   (`SumNetwork.IsRegionDecomp.isAcyclic_regionGraph`), and code lifting from
   `PaperLib.Digraph.IsLinearCode` / `PaperLib.Digraph.IsFeasibleOver` /
   `PaperLib.Digraph.IsFeasible`
   (`SumNetwork.IsRegionDecomp.isSolvableOver_of_isFeasibleOver`,
   `SumNetwork.IsRegionDecomp.isSolvable_of_isFeasible`).
3. **Basic region decomposition existence and uniqueness** (`SumNetwork.IsBasicRegionDecomp`,
   `SumNetwork.basicLeader`, `SumNetwork.basicRegionDecomp`): source-reachability equivalence
   (`SumNetwork.hasNonemptyInLinks_iff_forall_reachable_source`) and unique existence
   (`SumNetwork.existsUnique_isBasicRegionDecomp`).
4. **Solvability equivalence on `N.regionGraph D`**
   (`SumNetwork.IsBasicRegionDecomp.isSolvableOver_iff_isFeasibleOver`,
   `SumNetwork.IsBasicRegionDecomp.isSolvable_iff_isFeasible`), together with concrete witnesses
   showing sharpness of both basic-region axioms
   (`PaperLib.InformationTheory.SumNetwork.nonBasicSolExample`,
   `PaperLib.InformationTheory.SumNetwork.chainOneSourceOneTerm`).

## Main declarations

- `PaperLib.InformationTheory.SumNetwork.IsLeader`,
  `PaperLib.InformationTheory.SumNetwork.IsRegion`,
  `PaperLib.InformationTheory.SumNetwork.regionLeader`,
  `PaperLib.InformationTheory.SumNetwork.IsLeader.eq_of_isLeader`
- `PaperLib.InformationTheory.SumNetwork.IsRegionDecomp`,
  `PaperLib.InformationTheory.SumNetwork.linkRegion`,
  `PaperLib.InformationTheory.SumNetwork.srcRegion`,
  `PaperLib.InformationTheory.SumNetwork.termRegion`,
  `PaperLib.InformationTheory.SumNetwork.regionGraph`,
  `PaperLib.InformationTheory.SumNetwork.IsRegionDecomp.isAcyclic_regionGraph`,
  `PaperLib.InformationTheory.SumNetwork.IsRegionDecomp.isSolvable_of_isFeasible`
- `PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp`,
  `PaperLib.InformationTheory.SumNetwork.basicLeader`,
  `PaperLib.InformationTheory.SumNetwork.basicRegionDecomp`,
  `PaperLib.InformationTheory.SumNetwork.hasNonemptyInLinks_iff_forall_reachable_source`,
  `PaperLib.InformationTheory.SumNetwork.existsUnique_isBasicRegionDecomp`
- `PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp.isSolvableOver_iff_isFeasibleOver`,
  `PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp.isSolvable_iff_isFeasible`
- `PaperLib.InformationTheory.SumNetwork.nonBasicSolExample`,
  `PaperLib.InformationTheory.SumNetwork.nonBasicSolExample_solvable`,
  `PaperLib.InformationTheory.SumNetwork.nonBasicDecompExample_not_feasible`,
  `PaperLib.InformationTheory.SumNetwork.chainOneSourceOneTerm`
-/

public section

universe u v

open Function Relation

namespace PaperLib.InformationTheory

namespace SumNetwork

section RegionsAndLeaders

variable {V : Type u} {E : Type v} {k n : ℕ}

/-- `e₀` is a leader of link subset `R` in sum network `N` if `e₀ ∈ R` and every other link
`e ∈ R` receives at least one incoming link from inside `R`. -/
@[expose] def IsLeader (N : SumNetwork V E k n) (R : Set (SumLink E k n))
    (e₀ : SumLink E k n) : Prop :=
  e₀ ∈ R ∧ ∀ e ∈ R, e ≠ e₀ → (R ∩ N.inLinkSet e).Nonempty

/-- Definitional unfolding of `SumNetwork.IsLeader`. -/
lemma isLeader_def (N : SumNetwork V E k n) (R : Set (SumLink E k n)) (e₀ : SumLink E k n) :
    N.IsLeader R e₀ = (e₀ ∈ R ∧ ∀ e ∈ R, e ≠ e₀ → (R ∩ N.inLinkSet e).Nonempty) := rfl

/-- Characterization of `SumNetwork.IsLeader`. -/
@[grind =] theorem isLeader_iff {N : SumNetwork V E k n} {R : Set (SumLink E k n)}
    {e₀ : SumLink E k n} :
    N.IsLeader R e₀ ↔ e₀ ∈ R ∧ ∀ e ∈ R, e ≠ e₀ → (R ∩ N.inLinkSet e).Nonempty := .rfl

/-- Any leader of `R` belongs to `R`. -/
theorem IsLeader.mem {N : SumNetwork V E k n} {R : Set (SumLink E k n)} {e₀ : SumLink E k n}
    (h : N.IsLeader R e₀) : e₀ ∈ R := h.1

/-- Any element of `R` distinct from a leader `e₀` has an incoming link inside `R`. -/
theorem IsLeader.inter_inLinkSet_nonempty {N : SumNetwork V E k n} {R : Set (SumLink E k n)}
    {e₀ : SumLink E k n} (h : N.IsLeader R e₀) {e : SumLink E k n} (he : e ∈ R)
    (hne : e ≠ e₀) : (R ∩ N.inLinkSet e).Nonempty := h.2 e he hne

/-- Any singleton `{e₀}` is a region with leader `e₀`. -/
theorem isLeader_singleton (N : SumNetwork V E k n) (e₀ : SumLink E k n) :
    N.IsLeader {e₀} e₀ :=
  ⟨rfl, fun _ he hne ↦ (hne (Set.mem_singleton_iff.mp he)).elim⟩

/-- If an imaginary source link `.source i` belongs to `R`, any leader of `R` must equal
`.source i`. -/
theorem IsLeader.eq_source_of_mem {N : SumNetwork V E k n} {R : Set (SumLink E k n)}
    {e₀ : SumLink E k n} (h : N.IsLeader R e₀) {i : Fin k} (hs : (.source i) ∈ R) :
    e₀ = .source i := by
  by_contra hne
  obtain ⟨u, _, hu⟩ := h.inter_inLinkSet_nonempty hs (Ne.symm hne)
  simp at hu

/-- A link subset `R` is a region of `N` if it admits a leader. -/
@[expose] def IsRegion (N : SumNetwork V E k n) (R : Set (SumLink E k n)) : Prop :=
  ∃ e₀ : SumLink E k n, N.IsLeader R e₀

/-- Definitional unfolding of `SumNetwork.IsRegion`. -/
lemma isRegion_def (N : SumNetwork V E k n) (R : Set (SumLink E k n)) :
    N.IsRegion R = ∃ e₀ : SumLink E k n, N.IsLeader R e₀ := rfl

/-- Characterization of `SumNetwork.IsRegion`. -/
@[grind =] theorem isRegion_iff {N : SumNetwork V E k n} {R : Set (SumLink E k n)} :
    N.IsRegion R ↔ ∃ e₀ : SumLink E k n, N.IsLeader R e₀ := .rfl

/-- Every singleton `{e₀}` is a region of `N`. -/
theorem isRegion_singleton (N : SumNetwork V E k n) (e₀ : SumLink E k n) :
    N.IsRegion {e₀} := ⟨e₀, N.isLeader_singleton e₀⟩

/-- Every region is nonempty. -/
theorem IsRegion.nonempty {N : SumNetwork V E k n} {R : Set (SumLink E k n)}
    (hR : N.IsRegion R) : R.Nonempty :=
  let ⟨e₀, he₀⟩ := hR
  ⟨e₀, he₀.mem⟩

/-- Canonical choice of leader for a region `R`. When `N` is acyclic and `R` is finite, this
leader is unique (`SumNetwork.IsLeader.eq_of_isLeader`). -/
noncomputable def regionLeader (N : SumNetwork V E k n) {R : Set (SumLink E k n)}
    (hR : N.IsRegion R) : SumLink E k n := Classical.choose hR

/-- `N.regionLeader hR` is a leader of `R`. -/
theorem regionLeader_spec (N : SumNetwork V E k n) {R : Set (SumLink E k n)}
    (hR : N.IsRegion R) : N.IsLeader R (N.regionLeader hR) := Classical.choose_spec hR

/-- `N.regionLeader hR` belongs to `R`. -/
theorem regionLeader_mem (N : SumNetwork V E k n) {R : Set (SumLink E k n)}
    (hR : N.IsRegion R) : N.regionLeader hR ∈ R := (N.regionLeader_spec hR).mem

/-- If `.source i ∈ R` for a region `R`, then `N.regionLeader hR = .source i`. -/
theorem IsRegion.regionLeader_eq_source {N : SumNetwork V E k n} {R : Set (SumLink E k n)}
    (hR : N.IsRegion R) {i : Fin k} (hs : (.source i) ∈ R) :
    N.regionLeader hR = .source i :=
  (N.regionLeader_spec hR).eq_source_of_mem hs

/-- Positive-length reachability in `N.linkDigraph` is well-founded when `E` is finite and `N` is
acyclic. -/
theorem IsAcyclic.wellFounded_transGen_linkDigraph [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) : WellFounded (TransGen N.linkDigraph.Adj) :=
  have : IsTrans (SumLink E k n) (TransGen N.linkDigraph.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (TransGen N.linkDigraph.Adj) := ⟨hacyc.linkDigraph⟩
  Finite.wellFounded_of_trans_of_irrefl (TransGen N.linkDigraph.Adj)

/-- In an acyclic sum network, every element of a finite region `R` is reachable from any leader
`e₀` of `R` by a directed path in `N.linkDigraph.induce R`. -/
theorem IsLeader.reflTransGen_in_region {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    {R : Set (SumLink E k n)} (hfin : R.Finite) {e₀ : SumLink E k n} (hlead : N.IsLeader R e₀) :
    ∀ e : SumLink E k n, ∀ he : e ∈ R,
      ReflTransGen (N.linkDigraph.induce R).Adj ⟨e₀, hlead.mem⟩ ⟨e, he⟩ := by
  have : Finite ↥R := hfin.to_subtype
  let rel : ↥R → ↥R → Prop := (N.linkDigraph.induce R).Adj
  have hacycR : (N.linkDigraph.induce R).IsAcyclic := hacyc.linkDigraph.induce R
  have : IsTrans ↥R (TransGen rel) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (TransGen rel) := ⟨hacycR⟩
  have hwf : WellFounded (TransGen rel) := Finite.wellFounded_of_trans_of_irrefl (TransGen rel)
  intro e he
  have hind : ∀ x : ↥R, ReflTransGen rel ⟨e₀, hlead.mem⟩ x := by
    refine fun x ↦ hwf.induction x fun ⟨u, hu⟩ ih ↦ ?_
    by_cases hue : u = e₀
    · subst hue; exact .refl
    · obtain ⟨u', hu'R, hu'adj⟩ := hlead.inter_inLinkSet_nonempty hu hue
      have hadj : rel ⟨u', hu'R⟩ ⟨u, hu⟩ :=
        _root_.Digraph.induce_adj.mpr
          ((N.linkDigraph_adj u' u).mpr ((N.mem_inLinkSet_iff).mp hu'adj))
      exact (ih ⟨u', hu'R⟩ (.single hadj)).tail hadj
  exact hind ⟨e, he⟩

/-- In an acyclic sum network, every element of a finite region `R` is reachable from `e₀` in
`N.linkDigraph`. -/
theorem IsLeader.reflTransGen_linkDigraph {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    {R : Set (SumLink E k n)} (hfin : R.Finite) {e₀ : SumLink E k n} (hlead : N.IsLeader R e₀)
    {e : SumLink E k n} (he : e ∈ R) : ReflTransGen N.linkDigraph.Adj e₀ e := by
  have hlift : ∀ x : ↥R,
      ReflTransGen (N.linkDigraph.induce R).Adj ⟨e₀, hlead.mem⟩ x →
        ReflTransGen N.linkDigraph.Adj e₀ x.1 := by
    intro x hx
    induction hx with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (_root_.Digraph.induce_adj.mp hadj)
  exact hlift ⟨e, he⟩ (hlead.reflTransGen_in_region hacyc hfin e he)

/-- **Leader uniqueness**: in an acyclic sum network, a finite region `R` has at most one leader.
-/
theorem IsLeader.eq_of_isLeader {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    {R : Set (SumLink E k n)} (hfin : R.Finite) {e₁ e₂ : SumLink E k n}
    (h₁ : N.IsLeader R e₁) (h₂ : N.IsLeader R e₂) : e₁ = e₂ :=
  hacyc.linkDigraph.eq_of_reflTransGen
    (h₁.reflTransGen_linkDigraph hacyc hfin h₂.mem)
    (h₂.reflTransGen_linkDigraph hacyc hfin h₁.mem)

/-- In an acyclic sum network, a link is a leader of a finite region `R` iff it equals
`N.regionLeader hR`. -/
theorem IsRegion.isLeader_iff_eq_regionLeader {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    {R : Set (SumLink E k n)} (hfin : R.Finite) (hR : N.IsRegion R) {e : SumLink E k n} :
    N.IsLeader R e ↔ e = N.regionLeader hR :=
  ⟨fun h ↦ h.eq_of_isLeader hacyc hfin (N.regionLeader_spec hR),
    fun he ↦ he ▸ N.regionLeader_spec hR⟩

end RegionsAndLeaders

section RegionDecomposition

variable {V : Type u} {E : Type v} {k n : ℕ}

/-- A collection `D` of link subsets is a region decomposition of `N` if every block is a region,
blocks are pairwise disjoint, and their union covers `SumLink E k n`. -/
@[expose] def IsRegionDecomp (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) : Prop :=
  (∀ R ∈ D, N.IsRegion R) ∧ D.Pairwise Disjoint ∧ ⋃₀ D = Set.univ

/-- Definitional unfolding of `SumNetwork.IsRegionDecomp`. -/
lemma isRegionDecomp_def (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) :
    N.IsRegionDecomp D =
      ((∀ R ∈ D, N.IsRegion R) ∧ D.Pairwise Disjoint ∧ ⋃₀ D = Set.univ) := rfl

/-- Characterization of `SumNetwork.IsRegionDecomp`. -/
@[grind =] theorem isRegionDecomp_iff {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} :
    N.IsRegionDecomp D ↔ (∀ R ∈ D, N.IsRegion R) ∧ D.Pairwise Disjoint ∧ ⋃₀ D = Set.univ := .rfl

theorem IsRegionDecomp.isRegion {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) {R : Set (SumLink E k n)} (hR : R ∈ D) : N.IsRegion R := hD.1 R hR

theorem IsRegionDecomp.pairwiseDisjoint {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) : D.Pairwise Disjoint := hD.2.1

theorem IsRegionDecomp.sUnion_eq {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) : ⋃₀ D = Set.univ := hD.2.2

/-- Two blocks in a region decomposition sharing a link are equal. -/
theorem IsRegionDecomp.eq_of_mem {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) {R₁ R₂ : Set (SumLink E k n)} (h₁ : R₁ ∈ D) (h₂ : R₂ ∈ D)
    {e : SumLink E k n} (he₁ : e ∈ R₁) (he₂ : e ∈ R₂) : R₁ = R₂ :=
  hD.pairwiseDisjoint.eq h₁ h₂ (Set.not_disjoint_iff.mpr ⟨e, he₁, he₂⟩)

/-- Every link `e` belongs to a unique block of any region decomposition `D`. -/
theorem IsRegionDecomp.existsUnique_mem {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) (e : SumLink E k n) :
    ∃! R : ↥D, e ∈ R.1 := by
  have he : e ∈ ⋃₀ D := hD.sUnion_eq.symm ▸ Set.mem_univ e
  obtain ⟨R, hRD, heR⟩ := Set.mem_sUnion.mp he
  exact ⟨⟨R, hRD⟩, heR, fun R' heR' ↦ Subtype.ext (hD.eq_of_mem R'.2 hRD heR' heR)⟩

/-- When `E` is finite, any region decomposition `D` has finitely many blocks. -/
theorem IsRegionDecomp.finite [Finite E] {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) : Finite ↥D := by
  refine Finite.of_injective (fun R : ↥D ↦ N.regionLeader (hD.isRegion R.2)) fun R₁ R₂ heq ↦ ?_
  dsimp only at heq
  have h1 : N.regionLeader (hD.isRegion R₁.2) ∈ R₁.1 := N.regionLeader_mem (hD.isRegion R₁.2)
  have h2 : N.regionLeader (hD.isRegion R₁.2) ∈ R₂.1 := by
    rw [heq]; exact N.regionLeader_mem (hD.isRegion R₂.2)
  exact Subtype.ext (hD.eq_of_mem R₁.2 R₂.2 h1 h2)

/-- The unique block in `D` containing link `e`. -/
noncomputable def linkRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (e : SumLink E k n) : ↥D :=
  Classical.choose (hD.existsUnique_mem e)

/-- `e` belongs to `(N.linkRegion hD e).1`. -/
theorem mem_linkRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (e : SumLink E k n) : e ∈ (N.linkRegion hD e).1 :=
  (Classical.choose_spec (hD.existsUnique_mem e)).1

/-- Any block `R : ↥D` containing `e` equals `N.linkRegion hD e`. -/
theorem eq_linkRegion_of_mem {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) {R : ↥D} {e : SumLink E k n} (he : e ∈ R.1) :
    R = N.linkRegion hD e :=
  (Classical.choose_spec (hD.existsUnique_mem e)).2 R he

@[simp] theorem linkRegion_regionLeader (N : SumNetwork V E k n)
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) (R : ↥D) :
    N.linkRegion hD (N.regionLeader (hD.isRegion R.2)) = R :=
  (N.eq_linkRegion_of_mem hD (N.regionLeader_mem (hD.isRegion R.2))).symm

/-- The `X_i` source region in region decomposition `D`. -/
@[expose] noncomputable def srcRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (i : Fin k) : ↥D := N.linkRegion hD (.source i)

lemma srcRegion_def (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (i : Fin k) :
    N.srcRegion hD i = N.linkRegion hD (.source i) := rfl

/-- The source link `.source i` belongs to `N.srcRegion hD i`. -/
theorem source_mem_srcRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (i : Fin k) : (.source i) ∈ (N.srcRegion hD i).1 :=
  N.mem_linkRegion hD (.source i)

/-- The leader of `N.srcRegion hD i` is `.source i`. -/
theorem regionLeader_srcRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (i : Fin k) :
    N.regionLeader (hD.isRegion (N.srcRegion hD i).2) = .source i :=
  (hD.isRegion (N.srcRegion hD i).2).regionLeader_eq_source (N.source_mem_srcRegion hD i)

/-- Every source region index maps injectively into `↥D`: there are exactly `k` distinct
source regions. -/
theorem srcRegion_injective (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) : Injective (N.srcRegion hD) := by
  intro i₁ i₂ h
  have h1 : N.regionLeader (hD.isRegion (N.srcRegion hD i₁).2) = .source i₁ :=
    N.regionLeader_srcRegion hD i₁
  have h2 : N.regionLeader (hD.isRegion (N.srcRegion hD i₂).2) = .source i₂ :=
    N.regionLeader_srcRegion hD i₂
  have heq : (.source i₁ : SumLink E k n) = .source i₂ := h1.symm.trans (by simp [h, h2])
  exact SumLink.source.inj heq

/-- A block `R : ↥D` lies in `Set.range (N.srcRegion hD)` iff it contains some source link
`.source i`. -/
theorem mem_range_srcRegion_iff {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) {R : ↥D} :
    R ∈ Set.range (N.srcRegion hD) ↔ ∃ i : Fin k, (.source i) ∈ R.1 := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨i, (eq_linkRegion_of_mem hD hi).symm⟩⟩
  rintro ⟨i, rfl⟩; exact ⟨i, N.source_mem_srcRegion hD i⟩

/-- The `j`-th terminal region in region decomposition `D`. -/
@[expose] noncomputable def termRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (j : Fin n) : ↥D := N.linkRegion hD (.terminal j)

lemma termRegion_def (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (j : Fin n) :
    N.termRegion hD j = N.linkRegion hD (.terminal j) := rfl

/-- The terminal link `.terminal j` belongs to `N.termRegion hD j`. -/
theorem terminal_mem_termRegion (N : SumNetwork V E k n) {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) (j : Fin n) : (.terminal j) ∈ (N.termRegion hD j).1 :=
  N.mem_linkRegion hD (.terminal j)

/-- A block `R : ↥D` lies in `Set.range (N.termRegion hD)` iff it contains some terminal link. -/
theorem mem_range_termRegion_iff {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))}
    (hD : N.IsRegionDecomp D) {R : ↥D} :
    R ∈ Set.range (N.termRegion hD) ↔ ∃ j : Fin n, (.terminal j) ∈ R.1 := by
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j, (eq_linkRegion_of_mem hD hj).symm⟩⟩
  rintro ⟨j, rfl⟩; exact ⟨j, N.terminal_mem_termRegion hD j⟩

/-- The region graph `RG(D)` on `↥D`, with an arc `R₁ → R₂` when `R₁` contains an incoming link
of the leader of `R₂`. -/
@[expose] noncomputable def regionGraph (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) :
    Digraph ↥D where
  Adj R₁ R₂ := ∃ hR₂ : N.IsRegion R₂.1, (R₁.1 ∩ N.inLinkSet (N.regionLeader hR₂)).Nonempty

lemma regionGraph_def (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) :
    N.regionGraph D =
      ⟨fun R₁ R₂ ↦ ∃ hR₂ : N.IsRegion R₂.1, (R₁.1 ∩ N.inLinkSet (N.regionLeader hR₂)).Nonempty⟩ :=
  rfl

/-- Adjacency characterization for `N.regionGraph D` given any proof `hR₂ : N.IsRegion R₂.1`. -/
@[simp, grind =] theorem regionGraph_adj_iff (N : SumNetwork V E k n)
    (D : Set (Set (SumLink E k n))) {R₁ R₂ : ↥D} (hR₂ : N.IsRegion R₂.1) :
    (N.regionGraph D).Adj R₁ R₂ ↔ (R₁.1 ∩ N.inLinkSet (N.regionLeader hR₂)).Nonempty :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hR₂, h⟩⟩

/-- Every source region `N.srcRegion hD i` is a source vertex of `N.regionGraph D`. -/
theorem isSource_regionGraph_srcRegion (N : SumNetwork V E k n)
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) (i : Fin k) :
    (N.regionGraph D).IsSource (N.srcRegion hD i) := by
  rw [_root_.Digraph.isSource_iff]
  intro R₁ hadj
  rw [N.regionGraph_adj_iff D (hD.isRegion (N.srcRegion hD i).2), N.regionLeader_srcRegion hD i,
    N.inLinkSet_source i, Set.inter_empty] at hadj
  exact hadj.ne_empty rfl

/-- In a region decomposition `D`, `N.linkRegion hD e'` is a parent of `R` whenever `e'` enters
the leader of `R`. -/
theorem regionGraph_adj_of_mem_inLinkSet {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) {R : ↥D} {e' : SumLink E k n}
    (he' : e' ∈ N.inLinkSet (N.regionLeader (hD.isRegion R.2))) :
    (N.regionGraph D).Adj (N.linkRegion hD e') R :=
  (N.regionGraph_adj_iff D (hD.isRegion R.2)).mpr ⟨e', N.mem_linkRegion hD e', he'⟩

/-- Every arc `R₁ → R₂` in `N.regionGraph D` lifts to a positive-length directed path from
`leader(R₁)` to `leader(R₂)` in `N.linkDigraph`. -/
theorem IsRegionDecomp.transGen_leader_of_adj [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {R₁ R₂ : ↥D} (hadj : (N.regionGraph D).Adj R₁ R₂) :
    TransGen N.linkDigraph.Adj
      (N.regionLeader (hD.isRegion R₁.2)) (N.regionLeader (hD.isRegion R₂.2)) := by
  obtain ⟨e', he'R₁, he'in⟩ := (N.regionGraph_adj_iff D (hD.isRegion R₂.2)).mp hadj
  have hreach := (N.regionLeader_spec (hD.isRegion R₁.2)).reflTransGen_linkDigraph hacyc
    (Set.toFinite _) he'R₁
  exact TransGen.tail' hreach ((N.linkDigraph_adj _ _).mpr ((N.mem_inLinkSet_iff).mp he'in))

/-- Positive-length reachability in `N.regionGraph D` lifts to positive-length reachability of
leaders in `N.linkDigraph`. -/
theorem IsRegionDecomp.transGen_leader_of_transGen [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {R₁ R₂ : ↥D} (ht : TransGen (N.regionGraph D).Adj R₁ R₂) :
    TransGen N.linkDigraph.Adj
      (N.regionLeader (hD.isRegion R₁.2)) (N.regionLeader (hD.isRegion R₂.2)) := by
  induction ht with
  | single h => exact hD.transGen_leader_of_adj hacyc h
  | tail _ h ih => exact ih.trans (hD.transGen_leader_of_adj hacyc h)

/-- Reflexive-transitive reachability in `N.regionGraph D` lifts to reflexive-transitive
reachability of leaders in `N.linkDigraph`. -/
theorem IsRegionDecomp.reflTransGen_leader_of_reflTransGen [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {R₁ R₂ : ↥D} (ht : ReflTransGen (N.regionGraph D).Adj R₁ R₂) :
    ReflTransGen N.linkDigraph.Adj
      (N.regionLeader (hD.isRegion R₁.2)) (N.regionLeader (hD.isRegion R₂.2)) := by
  rcases reflTransGen_iff_eq_or_transGen.mp ht with rfl | ht'
  · exact .refl
  · exact (hD.transGen_leader_of_transGen hacyc ht').to_reflTransGen

/-- **Acyclicity of the region graph**: when `N` is finite and acyclic, `N.regionGraph D` is
acyclic (hence loopless). -/
theorem IsRegionDecomp.isAcyclic_regionGraph [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D) :
    (N.regionGraph D).IsAcyclic := fun R hRR ↦
  hacyc.linkDigraph (N.regionLeader (hD.isRegion R.2))
    (hD.transGen_leader_of_transGen hacyc hRR)

/-- **Code lifting**: any linear code `cR` on `(N.regionGraph D, N.srcRegion hD)` lifts to a
linear code `fun l ↦ cR (N.linkRegion hD l)` on `N` by assigning every link its region vector.
-/
theorem IsRegionDecomp.liftCode_isLinearCode {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {F : Type*} [Semiring F] {cR : ↥D → Fin k → F}
    (hcR : PaperLib.Digraph.IsLinearCode (N.regionGraph D) (N.srcRegion hD) F cR) :
    N.IsLinearCode F (fun l ↦ cR (N.linkRegion hD l)) := by
  rw [isLinearCode_iff]
  refine ⟨fun i ↦ hcR.src_eq i, fun l hl ↦ ?_⟩
  let R := N.linkRegion hD l
  have hR : N.IsRegion R.1 := hD.isRegion R.2
  by_cases hl_lead : l = N.regionLeader hR
  · have hR_non_src : R ∉ Set.range (N.srcRegion hD) := by
      rintro ⟨i, hi⟩
      have heq : N.regionLeader hR = .source i := by
        simpa [R, hi] using N.regionLeader_srcRegion hD i
      exact hl (by rw [hl_lead, heq]; simp)
    have hsub : cR '' (N.regionGraph D).inNeighborSet R ⊆
        (fun u ↦ cR (N.linkRegion hD u)) '' N.inLinkSet l := by
      rintro _ ⟨R', hR', rfl⟩
      obtain ⟨e', he'R', he'in⟩ := (N.regionGraph_adj_iff D hR).mp hR'
      have he'in_l : e' ∈ N.inLinkSet l := hl_lead ▸ he'in
      have hlink : N.linkRegion hD e' = R' := (N.eq_linkRegion_of_mem hD he'R').symm
      exact ⟨e', he'in_l, congrArg cR hlink⟩
    exact Submodule.span_mono hsub (hcR.mem_span hR_non_src)
  · obtain ⟨e', he'R, he'in⟩ :=
      (N.regionLeader_spec hR).inter_inLinkSet_nonempty (N.mem_linkRegion hD l) hl_lead
    have hlink : N.linkRegion hD e' = R := (N.eq_linkRegion_of_mem hD he'R).symm
    exact Submodule.subset_span ⟨e', he'in, congrArg cR hlink⟩

/-- Lifting a linear solution from `N.regionGraph D` to `N`. -/
theorem IsRegionDecomp.liftCode_isLinearSolution {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {F : Type*} [Semiring F] {cR : ↥D → Fin k → F}
    (hcR : PaperLib.Digraph.IsLinearSolution (N.regionGraph D)
      (N.srcRegion hD) (N.termRegion hD) F cR) :
    N.IsLinearSolution F (fun l ↦ cR (N.linkRegion hD l)) :=
  ⟨hD.liftCode_isLinearCode hcR.isLinearCode, fun j ↦ hcR.term_eq j⟩

/-- Feasibility of `N.regionGraph D` over `F` implies linear solvability of `N` over `F`. -/
theorem IsRegionDecomp.isSolvableOver_of_isFeasibleOver {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    {F : Type*} [Semiring F]
    (hfeas : PaperLib.Digraph.IsFeasibleOver (N.regionGraph D)
      (N.srcRegion hD) (N.termRegion hD) F) :
    N.IsSolvableOver F :=
  let ⟨cR, hcR⟩ := hfeas
  ⟨fun l ↦ cR (N.linkRegion hD l), hD.liftCode_isLinearSolution hcR⟩

/-- Feasibility of `N.regionGraph D` implies solvability of `N`. -/
theorem IsRegionDecomp.isSolvable_of_isFeasible {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hD : N.IsRegionDecomp D)
    (hfeas : PaperLib.Digraph.IsFeasible (N.regionGraph D) (N.srcRegion hD) (N.termRegion hD)) :
    N.IsSolvable :=
  let ⟨F, hF, hFin, hc⟩ := hfeas
  ⟨F, hF, hFin, hD.isSolvableOver_of_isFeasibleOver hc⟩

end RegionDecomposition

section BasicRegionDecomposition

variable {V : Type u} {E : Type v} {k n : ℕ}

/-- A partition `D` of the links of `N` is a basic region decomposition if:
(1) `D` is a region decomposition;
(2) for every region `R ∈ D` and every non-leader link `e ∈ R`, `N.inLinkSet e ⊆ R`; and
(3) every non-source region in `N.regionGraph D` has at least two distinct parent regions. -/
@[expose] def IsBasicRegionDecomp (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) : Prop :=
  ∃ hD : N.IsRegionDecomp D,
    (∀ R (hR : R ∈ D), ∀ e ∈ R, e ≠ N.regionLeader (hD.isRegion hR) → N.inLinkSet e ⊆ R) ∧
      (∀ R : ↥D, R ∉ Set.range (N.srcRegion hD) →
        ∃ R₁ R₂ : ↥D, R₁ ≠ R₂ ∧ (N.regionGraph D).Adj R₁ R ∧ (N.regionGraph D).Adj R₂ R)

/-- Definitional unfolding of `SumNetwork.IsBasicRegionDecomp`. -/
lemma isBasicRegionDecomp_def (N : SumNetwork V E k n) (D : Set (Set (SumLink E k n))) :
    N.IsBasicRegionDecomp D =
      (∃ hD : N.IsRegionDecomp D,
        (∀ R (hR : R ∈ D), ∀ e ∈ R, e ≠ N.regionLeader (hD.isRegion hR) → N.inLinkSet e ⊆ R) ∧
          (∀ R : ↥D, R ∉ Set.range (N.srcRegion hD) →
            ∃ R₁ R₂ : ↥D, R₁ ≠ R₂ ∧ (N.regionGraph D).Adj R₁ R ∧ (N.regionGraph D).Adj R₂ R)) :=
  rfl

/-- Characterization of `SumNetwork.IsBasicRegionDecomp`. -/
@[grind =] theorem isBasicRegionDecomp_iff {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} :
    N.IsBasicRegionDecomp D ↔
      ∃ hD : N.IsRegionDecomp D,
        (∀ R (hR : R ∈ D), ∀ e ∈ R, e ≠ N.regionLeader (hD.isRegion hR) → N.inLinkSet e ⊆ R) ∧
          (∀ R : ↥D, R ∉ Set.range (N.srcRegion hD) →
            ∃ R₁ R₂ : ↥D, R₁ ≠ R₂ ∧ (N.regionGraph D).Adj R₁ R ∧ (N.regionGraph D).Adj R₂ R) :=
  .rfl

/-- Underlying `IsRegionDecomp` proof of a basic region decomposition. -/
theorem IsBasicRegionDecomp.isRegionDecomp {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D) : N.IsRegionDecomp D :=
  hB.choose

/-- Every non-leader link in a block of a basic region decomposition has all incoming links inside
that same block. -/
theorem IsBasicRegionDecomp.inLinkSet_subset {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D) {R : Set (SumLink E k n)}
    (hR : R ∈ D) {e : SumLink E k n} (he : e ∈ R)
    (hne : e ≠ N.regionLeader (hB.isRegionDecomp.isRegion hR)) : N.inLinkSet e ⊆ R :=
  hB.choose_spec.1 R hR e he hne

/-- Every non-source region in a basic region decomposition has at least two distinct parents in
`N.regionGraph D`. -/
theorem IsBasicRegionDecomp.exists_two_parents {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D) {R : ↥D}
    (hnon : R ∉ Set.range (N.srcRegion hB.isRegionDecomp)) :
    ∃ R₁ R₂ : ↥D, R₁ ≠ R₂ ∧ (N.regionGraph D).Adj R₁ R ∧ (N.regionGraph D).Adj R₂ R :=
  hB.choose_spec.2 R hnon

/-- In a finite basic region decomposition, every non-source region has at least `2` parents as
measured by `Set.ncard`. -/
theorem IsBasicRegionDecomp.two_le_ncard_inNeighborSet [Finite E] {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D) {R : ↥D}
    (hnon : R ∉ Set.range (N.srcRegion hB.isRegionDecomp)) :
    2 ≤ ((N.regionGraph D).inNeighborSet R).ncard := by
  have : Finite ↥D := hB.isRegionDecomp.finite
  obtain ⟨R₁, R₂, hne, h₁, h₂⟩ := hB.exists_two_parents hnon
  exact Nat.succ_le_of_lt ((Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨R₁, R₂, h₁, h₂, hne⟩)

/-- In a finite basic region decomposition with `[Fintype ↥D]`, every non-source region has
`inDegree ≥ 2` and hence no vertex of `N.regionGraph D` has `inDegree = 1`. -/
theorem IsBasicRegionDecomp.inDegree_ne_one {N : SumNetwork V E k n}
    {D : Set (Set (SumLink E k n))} [Fintype ↥D] (hB : N.IsBasicRegionDecomp D) (R : ↥D) :
    (N.regionGraph D).inDegree R ≠ 1 := by
  by_cases hsrc : R ∈ Set.range (N.srcRegion hB.isRegionDecomp)
  · obtain ⟨i, rfl⟩ := hsrc
    have hs := N.isSource_regionGraph_srcRegion hB.isRegionDecomp i
    rw [(_root_.Digraph.isSource_iff_inDegree_eq_zero).mp hs]
    decide
  · obtain ⟨R₁, R₂, hne, h₁, h₂⟩ := hB.exists_two_parents hsrc
    have hlt : 1 < (N.regionGraph D).inDegree R := by
      rw [_root_.Digraph.inDegree_def]
      exact (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨R₁, R₂, h₁, h₂, hne⟩
    omega

/-- **Source-reachability equivalence**: in a finite acyclic sum network, every non-source link has
an incoming link if and only if every link is reachable from some source link `.source i`. -/
theorem hasNonemptyInLinks_iff_forall_reachable_source [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) :
    N.HasNonemptyInLinks ↔
      ∀ e : SumLink E k n, ∃ i : Fin k, ReflTransGen N.linkDigraph.Adj (.source i) e := by
  constructor
  · intro hne e
    have hwf := hacyc.wellFounded_transGen_linkDigraph
    induction e using hwf.induction with
    | h u ih =>
      cases u with
      | source i => exact ⟨i, .refl⟩
      | real r =>
        obtain ⟨u', hu'⟩ := hne (.real r) (by simp)
        have hadj : N.linkDigraph.Adj u' (.real r) := (N.mem_inLinkSet_iff).mp hu'
        obtain ⟨i, hi⟩ := ih u' (.single hadj)
        exact ⟨i, hi.tail hadj⟩
      | terminal j =>
        obtain ⟨u', hu'⟩ := hne (.terminal j) (by simp)
        have hadj : N.linkDigraph.Adj u' (.terminal j) := (N.mem_inLinkSet_iff).mp hu'
        obtain ⟨i, hi⟩ := ih u' (.single hadj)
        exact ⟨i, hi.tail hadj⟩
  · intro hreach e he
    obtain ⟨i, hi⟩ := hreach e
    cases hi with
    | refl => exact (he (by simp)).elim
    | tail _ hadj => exact ⟨_, (N.mem_inLinkSet_iff).mpr hadj⟩

/-- Canonical basic-region leader map `λ : SumLink E k n → SumLink E k n` constructed recursively
along `N.linkDigraph`: source links fix themselves, non-source links whose incoming links share a
unique common basic leader inherit that leader, and all other non-source links become leaders of
their own region. -/
@[expose] noncomputable def basicLeader [Finite E] (N : SumNetwork V E k n) (hacyc : N.IsAcyclic)
    (e : SumLink E k n) : SumLink E k n :=
  (hacyc.wellFounded_transGen_linkDigraph).fix (fun u rec ↦
    if u.IsSource then u
    else
      let S : Set (SumLink E k n) :=
        {ℓ | ∀ u', ∀ hu' : u' ∈ N.inLinkSet u,
          rec u' (.single ((N.mem_inLinkSet_iff).mp hu')) = ℓ}
      @dite _ S.Nonempty (Classical.propDecidable _)
        (fun hS ↦ Classical.choose hS) (fun _ ↦ u)) e

lemma basicLeader_def [Finite E] (N : SumNetwork V E k n) (hacyc : N.IsAcyclic)
    (e : SumLink E k n) :
    N.basicLeader hacyc e =
      (hacyc.wellFounded_transGen_linkDigraph).fix (fun u rec ↦
        if u.IsSource then u
        else
          let S : Set (SumLink E k n) :=
            {ℓ | ∀ u', ∀ hu' : u' ∈ N.inLinkSet u,
              rec u' (.single ((N.mem_inLinkSet_iff).mp hu')) = ℓ}
          @dite _ S.Nonempty (Classical.propDecidable _)
            (fun hS ↦ Classical.choose hS) (fun _ ↦ u)) e := rfl

private theorem basicLeader_eq [Finite E] {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    (e : SumLink E k n) :
    N.basicLeader hacyc e =
      if e.IsSource then e
      else
        let S : Set (SumLink E k n) :=
          {ℓ | ∀ u' ∈ N.inLinkSet e, N.basicLeader hacyc u' = ℓ}
        @dite _ S.Nonempty (Classical.propDecidable _)
          (fun hS ↦ Classical.choose hS) (fun _ ↦ e) := by
  rw [basicLeader_def, WellFounded.fix_eq]
  rfl

@[simp] theorem basicLeader_source [Finite E] (N : SumNetwork V E k n) (hacyc : N.IsAcyclic)
    (i : Fin k) : N.basicLeader hacyc (.source i) = .source i := by
  rw [basicLeader_eq]
  simp

theorem basicLeader_eq_of_forall_inLinkSet [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) {e ℓ : SumLink E k n}
    (he : ¬ e.IsSource) (h : ∀ u' ∈ N.inLinkSet e, N.basicLeader hacyc u' = ℓ) :
    N.basicLeader hacyc e = ℓ := by
  rw [basicLeader_eq]
  simp only [he, ↓reduceIte]
  split_ifs with hS
  · obtain ⟨u₀, hu₀⟩ := hne e he
    exact (Classical.choose_spec hS u₀ hu₀).symm.trans (h u₀ hu₀)
  · exact (hS ⟨ℓ, h⟩).elim

theorem basicLeader_eq_self_of_two_inLinkSet [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {e e₁ e₂ : SumLink E k n} (he : ¬ e.IsSource)
    (h₁ : e₁ ∈ N.inLinkSet e) (h₂ : e₂ ∈ N.inLinkSet e)
    (hne : N.basicLeader hacyc e₁ ≠ N.basicLeader hacyc e₂) :
    N.basicLeader hacyc e = e := by
  rw [basicLeader_eq]
  simp only [he, ↓reduceIte]
  split_ifs with hS
  · obtain ⟨ℓ, hℓ⟩ := hS
    exact (hne ((hℓ e₁ h₁).trans (hℓ e₂ h₂).symm)).elim
  · rfl

private theorem reflTransGen_basicLeader_self [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) (x : SumLink E k n) :
    ReflTransGen N.linkDigraph.Adj (N.basicLeader hacyc x) x := by
  have hwf := hacyc.wellFounded_transGen_linkDigraph
  induction x using hwf.induction with
  | h w ih =>
    by_cases hw : w.IsSource
    · obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hw
      rw [basicLeader_source]
    · by_cases hc : ∃ ℓ', ∀ u' ∈ N.inLinkSet w, N.basicLeader hacyc u' = ℓ'
      · obtain ⟨ℓ', hℓ'⟩ := hc
        rw [basicLeader_eq_of_forall_inLinkSet hacyc hne hw hℓ']
        obtain ⟨u₁, hu₁⟩ := hne w hw
        rw [← hℓ' u₁ hu₁]
        exact (ih u₁ (.single ((N.mem_inLinkSet_iff).mp hu₁))).tail
          ((N.mem_inLinkSet_iff).mp hu₁)
      · rw [basicLeader_eq]
        simp only [hw, ↓reduceIte]
        split_ifs with hS
        · exact (hc hS).elim
        · exact .refl

theorem basicLeader_spec [Finite E] {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    (hne : N.HasNonemptyInLinks) {e : SumLink E k n} (he : ¬ e.IsSource) :
    (N.basicLeader hacyc e ≠ e ∧
        ∀ u' ∈ N.inLinkSet e, N.basicLeader hacyc u' = N.basicLeader hacyc e) ∨
      (N.basicLeader hacyc e = e ∧
        ∃ e₁ ∈ N.inLinkSet e, ∃ e₂ ∈ N.inLinkSet e,
          N.basicLeader hacyc e₁ ≠ N.basicLeader hacyc e₂) := by
  classical
  by_cases hconst : ∃ ℓ, ∀ u' ∈ N.inLinkSet e, N.basicLeader hacyc u' = ℓ
  · obtain ⟨ℓ, hℓ⟩ := hconst
    have hval := basicLeader_eq_of_forall_inLinkSet hacyc hne he hℓ
    left
    refine ⟨?_, fun u' hu' ↦ (hℓ u' hu').trans hval.symm⟩
    intro heq
    rw [heq] at hval
    obtain ⟨u₀, hu₀⟩ := hne e he
    have hcyc := reflTransGen_basicLeader_self hacyc hne u₀
    have hadj : N.linkDigraph.Adj u₀ e := (N.mem_inLinkSet_iff).mp hu₀
    have he_eq : N.basicLeader hacyc u₀ = e := (hℓ u₀ hu₀).trans hval.symm
    rw [he_eq] at hcyc
    exact hacyc.linkDigraph e (TransGen.tail' hcyc hadj)
  · push Not at hconst
    obtain ⟨u₀, hu₀⟩ := hne e he
    obtain ⟨u₁, hu₁, hne1⟩ := hconst (N.basicLeader hacyc u₀)
    right
    exact ⟨basicLeader_eq_self_of_two_inLinkSet hacyc he hu₀ hu₁ (Ne.symm hne1),
      u₀, hu₀, u₁, hu₁, Ne.symm hne1⟩

/-- Every basic-leader image fixes itself (`λ (λ e) = λ e`). -/
@[simp] theorem basicLeader_idem [Finite E] {N : SumNetwork V E k n} (hacyc : N.IsAcyclic)
    (hne : N.HasNonemptyInLinks) (e : SumLink E k n) :
    N.basicLeader hacyc (N.basicLeader hacyc e) = N.basicLeader hacyc e := by
  have hwf := hacyc.wellFounded_transGen_linkDigraph
  induction e using hwf.induction with
  | h u ih =>
    by_cases hu : u.IsSource
    · obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hu; simp
    · rcases basicLeader_spec hacyc hne hu with ⟨_, hconst⟩ | ⟨heq, _⟩
      · obtain ⟨u₀, hu₀⟩ := hne u hu
        have heq₀ := hconst u₀ hu₀
        rw [← heq₀]
        exact ih u₀ (.single ((N.mem_inLinkSet_iff).mp hu₀))
      · exact heq.symm ▸ heq

/-- The canonical basic region decomposition `D**` of `N` under `[Finite E]`, `N.IsAcyclic`, and
`N.HasNonemptyInLinks`. -/
@[expose] noncomputable def basicRegionDecomp [Finite E] (N : SumNetwork V E k n)
    (hacyc : N.IsAcyclic) : Set (Set (SumLink E k n)) :=
  {R | ∃ ℓ ∈ Set.range (N.basicLeader hacyc), R = {e | N.basicLeader hacyc e = ℓ}}

lemma basicRegionDecomp_def [Finite E] (N : SumNetwork V E k n) (hacyc : N.IsAcyclic) :
    N.basicRegionDecomp hacyc =
      {R | ∃ ℓ ∈ Set.range (N.basicLeader hacyc), R = {e | N.basicLeader hacyc e = ℓ}} := rfl

private theorem isLeader_basicRegion_fiber [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) (u : SumLink E k n) :
    N.IsLeader {e | N.basicLeader hacyc e = N.basicLeader hacyc u} (N.basicLeader hacyc u) := by
  refine ⟨N.basicLeader_idem hacyc hne u, fun e he hne_lead ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq] at he
  have hes : ¬ e.IsSource := by
    intro hsrc
    obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hsrc
    rw [basicLeader_source] at he
    exact hne_lead he
  rcases basicLeader_spec hacyc hne hes with ⟨_, hconst⟩ | ⟨heq, _⟩
  · obtain ⟨u₀, hu₀⟩ := hne e hes
    exact ⟨u₀, (hconst u₀ hu₀).trans he, hu₀⟩
  · exact (hne_lead (heq.symm.trans he)).elim

private theorem basicRegionDecomp_isRegionDecomp [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) :
    N.IsRegionDecomp (N.basicRegionDecomp hacyc) := by
  rw [isRegionDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro R ⟨ℓ, ⟨u, rfl⟩, rfl⟩
    exact ⟨N.basicLeader hacyc u, isLeader_basicRegion_fiber hacyc hne u⟩
  · rintro R₁ ⟨ℓ₁, _, rfl⟩ R₂ ⟨ℓ₂, _, rfl⟩ hneR
    rw [Set.disjoint_left]
    intro e he₁ he₂
    exact hneR (by rw [he₁.symm.trans he₂])
  · rw [Set.eq_univ_iff_forall]
    intro e
    exact Set.mem_sUnion.mpr ⟨{x | N.basicLeader hacyc x = N.basicLeader hacyc e},
      ⟨N.basicLeader hacyc e, ⟨e, rfl⟩, rfl⟩, rfl⟩

private theorem regionLeader_basicRegionDecomp_fiber [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks)
    (hD : N.IsRegionDecomp (N.basicRegionDecomp hacyc))
    {u : SumLink E k n} {R : Set (SumLink E k n)}
    (hReq : R = {e | N.basicLeader hacyc e = N.basicLeader hacyc u})
    (hR : R ∈ N.basicRegionDecomp hacyc) :
    N.regionLeader (hD.isRegion hR) = N.basicLeader hacyc u := by
  rw [eq_comm, ← (hD.isRegion hR).isLeader_iff_eq_regionLeader hacyc (Set.toFinite _), hReq]
  exact isLeader_basicRegion_fiber hacyc hne u

/-- `N.basicRegionDecomp hacyc` is a basic region decomposition whenever `N.HasNonemptyInLinks`. -/
theorem isBasicRegionDecomp_basicRegionDecomp [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) :
    N.IsBasicRegionDecomp (N.basicRegionDecomp hacyc) := by
  have hD := basicRegionDecomp_isRegionDecomp hacyc hne
  refine ⟨hD, fun R hR e he hne_lead ↦ ?_, fun R hnon ↦ ?_⟩
  · have hR_mem : R ∈ N.basicRegionDecomp hacyc := hR
    obtain ⟨ℓ, ⟨u, rfl⟩, hReq⟩ := hR
    have hlead := regionLeader_basicRegionDecomp_fiber hacyc hne hD hReq hR_mem
    have hne_u : e ≠ N.basicLeader hacyc u := hlead ▸ hne_lead
    have he' : N.basicLeader hacyc e = N.basicLeader hacyc u := by
      rw [hReq] at he; exact he
    have hes : ¬ e.IsSource := by
      intro hsrc
      obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hsrc
      rw [basicLeader_source] at he'
      exact hne_u he'
    rcases basicLeader_spec hacyc hne hes with ⟨_, hconst⟩ | ⟨heq, _⟩
    · intro u' hu'; rw [hReq]; exact (hconst u' hu').trans he'
    · exact (hne_u (heq.symm.trans he')).elim
  · obtain ⟨ℓ, ⟨u, rfl⟩, hReq⟩ := R.2
    have hlead := regionLeader_basicRegionDecomp_fiber hacyc hne hD hReq R.2
    have hnsrc : ¬ (N.basicLeader hacyc u).IsSource := by
      intro hsrc
      obtain ⟨i, hi⟩ := SumLink.isSource_iff.mp hsrc
      apply hnon
      refine (N.mem_range_srcRegion_iff hD).mpr ⟨i, ?_⟩
      rw [hReq]
      have hidem := N.basicLeader_idem hacyc hne u
      dsimp only [Set.mem_ofPred_eq]
      rw [hi] at hidem ⊢
      exact hidem
    rcases basicLeader_spec hacyc hne hnsrc with ⟨hneq, _⟩ | ⟨_, e₁, he₁, e₂, he₂, hdiff⟩
    · exact (hneq (N.basicLeader_idem hacyc hne u)).elim
    · refine ⟨N.linkRegion hD e₁, N.linkRegion hD e₂, ?_,
        N.regionGraph_adj_of_mem_inLinkSet hD (hlead ▸ he₁),
        N.regionGraph_adj_of_mem_inLinkSet hD (hlead ▸ he₂)⟩
      intro heqR
      have hm1 : e₁ ∈ (N.linkRegion hD e₁).1 := N.mem_linkRegion hD e₁
      have hm2 : e₂ ∈ (N.linkRegion hD e₁).1 := heqR ▸ N.mem_linkRegion hD e₂
      obtain ⟨ℓ₀, _, hR0⟩ := (N.linkRegion hD e₁).2
      rw [hR0] at hm1 hm2
      exact hdiff (hm1.trans hm2.symm)

/-- **Uniqueness of the basic region decomposition**: every basic region decomposition of a finite
acyclic sum network with `N.HasNonemptyInLinks` coincides with `N.basicRegionDecomp hacyc`. -/
theorem eq_basicRegionDecomp_of_isBasicRegionDecomp [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) {D : Set (Set (SumLink E k n))}
    (hB : N.IsBasicRegionDecomp D) : D = N.basicRegionDecomp hacyc := by
  let hD := hB.isRegionDecomp
  let μ : SumLink E k n → SumLink E k n := fun e ↦
    N.regionLeader (hD.isRegion (N.linkRegion hD e).2)
  have hμ_eq : ∀ e, μ e = N.basicLeader hacyc e := by
    intro e
    have hwf := hacyc.wellFounded_transGen_linkDigraph
    induction e using hwf.induction with
    | h u ih =>
      by_cases hus : u.IsSource
      · obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hus
        have hs : (.source i) ∈ (N.linkRegion hD (.source i)).1 := N.mem_linkRegion hD (.source i)
        rw [basicLeader_source]
        exact (hD.isRegion (N.linkRegion hD (.source i)).2).regionLeader_eq_source hs
      · have ih_in : ∀ u' ∈ N.inLinkSet u, μ u' = N.basicLeader hacyc u' :=
          fun u' hu' ↦ ih u' (.single ((N.mem_inLinkSet_iff).mp hu'))
        rcases basicLeader_spec hacyc hne hus with ⟨_, hconst⟩ | ⟨heq, e₁, he₁, e₂, he₂, hdiff⟩
        · have hnot_lead : u ≠ μ u := by
            intro hlead
            have hnon : N.linkRegion hD u ∉ Set.range (N.srcRegion hD) := by
              rintro ⟨i, hi⟩
              have hs : μ u = .source i := by
                simpa [μ, hi] using N.regionLeader_srcRegion hD i
              exact hus (by rw [hlead, hs]; simp)
            obtain ⟨R₁, R₂, hneR, hadj₁, hadj₂⟩ := hB.exists_two_parents hnon
            obtain ⟨e₁', he₁'R₁, he₁'in⟩ :=
              (N.regionGraph_adj_iff D (hD.isRegion (N.linkRegion hD u).2)).mp hadj₁
            obtain ⟨e₂', he₂'R₂, he₂'in⟩ :=
              (N.regionGraph_adj_iff D (hD.isRegion (N.linkRegion hD u).2)).mp hadj₂
            have hlead' : u = N.regionLeader (hD.isRegion (N.linkRegion hD u).2) := hlead
            rw [← hlead'] at he₁'in he₂'in
            have h12 : μ e₁' = μ e₂' := by
              rw [ih_in e₁' he₁'in, ih_in e₂' he₂'in, hconst e₁' he₁'in, hconst e₂' he₂'in]
            have hR1 : R₁ = N.linkRegion hD e₁' := N.eq_linkRegion_of_mem hD he₁'R₁
            have hR2 : R₂ = N.linkRegion hD e₂' := N.eq_linkRegion_of_mem hD he₂'R₂
            have hm1 : μ e₁' ∈ R₁.1 := by simpa [μ, hR1] using N.regionLeader_mem (hD.isRegion R₁.2)
            have hm2 : μ e₁' ∈ R₂.1 := by
              rw [h12]; simpa [μ, hR2] using N.regionLeader_mem (hD.isRegion R₂.2)
            exact hneR (Subtype.ext (hD.eq_of_mem R₁.2 R₂.2 hm1 hm2))
          have hsub : N.inLinkSet u ⊆ (N.linkRegion hD u).1 :=
            hB.inLinkSet_subset (N.linkRegion hD u).2 (N.mem_linkRegion hD u) hnot_lead
          obtain ⟨u₀, hu₀⟩ := hne u hus
          have heqR : N.linkRegion hD u = N.linkRegion hD u₀ :=
            N.eq_linkRegion_of_mem hD (hsub hu₀)
          have hμu : μ u = μ u₀ := by simp only [μ, heqR]
          exact hμu.trans ((ih_in u₀ hu₀).trans (hconst u₀ hu₀))
        · have hlead : u = μ u := by
            by_contra hnot_lead
            have hsub : N.inLinkSet u ⊆ (N.linkRegion hD u).1 :=
              hB.inLinkSet_subset (N.linkRegion hD u).2 (N.mem_linkRegion hD u) hnot_lead
            have hR1 : N.linkRegion hD u = N.linkRegion hD e₁ :=
              N.eq_linkRegion_of_mem hD (hsub he₁)
            have hR2 : N.linkRegion hD u = N.linkRegion hD e₂ :=
              N.eq_linkRegion_of_mem hD (hsub he₂)
            have hμeq : μ e₁ = μ e₂ := by simp only [μ, ← hR1, ← hR2]
            exact hdiff ((ih_in e₁ he₁).symm.trans (hμeq.trans (ih_in e₂ he₂)))
          exact hlead.symm.trans heq.symm
  have hfiber : ∀ (R : Set (SumLink E k n)) (hR : R ∈ D),
      R = {e | N.basicLeader hacyc e = N.regionLeader (hD.isRegion hR)} := by
    intro R hR
    ext e
    constructor
    · intro heR
      have hlink : R = (N.linkRegion hD e).1 :=
        congrArg Subtype.val (N.eq_linkRegion_of_mem hD (R := ⟨R, hR⟩) heR)
      have hRe : N.linkRegion hD e = ⟨R, hR⟩ := Subtype.ext hlink.symm
      dsimp only [Set.mem_ofPred_eq]
      rw [← hμ_eq e]
      dsimp only [μ]
      rw [hRe]
    · intro he
      have hm : N.basicLeader hacyc e ∈ R := by
        rw [he]; exact N.regionLeader_mem (hD.isRegion hR)
      have hlink : R = (N.linkRegion hD (N.basicLeader hacyc e)).1 :=
        congrArg Subtype.val (N.eq_linkRegion_of_mem hD (R := ⟨R, hR⟩) hm)
      have hm2 : N.basicLeader hacyc e ∈ (N.linkRegion hD e).1 := by
        rw [← hμ_eq e]; exact N.regionLeader_mem (hD.isRegion (N.linkRegion hD e).2)
      have hlink2 : (N.linkRegion hD e).1 = (N.linkRegion hD (N.basicLeader hacyc e)).1 :=
        congrArg Subtype.val (N.eq_linkRegion_of_mem hD hm2)
      rw [hlink, ← hlink2]
      exact N.mem_linkRegion hD e
  ext R
  constructor
  · intro hR
    refine ⟨N.regionLeader (hD.isRegion hR), ?_, hfiber R hR⟩
    exact ⟨N.regionLeader (hD.isRegion hR),
      (hμ_eq _).symm.trans (by simp [μ, N.linkRegion_regionLeader hD ⟨R, hR⟩])⟩
  · rintro ⟨ℓ, ⟨u, rfl⟩, rfl⟩
    let Ru := N.linkRegion hD u
    have hRu : Ru.1 = {e | N.basicLeader hacyc e = N.basicLeader hacyc u} := by
      simpa [μ, hμ_eq u] using hfiber Ru.1 Ru.2
    rw [← hRu]
    exact Ru.2

/-- **Existence and uniqueness of the basic region decomposition**: a finite acyclic sum network
with `N.HasNonemptyInLinks` has a unique basic region decomposition. -/
theorem existsUnique_isBasicRegionDecomp [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) (hne : N.HasNonemptyInLinks) :
    ∃! D : Set (Set (SumLink E k n)), N.IsBasicRegionDecomp D :=
  ⟨N.basicRegionDecomp hacyc, isBasicRegionDecomp_basicRegionDecomp hacyc hne,
    fun _ hB ↦ eq_basicRegionDecomp_of_isBasicRegionDecomp hacyc hne hB⟩

/-- **Solvability equivalence on a basic region graph**: if `D` is a basic region decomposition of
a finite acyclic sum network `N`, then for every field `F`, `N` is linearly solvable over `F` if
and only if `N.regionGraph D` is feasible over `F`. -/
theorem IsBasicRegionDecomp.isSolvableOver_iff_isFeasibleOver [Finite E]
    {N : SumNetwork V E k n} (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))}
    (hB : N.IsBasicRegionDecomp D) (F : Type*) [Field F] :
    N.IsSolvableOver F ↔ PaperLib.Digraph.IsFeasibleOver (N.regionGraph D)
      (N.srcRegion hB.isRegionDecomp) (N.termRegion hB.isRegionDecomp) F := by
  let hD := hB.isRegionDecomp
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hfeas ↦ hD.isSolvableOver_of_isFeasibleOver hfeas⟩
  have hspan_block : ∀ (R : ↥D) (e : SumLink E k n), e ∈ R.1 →
      c e ∈ Submodule.span F {c (N.regionLeader (hD.isRegion R.2))} := by
    have hwf := hacyc.wellFounded_transGen_linkDigraph
    intro R e
    induction e using hwf.induction with
    | h u ih =>
      intro huR
      by_cases hu_lead : u = N.regionLeader (hD.isRegion R.2)
      · subst hu_lead; exact Submodule.subset_span rfl
      · have hus : ¬ u.IsSource := by
          intro hsrc
          obtain ⟨i, rfl⟩ := SumLink.isSource_iff.mp hsrc
          exact hu_lead ((hD.isRegion R.2).regionLeader_eq_source huR).symm
        have hsub : N.inLinkSet u ⊆ R.1 := hB.inLinkSet_subset R.2 huR hu_lead
        refine Submodule.span_le.mpr ?_ (hc.isLinearCode.mem_span hus)
        rintro _ ⟨u', hu', rfl⟩
        exact ih u' (.single ((N.mem_inLinkSet_iff).mp hu')) (hsub hu')
  classical
  let cR : ↥D → Fin k → F := fun R ↦
    if R ∈ Set.range (N.termRegion hD) then allOnesVec F k
    else c (N.regionLeader (hD.isRegion R.2))
  have hspan_cR : ∀ R : ↥D,
      Submodule.span F {c (N.regionLeader (hD.isRegion R.2))} = Submodule.span F {cR R} := by
    intro R
    by_cases hR : R ∈ Set.range (N.termRegion hD)
    · have hcR_eq : cR R = allOnesVec F k := by dsimp only [cR]; split_ifs; rfl
      rw [hcR_eq]
      obtain ⟨j, rfl⟩ := hR
      have hones : allOnesVec F k ∈
          Submodule.span F {c (N.regionLeader (hD.isRegion (N.termRegion hD j).2))} := by
        rw [← hc.terminal_eq j]
        exact hspan_block (N.termRegion hD j) (.terminal j) (N.terminal_mem_termRegion hD j)
      have hc_mem : c (N.regionLeader (hD.isRegion (N.termRegion hD j).2)) ∈
          Submodule.span F {allOnesVec F k} := by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hones
        rcases eq_or_ne k 0 with rfl | hk
        · exact Submodule.mem_span_singleton.mpr ⟨0, by ext i; exact Fin.elim0 i⟩
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
          have ha_ne : a ≠ 0 := by
            intro ha0
            have h0 := congrFun ha ⟨0, hkpos⟩
            simp [ha0] at h0
          refine Submodule.mem_span_singleton.mpr ⟨a⁻¹, ?_⟩
          rw [← ha, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      exact le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hones))
    · have hcR_eq : cR R = c (N.regionLeader (hD.isRegion R.2)) := by
        dsimp only [cR]; split_ifs; rfl
      rw [hcR_eq]
  refine ⟨cR, ⟨fun i ↦ ?_, fun R hnon ↦ ?_⟩, fun j ↦ by simp [cR]⟩
  · by_cases hT : N.srcRegion hD i ∈ Set.range (N.termRegion hD)
    · obtain ⟨j, hj⟩ := hT
      have hterm : (.terminal j) ∈ (N.srcRegion hD i).1 := by
        rw [← hj]; exact N.terminal_mem_termRegion hD j
      have hones : allOnesVec F k ∈ Submodule.span F {basisVec F i} := by
        rw [← hc.terminal_eq j, ← hc.isLinearCode.source_eq i,
          ← N.regionLeader_srcRegion hD i]
        exact hspan_block (N.srcRegion hD i) (.terminal j) hterm
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · exact Fin.elim0 (Nat.lt_one_iff.mp hk0 ▸ i)
      · have hcR_eq : cR (N.srcRegion hD i) = allOnesVec F 1 := by
          dsimp only [cR]; split_ifs with h
          · rfl
          · exact (h ⟨j, hj⟩).elim
        rw [hcR_eq]
        fin_cases i
        ext x; fin_cases x; simp
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin k, i' ≠ i := by
          by_cases h0 : i.1 = 0
          · refine ⟨⟨1, hk2⟩, fun h ↦ ?_⟩
            have hv : (1 : ℕ) = i.1 := congrArg Fin.val h
            exact Nat.one_ne_zero (hv.trans h0)
          · exact ⟨⟨0, Nat.zero_lt_of_lt hk2⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
        have himg : ({basisVec F i} : Set (Fin k → F)) =
            basisVec F '' ({i} : Set (Fin k)) := by simp
        rw [himg] at hones
        exact (allOnesVec_notMem_span_image F hi' hones).elim
    · have hcR_eq : cR (N.srcRegion hD i) =
          c (N.regionLeader (hD.isRegion (N.srcRegion hD i).2)) := by
        dsimp only [cR]; split_ifs; rfl
      rw [hcR_eq, N.regionLeader_srcRegion hD i, hc.isLinearCode.source_eq i]
  · have hlead_non_src : ¬ (N.regionLeader (hD.isRegion R.2)).IsSource := by
      intro hsrc
      obtain ⟨i, hi⟩ := SumLink.isSource_iff.mp hsrc
      apply hnon
      refine (N.mem_range_srcRegion_iff hD).mpr ⟨i, ?_⟩
      rw [← hi]
      exact N.regionLeader_mem (hD.isRegion R.2)
    have hmem_cR : cR R ∈ Submodule.span F {c (N.regionLeader (hD.isRegion R.2))} := by
      rw [hspan_cR R]
      exact Submodule.subset_span rfl
    have hlead_mem : c (N.regionLeader (hD.isRegion R.2)) ∈
        Submodule.span F (cR '' (N.regionGraph D).inNeighborSet R) := by
      refine Submodule.span_le.mpr ?_ (hc.isLinearCode.mem_span hlead_non_src)
      rintro _ ⟨e', he', rfl⟩
      have he'_span : c e' ∈ Submodule.span F (cR '' {N.linkRegion hD e'}) := by
        rw [Set.image_singleton, ← hspan_cR (N.linkRegion hD e')]
        exact hspan_block (N.linkRegion hD e') e' (N.mem_linkRegion hD e')
      have hadj : N.linkRegion hD e' ∈ (N.regionGraph D).inNeighborSet R :=
        N.regionGraph_adj_of_mem_inLinkSet hD he'
      exact Submodule.span_mono (Set.image_mono (Set.singleton_subset_iff.mpr hadj)) he'_span
    exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlead_mem)) hmem_cR

/-- **Solvability equivalence over finite fields**: if `D` is a basic region decomposition of a
finite acyclic sum network `N`, then `N` is solvable if and only if `N.regionGraph D` is feasible.
-/
theorem IsBasicRegionDecomp.isSolvable_iff_isFeasible [Finite E] {N : SumNetwork V E k n}
    (hacyc : N.IsAcyclic) {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D) :
    N.IsSolvable ↔
      PaperLib.Digraph.IsFeasible (N.regionGraph D) (N.srcRegion hB.isRegionDecomp)
        (N.termRegion hB.isRegionDecomp) := by
  constructor
  · rintro ⟨F, hF, hFin, h⟩
    exact ⟨F, hF, hFin, (hB.isSolvableOver_iff_isFeasibleOver hacyc F).mp h⟩
  · rintro ⟨F, hF, hFin, h⟩
    exact ⟨F, hF, hFin, (hB.isSolvableOver_iff_isFeasibleOver hacyc F).mpr h⟩

end BasicRegionDecomposition

section Counterexamples

/-- Explicit `2s/2t` acyclic sum network witnessing failure of solvability equivalence when a
region decomposition violates condition `(1)` (`inLinkSet e ⊆ R`) of `IsBasicRegionDecomp`.
Vertices: `0 = b₁`, `1 = b₂`, `2 = w`, `3 = b_w`, `4 = u₁`, `5 = u₂`. -/
def nonBasicSolExample : SumNetwork (Fin 6) (Fin 7) 2 2 where
  tail
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3
  head
    | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 5
  src i := if i = 0 then 0 else 1
  term j := if j = 0 then 4 else 5

/-- `nonBasicSolExample` is acyclic. -/
theorem nonBasicSolExample_isAcyclic : nonBasicSolExample.IsAcyclic := by
  rw [SumNetwork.isAcyclic_iff, _root_.Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v huv ↦ ?_⟩
  obtain ⟨e, rfl, rfl⟩ := huv
  fin_cases e <;> decide

/-- `nonBasicSolExample` is linearly solvable over every commutative semiring (witnessed over
`ZMod 2`). -/
theorem nonBasicSolExample_solvable : nonBasicSolExample.IsSolvable := by
  let c : SumLink (Fin 7) 2 2 → Fin 2 → ZMod 2
    | .source i => basisVec (ZMod 2) i
    | .real e => match e with
      | 0 => basisVec (ZMod 2) 0
      | 1 => basisVec (ZMod 2) 1
      | 2 => basisVec (ZMod 2) 0
      | 3 => basisVec (ZMod 2) 1
      | _ => allOnesVec (ZMod 2) 2
    | .terminal _ => allOnesVec (ZMod 2) 2
  refine ⟨ZMod 2, inferInstance, inferInstance, c, ⟨fun _ ↦ rfl, fun l hl ↦ ?_⟩, fun _ ↦ rfl⟩
  cases l with
  | source i => exact (hl trivial).elim
  | real e =>
    fin_cases e
    · exact Submodule.subset_span ⟨.source 0, by simp [nonBasicSolExample], rfl⟩
    · exact Submodule.subset_span ⟨.source 1, by simp [nonBasicSolExample], rfl⟩
    · exact Submodule.subset_span ⟨.source 0, by simp [nonBasicSolExample], rfl⟩
    · exact Submodule.subset_span ⟨.source 1, by simp [nonBasicSolExample], rfl⟩
    · have hsum : c (.real 4) = c (.real 0) + c (.real 1) := by ext i; fin_cases i <;> decide
      change c (.real 4) ∈ Submodule.span (ZMod 2) (c '' nonBasicSolExample.inLinkSet (.real 4))
      rw [hsum]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨.real 0, by simp [nonBasicSolExample], rfl⟩)
        (Submodule.subset_span ⟨.real 1, by simp [nonBasicSolExample], rfl⟩)
    · exact Submodule.subset_span ⟨.real 4, by simp [nonBasicSolExample], rfl⟩
    · exact Submodule.subset_span ⟨.real 4, by simp [nonBasicSolExample], rfl⟩
  | terminal j =>
    fin_cases j
    · exact Submodule.subset_span ⟨.real 5, by simp [nonBasicSolExample], rfl⟩
    · exact Submodule.subset_span ⟨.real 6, by simp [nonBasicSolExample], rfl⟩

/-- Non-basic region decomposition `D'` of `nonBasicSolExample` grouping `.terminal 0` into `S₁`. -/
def nonBasicDecompExample : Set (Set (SumLink (Fin 7) 2 2)) :=
  {{.source 0, .real 0, .real 2, .terminal 0},
   {.source 1, .real 1, .real 3},
   {.real 4, .real 5, .real 6},
   {.terminal 1}}

/-- `nonBasicDecompExample` is a valid region decomposition of `nonBasicSolExample`. -/
theorem nonBasicDecompExample_isRegionDecomp :
    nonBasicSolExample.IsRegionDecomp nonBasicDecompExample := by
  let R₀ : Set (SumLink (Fin 7) 2 2) := {.source 0, .real 0, .real 2, .terminal 0}
  let R₁ : Set (SumLink (Fin 7) 2 2) := {.source 1, .real 1, .real 3}
  let R₂ : Set (SumLink (Fin 7) 2 2) := {.real 4, .real 5, .real 6}
  let R₃ : Set (SumLink (Fin 7) 2 2) := {.terminal 1}
  rw [isRegionDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rcases hR with rfl | rfl | rfl | rfl
    · refine ⟨.source 0, by simp, fun e he hne ↦ ?_⟩
      rcases he with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨.source 0, by simp, by simp [nonBasicSolExample]⟩
      · exact ⟨.source 0, by simp, by simp [nonBasicSolExample]⟩
      · exact ⟨.real 2, by simp, by simp [nonBasicSolExample]⟩
    · refine ⟨.source 1, by simp, fun e he hne ↦ ?_⟩
      rcases he with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨.source 1, by simp, by simp [nonBasicSolExample]⟩
      · exact ⟨.source 1, by simp, by simp [nonBasicSolExample]⟩
    · refine ⟨.real 4, by simp, fun e he hne ↦ ?_⟩
      rcases he with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨.real 4, by simp, by simp [nonBasicSolExample]⟩
      · exact ⟨.real 4, by simp, by simp [nonBasicSolExample]⟩
    · exact nonBasicSolExample.isRegion_singleton (.terminal 1)
  · intro A hA B hB hne
    rw [Set.disjoint_left]
    intro x hxA hxB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | (rcases hxA with rfl | rfl | rfl | rfl <;> simp at hxB)
  · rw [Set.eq_univ_iff_forall]
    intro l
    cases l with
    | source i =>
      fin_cases i
      · exact Set.mem_sUnion.mpr ⟨R₀, by simp [nonBasicDecompExample, R₀], by simp [R₀]⟩
      · exact Set.mem_sUnion.mpr ⟨R₁, by simp [nonBasicDecompExample, R₁], by simp [R₁]⟩
    | real e =>
      fin_cases e
      · exact Set.mem_sUnion.mpr ⟨R₀, by simp [nonBasicDecompExample, R₀], by simp [R₀]⟩
      · exact Set.mem_sUnion.mpr ⟨R₁, by simp [nonBasicDecompExample, R₁], by simp [R₁]⟩
      · exact Set.mem_sUnion.mpr ⟨R₀, by simp [nonBasicDecompExample, R₀], by simp [R₀]⟩
      · exact Set.mem_sUnion.mpr ⟨R₁, by simp [nonBasicDecompExample, R₁], by simp [R₁]⟩
      · exact Set.mem_sUnion.mpr ⟨R₂, by simp [nonBasicDecompExample, R₂], by simp [R₂]⟩
      · exact Set.mem_sUnion.mpr ⟨R₂, by simp [nonBasicDecompExample, R₂], by simp [R₂]⟩
      · exact Set.mem_sUnion.mpr ⟨R₂, by simp [nonBasicDecompExample, R₂], by simp [R₂]⟩
    | terminal j =>
      fin_cases j
      · exact Set.mem_sUnion.mpr ⟨R₀, by simp [nonBasicDecompExample, R₀], by simp [R₀]⟩
      · exact Set.mem_sUnion.mpr ⟨R₃, by simp [nonBasicDecompExample, R₃], by simp [R₃]⟩

/-- `nonBasicSolExample.regionGraph nonBasicDecompExample` is infeasible over every nontrivial
semiring because `srcRegion 0 = termRegion 0`. -/
theorem nonBasicDecompExample_not_feasible :
    ¬ PaperLib.Digraph.IsFeasible (nonBasicSolExample.regionGraph nonBasicDecompExample)
      (nonBasicSolExample.srcRegion nonBasicDecompExample_isRegionDecomp)
      (nonBasicSolExample.termRegion nonBasicDecompExample_isRegionDecomp) := by
  rintro ⟨F, hF, hFin, cR, hcR⟩
  let R₀ : ↥nonBasicDecompExample :=
    ⟨{.source 0, .real 0, .real 2, .terminal 0}, by simp [nonBasicDecompExample]⟩
  have heq : nonBasicSolExample.srcRegion nonBasicDecompExample_isRegionDecomp 0 =
      nonBasicSolExample.termRegion nonBasicDecompExample_isRegionDecomp 0 :=
    (nonBasicSolExample.eq_linkRegion_of_mem nonBasicDecompExample_isRegionDecomp
      (R := R₀) (by simp [R₀])).symm.trans
      (nonBasicSolExample.eq_linkRegion_of_mem nonBasicDecompExample_isRegionDecomp
        (R := R₀) (by simp [R₀]))
  have h0 := hcR.isLinearCode.src_eq 0
  rw [heq, hcR.term_eq 0] at h0
  have h1 := congrFun h0 1
  simp at h1

/-- `1s/1t` chain network `s₁ → e₁ → t₁`, showing why condition `(2)` (non-source regions have
at least two parents) is necessary for uniqueness of `basicRegionDecomp`. -/
def chainOneSourceOneTerm : SumNetwork (Fin 2) (Fin 1) 1 1 where
  tail _ := 0
  head _ := 1
  src _ := 0
  term _ := 1

/-- `chainOneSourceOneTerm` is acyclic and satisfies `HasNonemptyInLinks`. -/
theorem chainOneSourceOneTerm_isAcyclic : chainOneSourceOneTerm.IsAcyclic := by
  rw [SumNetwork.isAcyclic_iff, _root_.Digraph.isAcyclic_iff_exists_linearOrder]
  exact ⟨inferInstance, fun u v huv ↦ by obtain ⟨e, rfl, rfl⟩ := huv; fin_cases e; decide⟩

theorem chainOneSourceOneTerm_hasNonemptyInLinks : chainOneSourceOneTerm.HasNonemptyInLinks := by
  intro l hl
  cases l with
  | source i => exact (hl trivial).elim
  | real e => fin_cases e; exact ⟨.source 0, by simp [chainOneSourceOneTerm]⟩
  | terminal j => fin_cases j; exact ⟨.real 0, by simp [chainOneSourceOneTerm]⟩

/-- Without condition `(2)`, `chainOneSourceOneTerm` admits two distinct region decompositions both
satisfying condition `(1)` (`inLinkSet e ⊆ R`). -/
theorem chainOneSourceOneTerm_two_condOne_decomps :
    ∃ D₁ D₂ : Set (Set (SumLink (Fin 1) 1 1)),
      D₁ ≠ D₂ ∧
        (∃ h₁ : chainOneSourceOneTerm.IsRegionDecomp D₁,
          ∀ R (hR : R ∈ D₁), ∀ e ∈ R, e ≠ chainOneSourceOneTerm.regionLeader (h₁.isRegion hR) →
            chainOneSourceOneTerm.inLinkSet e ⊆ R) ∧
        (∃ h₂ : chainOneSourceOneTerm.IsRegionDecomp D₂,
          ∀ R (hR : R ∈ D₂), ∀ e ∈ R, e ≠ chainOneSourceOneTerm.regionLeader (h₂.isRegion hR) →
            chainOneSourceOneTerm.inLinkSet e ⊆ R) := by
  let R_a : Set (SumLink (Fin 1) 1 1) := {.source 0, .real 0}
  let R_b : Set (SumLink (Fin 1) 1 1) := {.terminal 0}
  let D₁ : Set (Set (SumLink (Fin 1) 1 1)) := {Set.univ}
  let D₂ : Set (Set (SumLink (Fin 1) 1 1)) := {R_a, R_b}
  have hD1 : chainOneSourceOneTerm.IsRegionDecomp D₁ := by
    rw [isRegionDecomp_iff]
    refine ⟨?_, ?_, by simp [D₁]⟩
    · intro R hR
      rw [Set.mem_singleton_iff.mp hR]
      refine ⟨.source 0, trivial, fun e _ hne ↦ ?_⟩
      cases e with
      | source i => fin_cases i; exact (hne rfl).elim
      | real e => fin_cases e; exact ⟨.source 0, trivial, by simp [chainOneSourceOneTerm]⟩
      | terminal j => fin_cases j; exact ⟨.real 0, trivial, by simp [chainOneSourceOneTerm]⟩
    · intro A hA B hB hne
      rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB] at hne
      exact (hne rfl).elim
  have hD2 : chainOneSourceOneTerm.IsRegionDecomp D₂ := by
    rw [isRegionDecomp_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro R hR
      rcases hR with rfl | rfl
      · refine ⟨.source 0, by simp [R_a], fun e he hne ↦ ?_⟩
        rcases he with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨.source 0, by simp [R_a], by simp [chainOneSourceOneTerm]⟩
      · exact chainOneSourceOneTerm.isRegion_singleton (.terminal 0)
    · intro A hA B hB hne
      rw [Set.disjoint_left]
      intro x hxA hxB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hne rfl
      · rcases hxA with rfl | rfl <;> simp [R_b] at hxB
      · rw [Set.mem_singleton_iff.mp hxA] at hxB; simp [R_a] at hxB
      · exact hne rfl
    · rw [Set.eq_univ_iff_forall]
      intro l
      cases l with
      | source i => fin_cases i; exact Set.mem_sUnion.mpr ⟨R_a, by simp [D₂], by simp [R_a]⟩
      | real e => fin_cases e; exact Set.mem_sUnion.mpr ⟨R_a, by simp [D₂], by simp [R_a]⟩
      | terminal j => fin_cases j; exact Set.mem_sUnion.mpr ⟨R_b, by simp [D₂], by simp [R_b]⟩
  refine ⟨D₁, D₂, ?_, ⟨hD1, fun R hR e _ _ ↦ ?_⟩, ⟨hD2, fun R hR e he hne ↦ ?_⟩⟩
  · intro heq
    have hmem : Set.univ ∈ D₂ := heq ▸ rfl
    rcases hmem with h | h
    · have : (.terminal 0 : SumLink (Fin 1) 1 1) ∈ R_a := h ▸ trivial
      simp [R_a] at this
    · have : (.source 0 : SumLink (Fin 1) 1 1) ∈ R_b := h ▸ trivial
      simp [R_b] at this
  · rw [Set.mem_singleton_iff.mp hR]; exact Set.subset_univ _
  · have hR_mem : R ∈ D₂ := hR
    rcases hR with rfl | rfl
    · have hlead : chainOneSourceOneTerm.regionLeader (hD2.isRegion hR_mem) = .source 0 :=
        (hD2.isRegion hR_mem).regionLeader_eq_source (by simp [R_a])
      rw [hlead] at hne
      rcases he with rfl | rfl
      · exact (hne rfl).elim
      · intro x hx
        cases x with
        | source i => fin_cases i; simp [R_a]
        | real e => simp [chainOneSourceOneTerm] at hx
        | terminal j => simp at hx
    · have hm : chainOneSourceOneTerm.regionLeader (hD2.isRegion hR_mem) ∈ R_b :=
        chainOneSourceOneTerm.regionLeader_mem (hD2.isRegion hR_mem)
      rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp hm] at hne
      exact (hne rfl).elim

end Counterexamples

end SumNetwork

end PaperLib.InformationTheory
