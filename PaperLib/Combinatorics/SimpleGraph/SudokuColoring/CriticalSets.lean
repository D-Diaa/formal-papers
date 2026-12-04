module

public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Basic.Finite.Sum

/-!
# Critical Sets, Fixed Vertices, and Coloring-Extremal Parameters

This module develops determining sets (`PaperLib.SimpleGraph.IsColoringDeterminingSet`), minimal
determining sets called critical sets (`PaperLib.SimpleGraph.IsCriticalSet`), fixed vertices
(`PaperLib.SimpleGraph.IsFixedVertex`), per-coloring smallest and largest critical-set sizes
(`PaperLib.SimpleGraph.scs`, `PaperLib.SimpleGraph.lcs`), and their graph-level extremal parameters
over `k`-colorings (`PaperLib.SimpleGraph.sudokuNumberK`, `PaperLib.SimpleGraph.minLcsK`,
`PaperLib.SimpleGraph.maxScsK`, `PaperLib.SimpleGraph.maxLcsK`) and over chromatic colorings
(`PaperLib.SimpleGraph.minLcs`, `PaperLib.SimpleGraph.maxScs`, `PaperLib.SimpleGraph.maxLcs`).

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsColoringDeterminingSet`: vertex subsets uniquely determining a proper
  coloring.
- `PaperLib.SimpleGraph.IsCriticalSet`: inclusion-minimal determining sets for a proper coloring.
- `PaperLib.SimpleGraph.IsFixedVertex`: vertices whose neighbors realize every color other than
  their own.
- `PaperLib.SimpleGraph.scs`, `PaperLib.SimpleGraph.lcs`: smallest and largest critical-set sizes
  for a proper coloring.
- `PaperLib.SimpleGraph.sudokuNumberK`, `PaperLib.SimpleGraph.minLcsK`,
  `PaperLib.SimpleGraph.maxScsK`, `PaperLib.SimpleGraph.maxLcsK`: graph-level extremal critical-set
  parameters over `k`-colorings.
- `PaperLib.SimpleGraph.minLcs`, `PaperLib.SimpleGraph.maxScs`, `PaperLib.SimpleGraph.maxLcs`:
  chromatic-coloring specializations of `minLcsK`, `maxScsK`, and `maxLcsK`.

## Main results

- **Determining & critical sets**:
  `PaperLib.SimpleGraph.isColoringDeterminingSet_iff_isSudokuColoring`,
  `PaperLib.SimpleGraph.isColoringDeterminingSet_univ`,
  `PaperLib.SimpleGraph.IsColoringDeterminingSet.mono`,
  `PaperLib.SimpleGraph.IsColoringDeterminingSet.congr`,
  `PaperLib.SimpleGraph.IsColoringDeterminingSet.recolorOfEquiv`,
  `PaperLib.SimpleGraph.IsCriticalSet.isColoringDeterminingSet`,
  `PaperLib.SimpleGraph.IsCriticalSet.not_isColoringDeterminingSet_ssubset`,
  `PaperLib.SimpleGraph.IsCriticalSet.congr`,
  `PaperLib.SimpleGraph.IsCriticalSet.recolorOfEquiv`,
  `PaperLib.SimpleGraph.IsColoringDeterminingSet.exists_isCriticalSet_subset`.
- **Fixed vertices**: `PaperLib.SimpleGraph.IsFixedVertex.congr`,
  `PaperLib.SimpleGraph.IsColoringDeterminingSet.mem_of_not_isFixedVertex`,
  `PaperLib.SimpleGraph.IsFixedVertex.isIndepSet_colorClass`,
  `PaperLib.SimpleGraph.isColoringDeterminingSet_compl_of_isIndepSet_isFixedVertex`.
- **Per-coloring parameters**: `PaperLib.SimpleGraph.scs_le_of_isColoringDeterminingSet`,
  `PaperLib.SimpleGraph.scs_le_of_isCriticalSet`,
  `PaperLib.SimpleGraph.le_lcs_of_isCriticalSet`, `PaperLib.SimpleGraph.scs_le_lcs`,
  `PaperLib.SimpleGraph.lcs_le_card`,
  `PaperLib.SimpleGraph.exists_isCriticalSet_ncard_eq_scs`,
  `PaperLib.SimpleGraph.exists_isCriticalSet_ncard_eq_lcs`,
  `PaperLib.SimpleGraph.scs_eq_card_iff_forall_not_isFixedVertex`,
  `PaperLib.SimpleGraph.lcs_lt_card_of_isColoringDeterminingSet_ssubset`,
  `PaperLib.SimpleGraph.Iso.scs_eq`, `PaperLib.SimpleGraph.Iso.lcs_eq`,
  `PaperLib.SimpleGraph.scs_recolorOfEquiv`, `PaperLib.SimpleGraph.lcs_recolorOfEquiv`.
- **Graph-level parameters, invariance, and disjoint-union additivity**:
  `PaperLib.SimpleGraph.sudokuNumberK_chromaticNumber_eq_sudokuNumber`,
  `PaperLib.SimpleGraph.sudokuNumberK_sum`, `PaperLib.SimpleGraph.minLcsK_sum`,
  `PaperLib.SimpleGraph.maxScsK_sum`, `PaperLib.SimpleGraph.maxLcsK_sum`, and concrete witnesses
  `PaperLib.SimpleGraph.criticalSet_params_top_fin_three` and
  `PaperLib.SimpleGraph.criticalSet_params_cycleGraph_four_three`.

## References

- E. S. Mahmoodian, R. Naserasr, and M. Zaker, *Defining sets in vertex colorings of graphs and
  latin rectangles*, Discrete Mathematics **167/168** (1997), 451–460,
  DOI `10.1016/s0012-365x(96)00247-6`.
- J. Cooper and A. Kirkpatrick, *Critical sets for Sudoku and general graph colorings*, Discrete
  Mathematics **315–316** (2014), 112–119, DOI `10.1016/j.disc.2013.10.011`.
- F. Harary, S. T. Hedetniemi, and R. W. Robinson, *Uniquely colorable graphs*, Journal of
  Combinatorial Theory **6** (1969), 264–270, DOI `10.1016/s0021-9800(69)80086-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Determining Sets and Critical Sets -/

private lemma coloringCongr_apply {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) (c : G.Coloring α) (w : W) :
    coloringCongr e g c w = g (c (e.symm w)) := rfl

private lemma coloringCongr_symm_apply {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) (d : H.Coloring β) (v : V) :
    (coloringCongr e g).symm d v = g.symm (d (e v)) := rfl

section DeterminingAndCritical

variable {V W α β : Type*}

/-- A vertex subset `S` is a **determining set** for a proper coloring `c : G.Coloring α` if `c`
is the unique proper `α`-coloring of `G` agreeing with `c` on `S`. -/
def IsColoringDeterminingSet (G : SimpleGraph V) (c : G.Coloring α) (S : Set V) : Prop :=
  ∀ c' : G.Coloring α, (∀ s ∈ S, c' s = c s) → c' = c

/-- Definitional expansion of `PaperLib.SimpleGraph.IsColoringDeterminingSet`. -/
theorem isColoringDeterminingSet_def (G : SimpleGraph V) (c : G.Coloring α) (S : Set V) :
    IsColoringDeterminingSet G c S = (∀ c' : G.Coloring α, (∀ s ∈ S, c' s = c s) → c' = c) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsColoringDeterminingSet`. -/
@[grind =]
theorem isColoringDeterminingSet_iff {G : SimpleGraph V} {c : G.Coloring α} {S : Set V} :
    IsColoringDeterminingSet G c S ↔ ∀ c' : G.Coloring α, (∀ s ∈ S, c' s = c s) → c' = c := Iff.rfl

/-- A set `S` is a determining set for `c` if and only if restricting `c` to `S` is a Sudoku
coloring of `G`. -/
theorem isColoringDeterminingSet_iff_isSudokuColoring {G : SimpleGraph V} {c : G.Coloring α}
    {S : Set V} : IsColoringDeterminingSet G c S ↔ IsSudokuColoring G (c.induce S) := by
  rw [isColoringDeterminingSet_iff, isSudokuColoring_iff]
  constructor
  · intro hS
    refine ⟨c, rfl, fun c' hc' ↦ hS c' fun s hs ↦ ?_⟩
    simpa [Coloring.induce_apply] using DFunLike.congr_fun hc' ⟨s, hs⟩
  · rintro ⟨c₀, _, huniq⟩ c' hc'
    have hc_eq : c = c₀ := huniq c rfl
    have hc'_ind : c'.induce S = c.induce S := by
      ext ⟨s, hs⟩
      simpa [Coloring.induce_apply] using hc' s hs
    exact (huniq c' hc'_ind).trans hc_eq.symm

/-- The full vertex set `Set.univ` is a determining set for every proper coloring. -/
theorem isColoringDeterminingSet_univ {G : SimpleGraph V} (c : G.Coloring α) :
    IsColoringDeterminingSet G c Set.univ := fun _ hc' ↦
  DFunLike.ext _ _ fun v ↦ hc' v (Set.mem_univ v)

/-- Any superset of a determining set is again a determining set. -/
theorem IsColoringDeterminingSet.mono {G : SimpleGraph V} {c : G.Coloring α} {S T : Set V}
    (hS : IsColoringDeterminingSet G c S) (hST : S ⊆ T) : IsColoringDeterminingSet G c T :=
  fun c' hc' ↦ hS c' fun s hs ↦ hc' s (hST hs)

/-- Being a determining set transfers along a graph isomorphism `e : G ≃g H` (with `BijOn e S T`)
and a color equivalence `g : α ≃ β`. -/
theorem IsColoringDeterminingSet.congr {G : SimpleGraph V} {H : SimpleGraph W} {c : G.Coloring α}
    {S : Set V} {T : Set W} (hS : IsColoringDeterminingSet G c S) (e : G ≃g H)
    (he : Set.BijOn e S T) (g : α ≃ β) : IsColoringDeterminingSet H (coloringCongr e g c) T := by
  intro d' hd'
  set c' : G.Coloring α := (coloringCongr e g).symm d'
  have hc'_eq : c' = c := hS c' fun s hs ↦ by
    have h1 := hd' (e s) (he.mapsTo hs)
    have h2 : g (c' s) = d' (e s) := by
      simp [c', coloringCongr_symm_apply]
    have h3 : coloringCongr e g c (e s) = g (c s) := by
      simp [coloringCongr_apply]
    exact g.injective ((h2.trans h1).trans h3)
  calc
    d' = coloringCongr e g c' := ((coloringCongr e g).apply_symm_apply d').symm
    _ = coloringCongr e g c := congrArg (coloringCongr e g) hc'_eq

/-- Being a determining set is invariant under relabeling colors along `g : α ≃ β`. -/
theorem IsColoringDeterminingSet.recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α} {S : Set V}
    (hS : IsColoringDeterminingSet G c S) (g : α ≃ β) :
    IsColoringDeterminingSet G (G.recolorOfEquiv g c) S := by
  have h := hS.congr Iso.refl (Set.bijOn_id S) g
  have hEq : coloringCongr (Iso.refl (G := G)) g c = G.recolorOfEquiv g c := by
    ext v
    simp [coloringCongr_apply]
  rwa [hEq] at h

/-- A vertex subset `S` is a **critical set** for `c : G.Coloring α` if `S` is an
inclusion-minimal determining set for `c`. -/
def IsCriticalSet (G : SimpleGraph V) (c : G.Coloring α) (S : Set V) : Prop :=
  IsColoringDeterminingSet G c S ∧ ∀ S' ⊂ S, ¬ IsColoringDeterminingSet G c S'

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCriticalSet`. -/
theorem isCriticalSet_def (G : SimpleGraph V) (c : G.Coloring α) (S : Set V) :
    IsCriticalSet G c S =
      (IsColoringDeterminingSet G c S ∧ ∀ S' ⊂ S, ¬ IsColoringDeterminingSet G c S') := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCriticalSet`. -/
@[grind =]
theorem isCriticalSet_iff {G : SimpleGraph V} {c : G.Coloring α} {S : Set V} :
    IsCriticalSet G c S ↔
      IsColoringDeterminingSet G c S ∧ ∀ S' ⊂ S, ¬ IsColoringDeterminingSet G c S' := Iff.rfl

/-- Every critical set is a determining set. -/
theorem IsCriticalSet.isColoringDeterminingSet {G : SimpleGraph V} {c : G.Coloring α} {S : Set V}
    (h : IsCriticalSet G c S) : IsColoringDeterminingSet G c S := h.1

/-- No proper subset of a critical set is a determining set. -/
theorem IsCriticalSet.not_isColoringDeterminingSet_ssubset {G : SimpleGraph V} {c : G.Coloring α}
    {S S' : Set V} (h : IsCriticalSet G c S) (hS' : S' ⊂ S) : ¬ IsColoringDeterminingSet G c S' :=
  h.2 S' hS'

/-- Being a critical set transfers along a graph isomorphism `e : G ≃g H` (with `BijOn e S T`)
and a color equivalence `g : α ≃ β`. -/
theorem IsCriticalSet.congr {G : SimpleGraph V} {H : SimpleGraph W} {c : G.Coloring α}
    {S : Set V} {T : Set W} (hS : IsCriticalSet G c S) (e : G ≃g H) (he : Set.BijOn e S T)
    (g : α ≃ β) : IsCriticalSet H (coloringCongr e g c) T := by
  refine ⟨hS.1.congr e he g, fun T' hT' hdet ↦ ?_⟩
  have hbij : Set.BijOn e.symm T' (e.symm '' T') := e.symm.injective.injOn.bijOn_image
  have hdet' : IsColoringDeterminingSet G c (e.symm '' T') := by
    have h := hdet.congr e.symm hbij g.symm
    have hEq : coloringCongr e.symm g.symm (coloringCongr e g c) = c := by
      ext v
      simp [coloringCongr_apply]
    rwa [hEq] at h
  have hsub : e.symm '' T' ⊂ S := by
    refine ⟨?_, fun hSsub ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hwT : w ∈ T := hT'.1 hw
      obtain ⟨v, hvS, rfl⟩ := he.surjOn hwT
      simpa using hvS
    · obtain ⟨w, hwT, hwT'⟩ := Set.exists_of_ssubset hT'
      obtain ⟨v, hvS, rfl⟩ := he.surjOn hwT
      obtain ⟨w', hw'T', hww'⟩ := hSsub hvS
      have hw'eq : w' = e v := e.symm_apply_eq.mp hww'
      exact hwT' (hw'eq ▸ hw'T')
  exact hS.2 (e.symm '' T') hsub hdet'

/-- Being a critical set is invariant under relabeling colors along `g : α ≃ β`. -/
theorem IsCriticalSet.recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α} {S : Set V}
    (hS : IsCriticalSet G c S) (g : α ≃ β) : IsCriticalSet G (G.recolorOfEquiv g c) S := by
  have h := hS.congr Iso.refl (Set.bijOn_id S) g
  have hEq : coloringCongr (Iso.refl (G := G)) g c = G.recolorOfEquiv g c := by
    ext v
    simp [coloringCongr_apply]
  rwa [hEq] at h

/-- On a finite vertex type, every determining set contains a critical set. -/
theorem IsColoringDeterminingSet.exists_isCriticalSet_subset [Finite V] {G : SimpleGraph V}
    {c : G.Coloring α} {S : Set V} (hS : IsColoringDeterminingSet G c S) :
    ∃ T ⊆ S, IsCriticalSet G c T := by
  classical
  have hex : ∃ n : ℕ, ∃ T ⊆ S, T.ncard = n ∧ IsColoringDeterminingSet G c T :=
    ⟨S.ncard, S, Set.Subset.rfl, rfl, hS⟩
  let m := Nat.find hex
  obtain ⟨T, hTS, hTcard, hTdet⟩ := Nat.find_spec hex
  refine ⟨T, hTS, hTdet, fun T' hT' hT'det ↦ ?_⟩
  have hlt : T'.ncard < m := (Set.ncard_lt_ncard hT' T.toFinite).trans_eq hTcard
  exact Nat.find_min hex hlt ⟨T', hT'.1.trans hTS, rfl, hT'det⟩

end DeterminingAndCritical

/-! ### 2. Fixed Vertices -/

section FixedVertices

variable {V W α β : Type*}

/-- A vertex `v` is **fixed** under a coloring `c : G.Coloring α` if every color `a ≠ c v`
appears on at least one neighbor of `v`. -/
def IsFixedVertex (G : SimpleGraph V) (c : G.Coloring α) (v : V) : Prop :=
  ∀ a : α, a ≠ c v → ∃ u, G.Adj v u ∧ c u = a

/-- Definitional expansion of `PaperLib.SimpleGraph.IsFixedVertex`. -/
theorem isFixedVertex_def (G : SimpleGraph V) (c : G.Coloring α) (v : V) :
    IsFixedVertex G c v = (∀ a : α, a ≠ c v → ∃ u, G.Adj v u ∧ c u = a) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsFixedVertex`. -/
@[grind =]
theorem isFixedVertex_iff {G : SimpleGraph V} {c : G.Coloring α} {v : V} :
    IsFixedVertex G c v ↔ ∀ a : α, a ≠ c v → ∃ u, G.Adj v u ∧ c u = a := Iff.rfl

/-- Being a fixed vertex transfers along a graph isomorphism `e : G ≃g H` and a color equivalence
`g : α ≃ β`. -/
theorem IsFixedVertex.congr {G : SimpleGraph V} {H : SimpleGraph W} {c : G.Coloring α} {v : V}
    (hv : IsFixedVertex G c v) (e : G ≃g H) (g : α ≃ β) :
    IsFixedVertex H (coloringCongr e g c) (e v) := by
  intro b hb
  have hne : g.symm b ≠ c v := fun h ↦ hb (by simp [coloringCongr_apply, ← h])
  obtain ⟨u, hadj, hcu⟩ := hv (g.symm b) hne
  exact ⟨e u, e.map_rel_iff.mpr hadj, by simp [coloringCongr_apply, hcu]⟩

/-- Every non-fixed vertex must belong to every determining set for `(G, c)`. -/
theorem IsColoringDeterminingSet.mem_of_not_isFixedVertex {G : SimpleGraph V} {c : G.Coloring α}
    {S : Set V} (hS : IsColoringDeterminingSet G c S) {v : V} (hv : ¬ IsFixedVertex G c v) :
    v ∈ S := by
  by_contra hvS
  rw [isFixedVertex_iff] at hv
  push Not at hv
  obtain ⟨a, ha_ne, ha_adj⟩ := hv
  classical
  let c' : G.Coloring α :=
    (isProperColoring_update_of_forall_adj_ne c.isProperColoring v ha_adj).toColoring
  have hc' : c' = c := hS c' fun s hs ↦ by
    have hne : s ≠ v := fun h ↦ hvS (h ▸ hs)
    simp [c', Function.update_of_ne hne]
  have hv_eq := DFunLike.congr_fun hc' v
  have hcv : c' v = a := by simp [c']
  exact ha_ne (hcv.symm.trans hv_eq)

/-- For any color `a : α`, the set of fixed vertices receiving color `a` is an independent set. -/
theorem IsFixedVertex.isIndepSet_colorClass {G : SimpleGraph V} {c : G.Coloring α} (a : α) :
    G.IsIndepSet (c.colorClass a ∩ {v : V | IsFixedVertex G c v}) :=
  fun _ hu _ hv hne ↦ c.isIndepSet_colorClass a hu.1 hv.1 hne

/-- The complement of any independent set `I` of fixed vertices for `(G, c)` is a determining set
for `(G, c)`. -/
theorem isColoringDeterminingSet_compl_of_isIndepSet_isFixedVertex {G : SimpleGraph V}
    {c : G.Coloring α} {I : Set V} (hI : G.IsIndepSet I) (hfix : ∀ v ∈ I, IsFixedVertex G c v) :
    IsColoringDeterminingSet G c Iᶜ := by
  intro c' hc'
  ext v
  by_cases hv : v ∈ I
  · by_contra hne
    obtain ⟨u, hadj, hcu⟩ := hfix v hv (c' v) hne
    have hu : u ∉ I := fun huI ↦ hI hv huI hadj.ne hadj
    exact c'.valid hadj ((hc' u hu).trans hcu).symm
  · exact hc' v hv

end FixedVertices

/-! ### 3. Per-Coloring Critical-Set Parameters (`scs` and `lcs`) -/

section ScsLcs

variable {V W α β : Type*}

/-- The **smallest critical-set size** `scs(G, c)` of a proper coloring `c : G.Coloring α`. -/
noncomputable def scs (G : SimpleGraph V) (c : G.Coloring α) : ℕ :=
  sInf {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S}

/-- Definitional expansion of `PaperLib.SimpleGraph.scs`. -/
theorem scs_def (G : SimpleGraph V) (c : G.Coloring α) :
    scs G c = sInf {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S} := by rfl

/-- The **largest critical-set size** `lcs(G, c)` of a proper coloring `c : G.Coloring α`. -/
noncomputable def lcs (G : SimpleGraph V) (c : G.Coloring α) : ℕ :=
  sSup {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S}

/-- Definitional expansion of `PaperLib.SimpleGraph.lcs`. -/
theorem lcs_def (G : SimpleGraph V) (c : G.Coloring α) :
    lcs G c = sSup {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S} := by rfl

private lemma critSetSizes_nonempty [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S}.Nonempty := by
  obtain ⟨T, _, hT⟩ := (isColoringDeterminingSet_univ c).exists_isCriticalSet_subset
  exact ⟨T.ncard, T, T.toFinite, rfl, hT⟩

private lemma critSetSizes_bddAbove [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    BddAbove {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S} := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨S, _, rfl, _⟩
  exact (Set.ncard_le_ncard (Set.subset_univ S)).trans (by simp)

/-- Every finite critical set upper-bounds `scs G c` by its cardinality. -/
theorem scs_le_of_isCriticalSet {G : SimpleGraph V} {c : G.Coloring α} {S : Set V}
    (hSfin : S.Finite) (hS : IsCriticalSet G c S) : scs G c ≤ S.ncard :=
  Nat.sInf_le ⟨S, hSfin, rfl, hS⟩

/-- On a finite vertex type, every determining set upper-bounds `scs G c` by its cardinality. -/
theorem scs_le_of_isColoringDeterminingSet [Finite V] {G : SimpleGraph V} {c : G.Coloring α}
    {S : Set V} (hS : IsColoringDeterminingSet G c S) : scs G c ≤ S.ncard := by
  obtain ⟨T, hTS, hT⟩ := hS.exists_isCriticalSet_subset
  exact (scs_le_of_isCriticalSet T.toFinite hT).trans (Set.ncard_le_ncard hTS)

/-- On a finite vertex type, every critical set lower-bounds `lcs G c` by its cardinality. -/
theorem le_lcs_of_isCriticalSet [Finite V] {G : SimpleGraph V} {c : G.Coloring α} {S : Set V}
    (hS : IsCriticalSet G c S) : S.ncard ≤ lcs G c :=
  le_csSup (critSetSizes_bddAbove G c) ⟨S, S.toFinite, rfl, hS⟩

/-- Every coloring of a finite graph admits a critical set achieving `scs G c`. -/
theorem exists_isCriticalSet_ncard_eq_scs [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    ∃ S : Set V, S.ncard = scs G c ∧ IsCriticalSet G c S := by
  obtain ⟨S, _, hncard, hS⟩ := Nat.sInf_mem (critSetSizes_nonempty G c)
  exact ⟨S, hncard, hS⟩

/-- Every coloring of a finite graph admits a critical set achieving `lcs G c`. -/
theorem exists_isCriticalSet_ncard_eq_lcs [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    ∃ S : Set V, S.ncard = lcs G c ∧ IsCriticalSet G c S := by
  obtain ⟨S, _, hncard, hS⟩ := Nat.sSup_mem (critSetSizes_nonempty G c) (critSetSizes_bddAbove G c)
  exact ⟨S, hncard, hS⟩

/-- For any coloring of a finite graph, `scs G c ≤ lcs G c`. -/
theorem scs_le_lcs [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    scs G c ≤ lcs G c := by
  obtain ⟨S, hncard, hS⟩ := exists_isCriticalSet_ncard_eq_scs G c
  exact hncard ▸ le_lcs_of_isCriticalSet hS

/-- For any coloring of a finite graph, `lcs G c ≤ Nat.card V`. -/
theorem lcs_le_card [Finite V] (G : SimpleGraph V) (c : G.Coloring α) :
    lcs G c ≤ Nat.card V := by
  obtain ⟨S, hncard, _⟩ := exists_isCriticalSet_ncard_eq_lcs G c
  exact hncard ▸ (Set.ncard_le_ncard (Set.subset_univ S)).trans (by simp)

/-- If `(G, c)` admits a proper determining subset `S ⊂ Set.univ`, then `lcs G c < Nat.card V`. -/
theorem lcs_lt_card_of_isColoringDeterminingSet_ssubset [Finite V] {G : SimpleGraph V}
    {c : G.Coloring α} {S : Set V} (hSsub : S ⊂ Set.univ) (hS : IsColoringDeterminingSet G c S) :
    lcs G c < Nat.card V := by
  obtain ⟨T, hTcard, hTcrit⟩ := exists_isCriticalSet_ncard_eq_lcs G c
  have hTne : T ≠ Set.univ := fun hEq ↦ hTcrit.2 S (hEq ▸ hSsub) hS
  have hTssub : T ⊂ Set.univ := ssubset_iff_subset_ne.mpr ⟨Set.subset_univ T, hTne⟩
  have hlt : T.ncard < (Set.univ : Set V).ncard := Set.ncard_lt_ncard hTssub Set.finite_univ
  simpa [hTcard] using hlt

/-- For a coloring `c` of a finite graph `G`, `scs G c = Nat.card V` if and only if no vertex is
fixed under `c`. -/
theorem scs_eq_card_iff_forall_not_isFixedVertex [Finite V] (G : SimpleGraph V)
    (c : G.Coloring α) : scs G c = Nat.card V ↔ ∀ v : V, ¬ IsFixedVertex G c v := by
  constructor
  · intro hcard v hv
    have hI : G.IsIndepSet ({v} : Set V) := fun x hx y hy hne ↦
      (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
    have hdet : IsColoringDeterminingSet G c ({v} : Set V)ᶜ :=
      isColoringDeterminingSet_compl_of_isIndepSet_isFixedVertex hI fun u hu ↦
        (Set.mem_singleton_iff.mp hu) ▸ hv
    have hssub : ({v} : Set V)ᶜ ⊂ Set.univ :=
      ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ by
        have : v ∈ ({v} : Set V)ᶜ := h ▸ Set.mem_univ v
        exact this rfl⟩
    have hlt := lcs_lt_card_of_isColoringDeterminingSet_ssubset hssub hdet
    have hle := scs_le_lcs G c
    omega
  · intro hnofix
    obtain ⟨S, hncard, hScrit⟩ := exists_isCriticalSet_ncard_eq_scs G c
    have hSuniv : S = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
      hScrit.1.mem_of_not_isFixedVertex (hnofix v)
    simpa [hSuniv] using hncard.symm

private lemma critSetSizes_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (g : α ≃ β) (c : G.Coloring α) :
    {m | ∃ S : Set V, S.Finite ∧ S.ncard = m ∧ IsCriticalSet G c S} =
    {m | ∃ T : Set W, T.Finite ∧ T.ncard = m ∧ IsCriticalSet H (coloringCongr e g c) T} := by
  ext m
  constructor
  · rintro ⟨S, hSfin, rfl, hS⟩
    exact ⟨e '' S, hSfin.image e, Set.ncard_image_of_injective S e.injective,
      hS.congr e e.injective.injOn.bijOn_image g⟩
  · rintro ⟨T, hTfin, rfl, hT⟩
    have hcrit : IsCriticalSet G c (e.symm '' T) := by
      have h := hT.congr e.symm e.symm.injective.injOn.bijOn_image g.symm
      have hEq : coloringCongr e.symm g.symm (coloringCongr e g c) = c := by
        ext v
        simp [coloringCongr_apply]
      rwa [hEq] at h
    exact ⟨e.symm '' T, hTfin.image e.symm, Set.ncard_image_of_injective T e.symm.injective, hcrit⟩

/-- Graph isomorphisms and color equivalences preserve `PaperLib.SimpleGraph.scs`. -/
theorem Iso.scs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (g : α ≃ β)
    (c : G.Coloring α) : scs H (coloringCongr e g c) = scs G c := by
  rw [scs_def, scs_def, critSetSizes_congr e g c]

/-- Graph isomorphisms and color equivalences preserve `PaperLib.SimpleGraph.lcs`. -/
theorem Iso.lcs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (g : α ≃ β)
    (c : G.Coloring α) : lcs H (coloringCongr e g c) = lcs G c := by
  rw [lcs_def, lcs_def, critSetSizes_congr e g c]

/-- Relabeling colors along `g : α ≃ β` preserves `PaperLib.SimpleGraph.scs`. -/
theorem scs_recolorOfEquiv {G : SimpleGraph V} (g : α ≃ β) (c : G.Coloring α) :
    scs G (G.recolorOfEquiv g c) = scs G c := by
  have hEq : coloringCongr (Iso.refl (G := G)) g c = G.recolorOfEquiv g c := by
    ext v
    simp [coloringCongr_apply]
  rw [← hEq, Iso.scs_eq]

/-- Relabeling colors along `g : α ≃ β` preserves `PaperLib.SimpleGraph.lcs`. -/
theorem lcs_recolorOfEquiv {G : SimpleGraph V} (g : α ≃ β) (c : G.Coloring α) :
    lcs G (G.recolorOfEquiv g c) = lcs G c := by
  have hEq : coloringCongr (Iso.refl (G := G)) g c = G.recolorOfEquiv g c := by
    ext v
    simp [coloringCongr_apply]
  rw [← hEq, Iso.lcs_eq]

end ScsLcs

/-! ### 4. Graph-Level Extremal Parameters -/

section GraphParameters

variable {V W : Type*}

/-- Minimum over all `k`-colorings `c` of `G` of the smallest critical-set size `scs G c`. -/
noncomputable def sudokuNumberK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | ∃ c : G.Coloring (Fin k), scs G c = m}

/-- Definitional expansion of `PaperLib.SimpleGraph.sudokuNumberK`. -/
theorem sudokuNumberK_def (G : SimpleGraph V) (k : ℕ) :
    sudokuNumberK G k = sInf {m | ∃ c : G.Coloring (Fin k), scs G c = m} := by rfl

/-- Minimum over all `k`-colorings `c` of `G` of the largest critical-set size `lcs G c`. -/
noncomputable def minLcsK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | ∃ c : G.Coloring (Fin k), lcs G c = m}

/-- Definitional expansion of `PaperLib.SimpleGraph.minLcsK`. -/
theorem minLcsK_def (G : SimpleGraph V) (k : ℕ) :
    minLcsK G k = sInf {m | ∃ c : G.Coloring (Fin k), lcs G c = m} := by rfl

/-- Maximum over all `k`-colorings `c` of `G` of the smallest critical-set size `scs G c`. -/
noncomputable def maxScsK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m | ∃ c : G.Coloring (Fin k), scs G c = m}

/-- Definitional expansion of `PaperLib.SimpleGraph.maxScsK`. -/
theorem maxScsK_def (G : SimpleGraph V) (k : ℕ) :
    maxScsK G k = sSup {m | ∃ c : G.Coloring (Fin k), scs G c = m} := by rfl

/-- Maximum over all `k`-colorings `c` of `G` of the largest critical-set size `lcs G c`. -/
noncomputable def maxLcsK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m | ∃ c : G.Coloring (Fin k), lcs G c = m}

/-- Definitional expansion of `PaperLib.SimpleGraph.maxLcsK`. -/
theorem maxLcsK_def (G : SimpleGraph V) (k : ℕ) :
    maxLcsK G k = sSup {m | ∃ c : G.Coloring (Fin k), lcs G c = m} := by rfl

/-- Minimum over all chromatic colorings of `G` of `lcs G c`. -/
noncomputable def minLcs (G : SimpleGraph V) : ℕ :=
  minLcsK G G.chromaticNumber.toNat

/-- Definitional expansion of `PaperLib.SimpleGraph.minLcs`. -/
theorem minLcs_def (G : SimpleGraph V) : minLcs G = minLcsK G G.chromaticNumber.toNat := by rfl

/-- Maximum over all chromatic colorings of `G` of `scs G c`. -/
noncomputable def maxScs (G : SimpleGraph V) : ℕ :=
  maxScsK G G.chromaticNumber.toNat

/-- Definitional expansion of `PaperLib.SimpleGraph.maxScs`. -/
theorem maxScs_def (G : SimpleGraph V) : maxScs G = maxScsK G G.chromaticNumber.toNat := by rfl

/-- Maximum over all chromatic colorings of `G` of `lcs G c`. -/
noncomputable def maxLcs (G : SimpleGraph V) : ℕ :=
  maxLcsK G G.chromaticNumber.toNat

/-- Definitional expansion of `PaperLib.SimpleGraph.maxLcs`. -/
theorem maxLcs_def (G : SimpleGraph V) : maxLcs G = maxLcsK G G.chromaticNumber.toNat := by rfl

private lemma scsSet_bddAbove [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m | ∃ c : G.Coloring (Fin k), scs G c = m} := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact (scs_le_lcs G c).trans (lcs_le_card G c)

private lemma lcsSet_bddAbove [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m | ∃ c : G.Coloring (Fin k), lcs G c = m} := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact lcs_le_card G c

/-- Every `k`-coloring `c` upper-bounds `sudokuNumberK G k` by `scs G c`. -/
theorem sudokuNumberK_le_scs {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    sudokuNumberK G k ≤ scs G c :=
  Nat.sInf_le ⟨c, rfl⟩

/-- Every `k`-coloring `c` upper-bounds `minLcsK G k` by `lcs G c`. -/
theorem minLcsK_le_lcs {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    minLcsK G k ≤ lcs G c :=
  Nat.sInf_le ⟨c, rfl⟩

/-- On a finite graph, every `k`-coloring `c` lower-bounds `maxScsK G k` by `scs G c`. -/
theorem scs_le_maxScsK [Finite V] {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    scs G c ≤ maxScsK G k :=
  le_csSup (scsSet_bddAbove G k) ⟨c, rfl⟩

/-- On a finite graph, every `k`-coloring `c` lower-bounds `maxLcsK G k` by `lcs G c`. -/
theorem lcs_le_maxLcsK [Finite V] {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    lcs G c ≤ maxLcsK G k :=
  le_csSup (lcsSet_bddAbove G k) ⟨c, rfl⟩

/-- Every `k`-colorable graph admits a `k`-coloring achieving `sudokuNumberK G k`. -/
theorem exists_coloring_scs_eq_sudokuNumberK {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    ∃ c : G.Coloring (Fin k), scs G c = sudokuNumberK G k := by
  obtain ⟨c₀⟩ := hc
  rw [sudokuNumberK_def]
  have hne : {m | ∃ c : G.Coloring (Fin k), scs G c = m}.Nonempty := ⟨scs G c₀, c₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every `k`-colorable graph admits a `k`-coloring achieving `minLcsK G k`. -/
theorem exists_coloring_lcs_eq_minLcsK {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    ∃ c : G.Coloring (Fin k), lcs G c = minLcsK G k := by
  obtain ⟨c₀⟩ := hc
  rw [minLcsK_def]
  have hne : {m | ∃ c : G.Coloring (Fin k), lcs G c = m}.Nonempty := ⟨lcs G c₀, c₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every finite `k`-colorable graph admits a `k`-coloring achieving `maxScsK G k`. -/
theorem exists_coloring_scs_eq_maxScsK [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : ∃ c : G.Coloring (Fin k), scs G c = maxScsK G k := by
  obtain ⟨c₀⟩ := hc
  rw [maxScsK_def]
  have hne : {m | ∃ c : G.Coloring (Fin k), scs G c = m}.Nonempty := ⟨scs G c₀, c₀, rfl⟩
  exact Nat.sSup_mem hne (scsSet_bddAbove G k)

/-- Every finite `k`-colorable graph admits a `k`-coloring achieving `maxLcsK G k`. -/
theorem exists_coloring_lcs_eq_maxLcsK [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : ∃ c : G.Coloring (Fin k), lcs G c = maxLcsK G k := by
  obtain ⟨c₀⟩ := hc
  rw [maxLcsK_def]
  have hne : {m | ∃ c : G.Coloring (Fin k), lcs G c = m}.Nonempty := ⟨lcs G c₀, c₀, rfl⟩
  exact Nat.sSup_mem hne (lcsSet_bddAbove G k)

/-- On a finite `k`-colorable graph, `sudokuNumberK G k ≤ minLcsK G k`. -/
theorem sudokuNumberK_le_minLcsK [Finite V] {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    sudokuNumberK G k ≤ minLcsK G k := by
  obtain ⟨c, hc_eq⟩ := exists_coloring_lcs_eq_minLcsK hc
  exact (sudokuNumberK_le_scs c).trans ((scs_le_lcs G c).trans hc_eq.le)

/-- On a finite `k`-colorable graph, `sudokuNumberK G k ≤ maxScsK G k`. -/
theorem sudokuNumberK_le_maxScsK [Finite V] {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    sudokuNumberK G k ≤ maxScsK G k := by
  obtain ⟨c⟩ := hc
  exact (sudokuNumberK_le_scs c).trans (scs_le_maxScsK c)

/-- On a finite `k`-colorable graph, `minLcsK G k ≤ maxLcsK G k`. -/
theorem minLcsK_le_maxLcsK [Finite V] {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    minLcsK G k ≤ maxLcsK G k := by
  obtain ⟨c⟩ := hc
  exact (minLcsK_le_lcs c).trans (lcs_le_maxLcsK c)

/-- On a finite `k`-colorable graph, `maxScsK G k ≤ maxLcsK G k`. -/
theorem maxScsK_le_maxLcsK [Finite V] {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) :
    maxScsK G k ≤ maxLcsK G k := by
  obtain ⟨c, hc_eq⟩ := exists_coloring_scs_eq_maxScsK hc
  exact hc_eq ▸ (scs_le_lcs G c).trans (lcs_le_maxLcsK c)

/-- On a finite graph, `maxLcsK G k ≤ Nat.card V` for every `k`. -/
theorem maxLcsK_le_card [Finite V] (G : SimpleGraph V) (k : ℕ) :
    maxLcsK G k ≤ Nat.card V := by
  by_cases hc : G.Colorable k
  · obtain ⟨c, hc_eq⟩ := exists_coloring_lcs_eq_maxLcsK hc
    exact hc_eq ▸ lcs_le_card G c
  · have hemp : {m | ∃ c : G.Coloring (Fin k), lcs G c = m} = ∅ := by
      ext m
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, _⟩
      exact hc ⟨c⟩
    rw [maxLcsK_def, hemp, csSup_empty]
    exact Nat.zero_le _

/-- Every determining set for a `k`-coloring of a finite graph upper-bounds `sudokuNumberK G k`. -/
theorem sudokuNumberK_le_of_isColoringDeterminingSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} {S : Set V} (hS : IsColoringDeterminingSet G c S) :
    sudokuNumberK G k ≤ S.ncard :=
  (sudokuNumberK_le_scs c).trans (scs_le_of_isColoringDeterminingSet hS)

/-- Lower-bound characterization of `sudokuNumberK G k` on finite `k`-colorable graphs. -/
theorem le_sudokuNumberK_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} (hc : G.Colorable k) :
    m ≤ sudokuNumberK G k ↔
      ∀ (c : G.Coloring (Fin k)) (S : Set V), IsColoringDeterminingSet G c S → m ≤ S.ncard := by
  refine ⟨fun hm c S hS ↦ hm.trans (sudokuNumberK_le_of_isColoringDeterminingSet hS), fun h ↦ ?_⟩
  obtain ⟨c, hc_eq⟩ := exists_coloring_scs_eq_sudokuNumberK hc
  obtain ⟨S, hS_eq, hScrit⟩ := exists_isCriticalSet_ncard_eq_scs G c
  exact (hS_eq.trans hc_eq) ▸ h c S hScrit.1

/-- At the chromatic number `k = G.chromaticNumber.toNat`, `sudokuNumberK G` coincides with
`sudokuNumber G` on every finite graph. -/
theorem sudokuNumberK_chromaticNumber_eq_sudokuNumber [Finite V] (G : SimpleGraph V) :
    sudokuNumberK G G.chromaticNumber.toNat = sudokuNumber G := by
  apply le_antisymm
  · obtain ⟨S, C₀, hncard, hC₀⟩ := exists_isSudokuColoring_ncard_eq_sudokuNumber G
    obtain ⟨c, rfl⟩ := isExtendableColoring_iff.mp hC₀.isExtendableColoring
    have hdet : IsColoringDeterminingSet G c S :=
      isColoringDeterminingSet_iff_isSudokuColoring.mpr hC₀
    exact hncard ▸ sudokuNumberK_le_of_isColoringDeterminingSet hdet
  · obtain ⟨c, hc_eq⟩ :=
      exists_coloring_scs_eq_sudokuNumberK G.colorable_chromaticNumber_of_fintype
    obtain ⟨S, hS_eq, hScrit⟩ := exists_isCriticalSet_ncard_eq_scs G c
    have hsud : IsSudokuColoring G (c.induce S) :=
      isColoringDeterminingSet_iff_isSudokuColoring.mp hScrit.1
    exact (sudokuNumber_le S.toFinite hsud).trans (hS_eq.trans hc_eq).le

private lemma scsImage_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    {m | ∃ c : G.Coloring (Fin k), scs G c = m} =
    {m | ∃ d : H.Coloring (Fin k), scs H d = m} := by
  ext m
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨coloringCongr e (Equiv.refl _) c, Iso.scs_eq e (Equiv.refl _) c⟩
  · rintro ⟨d, rfl⟩
    exact ⟨coloringCongr e.symm (Equiv.refl _) d, Iso.scs_eq e.symm (Equiv.refl _) d⟩

private lemma lcsImage_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    {m | ∃ c : G.Coloring (Fin k), lcs G c = m} =
    {m | ∃ d : H.Coloring (Fin k), lcs H d = m} := by
  ext m
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨coloringCongr e (Equiv.refl _) c, Iso.lcs_eq e (Equiv.refl _) c⟩
  · rintro ⟨d, rfl⟩
    exact ⟨coloringCongr e.symm (Equiv.refl _) d, Iso.lcs_eq e.symm (Equiv.refl _) d⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.sudokuNumberK`. -/
theorem Iso.sudokuNumberK_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    sudokuNumberK G k = sudokuNumberK H k := by
  rw [sudokuNumberK_def, sudokuNumberK_def, scsImage_congr e k]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minLcsK`. -/
theorem Iso.minLcsK_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    minLcsK G k = minLcsK H k := by
  rw [minLcsK_def, minLcsK_def, lcsImage_congr e k]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxScsK`. -/
theorem Iso.maxScsK_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    maxScsK G k = maxScsK H k := by
  rw [maxScsK_def, maxScsK_def, scsImage_congr e k]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxLcsK`. -/
theorem Iso.maxLcsK_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    maxLcsK G k = maxLcsK H k := by
  rw [maxLcsK_def, maxLcsK_def, lcsImage_congr e k]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minLcs`. -/
theorem Iso.minLcs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minLcs G = minLcs H := by
  rw [minLcs_def, minLcs_def, congrArg ENat.toNat (chromaticNumber_congr e), Iso.minLcsK_eq e]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxScs`. -/
theorem Iso.maxScs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxScs G = maxScs H := by
  rw [maxScs_def, maxScs_def, congrArg ENat.toNat (chromaticNumber_congr e), Iso.maxScsK_eq e]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.maxLcs`. -/
theorem Iso.maxLcs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxLcs G = maxLcs H := by
  rw [maxLcs_def, maxLcs_def, congrArg ENat.toNat (chromaticNumber_congr e), Iso.maxLcsK_eq e]

end GraphParameters

/-! ### 5. Disjoint-Union Additivity -/

section SumAdditivity

variable {V W α : Type*}

private lemma sum_set_decomp (S : Set (V ⊕ W)) :
    S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
  ext x
  cases x <;> simp

private lemma ncard_sum_decomp [Finite V] [Finite W] (S : Set (V ⊕ W)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  conv_lhs => rw [sum_set_decomp S]
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- A subset `S` of `V ⊕ W` is a determining set for `cG.sum cH` on `G ⊕g H` if and only if its
left and right preimages are determining sets for `cG` on `G` and `cH` on `H`. -/
theorem isColoringDeterminingSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring α) (cH : H.Coloring α) (S : Set (V ⊕ W)) :
    IsColoringDeterminingSet (G ⊕g H) (cG.sum cH) S ↔
      IsColoringDeterminingSet G cG (Sum.inl ⁻¹' S) ∧
        IsColoringDeterminingSet H cH (Sum.inr ⁻¹' S) := by
  constructor
  · intro hS
    refine ⟨fun cG' hcG' ↦ ?_, fun cH' hcH' ↦ ?_⟩
    · have heq : cG'.sum cH = cG.sum cH := hS (cG'.sum cH) fun x hx ↦ by
        cases x with
        | inl v => exact hcG' v hx
        | inr w => rfl
      simpa [Coloring.sumLeft_sum] using congrArg Coloring.sumLeft heq
    · have heq : cG.sum cH' = cG.sum cH := hS (cG.sum cH') fun x hx ↦ by
        cases x with
        | inl v => rfl
        | inr w => exact hcH' w hx
      simpa [Coloring.sumRight_sum] using congrArg Coloring.sumRight heq
  · rintro ⟨hG, hH⟩ c' hc'
    have hL : c'.sumLeft = cG := hG c'.sumLeft fun v hv ↦ hc' (Sum.inl v) hv
    have hR : c'.sumRight = cH := hH c'.sumRight fun w hw ↦ hc' (Sum.inr w) hw
    rw [← Coloring.sum_sumLeft_sumRight c', hL, hR]

/-- A subset `S` of `V ⊕ W` is a critical set for `cG.sum cH` on `G ⊕g H` if and only if its
left and right preimages are critical sets for `cG` on `G` and `cH` on `H`. -/
theorem isCriticalSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} (cG : G.Coloring α)
    (cH : H.Coloring α) (S : Set (V ⊕ W)) :
    IsCriticalSet (G ⊕g H) (cG.sum cH) S ↔
      IsCriticalSet G cG (Sum.inl ⁻¹' S) ∧ IsCriticalSet H cH (Sum.inr ⁻¹' S) := by
  constructor
  · intro hcrit
    obtain ⟨hGdet, hHdet⟩ := (isColoringDeterminingSet_sum_iff cG cH S).mp hcrit.1
    refine ⟨⟨hGdet, fun S₁ hS₁ hdet₁ ↦ ?_⟩, ⟨hHdet, fun S₂ hS₂ hdet₂ ↦ ?_⟩⟩
    · let S' : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' (Sum.inr ⁻¹' S)
      have hS'L : Sum.inl ⁻¹' S' = S₁ := by ext v; simp [S']
      have hS'R : Sum.inr ⁻¹' S' = Sum.inr ⁻¹' S := by ext w; simp [S']
      have hssub : S' ⊂ S := by
        refine ⟨?_, fun hsub ↦ ?_⟩
        · rintro _ (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact hS₁.1 hv
          · exact hw
        · obtain ⟨v, hvS, hv1⟩ := Set.exists_of_ssubset hS₁
          have hv' : Sum.inl v ∈ S' := hsub hvS
          rw [← hS'L] at hv1
          exact hv1 hv'
      exact hcrit.2 S' hssub
        ((isColoringDeterminingSet_sum_iff cG cH S').mpr ⟨hS'L ▸ hdet₁, hS'R ▸ hHdet⟩)
    · let S' : Set (V ⊕ W) := Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' S₂
      have hS'L : Sum.inl ⁻¹' S' = Sum.inl ⁻¹' S := by ext v; simp [S']
      have hS'R : Sum.inr ⁻¹' S' = S₂ := by ext w; simp [S']
      have hssub : S' ⊂ S := by
        refine ⟨?_, fun hsub ↦ ?_⟩
        · rintro _ (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact hv
          · exact hS₂.1 hw
        · obtain ⟨w, hwS, hw2⟩ := Set.exists_of_ssubset hS₂
          have hw' : Sum.inr w ∈ S' := hsub hwS
          rw [← hS'R] at hw2
          exact hw2 hw'
      exact hcrit.2 S' hssub
        ((isColoringDeterminingSet_sum_iff cG cH S').mpr ⟨hS'L ▸ hGdet, hS'R ▸ hdet₂⟩)
  · rintro ⟨hG, hH⟩
    refine ⟨(isColoringDeterminingSet_sum_iff cG cH S).mpr ⟨hG.1, hH.1⟩, fun S' hS' hdet' ↦ ?_⟩
    obtain ⟨hLdet, hRdet⟩ := (isColoringDeterminingSet_sum_iff cG cH S').mp hdet'
    obtain ⟨x, hxS, hxS'⟩ := Set.exists_of_ssubset hS'
    cases x with
    | inl v =>
      have hssub : Sum.inl ⁻¹' S' ⊂ Sum.inl ⁻¹' S :=
        ⟨Set.preimage_mono hS'.1, fun h ↦ hxS' (h hxS)⟩
      exact hG.2 _ hssub hLdet
    | inr w =>
      have hssub : Sum.inr ⁻¹' S' ⊂ Sum.inr ⁻¹' S :=
        ⟨Set.preimage_mono hS'.1, fun h ↦ hxS' (h hxS)⟩
      exact hH.2 _ hssub hRdet

/-- `PaperLib.SimpleGraph.scs` is additive on disjoint unions of finite graphs. -/
theorem scs_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring α) (cH : H.Coloring α) :
    scs (G ⊕g H) (cG.sum cH) = scs G cG + scs H cH := by
  apply le_antisymm
  · obtain ⟨S₁, h1card, h1crit⟩ := exists_isCriticalSet_ncard_eq_scs G cG
    obtain ⟨S₂, h2card, h2crit⟩ := exists_isCriticalSet_ncard_eq_scs H cH
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hL : Sum.inl ⁻¹' S = S₁ := by ext v; simp [S]
    have hR : Sum.inr ⁻¹' S = S₂ := by ext w; simp [S]
    have hcrit : IsCriticalSet (G ⊕g H) (cG.sum cH) S :=
      (isCriticalSet_sum_iff cG cH S).mpr ⟨hL ▸ h1crit, hR ▸ h2crit⟩
    have hcard : S.ncard = scs G cG + scs H cH := by
      rw [ncard_sum_decomp S, hL, hR, h1card, h2card]
    exact hcard ▸ scs_le_of_isCriticalSet S.toFinite hcrit
  · obtain ⟨S, hScard, hScrit⟩ := exists_isCriticalSet_ncard_eq_scs (G ⊕g H) (cG.sum cH)
    obtain ⟨hLcrit, hRcrit⟩ := (isCriticalSet_sum_iff cG cH S).mp hScrit
    have hle := Nat.add_le_add (scs_le_of_isCriticalSet (Sum.inl ⁻¹' S).toFinite hLcrit)
      (scs_le_of_isCriticalSet (Sum.inr ⁻¹' S).toFinite hRcrit)
    rwa [← ncard_sum_decomp S, hScard] at hle

/-- `PaperLib.SimpleGraph.lcs` is additive on disjoint unions of finite graphs. -/
theorem lcs_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring α) (cH : H.Coloring α) :
    lcs (G ⊕g H) (cG.sum cH) = lcs G cG + lcs H cH := by
  apply le_antisymm
  · obtain ⟨S, hScard, hScrit⟩ := exists_isCriticalSet_ncard_eq_lcs (G ⊕g H) (cG.sum cH)
    obtain ⟨hLcrit, hRcrit⟩ := (isCriticalSet_sum_iff cG cH S).mp hScrit
    have hle := Nat.add_le_add (le_lcs_of_isCriticalSet hLcrit) (le_lcs_of_isCriticalSet hRcrit)
    rwa [← ncard_sum_decomp S, hScard] at hle
  · obtain ⟨S₁, h1card, h1crit⟩ := exists_isCriticalSet_ncard_eq_lcs G cG
    obtain ⟨S₂, h2card, h2crit⟩ := exists_isCriticalSet_ncard_eq_lcs H cH
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hL : Sum.inl ⁻¹' S = S₁ := by ext v; simp [S]
    have hR : Sum.inr ⁻¹' S = S₂ := by ext w; simp [S]
    have hcrit : IsCriticalSet (G ⊕g H) (cG.sum cH) S :=
      (isCriticalSet_sum_iff cG cH S).mpr ⟨hL ▸ h1crit, hR ▸ h2crit⟩
    have hcard : S.ncard = lcs G cG + lcs H cH := by
      rw [ncard_sum_decomp S, hL, hR, h1card, h2card]
    exact hcard ▸ le_lcs_of_isCriticalSet hcrit

/-- `PaperLib.SimpleGraph.sudokuNumberK` is additive on disjoint unions of finite `k`-colorable
graphs. -/
theorem sudokuNumberK_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    sudokuNumberK (G ⊕g H) k = sudokuNumberK G k + sudokuNumberK H k := by
  apply le_antisymm
  · obtain ⟨cG, hcG⟩ := exists_coloring_scs_eq_sudokuNumberK hG
    obtain ⟨cH, hcH⟩ := exists_coloring_scs_eq_sudokuNumberK hH
    have hle := sudokuNumberK_le_scs (cG.sum cH)
    rwa [scs_sum, hcG, hcH] at hle
  · obtain ⟨c, hc⟩ := exists_coloring_scs_eq_sudokuNumberK (colorable_sum.mpr ⟨hG, hH⟩)
    have hle := Nat.add_le_add (sudokuNumberK_le_scs c.sumLeft) (sudokuNumberK_le_scs c.sumRight)
    rwa [← scs_sum, Coloring.sum_sumLeft_sumRight, hc] at hle

/-- `PaperLib.SimpleGraph.minLcsK` is additive on disjoint unions of finite `k`-colorable graphs. -/
theorem minLcsK_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    minLcsK (G ⊕g H) k = minLcsK G k + minLcsK H k := by
  apply le_antisymm
  · obtain ⟨cG, hcG⟩ := exists_coloring_lcs_eq_minLcsK hG
    obtain ⟨cH, hcH⟩ := exists_coloring_lcs_eq_minLcsK hH
    have hle := minLcsK_le_lcs (cG.sum cH)
    rwa [lcs_sum, hcG, hcH] at hle
  · obtain ⟨c, hc⟩ := exists_coloring_lcs_eq_minLcsK (colorable_sum.mpr ⟨hG, hH⟩)
    have hle := Nat.add_le_add (minLcsK_le_lcs c.sumLeft) (minLcsK_le_lcs c.sumRight)
    rwa [← lcs_sum, Coloring.sum_sumLeft_sumRight, hc] at hle

/-- `PaperLib.SimpleGraph.maxScsK` is additive on disjoint unions of finite `k`-colorable graphs. -/
theorem maxScsK_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    maxScsK (G ⊕g H) k = maxScsK G k + maxScsK H k := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_coloring_scs_eq_maxScsK (colorable_sum.mpr ⟨hG, hH⟩)
    have hle := Nat.add_le_add (scs_le_maxScsK c.sumLeft) (scs_le_maxScsK c.sumRight)
    rwa [← scs_sum, Coloring.sum_sumLeft_sumRight, hc] at hle
  · obtain ⟨cG, hcG⟩ := exists_coloring_scs_eq_maxScsK hG
    obtain ⟨cH, hcH⟩ := exists_coloring_scs_eq_maxScsK hH
    have hle := scs_le_maxScsK (cG.sum cH)
    rwa [scs_sum, hcG, hcH] at hle

/-- `PaperLib.SimpleGraph.maxLcsK` is additive on disjoint unions of finite `k`-colorable graphs. -/
theorem maxLcsK_sum [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    maxLcsK (G ⊕g H) k = maxLcsK G k + maxLcsK H k := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_coloring_lcs_eq_maxLcsK (colorable_sum.mpr ⟨hG, hH⟩)
    have hle := Nat.add_le_add (lcs_le_maxLcsK c.sumLeft) (lcs_le_maxLcsK c.sumRight)
    rwa [← lcs_sum, Coloring.sum_sumLeft_sumRight, hc] at hle
  · obtain ⟨cG, hcG⟩ := exists_coloring_lcs_eq_maxLcsK hG
    obtain ⟨cH, hcH⟩ := exists_coloring_lcs_eq_maxLcsK hH
    have hle := lcs_le_maxLcsK (cG.sum cH)
    rwa [lcs_sum, hcG, hcH] at hle

end SumAdditivity

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- Concrete witness on `K₃`: every `3`-coloring has `scs = lcs = 2`, and all chromatic
critical-set parameters of `⊤ : SimpleGraph (Fin 3)` equal `2`. -/
theorem criticalSet_params_top_fin_three :
    Nontrivial (Fin 3) ∧
      sudokuNumberK (⊤ : SimpleGraph (Fin 3)) 3 = 2 ∧
      minLcs (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      maxScs (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      maxLcs (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hchi : (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    simp [chromaticNumber_top]
  have hcol : (⊤ : SimpleGraph (Fin 3)).Colorable 3 := ⟨(⊤ : SimpleGraph (Fin 3)).selfColoring⟩
  have hfixed : ∀ (c : (⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3)) (v : Fin 3),
      IsFixedVertex (⊤ : SimpleGraph (Fin 3)) c v := by
    intro c v a ha
    have hinj : Function.Injective c := Hom.injective_of_top_hom c
    have hsurj : Function.Surjective c := Finite.injective_iff_surjective.mp hinj
    obtain ⟨u, rfl⟩ := hsurj a
    exact ⟨u, fun hvu ↦ ha (congrArg c hvu.symm), rfl⟩
  have hscs_lcs : ∀ c : (⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3),
      scs (⊤ : SimpleGraph (Fin 3)) c = 2 ∧ lcs (⊤ : SimpleGraph (Fin 3)) c = 2 := by
    intro c
    have hlcs_lt : lcs (⊤ : SimpleGraph (Fin 3)) c < 3 := by
      have hI : (⊤ : SimpleGraph (Fin 3)).IsIndepSet ({(0 : Fin 3)} : Set (Fin 3)) :=
        fun x hx y hy hne ↦
          (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
      have hdet := isColoringDeterminingSet_compl_of_isIndepSet_isFixedVertex hI fun u hu ↦
        (Set.mem_singleton_iff.mp hu) ▸ hfixed c 0
      have hssub : ({(0 : Fin 3)} : Set (Fin 3))ᶜ ⊂ Set.univ :=
        ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ by
          have : (0 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := h ▸ Set.mem_univ 0
          exact this rfl⟩
      simpa using lcs_lt_card_of_isColoringDeterminingSet_ssubset hssub hdet
    have hscs_ge : 2 ≤ scs (⊤ : SimpleGraph (Fin 3)) c := by
      have h1 : sudokuNumber (⊤ : SimpleGraph (Fin 3)) = 2 := sudokuNumber_top_fin_three
      have h2 := sudokuNumberK_chromaticNumber_eq_sudokuNumber (⊤ : SimpleGraph (Fin 3))
      rw [hchi, h1] at h2
      exact h2 ▸ sudokuNumberK_le_scs c
    have hle := scs_le_lcs (⊤ : SimpleGraph (Fin 3)) c
    omega
  have hsud : sudokuNumberK (⊤ : SimpleGraph (Fin 3)) 3 = 2 := by
    obtain ⟨c, hc⟩ := exists_coloring_scs_eq_sudokuNumberK hcol
    rw [← hc, (hscs_lcs c).1]
  have hminLcs : minLcs (⊤ : SimpleGraph (Fin 3)) = 2 := by
    rw [minLcs_def, hchi]
    obtain ⟨c, hc⟩ := exists_coloring_lcs_eq_minLcsK hcol
    rw [← hc, (hscs_lcs c).2]
  have hmaxScs : maxScs (⊤ : SimpleGraph (Fin 3)) = 2 := by
    rw [maxScs_def, hchi]
    obtain ⟨c, hc⟩ := exists_coloring_scs_eq_maxScsK hcol
    rw [← hc, (hscs_lcs c).1]
  have hmaxLcs : maxLcs (⊤ : SimpleGraph (Fin 3)) = 2 := by
    rw [maxLcs_def, hchi]
    obtain ⟨c, hc⟩ := exists_coloring_lcs_eq_maxLcsK hcol
    rw [← hc, (hscs_lcs c).2]
  exact ⟨inferInstance, hsud, hminLcs, hmaxScs, hmaxLcs⟩

/-- Concrete witness on `C₄` with `3` colors: the `3`-coloring `0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 2` has
an independent fixed-vertex set `{0, 2}` and non-fixed vertices `1, 3`, giving `scs = 2`, while a
`2`-color coloring viewed in `Fin 3` has no fixed vertices and `scs = 4`, witnessing
`sudokuNumberK (cycleGraph 4) 3 ≤ 2 < 4 = maxScsK (cycleGraph 4) 3`. -/
theorem criticalSet_params_cycleGraph_four_three :
    Nontrivial (Fin 4) ∧
      sudokuNumberK (cycleGraph 4) 3 ≤ 2 ∧
      maxScsK (cycleGraph 4) 3 = 4 := by
  let c₁ : (cycleGraph 4).Coloring (Fin 3) :=
    Coloring.mk (fun u : Fin 4 ↦ match u with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2)
      fun {u v} huv ↦ by
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  let c₂ : (cycleGraph 4).Coloring (Fin 3) :=
    Coloring.mk (fun u : Fin 4 ↦ match u with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1)
      fun {u v} huv ↦ by
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  have hI : (cycleGraph 4).IsIndepSet ({(0 : Fin 4), 2} : Set (Fin 4)) := by
    intro u hu v hv _ huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd huv (by decide)
  have hfix : ∀ v ∈ ({(0 : Fin 4), 2} : Set (Fin 4)), IsFixedVertex (cycleGraph 4) c₁ v := by
    intro v hv a ha
    rcases hv with rfl | rfl
    · fin_cases a
      · exact (ha rfl).elim
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
    · fin_cases a
      · exact (ha rfl).elim
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
  have hdet : IsColoringDeterminingSet (cycleGraph 4) c₁ ({(0 : Fin 4), 2} : Set (Fin 4))ᶜ :=
    isColoringDeterminingSet_compl_of_isIndepSet_isFixedVertex hI hfix
  have hcard1 : ({(0 : Fin 4), 2} : Set (Fin 4))ᶜ.ncard = 2 := by
    have hset : ({(0 : Fin 4), 2} : Set (Fin 4))ᶜ = ({(1 : Fin 4), 3} : Set (Fin 4)) := by
      ext v
      fin_cases v <;> decide
    rw [hset, Set.ncard_pair (by decide)]
  have hsud_le : sudokuNumberK (cycleGraph 4) 3 ≤ 2 :=
    hcard1 ▸ sudokuNumberK_le_of_isColoringDeterminingSet hdet
  have hnofix : ∀ v : Fin 4, ¬ IsFixedVertex (cycleGraph 4) c₂ v := by
    intro v hv
    have hne : (2 : Fin 3) ≠ c₂ v := by fin_cases v <;> decide
    obtain ⟨u, _, hcu⟩ := hv 2 hne
    fin_cases u <;> exact absurd hcu (by decide)
  have hscs2 : scs (cycleGraph 4) c₂ = 4 := by
    simpa using (scs_eq_card_iff_forall_not_isFixedVertex (cycleGraph 4) c₂).mpr hnofix
  have hmax_eq : maxScsK (cycleGraph 4) 3 = 4 := by
    apply le_antisymm
    · have hle := maxScsK_le_maxLcsK (G := cycleGraph 4) ⟨c₂⟩
      have hcard := maxLcsK_le_card (cycleGraph 4) 3
      simpa using hle.trans hcard
    · exact hscs2.ge.trans (scs_le_maxScsK c₂)
  exact ⟨inferInstance, hsud_le, hmax_eq⟩

end Witnesses

end PaperLib.SimpleGraph
