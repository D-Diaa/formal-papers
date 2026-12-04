module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Cardinal Graph Invariants and Comparability Graph Perfection

This module develops cardinal-valued clique, independence, chromatic, and domination numbers on
arbitrary simple graphs (finite or infinite) together with the comparability graph of a preorder and
Mirsky's dual theorem establishing that every comparability graph of a preorder is Berge-perfect and
has chromatic number equal to its maximum chain size, under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.cliqueCardinal`, `PaperLib.SimpleGraph.indepCardinal`,
  `PaperLib.SimpleGraph.chromaticCardinal`, `PaperLib.SimpleGraph.dominationCardinal`:
  cardinal-valued clique, independence, chromatic, and domination invariants of `G : SimpleGraph V`.
* `PaperLib.Preorder.comparabilityGraph`: comparability graph of a preorder `(P, ≤)`, with distinct
  vertices adjacent when `x ≤ y ∨ y ≤ x`.
* `PaperLib.Preorder.comparabilityGraphInduceIso`: canonical isomorphism between
  `comparabilityGraph S` and `(comparabilityGraph P).induce S`.

## Main results

* `PaperLib.SimpleGraph.cliqueCardinal_lt_aleph0_iff`,
  `PaperLib.SimpleGraph.indepCardinal_lt_aleph0_iff`,
  `PaperLib.SimpleGraph.chromaticCardinal_lt_aleph0_iff`,
  `PaperLib.SimpleGraph.cliqueCardinal_le_aleph0_iff`,
  `PaperLib.SimpleGraph.chromaticCardinal_le_aleph0_iff`,
  `PaperLib.SimpleGraph.dominationCardinal_eq_one_iff`: finiteness, countability, and
  singleton-domination characterizations.
* `PaperLib.SimpleGraph.cliqueCardinal_le_chromaticCardinal`,
  `PaperLib.SimpleGraph.indepCardinal_eq_cliqueCardinal_compl`: fundamental cardinal relations.
* `PaperLib.Preorder.colorable_comparabilityGraph_of_forall_isChain_card_le`: Mirsky's dual
  chain-height coloring theorem for preorders of bounded finite chain size.
* `PaperLib.Preorder.isPerfect_comparabilityGraph`: every comparability graph of a preorder is
  Berge-perfect (`_root_.SimpleGraph.IsPerfect`).
* `PaperLib.Preorder.invariants_comparabilityGraph_of_max_isChain`: for a preorder `P` whose finite
  chains have maximum cardinality `m ≥ 1`, `cliqueCardinal = chromaticCardinal = m` and
  `chromaticNumber = cliqueNum = m`.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Vol. 173, Springer Berlin Heidelberg
  (2025), `doi:10.1007/978-3-662-70107-2`.
* L. Mirsky, "A Dual of Dilworth's Decomposition Theorem", *The American Mathematical Monthly*
  **78**:8 (1971), 876–877, `doi:10.1080/00029890.1971.11992886`.

## Tags

cardinal invariants, clique number, chromatic number, domination number, comparability graph,
perfect graph, Mirsky theorem
-/

public section

open Cardinal

namespace PaperLib

/-! ### 1. Cardinal-Valued Graph Invariants -/

namespace SimpleGraph

section CardinalInvariants

universe u
variable {V W : Type u} (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)

/-- The cardinal clique number `ω(G)` of `G : SimpleGraph V`: the supremum of `#S` over all cliques
`S : Set V` of `G`. -/
@[expose] noncomputable def cliqueCardinal : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ S : Set V, G.IsClique S ∧ #S = κ}

/-- Definitional expansion of `PaperLib.SimpleGraph.cliqueCardinal`. -/
lemma cliqueCardinal_def :
    cliqueCardinal G = sSup {κ : Cardinal.{u} | ∃ S : Set V, G.IsClique S ∧ #S = κ} := rfl

private lemma bddAbove_cliqueCardinal_set :
    BddAbove {κ : Cardinal.{u} | ∃ S : Set V, G.IsClique S ∧ #S = κ} :=
  ⟨#V, fun _ ⟨S, _, hκ⟩ ↦ hκ ▸ Cardinal.mk_subtype_le (· ∈ S)⟩

private lemma nonempty_cliqueCardinal_set :
    {κ : Cardinal.{u} | ∃ S : Set V, G.IsClique S ∧ #S = κ}.Nonempty :=
  ⟨0, ∅, _root_.SimpleGraph.isClique_empty, by simp⟩

variable {G H}

/-- Every clique `S : Set V` of `G` has cardinality `#S ≤ cliqueCardinal G`. -/
theorem le_cliqueCardinal_of_isClique {S : Set V} (hS : G.IsClique S) :
    #S ≤ cliqueCardinal G :=
  le_csSup (bddAbove_cliqueCardinal_set G) ⟨S, hS, rfl⟩

/-- Every finite `n`-clique of `G` witnesses `(n : Cardinal) ≤ cliqueCardinal G`. -/
theorem natCast_le_cliqueCardinal_of_isNClique {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    (n : Cardinal.{u}) ≤ cliqueCardinal G := by
  have hle := le_cliqueCardinal_of_isClique hs.isClique
  simpa [hs.card_eq] using hle

/-- Upper bound characterization `cliqueCardinal G ≤ κ`. -/
theorem cliqueCardinal_le_iff {κ : Cardinal.{u}} :
    cliqueCardinal G ≤ κ ↔ ∀ S : Set V, G.IsClique S → #S ≤ κ :=
  ⟨fun h _ hS ↦ (le_cliqueCardinal_of_isClique hS).trans h,
   fun h ↦ csSup_le (nonempty_cliqueCardinal_set G) fun _ ⟨S, hS, hκ⟩ ↦ hκ ▸ h S hS⟩

/-- `cliqueCardinal G < ℵ₀` if and only if `G` is `(n + 1)`-clique-free for some `n : ℕ`. -/
theorem cliqueCardinal_lt_aleph0_iff :
    cliqueCardinal G < ℵ₀ ↔ ∃ n : ℕ, G.CliqueFree (n + 1) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hcf⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    refine ⟨n, fun s hs ↦ ?_⟩
    have hle := natCast_le_cliqueCardinal_of_isNClique hs
    rw [hn, Nat.cast_le] at hle
    omega
  · refine lt_of_le_of_lt (cliqueCardinal_le_iff.mpr fun S hS ↦ ?_)
      (Cardinal.natCast_lt_aleph0 (n := n))
    by_cases hfin : S.Finite
    · have hcard : hfin.toFinset.card ≤ n := by
        by_contra hgt
        push Not at hgt
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        refine hcf t ⟨fun x hx y hy hxy ↦ hS ?_ ?_ hxy, ht_card⟩
        · exact hfin.mem_toFinset.mp (ht_sub hx)
        · exact hfin.mem_toFinset.mp (ht_sub hy)
      have hmk : #S = (hfin.toFinset.card : Cardinal.{u}) :=
        (congrArg (fun X : Set V ↦ #X) hfin.coe_toFinset.symm).trans
          Cardinal.mk_coe_finset
      rw [hmk, Nat.cast_le]
      exact hcard
    · exfalso
      have hinf : S.Infinite := hfin
      obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq (n + 1)
      exact hcf t ⟨fun x hx y hy hxy ↦ hS (ht_sub hx) (ht_sub hy) hxy, ht_card⟩

/-- When `G` is `(n + 1)`-clique-free, `cliqueCardinal G` coincides with `(G.cliqueNum : Cardinal)`.
-/
theorem cliqueCardinal_eq_natCast_cliqueNum_of_cliqueFree {n : ℕ} (hcf : G.CliqueFree (n + 1)) :
    cliqueCardinal G = (G.cliqueNum : Cardinal.{u}) := by
  have hbdd : BddAbove {k : ℕ | ∃ s : Finset V, G.IsNClique k s} := by
    refine ⟨n, fun k ⟨s, hs⟩ ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨t, ht_sub, ht_card⟩ :=
      Finset.exists_subset_card_eq (hs.card_eq ▸ Nat.succ_le_of_lt hgt)
    exact hcf t ⟨fun x hx y hy hxy ↦ hs.isClique (ht_sub hx) (ht_sub hy) hxy, ht_card⟩
  apply le_antisymm
  · refine cliqueCardinal_le_iff.mpr fun S hS ↦ ?_
    have hfin : S.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      exact hcf t ⟨fun x hx y hy hxy ↦ hS (ht_sub hx) (ht_sub hy) hxy, ht_card⟩
    have hcl : G.IsNClique hfin.toFinset.card hfin.toFinset := by
      refine ⟨?_, rfl⟩
      rwa [hfin.coe_toFinset]
    have hle : hfin.toFinset.card ≤ G.cliqueNum := le_csSup hbdd ⟨hfin.toFinset, hcl⟩
    have hmk : #S = (hfin.toFinset.card : Cardinal.{u}) :=
      (congrArg (fun X : Set V ↦ #X) hfin.coe_toFinset.symm).trans
        Cardinal.mk_coe_finset
    rw [hmk, Nat.cast_le]
    exact hle
  · by_cases hzero : G.cliqueNum = 0
    · simp [hzero]
    · have hne : {k : ℕ | ∃ s : Finset V, G.IsNClique k s}.Nonempty := ⟨0, ∅, by simp⟩
      obtain ⟨s, hs⟩ := Nat.sSup_mem hne hbdd
      exact natCast_le_cliqueCardinal_of_isNClique hs

/-- `cliqueCardinal G ≤ ℵ₀` if and only if every clique `S : Set V` of `G` is countable. -/
theorem cliqueCardinal_le_aleph0_iff :
    cliqueCardinal G ≤ ℵ₀ ↔ ∀ S : Set V, G.IsClique S → S.Countable := by
  rw [cliqueCardinal_le_iff]
  exact forall₂_congr fun S _ ↦ Cardinal.le_aleph0_iff_set_countable

/-- Graph isomorphism preserves `cliqueCardinal`. -/
theorem Iso.cliqueCardinal_eq (e : G ≃g H) : cliqueCardinal G = cliqueCardinal H := by
  apply le_antisymm
  · refine cliqueCardinal_le_iff.mpr fun S hS ↦ ?_
    have hcl : H.IsClique (e '' S) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact e.map_adj_iff.mpr (hS hx hy fun h ↦ hne (congrArg e h))
    have hmk : #(e '' S) = #S := Cardinal.mk_image_eq e.injective
    exact hmk ▸ le_cliqueCardinal_of_isClique hcl
  · refine cliqueCardinal_le_iff.mpr fun T hT ↦ ?_
    have hcl : G.IsClique (e.symm '' T) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact e.symm.map_adj_iff.mpr (hT hx hy fun h ↦ hne (congrArg e.symm h))
    have hmk : #(e.symm '' T) = #T := Cardinal.mk_image_eq e.symm.injective
    exact hmk ▸ le_cliqueCardinal_of_isClique hcl

variable (G) in
/-- The cardinal independence number `α(G)` of `G : SimpleGraph V`: the supremum of `#S` over all
independent sets `S : Set V` of `G`. -/
@[expose] noncomputable def indepCardinal : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ S : Set V, G.IsIndepSet S ∧ #S = κ}

variable (G) in
/-- Definitional expansion of `PaperLib.SimpleGraph.indepCardinal`. -/
lemma indepCardinal_def :
    indepCardinal G = sSup {κ : Cardinal.{u} | ∃ S : Set V, G.IsIndepSet S ∧ #S = κ} := rfl

private lemma isIndepSet_iff_isClique_compl {S : Set V} :
    G.IsIndepSet S ↔ Gᶜ.IsClique S := by
  simp only [_root_.SimpleGraph.isIndepSet_iff, _root_.SimpleGraph.isClique_iff, Set.Pairwise,
    _root_.SimpleGraph.compl_adj]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hne ↦ ⟨hne, h hne⟩, fun h hne ↦ (h hne).2⟩

variable (G) in
/-- `indepCardinal G` equals the clique cardinal `cliqueCardinal Gᶜ` of the complement graph. -/
theorem indepCardinal_eq_cliqueCardinal_compl : indepCardinal G = cliqueCardinal Gᶜ := by
  simp only [indepCardinal, cliqueCardinal, isIndepSet_iff_isClique_compl]

/-- Every independent set `S : Set V` of `G` has cardinality `#S ≤ indepCardinal G`. -/
theorem le_indepCardinal_of_isIndepSet {S : Set V} (hS : G.IsIndepSet S) :
    #S ≤ indepCardinal G := by
  rw [indepCardinal_eq_cliqueCardinal_compl]
  exact le_cliqueCardinal_of_isClique (isIndepSet_iff_isClique_compl.mp hS)

/-- Upper bound characterization `indepCardinal G ≤ κ`. -/
theorem indepCardinal_le_iff {κ : Cardinal.{u}} :
    indepCardinal G ≤ κ ↔ ∀ S : Set V, G.IsIndepSet S → #S ≤ κ := by
  rw [indepCardinal_eq_cliqueCardinal_compl, cliqueCardinal_le_iff]
  exact forall_congr' fun S ↦ imp_congr_left isIndepSet_iff_isClique_compl.symm

/-- `indepCardinal G < ℵ₀` if and only if `Gᶜ` is `(n + 1)`-clique-free for some `n : ℕ`. -/
theorem indepCardinal_lt_aleph0_iff :
    indepCardinal G < ℵ₀ ↔ ∃ n : ℕ, Gᶜ.CliqueFree (n + 1) := by
  rw [indepCardinal_eq_cliqueCardinal_compl, cliqueCardinal_lt_aleph0_iff]

/-- Graph isomorphism preserves `indepCardinal`. -/
theorem Iso.indepCardinal_eq (e : G ≃g H) : indepCardinal G = indepCardinal H := by
  apply le_antisymm
  · refine indepCardinal_le_iff.mpr fun S hS ↦ ?_
    have hind : H.IsIndepSet (e '' S) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact hS hx hy (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
    have hmk : #(e '' S) = #S := Cardinal.mk_image_eq e.injective
    exact hmk ▸ le_indepCardinal_of_isIndepSet hind
  · refine indepCardinal_le_iff.mpr fun T hT ↦ ?_
    have hind : G.IsIndepSet (e.symm '' T) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact hT hx hy (fun h ↦ hne (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)
    have hmk : #(e.symm '' T) = #T := Cardinal.mk_image_eq e.symm.injective
    exact hmk ▸ le_indepCardinal_of_isIndepSet hind

variable (G) in
/-- The cardinal chromatic number `χ(G)` of `G : SimpleGraph V`: the infimum of `#C` over all color
types `C : Type u` admitting a proper coloring `G.Coloring C`. -/
@[expose] noncomputable def chromaticCardinal : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ C : Type u, Nonempty (G.Coloring C) ∧ #C = κ}

variable (G) in
/-- Definitional expansion of `PaperLib.SimpleGraph.chromaticCardinal`. -/
lemma chromaticCardinal_def :
    chromaticCardinal G =
      sInf {κ : Cardinal.{u} | ∃ C : Type u, Nonempty (G.Coloring C) ∧ #C = κ} :=
  rfl

variable (G) in
private lemma nonempty_chromaticCardinal_set :
    {κ : Cardinal.{u} | ∃ C : Type u, Nonempty (G.Coloring C) ∧ #C = κ}.Nonempty :=
  ⟨#V, V, ⟨G.selfColoring⟩, rfl⟩

/-- Any proper coloring `c : G.Coloring C` (`C : Type u`) bounds `chromaticCardinal G ≤ #C`. -/
theorem chromaticCardinal_le_mk_of_coloring {C : Type u} (c : G.Coloring C) :
    chromaticCardinal G ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, ⟨c⟩, rfl⟩

/-- Any proper coloring `c : G.Coloring ℕ` witnesses `chromaticCardinal G ≤ ℵ₀` (by re-indexing
colors into `ULift ℕ : Type u`). -/
theorem chromaticCardinal_le_aleph0_of_coloring_nat (c : G.Coloring ℕ) :
    chromaticCardinal G ≤ ℵ₀ := by
  let c' : G.Coloring (ULift.{u} ℕ) :=
    _root_.SimpleGraph.Coloring.mk (fun v ↦ ULift.up (c v))
      fun {u v} hadj h ↦ c.valid hadj (ULift.up.inj h)
  calc chromaticCardinal G ≤ #(ULift.{u} ℕ) := chromaticCardinal_le_mk_of_coloring c'
    _ = ℵ₀ := by simp

/-- If `G.Colorable n` for `n : ℕ`, then `chromaticCardinal G ≤ n`. -/
theorem chromaticCardinal_le_natCast_of_colorable {n : ℕ} (hc : G.Colorable n) :
    chromaticCardinal G ≤ (n : Cardinal.{u}) := by
  obtain ⟨c⟩ := hc
  let c' : G.Coloring (ULift.{u} (Fin n)) :=
    _root_.SimpleGraph.Coloring.mk (fun v ↦ ULift.up (c v))
      fun {u v} hadj h ↦ c.valid hadj (ULift.up.inj h)
  calc chromaticCardinal G ≤ #(ULift.{u} (Fin n)) := chromaticCardinal_le_mk_of_coloring c'
    _ = (n : Cardinal.{u}) := by simp

/-- For every simple graph `G`, `cliqueCardinal G ≤ chromaticCardinal G`. -/
theorem cliqueCardinal_le_chromaticCardinal : cliqueCardinal G ≤ chromaticCardinal G := by
  refine le_csInf (nonempty_chromaticCardinal_set G) ?_
  rintro _ ⟨C, ⟨c⟩, rfl⟩
  refine cliqueCardinal_le_iff.mpr fun S hS ↦ ?_
  refine Cardinal.mk_le_of_injective (f := fun x : S ↦ c x.1) fun x y hxy ↦ ?_
  by_contra hne
  exact c.valid (hS x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) hxy

/-- `chromaticCardinal G < ℵ₀` if and only if `G` is finitely colorable (`∃ n : ℕ, G.Colorable n`).
-/
theorem chromaticCardinal_lt_aleph0_iff :
    chromaticCardinal G < ℵ₀ ↔ ∃ n : ℕ, G.Colorable n := by
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hc⟩ ↦
    lt_of_le_of_lt (chromaticCardinal_le_natCast_of_colorable hc)
      (Cardinal.natCast_lt_aleph0 (n := n))⟩
  obtain ⟨C, ⟨c⟩, hmk⟩ := csInf_mem (nonempty_chromaticCardinal_set G)
  change #C = chromaticCardinal G at hmk
  rw [← hmk] at hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hfin : Finite C := Cardinal.lt_aleph0_iff_finite.mp hlt
  let _ := Fintype.ofFinite C
  have hcard : Fintype.card C = n := by
    have := Cardinal.mk_fintype C
    rw [hn] at this
    exact Nat.cast_injective this.symm
  refine ⟨n, ?_⟩
  let e : C ≃ Fin n := Fintype.equivFinOfCardEq hcard
  exact ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ e (c v))
    fun {u v} hadj h ↦ c.valid hadj (e.injective h)⟩

/-- `chromaticCardinal G ≤ ℵ₀` if and only if `G` admits a proper coloring with `ℕ`. -/
theorem chromaticCardinal_le_aleph0_iff :
    chromaticCardinal G ≤ ℵ₀ ↔ Nonempty (G.Coloring ℕ) := by
  refine ⟨fun hle ↦ ?_, fun ⟨c⟩ ↦ chromaticCardinal_le_aleph0_of_coloring_nat c⟩
  obtain ⟨C, ⟨c⟩, hmk⟩ := csInf_mem (nonempty_chromaticCardinal_set G)
  change #C = chromaticCardinal G at hmk
  rw [← hmk] at hle
  have hcnt : Countable C := Cardinal.mk_le_aleph0_iff.mp hle
  obtain ⟨f, hf⟩ := hcnt.exists_injective_nat
  exact ⟨_root_.SimpleGraph.Coloring.mk (fun v ↦ f (c v))
    fun {u v} hadj h ↦ c.valid hadj (hf h)⟩

/-- Graph isomorphism preserves `chromaticCardinal`. -/
theorem Iso.chromaticCardinal_eq (e : G ≃g H) : chromaticCardinal G = chromaticCardinal H := by
  obtain ⟨C, ⟨cH⟩, hmkH⟩ := csInf_mem (nonempty_chromaticCardinal_set H)
  obtain ⟨D, ⟨cG⟩, hmkG⟩ := csInf_mem (nonempty_chromaticCardinal_set G)
  change #C = chromaticCardinal H at hmkH
  change #D = chromaticCardinal G at hmkG
  apply le_antisymm
  · rw [← hmkH]
    exact chromaticCardinal_le_mk_of_coloring
      (_root_.SimpleGraph.Coloring.mk (fun v ↦ cH (e v))
        fun {u v} hadj h ↦ cH.valid (e.map_adj_iff.mpr hadj) h)
  · rw [← hmkG]
    exact chromaticCardinal_le_mk_of_coloring
      (_root_.SimpleGraph.Coloring.mk (fun w ↦ cG (e.symm w))
        fun {u v} hadj h ↦ cG.valid (e.symm.map_adj_iff.mpr hadj) h)

variable (G) in
/-- The cardinal domination number `γ(G)` of `G : SimpleGraph V`: the infimum of `#S` over all
dominating sets `S : Set V` of `G`. -/
@[expose] noncomputable def dominationCardinal : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ S : Set V, _root_.SimpleGraph.IsDominatingSet G S ∧ #S = κ}

variable (G) in
/-- Definitional expansion of `PaperLib.SimpleGraph.dominationCardinal`. -/
lemma dominationCardinal_def :
    dominationCardinal G =
      sInf {κ : Cardinal.{u} | ∃ S : Set V, _root_.SimpleGraph.IsDominatingSet G S ∧ #S = κ} :=
  rfl

variable (G) in
private lemma nonempty_dominationCardinal_set :
    {κ : Cardinal.{u} | ∃ S : Set V, _root_.SimpleGraph.IsDominatingSet G S ∧ #S = κ}.Nonempty :=
  ⟨#V, Set.univ, _root_.SimpleGraph.isDominatingSet_univ G, by simp⟩

/-- Any dominating set `S : Set V` of `G` bounds `dominationCardinal G ≤ #S`. -/
theorem dominationCardinal_le_of_isDominatingSet {S : Set V}
    (hS : _root_.SimpleGraph.IsDominatingSet G S) :
    dominationCardinal G ≤ #S :=
  csInf_le (OrderBot.bddBelow _) ⟨S, hS, rfl⟩

/-- On a nonempty vertex type `V`, `dominationCardinal G = 1` if and only if `G` has a dominating
vertex `v` adjacent to every other vertex `u ≠ v`. -/
theorem dominationCardinal_eq_one_iff [Nonempty V] :
    dominationCardinal G = 1 ↔ ∃ v : V, ∀ u : V, u ≠ v → G.Adj u v := by
  refine ⟨fun h1 ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨S, hS_dom, hmk⟩ := csInf_mem (nonempty_dominationCardinal_set G)
    obtain ⟨hsub, ⟨⟨v, hvS⟩⟩⟩ := Cardinal.eq_one_iff_unique.mp (hmk.trans h1)
    refine ⟨v, fun u huv ↦ ?_⟩
    have huS : u ∉ S := fun hu ↦ huv (congrArg Subtype.val (hsub.elim ⟨u, hu⟩ ⟨v, hvS⟩))
    obtain ⟨w, hwS, hadj⟩ := hS_dom u huS
    have hwv : w = v := congrArg Subtype.val (hsub.elim ⟨w, hwS⟩ ⟨v, hvS⟩)
    rwa [hwv] at hadj
  · apply le_antisymm
    · have hdom : _root_.SimpleGraph.IsDominatingSet G {v} := fun u hu ↦
        ⟨v, Set.mem_singleton v, hv u (Set.mem_singleton_iff.not.mp hu)⟩
      simpa using dominationCardinal_le_of_isDominatingSet hdom
    · refine le_csInf (nonempty_dominationCardinal_set G) ?_
      rintro _ ⟨S, hS_dom, rfl⟩
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        subst hemp
        exact not_isEmpty_of_nonempty V ((_root_.SimpleGraph.isDominatingSet_empty_iff G).mp hS_dom)
      rw [Cardinal.one_le_iff_ne_zero]
      exact Cardinal.mk_ne_zero_iff.mpr hne.to_subtype

/-- Graph isomorphism preserves `dominationCardinal`. -/
theorem Iso.dominationCardinal_eq (e : G ≃g H) :
    dominationCardinal G = dominationCardinal H := by
  obtain ⟨T, hT_dom, hmkT⟩ := csInf_mem (nonempty_dominationCardinal_set H)
  obtain ⟨S, hS_dom, hmkS⟩ := csInf_mem (nonempty_dominationCardinal_set G)
  change #T = dominationCardinal H at hmkT
  change #S = dominationCardinal G at hmkS
  apply le_antisymm
  · rw [← hmkT]
    have hdom : _root_.SimpleGraph.IsDominatingSet G (e.symm '' T) :=
      (_root_.SimpleGraph.Iso.isDominatingSet_image_iff e.symm T).mpr hT_dom
    have hmk : #(e.symm '' T) = #T := Cardinal.mk_image_eq e.symm.injective
    exact hmk ▸ dominationCardinal_le_of_isDominatingSet hdom
  · rw [← hmkS]
    have hdom : _root_.SimpleGraph.IsDominatingSet H (e '' S) :=
      (_root_.SimpleGraph.Iso.isDominatingSet_image_iff e S).mpr hS_dom
    have hmk : #(e '' S) = #S := Cardinal.mk_image_eq e.injective
    exact hmk ▸ dominationCardinal_le_of_isDominatingSet hdom

end CardinalInvariants

end SimpleGraph

/-! ### 2. Comparability Graph of a Preorder and Mirsky's Dual Theorem -/

namespace Preorder

section Comparability

universe u
variable (P : Type u) [_root_.Preorder P]

/-- The comparability graph `Υ(P)` of a preorder `(P, ≤)`: distinct elements `x, y : P` are
adjacent if and only if `x ≤ y ∨ y ≤ x`. -/
@[expose] def comparabilityGraph : _root_.SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `PaperLib.Preorder.comparabilityGraph`. -/
lemma comparabilityGraph_def :
    comparabilityGraph P =
      { Adj := fun x y ↦ x ≠ y ∧ (x ≤ y ∨ y ≤ x)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

variable {P}

/-- Adjacency characterization in `PaperLib.Preorder.comparabilityGraph P`. -/
@[simp, grind =]
theorem comparabilityGraph_adj {x y : P} :
    (comparabilityGraph P).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) :=
  Iff.rfl

/-- A subset `S : Set P` is a clique in `PaperLib.Preorder.comparabilityGraph P` if and only if
`S` is a chain (`IsChain (· ≤ ·) S`). -/
theorem isClique_comparabilityGraph_iff_isChain {S : Set P} :
    (comparabilityGraph P).IsClique S ↔ IsChain (· ≤ ·) S :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun hne ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-- Every induced subgraph `(comparabilityGraph P).induce S` is canonically isomorphic to
`comparabilityGraph S` for the induced preorder on `S`. -/
@[expose] def comparabilityGraphInduceIso (S : Set P) :
    comparabilityGraph S ≃g (comparabilityGraph P).induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' {u v} := by
    change (comparabilityGraph P).Adj (u : P) (v : P) ↔ (comparabilityGraph S).Adj u v
    simp only [comparabilityGraph_adj, ne_eq, Subtype.coe_inj, Subtype.coe_le_coe]

/-- Auxiliary tie-broken partial-order relation refining `(P, ≤)` via `WellOrderingRel` on preorder
equivalence classes while preserving comparability `x ≤ y ∨ y ≤ x`. -/
private def refinedLE (x y : P) : Prop :=
  x = y ∨ (x ≤ y ∧ ¬ y ≤ x) ∨ (x ≤ y ∧ y ≤ x ∧ WellOrderingRel x y)

private lemma refinedLE_refl (x : P) : refinedLE x x := Or.inl rfl

private lemma refinedLE_le {x y : P} (h : refinedLE x y) : x ≤ y := by
  rcases h with rfl | ⟨hxy, _⟩ | ⟨hxy, _, _⟩
  · exact le_rfl
  · exact hxy
  · exact hxy

private lemma refinedLE_antisymm {x y : P} (hxy : refinedLE x y) (hyx : refinedLE y x) : x = y := by
  rcases hxy with rfl | ⟨_, hn1⟩ | ⟨_, _, hw1⟩
  · rfl
  · exact False.elim (hn1 (refinedLE_le hyx))
  · rcases hyx with rfl | ⟨_, hn2⟩ | ⟨_, _, hw2⟩
    · rfl
    · exact False.elim (hn2 (by assumption))
    · exact False.elim (asymm hw1 hw2)

private lemma refinedLE_trans {x y z : P} (hxy : refinedLE x y) (hyz : refinedLE y z) :
    refinedLE x z := by
  rcases hxy with rfl | ⟨h1, hn1⟩ | ⟨h1a, h1b, hw1⟩
  · exact hyz
  · rcases hyz with rfl | ⟨h2, _⟩ | ⟨h2a, _, _⟩
    · exact Or.inr (Or.inl ⟨h1, hn1⟩)
    · exact Or.inr (Or.inl ⟨h1.trans h2, fun hzx ↦ hn1 (h2.trans hzx)⟩)
    · exact Or.inr (Or.inl ⟨h1.trans h2a, fun hzx ↦ hn1 (h2a.trans hzx)⟩)
  · rcases hyz with rfl | ⟨h2, hn2⟩ | ⟨h2a, h2b, hw2⟩
    · exact Or.inr (Or.inr ⟨h1a, h1b, hw1⟩)
    · exact Or.inr (Or.inl ⟨h1a.trans h2, fun hzx ↦ hn2 (hzx.trans h1a)⟩)
    · exact Or.inr (Or.inr ⟨h1a.trans h2a, h2b.trans h1b, IsTrans.trans x y z hw1 hw2⟩)

private lemma refinedLE_total_iff {x y : P} :
    refinedLE x y ∨ refinedLE y x ↔ x ≤ y ∨ y ≤ x := by
  refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (refinedLE_le h1)) (fun h2 ↦ Or.inr (refinedLE_le h2)),
    fun h ↦ ?_⟩
  by_cases hxy : x = y
  · exact Or.inl (Or.inl hxy)
  · by_cases h1 : x ≤ y
    · by_cases h2 : y ≤ x
      · rcases trichotomous_of WellOrderingRel x y with hw | heq | hw
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, hw⟩))
        · exact False.elim (hxy heq)
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, hw⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · rcases h with h1' | h2
      · exact False.elim (h1 h1')
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))

private lemma isChain_refinedLE_iff {S : Set P} :
    IsChain refinedLE S ↔ IsChain (· ≤ ·) S :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ refinedLE_total_iff

/-- **Mirsky's Dual Theorem for Preorders**: if every finite chain in a preorder `P` has
cardinality at most `m` (`m : ℕ`), then `PaperLib.Preorder.comparabilityGraph P` is
`m`-colorable. -/
theorem colorable_comparabilityGraph_of_forall_isChain_card_le {m : ℕ}
    (hchain : ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → s.card ≤ m) :
    (comparabilityGraph P).Colorable m := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : IsEmpty P := ⟨fun x ↦ by
      have := hchain {x} (by simp)
      simp at this⟩
    exact _root_.SimpleGraph.Colorable.of_isEmpty 0
  · let chainLengths (x : P) : Set ℕ :=
      {k : ℕ | ∃ s : Finset P, IsChain refinedLE (s : Set P) ∧ x ∈ s ∧
        (∀ z ∈ s, refinedLE z x) ∧ s.card = k}
    have hbdd : ∀ x : P, BddAbove (chainLengths x) := fun x ↦
      ⟨m, fun _ ⟨s, hs, _, _, hk⟩ ↦ hk ▸ hchain s (isChain_refinedLE_iff.mp hs)⟩
    have hne : ∀ x : P, (chainLengths x).Nonempty := fun x ↦
      ⟨1, {x}, by simp, Finset.mem_singleton_self x,
        fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact refinedLE_refl x,
        Finset.card_singleton x⟩
    let height : P → ℕ := fun x ↦ sSup (chainLengths x)
    have hpos_ht : ∀ x : P, 1 ≤ height x := fun x ↦
      le_csSup (hbdd x) ⟨{x}, by simp, Finset.mem_singleton_self x,
        fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact refinedLE_refl x,
        Finset.card_singleton x⟩
    have hle_m : ∀ x : P, height x ≤ m := fun x ↦
      csSup_le (hne x) fun _ ⟨s, hs, _, _, hk⟩ ↦ hk ▸ hchain s (isChain_refinedLE_iff.mp hs)
    have hstrict : ∀ {x y : P}, x ≠ y → refinedLE x y → height x < height y := by
      intro x y hxy hle_xy
      obtain ⟨s, hs_ch, _, hz_le, hcard⟩ := Nat.sSup_mem (hne x) (hbdd x)
      have hy_not_s : y ∉ s := fun hy_s ↦ hxy (refinedLE_antisymm hle_xy (hz_le y hy_s))
      have hins_mem : s.card + 1 ∈ chainLengths y := by
        refine ⟨insert y s, ?_, Finset.mem_insert_self y s, ?_,
          Finset.card_insert_of_notMem hy_not_s⟩
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact False.elim (hab rfl)
          · exact Or.inr (refinedLE_trans (hz_le b hb) hle_xy)
          · exact Or.inl (refinedLE_trans (hz_le a ha) hle_xy)
          · exact hs_ch ha hb hab
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz_s
          · exact refinedLE_refl z
          · exact refinedLE_trans (hz_le z hz_s) hle_xy
      change sSup (chainLengths x) < sSup (chainLengths y)
      rw [← hcard]
      exact Nat.lt_of_succ_le (le_csSup (hbdd y) hins_mem)
    refine ⟨_root_.SimpleGraph.Coloring.mk (fun x ↦ ⟨height x - 1, by
        have := hpos_ht x; have := hle_m x; omega⟩) ?_⟩
    intro x y ⟨hxy, hcomp⟩ heq
    have hval : height x - 1 = height y - 1 := Fin.ext_iff.mp heq
    have hx1 := hpos_ht x
    have hy1 := hpos_ht y
    have hht_eq : height x = height y := by omega
    rcases refinedLE_total_iff.mpr hcomp with h1 | h2
    · exact (ne_of_lt (hstrict hxy h1)) hht_eq
    · exact (ne_of_gt (hstrict hxy.symm h2)) hht_eq

variable (P) in
/-- Every comparability graph of a preorder `P` is Berge-perfect (`_root_.SimpleGraph.IsPerfect`).
-/
theorem isPerfect_comparabilityGraph : _root_.SimpleGraph.IsPerfect (comparabilityGraph P) := by
  intro S hS
  let _ : Finite S := hS
  let e := comparabilityGraphInduceIso S
  rw [← _root_.SimpleGraph.chromaticNumber_congr e, ← _root_.SimpleGraph.cliqueNum_congr e]
  apply le_antisymm
  · have hcol : (comparabilityGraph S).Colorable (comparabilityGraph S).cliqueNum := by
      refine colorable_comparabilityGraph_of_forall_isChain_card_le fun s hs ↦ ?_
      have hcl : (comparabilityGraph S).IsNClique s.card s :=
        ⟨isClique_comparabilityGraph_iff_isChain.mpr hs, rfl⟩
      exact hcl.isClique.card_le_cliqueNum
    exact hcol.chromaticNumber_le
  · exact (comparabilityGraph S).cliqueNum_le_chromaticNumber

/-- If a preorder `P` has a finite chain of cardinality `m` and every finite chain in `P` has
cardinality at most `m`, then `comparabilityGraph P` is perfect with `cliqueNum = m`,
`chromaticNumber = m`, `cliqueCardinal = m`, and `chromaticCardinal = m`. -/
theorem invariants_comparabilityGraph_of_max_isChain {m : ℕ}
    (hex : ∃ s₀ : Finset P, IsChain (· ≤ ·) (s₀ : Set P) ∧ s₀.card = m)
    (hmax : ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → s.card ≤ m) :
    _root_.SimpleGraph.IsPerfect (comparabilityGraph P) ∧
      (comparabilityGraph P).cliqueNum = m ∧
      (comparabilityGraph P).chromaticNumber = m ∧
      SimpleGraph.cliqueCardinal (comparabilityGraph P) = (m : Cardinal.{u}) ∧
      SimpleGraph.chromaticCardinal (comparabilityGraph P) = (m : Cardinal.{u}) := by
  obtain ⟨s₀, hs₀_ch, hs₀_card⟩ := hex
  have hcl₀ : (comparabilityGraph P).IsNClique m s₀ :=
    ⟨isClique_comparabilityGraph_iff_isChain.mpr hs₀_ch, hs₀_card⟩
  have hcf : (comparabilityGraph P).CliqueFree (m + 1) := fun s hs ↦ by
    have hle := hmax s (isClique_comparabilityGraph_iff_isChain.mp hs.isClique)
    have hc := hs.card_eq
    omega
  have hcol : (comparabilityGraph P).Colorable m :=
    colorable_comparabilityGraph_of_forall_isChain_card_le hmax
  have hcl_card : SimpleGraph.cliqueCardinal (comparabilityGraph P) = (m : Cardinal.{u}) := by
    apply le_antisymm
    · rw [SimpleGraph.cliqueCardinal_eq_natCast_cliqueNum_of_cliqueFree hcf, Nat.cast_le]
      by_contra hgt
      push Not at hgt
      have hbdd : BddAbove {k : ℕ | ∃ s : Finset P, (comparabilityGraph P).IsNClique k s} :=
        ⟨m, fun _ ⟨s, hs⟩ ↦ hs.card_eq ▸ hmax s
          (isClique_comparabilityGraph_iff_isChain.mp hs.isClique)⟩
      have hne : {k : ℕ | ∃ s : Finset P, (comparabilityGraph P).IsNClique k s}.Nonempty :=
        ⟨m, s₀, hcl₀⟩
      rw [_root_.SimpleGraph.cliqueNum] at hgt
      obtain ⟨s, hs⟩ := Nat.sSup_mem hne hbdd
      have := hmax s (isClique_comparabilityGraph_iff_isChain.mp hs.isClique)
      have := hs.card_eq
      omega
    · exact SimpleGraph.natCast_le_cliqueCardinal_of_isNClique hcl₀
  have hcl_num : (comparabilityGraph P).cliqueNum = m := by
    have h := SimpleGraph.cliqueCardinal_eq_natCast_cliqueNum_of_cliqueFree hcf
    rw [hcl_card] at h
    exact Nat.cast_injective h.symm
  have hchr_num : (comparabilityGraph P).chromaticNumber = m := by
    apply le_antisymm hcol.chromaticNumber_le
    rw [← hcl_num]
    exact (comparabilityGraph P).cliqueNum_le_chromaticNumber
  have hchr_card : SimpleGraph.chromaticCardinal (comparabilityGraph P) = (m : Cardinal.{u}) := by
    apply le_antisymm
      (SimpleGraph.chromaticCardinal_le_natCast_of_colorable hcol)
    rw [← hcl_card]
    exact SimpleGraph.cliqueCardinal_le_chromaticCardinal
  exact ⟨isPerfect_comparabilityGraph P, hcl_num, hchr_num, hcl_card, hchr_card⟩

/-! ### 3. Concrete Non-Vacuity Witnesses -/

-- On the nontrivial boolean lattice `Bool × Bool` (`4` elements, maximum chain size `3`),
-- `PaperLib.Preorder.comparabilityGraph (Bool × Bool)` is perfect with clique and chromatic
-- cardinal `3`, strictly smaller than `#(Bool × Bool) = 4`.
example :
    _root_.SimpleGraph.IsPerfect (comparabilityGraph (Bool × Bool)) ∧
      (comparabilityGraph (Bool × Bool)).cliqueNum = 3 ∧
      (comparabilityGraph (Bool × Bool)).chromaticNumber = 3 ∧
      SimpleGraph.cliqueCardinal (comparabilityGraph (Bool × Bool)) = 3 ∧
      SimpleGraph.chromaticCardinal (comparabilityGraph (Bool × Bool)) = 3 := by
  refine invariants_comparabilityGraph_of_max_isChain
    ⟨{(false, false), (false, true), (true, true)}, ?_, by decide⟩ ?_
  · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    intro x hx y hy _
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  · intro s hs
    by_contra hgt
    have hcard_u : Fintype.card (Bool × Bool) = 4 := by decide
    have hle_u : s.card ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ s
    have h4 : s = Finset.univ := Finset.eq_univ_of_card s (by omega)
    subst h4
    have hcomp := hs (Finset.mem_coe.mpr (Finset.mem_univ (false, true)))
      (Finset.mem_coe.mpr (Finset.mem_univ (true, false)))
      (by decide : (false, true) ≠ (true, false))
    revert hcomp; decide

end Comparability

end Preorder

end PaperLib
