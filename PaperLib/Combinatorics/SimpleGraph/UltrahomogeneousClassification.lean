module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Meta.Megatheorem
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Graph
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import PaperLib.Combinatorics.SimpleGraph.HensonReductRigidity
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import TauCeti.ModelTheory.BackAndForth.Graph
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Classification and Reducts of Countable Ultrahomogeneous Simple Graphs

This module provides canonical definitions, base cases and sharpness witnesses (under standard Lean
axioms), the unconditional proof of the Thomas / Bennett / Agarwal–Kompatscher reduct rigidity
theorem for Henson's universal $K_n$-free graphs, and the Lachlan–Woodrow classification
`megatheorem` for countably infinite ultrahomogeneous simple graphs:

1. **Universal $K_n$-free graphs (`PaperLib.SimpleGraph.IsUniversalCliqueFree`)**: characterizes
   graphs `G : SimpleGraph V` that are `FirstOrder.Language.graph`-ultrahomogeneous,
   `CliqueFree n`, and contain every finite $K_n$-free simple graph as an induced subgraph
   (Henson 1971), with `_def`/`_iff` API, $K_2$-freeness collapse to `⊥`, and infiniteness for
   `n ≥ 2`.
2. **Ultrahomogeneous simple graphs under standard Lean axioms**: proves invariance under graph
   isomorphism (`PaperLib.SimpleGraph.Iso.isUltrahomogeneous_graph_iff`) and complementation
   (`PaperLib.SimpleGraph.compl_isUltrahomogeneous_graph_iff`), ultrahomogeneity of `⊥`, `⊤`,
   disjoint cliques `disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))`, complete multipartite
   graphs `completeMultipartiteGraph (fun _ : ι ↦ κ)`, `TauCeti.radoGraph` (and its complement),
   and `cycleGraph 5` (`PaperLib.SimpleGraph.isUltrahomogeneous_cycleGraph_five` on `Fin 5`), plus
   equivalence-relation isomorphisms `PaperLib.SimpleGraph.disjointUnionTopIsoFromRel` and
   `PaperLib.SimpleGraph.completeMultipartiteGraphIsoFromRelCompl`, and non-isomorphism witnesses
   for `cycleGraph 5` demonstrating sharpness of `[Infinite V]` in Lachlan–Woodrow.
3. **Lachlan–Woodrow (1980) and Henson reduct rigidity**:
   - `PaperLib.SimpleGraph.lachlanWoodrow_ultrahomogeneous_classification` (`megatheorem`): every
     countably infinite ultrahomogeneous simple graph is (up to complementation) empty/complete
     (`⊥` or `⊤`), a disjoint union `ωK_m` (`m ≥ 2`), `nK_ω` (`n ≥ 2`), `ωK_ω`, Henson's universal
     $K_n$-free graph (`n ≥ 3`), or isomorphic to `TauCeti.radoGraph`.
   - `PaperLib.SimpleGraph.henson_cliqueFree_no_proper_nontrivial_reduct` (Bennett 1997; Thomas
     1991; Agarwal–Kompatscher 2018; proved unconditionally under standard Lean axioms via
     `reduct_dichotomy_of_universal_cliqueFree`): for `n ≥ 3`, every universal $K_n$-free graph
     (and its complement,
     `PaperLib.SimpleGraph.henson_cliqueFree_compl_no_proper_nontrivial_reduct`)
     has no proper nontrivial general reduct (`Aut(G) ≤ Aut(S0)` forces `Aut(S0) = Aut(G)` or
     `Aut(S0) = ⊤`).

## Main definitions

- `PaperLib.SimpleGraph.IsUniversalCliqueFree`
- `PaperLib.SimpleGraph.disjointUnionTopIsoFromRel`
- `PaperLib.SimpleGraph.completeMultipartiteGraphIsoFromRelCompl`

## Main results

- `PaperLib.SimpleGraph.isUniversalCliqueFree_def`,
  `PaperLib.SimpleGraph.isUniversalCliqueFree_iff`,
  `PaperLib.SimpleGraph.isUniversalCliqueFree_two_iff_eq_bot`,
  `PaperLib.SimpleGraph.IsUniversalCliqueFree.isUltrahomogeneous`,
  `PaperLib.SimpleGraph.IsUniversalCliqueFree.infinite`
- `PaperLib.SimpleGraph.Iso.isUltrahomogeneous_graph_iff`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_graph_bot`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_graph_top`,
  `PaperLib.SimpleGraph.compl_isUltrahomogeneous_graph_iff`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_disjointUnion_top`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_completeMultipartiteGraph`,
  `PaperLib.SimpleGraph.disjointUnionTopIsoFromRel_apply`,
  `PaperLib.SimpleGraph.disjointUnionTopIsoFromRel_symm_apply`,
  `PaperLib.SimpleGraph.completeMultipartiteGraphIsoFromRelCompl_apply`,
  `PaperLib.SimpleGraph.completeMultipartiteGraphIsoFromRelCompl_symm_apply`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_radoGraph`,
  `PaperLib.SimpleGraph.radoGraph_compl_isUltrahomogeneous`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_cycleGraph_five`,
  `PaperLib.SimpleGraph.isUltrahomogeneous_cycleGraph_five_compl`,
  `PaperLib.SimpleGraph.not_isUniversalCliqueFree_two_of_ne_bot`,
  `PaperLib.SimpleGraph.not_cycleGraph_five_iso_disjointUnion_top`,
  `PaperLib.SimpleGraph.not_cycleGraph_five_iso_completeMultipartiteGraph`
- `PaperLib.SimpleGraph.lachlanWoodrow_ultrahomogeneous_classification` (`megatheorem`)
- `PaperLib.SimpleGraph.henson_cliqueFree_no_proper_nontrivial_reduct`
- `PaperLib.SimpleGraph.henson_cliqueFree_compl_no_proper_nontrivial_reduct`

## References

- A. H. Lachlan and R. E. Woodrow, *Countable ultrahomogeneous undirected graphs*,
  Trans. Amer. Math. Soc. 262 (1980), no. 1, 51–94, DOI:10.1090/s0002-9947-1980-0583847-2.
- C. W. Henson, *A family of countable homogeneous graphs*, Pacific J. Math. 38 (1971),
  no. 1, 69–83, DOI:10.2140/pjm.1971.38.69.
- S. Thomas, *Reducts of the random graph*, J. Symbolic Logic 56 (1991), no. 1, 176–181,
  DOI:10.2307/2274912.
- J. H. Bennett, *The reducts of some infinite homogeneous graphs and tournaments*,
  J. Symbolic Logic 62 (1997), no. 3, 783–800.
- L. Agarwal and M. Kompatscher, *Pairwise nonisomorphic maximal-closed subgroups of `Sym(ℕ)`
  via the classification of the reducts of the Henson digraphs*, J. Symbolic Logic 83 (2018),
  no. 2, 395–415.

## Tags

simple graph, ultrahomogeneous, Fraisse limit, Henson graph, Rado graph, Lachlan-Woodrow, reduct
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.FirstOrder _root_.FirstOrder.Language

universe u v w

section UniversalCliqueFree

variable {V : Type*}

/-- A simple graph `G : SimpleGraph V` is *universal `K_n`-free* (Henson's graph `H_n` when
countable and `n ≥ 3`) if `G` is `Language.graph`-ultrahomogeneous, `CliqueFree n`, and every
finite `K_n`-free simple graph embeds into `G` as an induced subgraph. -/
@[expose]
def IsUniversalCliqueFree (n : ℕ) (G : SimpleGraph V) : Prop :=
  @IsUltrahomogeneous Language.graph V G.structure ∧ G.CliqueFree n ∧
    ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsUniversalCliqueFree`. -/
theorem isUniversalCliqueFree_def (n : ℕ) (G : SimpleGraph V) :
    IsUniversalCliqueFree n G =
      (@IsUltrahomogeneous Language.graph V G.structure ∧ G.CliqueFree n ∧
        ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsUniversalCliqueFree`. -/
@[grind =]
theorem isUniversalCliqueFree_iff {n : ℕ} {G : SimpleGraph V} :
    IsUniversalCliqueFree n G ↔
      @IsUltrahomogeneous Language.graph V G.structure ∧ G.CliqueFree n ∧
        ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G) :=
  Iff.rfl

/-- Any universal `K_n`-free graph is ultrahomogeneous in `FirstOrder.Language.graph`. -/
theorem IsUniversalCliqueFree.isUltrahomogeneous {n : ℕ} {G : SimpleGraph V}
    (h : IsUniversalCliqueFree n G) :
    @IsUltrahomogeneous Language.graph V G.structure :=
  h.1

/-- Any universal `K_n`-free graph for `n ≥ 2` is infinite. -/
theorem IsUniversalCliqueFree.infinite {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph V}
    (h : IsUniversalCliqueFree n G) : Infinite V := by
  refine ⟨fun hfin ↦ ?_⟩
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨e⟩ := h.2.2 (⊥ : SimpleGraph (Fin (Fintype.card V + 1))) (cliqueFree_bot hn)
  have hle := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hle
  omega

end UniversalCliqueFree

section BaseCasesAndSharpness

variable {V : Type*}

private lemma eq_equiv_of_isUltrahomogeneous_graph {G : SimpleGraph V}
    (hAut : ∀ S : @Language.Substructure Language.graph V G.structure,
      @Language.Substructure.FG Language.graph V G.structure S →
      ∀ φ : @Language.Embedding Language.graph S V _ G.structure,
      ∃ e : G ≃g G, ∀ s : S, e s.1 = φ s) :
    @Language.IsUltrahomogeneous Language.graph V G.structure := by
  let _ := G.structure
  intro S hS φ
  obtain ⟨e, he⟩ := hAut S hS φ
  refine ⟨Iso.toLanguageEquiv e, Language.Embedding.ext fun s ↦ ?_⟩
  change φ s = Iso.toLanguageEquiv e s.1
  rw [Iso.toLanguageEquiv_apply, he s]

private lemma fg_substructure_finite {L : Language.{u, v}} [L.IsRelational] {M : Type*}
    [L.Structure M] (S : L.Substructure M) (hS : S.FG) :
    Finite S :=
  ((Language.Substructure.fg_iff_structure_fg S).mp hS).finite

private lemma fg_substructure_finite_set {L : Language.{u, v}} [L.IsRelational] {M : Type*}
    [L.Structure M] (S : L.Substructure M) (hS : S.FG) :
    (S : Set M).Finite :=
  fg_substructure_finite S hS

private theorem isUltrahomogeneous_graph_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (eAB : GA ≃g GB)
    (hA : @Language.IsUltrahomogeneous Language.graph A GA.structure) :
    @Language.IsUltrahomogeneous Language.graph B GB.structure := by
  let _ := GB.structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S hS φ ↦ ?_
  let _ := GA.structure
  let S₀ : Language.graph.Substructure A :=
    { carrier := eAB.symm '' (S : Set B), fun_mem := fun fn ↦ isEmptyElim fn }
  have hS₀ : S₀.FG := by
    have hs := fg_substructure_finite_set S hS
    exact Language.Substructure.fg_iff_finite.mpr (hs.image eAB.symm)
  let φ₀ : S₀ ↪[Language.graph] A :=
    { toFun := fun s ↦ eAB.symm (φ ⟨eAB s.1, by obtain ⟨b, hb, hbeq⟩ := s.2; simpa [← hbeq]⟩)
      inj' := fun s₁ s₂ h ↦ Subtype.ext (eAB.injective (Subtype.ext_iff.mp
        (φ.injective (eAB.symm.injective h))))
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {d} r x ↦ by
        cases r
        have hrel := φ.map_rel Language.adj
          (fun i ↦ ⟨eAB (x i).1, by obtain ⟨b, hb, hbeq⟩ := (x i).2; simpa [← hbeq]⟩)
        change GA.Adj (eAB.symm (φ _)) (eAB.symm (φ _)) ↔ GA.Adj (x 0).1 (x 1).1
        rw [eAB.symm.map_adj_iff]
        change GB.Adj (φ _) (φ _) ↔ GB.Adj (eAB (x 0).1) (eAB (x 1).1) at hrel
        exact hrel.trans eAB.map_adj_iff }
  obtain ⟨ψ, hψ⟩ := hA S₀ hS₀ φ₀
  let ψB : GB ≃g GB :=
    { toEquiv := eAB.toEquiv.symm.trans (ψ.toEquiv.trans eAB.toEquiv)
      map_rel_iff' := fun {u v} ↦ by
        have hrel := ψ.map_rel Language.adj ![eAB.symm u, eAB.symm v]
        change GB.Adj (eAB (ψ (eAB.symm u))) (eAB (ψ (eAB.symm v))) ↔ GB.Adj u v
        rw [eAB.map_adj_iff]
        exact hrel.trans (by simp [eAB.symm.map_adj_iff]) }
  refine ⟨ψB, fun s ↦ ?_⟩
  have hs₀ : eAB.symm s.1 ∈ (S₀ : Set A) := ⟨s.1, s.2, rfl⟩
  have h1 := DFunLike.congr_fun hψ ⟨eAB.symm s.1, hs₀⟩
  change φ₀ ⟨eAB.symm s.1, hs₀⟩ = ψ (eAB.symm s.1) at h1
  have h0 : φ ⟨eAB (eAB.symm s.1), by simp [s.2]⟩ = φ s := by
    congr 1; exact Subtype.ext (eAB.apply_symm_apply s.1)
  have h2 : eAB.symm (φ s) = ψ (eAB.symm s.1) := by
    change eAB.symm (φ ⟨eAB (eAB.symm s.1), _⟩) = ψ (eAB.symm s.1) at h1
    rwa [h0] at h1
  have h3 : eAB (ψ.toEquiv (eAB.symm s.1)) = φ s := by
    change eAB (ψ (eAB.symm s.1)) = φ s
    rw [← h2, eAB.apply_symm_apply]
  exact h3

/-- Graph isomorphisms preserve `FirstOrder.Language.graph`-ultrahomogeneity. -/
theorem Iso.isUltrahomogeneous_graph_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    @Language.IsUltrahomogeneous Language.graph V G.structure ↔
      @Language.IsUltrahomogeneous Language.graph W H.structure :=
  ⟨isUltrahomogeneous_graph_of_iso e, isUltrahomogeneous_graph_of_iso e.symm⟩

/-- Every empty graph `⊥ : SimpleGraph V` is `Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_graph_bot (V : Type*) :
    @Language.IsUltrahomogeneous Language.graph V (⊥ : SimpleGraph V).structure := by
  let _ := (⊥ : SimpleGraph V).structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S hS φ ↦ ?_
  have _ : Finite S := fg_substructure_finite S hS
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun s : S ↦ s.1) (fun s : S ↦ φ s) Subtype.val_injective φ.injective
  exact ⟨⟨σ, by simp⟩, hσ⟩

/-- Every complete graph `⊤ : SimpleGraph V` is `Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_graph_top (V : Type*) :
    @Language.IsUltrahomogeneous Language.graph V (⊤ : SimpleGraph V).structure := by
  let _ := (⊤ : SimpleGraph V).structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S hS φ ↦ ?_
  have _ : Finite S := fg_substructure_finite S hS
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun s : S ↦ s.1) (fun s : S ↦ φ s) Subtype.val_injective φ.injective
  exact ⟨⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩, hσ⟩

private lemma compl_isUltrahomogeneous_graph_step {H : SimpleGraph V}
    (hH : @Language.IsUltrahomogeneous Language.graph V H.structure)
    (S : Set V) (hS : S.Finite) (f : S → V) (hinj : Function.Injective f)
    (hf : ∀ x y : S, H.Adj (f x) (f y) ↔ H.Adj x.1 y.1) :
    ∃ e : Hᶜ ≃g Hᶜ, ∀ x : S, e x.1 = f x := by
  let _ := H.structure
  let S₀ : Language.graph.Substructure V :=
    { carrier := S, fun_mem := fun fn ↦ isEmptyElim fn }
  have hS₀ : S₀.FG := Language.Substructure.fg_iff_finite.mpr hS
  let φ₀ : S₀ ↪[Language.graph] V :=
    { toFun := f
      inj' := hinj
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {d} r x ↦ by
        cases r
        exact hf (x 0) (x 1) }
  obtain ⟨ψ, hψ⟩ := hH S₀ hS₀ φ₀
  refine ⟨{
    toEquiv := ψ.toEquiv
    map_rel_iff' := fun {a b} ↦ by
      have hrel := ψ.map_rel Language.adj ![a, b]
      change H.Adj (ψ a) (ψ b) ↔ H.Adj a b at hrel
      change Hᶜ.Adj (ψ a) (ψ b) ↔ Hᶜ.Adj a b
      simp only [compl_adj, ne_eq, ψ.injective.eq_iff]
      exact and_congr Iff.rfl (not_congr hrel) }, fun x ↦ ?_⟩
  have h1 := DFunLike.congr_fun hψ x
  change f x = ψ x.1 at h1
  exact h1.symm

private lemma compl_isUltrahomogeneous_graph_aux {H : SimpleGraph V}
    (hH : @Language.IsUltrahomogeneous Language.graph V H.structure) :
    @Language.IsUltrahomogeneous Language.graph V Hᶜ.structure := by
  let _ := Hᶜ.structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S hS φ ↦ ?_
  have hfin : (S : Set V).Finite := fg_substructure_finite_set S hS
  have hf_adj : ∀ x y : S, H.Adj (φ x) (φ y) ↔ H.Adj x.1 y.1 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hφne : φ x ≠ φ y := fun h ↦ hxy (φ.injective h)
      have hrel := φ.map_rel Language.adj ![x, y]
      change Hᶜ.Adj (φ x) (φ y) ↔ Hᶜ.Adj x.1 y.1 at hrel
      simp only [compl_adj, ne_eq, hφne, not_false_eq_true, true_and, hne] at hrel
      exact not_iff_not.mp hrel
  exact compl_isUltrahomogeneous_graph_step hH (S : Set V) hfin φ φ.injective hf_adj

/-- Graph complementation preserves `Language.graph`-ultrahomogeneity. -/
theorem compl_isUltrahomogeneous_graph_iff (G : SimpleGraph V) :
    @Language.IsUltrahomogeneous Language.graph V Gᶜ.structure ↔
      @Language.IsUltrahomogeneous Language.graph V G.structure :=
  ⟨fun hc ↦ (compl_compl G) ▸ compl_isUltrahomogeneous_graph_aux hc,
    compl_isUltrahomogeneous_graph_aux⟩

/-- Every empty graph on an infinite vertex type is universal `K_2`-free. -/
theorem isUniversalCliqueFree_two_iff_eq_bot [Infinite V] {G : SimpleGraph V} :
    IsUniversalCliqueFree 2 G ↔ G = ⊥ := by
  refine ⟨fun h ↦ cliqueFree_two.mp h.2.1, ?_⟩
  rintro rfl
  refine ⟨isUltrahomogeneous_graph_bot V, cliqueFree_two.mpr rfl, fun {W} _ H hH ↦ ?_⟩
  rw [cliqueFree_two.mp hH]
  obtain ⟨n, ⟨eW⟩⟩ := Finite.exists_equiv_fin W
  exact ⟨⟨eW.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding V)), by simp⟩⟩

/-- Sharpness of `G = ⊥` in `isUniversalCliqueFree_two_iff_eq_bot`: any graph with an edge fails
`IsUniversalCliqueFree 2`. -/
theorem not_isUniversalCliqueFree_two_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ¬ IsUniversalCliqueFree 2 G :=
  fun h ↦ hG (cliqueFree_two.mp h.2.1)

/-- Isomorphism between the disjoint union of `ι` copies of the complete graph on `κ` and the
equivalence-relation graph `_root_.SimpleGraph.fromRel (Setoid.ker (Prod.fst : ι × κ → ι))`. -/
@[expose]
def disjointUnionTopIsoFromRel (ι κ : Type*) :
    disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ)) ≃g
      _root_.SimpleGraph.fromRel (Setoid.ker (Prod.fst : ι × κ → ι)) where
  toEquiv := Equiv.sigmaEquivProd ι κ
  map_rel_iff' {u v} := by
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    simp only [Equiv.sigmaEquivProd_apply, fromRel_adj, Setoid.ker_def, ne_eq, Prod.mk.injEq,
      not_and, disjointUnion_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, hij | hij⟩
      · cases hij
        exact ⟨rfl, fun hab ↦ hne rfl hab⟩
      · cases hij
        exact ⟨rfl, fun hab ↦ hne rfl hab⟩
    · rintro ⟨h, hadj⟩
      cases h
      exact ⟨fun _ hab ↦ hadj hab, Or.inl rfl⟩

/-- Forward evaluation of `disjointUnionTopIsoFromRel`. -/
@[simp]
theorem disjointUnionTopIsoFromRel_apply (ι κ : Type*) (x : Σ _ : ι, κ) :
    disjointUnionTopIsoFromRel ι κ x = (x.1, x.2) := rfl

/-- Inverse evaluation of `disjointUnionTopIsoFromRel`. -/
@[simp]
theorem disjointUnionTopIsoFromRel_symm_apply (ι κ : Type*) (x : ι × κ) :
    (disjointUnionTopIsoFromRel ι κ).symm x = ⟨x.1, x.2⟩ := rfl

/-- Isomorphism between `completeMultipartiteGraph (fun _ : ι ↦ κ)` and the complement of the
equivalence-relation graph `_root_.SimpleGraph.fromRel (Setoid.ker (Prod.fst : ι × κ → ι))`. -/
@[expose]
def completeMultipartiteGraphIsoFromRelCompl (ι κ : Type*) :
    completeMultipartiteGraph (fun _ : ι ↦ κ) ≃g
      (_root_.SimpleGraph.fromRel (Setoid.ker (Prod.fst : ι × κ → ι)))ᶜ where
  toEquiv := Equiv.sigmaEquivProd ι κ
  map_rel_iff' {u v} := by
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    simp only [Equiv.sigmaEquivProd_apply, compl_adj, fromRel_adj, Setoid.ker_def, ne_eq,
      Prod.mk.injEq, not_and]
    change ((i = j → a ≠ b) ∧ ((i = j → a ≠ b) → ¬ (i = j ∨ j = i))) ↔ i ≠ j
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, h2⟩ hij
      subst hij
      by_cases hab : a = b
      · exact hne rfl hab
      · exact h2 (fun _ ↦ hab) (Or.inl rfl)
    · intro hij
      exact ⟨fun h _ ↦ hij h, fun _ h ↦ h.elim hij fun h' ↦ hij h'.symm⟩

/-- Forward evaluation of `completeMultipartiteGraphIsoFromRelCompl`. -/
@[simp]
theorem completeMultipartiteGraphIsoFromRelCompl_apply (ι κ : Type*) (x : Σ _ : ι, κ) :
    completeMultipartiteGraphIsoFromRelCompl ι κ x = (x.1, x.2) := rfl

/-- Inverse evaluation of `completeMultipartiteGraphIsoFromRelCompl`. -/
@[simp]
theorem completeMultipartiteGraphIsoFromRelCompl_symm_apply (ι κ : Type*) (x : ι × κ) :
    (completeMultipartiteGraphIsoFromRelCompl ι κ).symm x = ⟨x.1, x.2⟩ := rfl

/-- Every disjoint union of complete graphs `disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))` is
`FirstOrder.Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_disjointUnion_top (ι κ : Type*) :
    @Language.IsUltrahomogeneous Language.graph (Σ _ : ι, κ)
      (disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))).structure := by
  let G := disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))
  let _ := G.structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S hS φ ↦ ?_
  classical
  have _ : Finite S := fg_substructure_finite S hS
  have _ : Fintype S := Fintype.ofFinite S
  have hS_inj (a b : S) : a.1.1 = b.1.1 ↔ (φ a).1 = (φ b).1 := by
    by_cases heq : a = b
    · subst heq; simp
    · have hne : a.1 ≠ b.1 := fun h ↦ heq (Subtype.ext h)
      have hφne : φ a ≠ φ b := fun h ↦ heq (φ.injective h)
      have hadj := φ.map_rel Language.adj ![a, b]
      change G.Adj (φ a) (φ b) ↔ G.Adj a.1 b.1 at hadj
      rcases a with ⟨⟨ia, ka⟩, ha⟩
      rcases b with ⟨⟨ib, kb⟩, hb⟩
      change (∃ h : (φ ⟨⟨ia, ka⟩, ha⟩).1 = (φ ⟨⟨ib, kb⟩, hb⟩).1, _) ↔
        (∃ h : ia = ib, _) at hadj
      constructor
      · intro hia
        subst hia
        have h2 : ka ≠ kb := fun h ↦ hne (by subst h; rfl)
        exact (hadj.mpr ⟨rfl, h2⟩).1
      · intro hφ1
        refine (hadj.mp ⟨hφ1, fun h2 ↦ hφne (Sigma.ext hφ1 ?_)⟩).1
        simpa [hφ1] using h2
  let usedDomI : Finset ι := Finset.univ.image (fun s : S ↦ s.1.1)
  let usedRanI : Finset ι := Finset.univ.image (fun s : S ↦ (φ s).1)
  let domToRan : usedDomI → usedRanI := fun i ↦
    let s := (Finset.mem_image.mp i.2).choose
    ⟨(φ s).1, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  have hdomToRan_eq (s : S) :
      (domToRan ⟨s.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩).1 = (φ s).1 := by
    change (φ (Finset.mem_image.mp
      (Finset.mem_image_of_mem (fun s : S ↦ s.1.1) (Finset.mem_univ s))).choose).1 = (φ s).1
    have hs₀ : ((Finset.mem_image.mp
        (Finset.mem_image_of_mem (fun s : S ↦ s.1.1) (Finset.mem_univ s))).choose).1.1 =
        s.1.1 :=
      (Finset.mem_image.mp
        (Finset.mem_image_of_mem (fun s : S ↦ s.1.1) (Finset.mem_univ s))).choose_spec.2
    exact (hS_inj _ s).mp hs₀
  have hdomToRan_inj : Function.Injective domToRan := by
    intro i₁ i₂ h
    dsimp only [domToRan] at h
    let s₁ := (Finset.mem_image.mp i₁.2).choose
    let s₂ := (Finset.mem_image.mp i₂.2).choose
    have hs₁ : s₁.1.1 = i₁.1 := (Finset.mem_image.mp i₁.2).choose_spec.2
    have hs₂ : s₂.1.1 = i₂.1 := (Finset.mem_image.mp i₂.2).choose_spec.2
    have hφeq : (φ s₁).1 = (φ s₂).1 := congrArg Subtype.val h
    exact Subtype.ext (hs₁.symm.trans (((hS_inj s₁ s₂).mpr hφeq).trans hs₂))
  obtain ⟨σI, hσI⟩ := Equiv.Perm.exists_extending_pair
    (fun i : usedDomI ↦ i.1) (fun i : usedDomI ↦ (domToRan i).1)
    Subtype.val_injective (Subtype.val_injective.comp hdomToRan_inj)
  have hσI_spec (s : S) : σI s.1.1 = (φ s).1 := by
    have hs := hσI ⟨s.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
    exact hs.trans (hdomToRan_eq s)
  have hσK : ∀ i : ι, ∃ τ : Equiv.Perm κ,
      ∀ s : S, s.1.1 = i → τ s.1.2 = (φ s).2 := fun i ↦ by
    let fK : (Finset.univ.filter fun s : S ↦ s.1.1 = i) → κ := fun s ↦ s.1.1.2
    let gK : (Finset.univ.filter fun s : S ↦ s.1.1 = i) → κ := fun s ↦ (φ s.1).2
    have hfK : Function.Injective fK := by
      intro s₁ s₂ h
      have hi₁ : s₁.1.1.1 = i := (Finset.mem_filter.mp s₁.2).2
      have hi₂ : s₂.1.1.1 = i := (Finset.mem_filter.mp s₂.2).2
      exact Subtype.ext (Subtype.ext (Sigma.ext (hi₁.trans hi₂.symm)
        (by simpa [fK, hi₁, hi₂] using h)))
    have hgK : Function.Injective gK := by
      intro s₁ s₂ h
      have hi₁ : s₁.1.1.1 = i := (Finset.mem_filter.mp s₁.2).2
      have hi₂ : s₂.1.1.1 = i := (Finset.mem_filter.mp s₂.2).2
      have hφ1 : (φ s₁.1).1 = (φ s₂.1).1 := (hS_inj s₁.1 s₂.1).mp (hi₁.trans hi₂.symm)
      exact Subtype.ext (φ.injective (Sigma.ext hφ1 (by simpa [gK, hφ1] using h)))
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair fK gK hfK hgK
    exact ⟨τ, fun s hs ↦ hτ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩⟩
  choose τK hτK using hσK
  let σ : Equiv.Perm (Σ _ : ι, κ) :=
    { toFun := fun x ↦ ⟨σI x.1, τK x.1 x.2⟩
      invFun := fun y ↦ ⟨σI.symm y.1, (τK (σI.symm y.1)).symm y.2⟩
      left_inv := fun ⟨i, k⟩ ↦ by simp
      right_inv := fun ⟨j, k⟩ ↦ by simp }
  refine ⟨⟨σ, fun {u v} ↦ ?_⟩, fun s ↦ ?_⟩
  · rcases u with ⟨iu, ku⟩
    rcases v with ⟨iv, kv⟩
    simp only [disjointUnion_adj, σ]
    constructor
    · rintro ⟨h, hne⟩
      have hi : iu = iv := σI.injective h
      subst hi
      refine ⟨rfl, fun hk ↦ hne ?_⟩
      simpa using congrArg (τK iu) hk
    · rintro ⟨h, hne⟩
      cases h
      exact ⟨rfl, fun hk ↦ hne (by simpa using (τK iu).injective hk)⟩
  · apply Sigma.ext
    · exact hσI_spec s
    · simpa [σ, hσI_spec s] using hτK s.1.1 s rfl

/-- Every symmetric complete multipartite graph `completeMultipartiteGraph (fun _ : ι ↦ κ)` is
`FirstOrder.Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_completeMultipartiteGraph (ι κ : Type*) :
    @Language.IsUltrahomogeneous Language.graph (Σ _ : ι, κ)
      (completeMultipartiteGraph (fun _ : ι ↦ κ)).structure := by
  have heqv : completeMultipartiteGraph (fun _ : ι ↦ κ) ≃g
      (disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ)))ᶜ :=
    (completeMultipartiteGraphIsoFromRelCompl ι κ).trans
      (Iso.compl (disjointUnionTopIsoFromRel ι κ).symm)
  rw [Iso.isUltrahomogeneous_graph_iff heqv, compl_isUltrahomogeneous_graph_iff]
  exact isUltrahomogeneous_disjointUnion_top ι κ

/-- `TauCeti.radoGraph` is `FirstOrder.Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_radoGraph :
    @Language.IsUltrahomogeneous Language.graph ℕ TauCeti.radoGraph.structure := by
  let _ := TauCeti.radoGraph.structure
  rw [isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable]
  exact @SimpleGraph.HasExtensionProperty.isExtensionPair ℕ ℕ
    TauCeti.radoGraph TauCeti.radoGraph TauCeti.hasExtensionProperty_radoGraph

/-- The complement of `TauCeti.radoGraph` is `FirstOrder.Language.graph`-ultrahomogeneous. -/
theorem radoGraph_compl_isUltrahomogeneous :
    @Language.IsUltrahomogeneous Language.graph ℕ TauCeti.radoGraphᶜ.structure :=
  (compl_isUltrahomogeneous_graph_iff TauCeti.radoGraph).mpr isUltrahomogeneous_radoGraph

private def cycle5Rot (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := i + k
  invFun i := i - k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj, Equiv.coe_fn_mk, add_sub_add_right_eq_sub]

private def cycle5Refl : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj, Equiv.coe_fn_mk, neg_sub_neg]
    exact or_comm

private lemma cycleGraph_five_homog_of_fix0_oriented {S : Set (Fin 5)}
    (f : S → Fin 5)
    (hinj : Function.Injective f)
    (hf : ∀ x y : S,
      (cycleGraph 5).Adj (f x) (f y) ↔ (cycleGraph 5).Adj x.1 y.1)
    (h0 : ∃ h : (0 : Fin 5) ∈ S, f ⟨0, h⟩ = 0)
    (hn14 : ¬ ∃ x : S, x.1 = 1 ∧ f x = 4)
    (hn41 : ¬ ∃ x : S, x.1 = 4 ∧ f x = 1)
    (hn23 : ¬ ∃ x : S, x.1 = 2 ∧ f x = 3)
    (hn32 : ¬ ∃ x : S, x.1 = 3 ∧ f x = 2) :
    ∀ x : S, f x = x.1 := by
  obtain ⟨h0S, hf0⟩ := h0
  have hadj0 (x : S) :
      (cycleGraph 5).Adj 0 (f x) ↔ (cycleGraph 5).Adj 0 x.1 := by
    have h := hf ⟨0, h0S⟩ x
    rwa [hf0] at h
  have hne0 (x : S) (hx : x.1 ≠ 0) : f x ≠ 0 := fun h ↦
    hx (congrArg Subtype.val (hinj (h.trans hf0.symm)))
  have fin5_cases (z : Fin 5) :
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
    rcases z with ⟨k, hk⟩
    match k with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | n + 5 => omega
  have h1_eq : ∀ x : S, x.1 = 1 → f x = 1 := fun x hx ↦ by
    have ha : (cycleGraph 5).Adj 0 (f x) := by rw [hadj0 x, hx]; decide
    have hn4 : f x ≠ 4 := fun h ↦ hn14 ⟨x, hx, h⟩
    rcases fin5_cases (f x) with h | h | h | h | h
    · rw [h] at ha; exact absurd ha (by decide)
    · exact h
    · rw [h] at ha; exact absurd ha (by decide)
    · rw [h] at ha; exact absurd ha (by decide)
    · exact absurd h hn4
  have h4_eq : ∀ x : S, x.1 = 4 → f x = 4 := fun x hx ↦ by
    have ha : (cycleGraph 5).Adj 0 (f x) := by rw [hadj0 x, hx]; decide
    have hn1 : f x ≠ 1 := fun h ↦ hn41 ⟨x, hx, h⟩
    rcases fin5_cases (f x) with h | h | h | h | h
    · rw [h] at ha; exact absurd ha (by decide)
    · exact absurd h hn1
    · rw [h] at ha; exact absurd ha (by decide)
    · rw [h] at ha; exact absurd ha (by decide)
    · exact h
  have h2_eq : ∀ x : S, x.1 = 2 → f x = 2 := fun x hx ↦ by
    have ha0 : ¬ (cycleGraph 5).Adj 0 (f x) := by rw [hadj0 x, hx]; decide
    have h0' : f x ≠ 0 := hne0 x (by simp [hx])
    have hn3 : f x ≠ 3 := fun h ↦ hn23 ⟨x, hx, h⟩
    rcases fin5_cases (f x) with h | h | h | h | h
    · exact absurd h h0'
    · exact absurd (by decide : (cycleGraph 5).Adj 0 1) (by rwa [← h])
    · exact h
    · exact absurd h hn3
    · exact absurd (by decide : (cycleGraph 5).Adj 0 4) (by rwa [← h])
  have h3_eq : ∀ x : S, x.1 = 3 → f x = 3 := fun x hx ↦ by
    have ha0 : ¬ (cycleGraph 5).Adj 0 (f x) := by rw [hadj0 x, hx]; decide
    have h0' : f x ≠ 0 := hne0 x (by simp [hx])
    have hn2 : f x ≠ 2 := fun h ↦ hn32 ⟨x, hx, h⟩
    rcases fin5_cases (f x) with h | h | h | h | h
    · exact absurd h h0'
    · exact absurd (by decide : (cycleGraph 5).Adj 0 1) (by rwa [← h])
    · exact absurd h hn2
    · exact h
    · exact absurd (by decide : (cycleGraph 5).Adj 0 4) (by rwa [← h])
  intro x
  rcases fin5_cases x.1 with hx | hx | hx | hx | hx
  · exact (congrArg f (Subtype.ext hx)).trans hf0 |>.trans hx.symm
  · exact (h1_eq x hx).trans hx.symm
  · exact (h2_eq x hx).trans hx.symm
  · exact (h3_eq x hx).trans hx.symm
  · exact (h4_eq x hx).trans hx.symm

private lemma cycleGraph_five_homog_of_fix0 {S : Set (Fin 5)}
    (f : S → Fin 5)
    (hinj : Function.Injective f)
    (hf : ∀ x y : S,
      (cycleGraph 5).Adj (f x) (f y) ↔ (cycleGraph 5).Adj x.1 y.1)
    (h0 : ∃ h : (0 : Fin 5) ∈ S, f ⟨0, h⟩ = 0) :
    ∃ σ : cycleGraph 5 ≃g cycleGraph 5, ∀ x : S, σ x.1 = f x := by
  have flip_iff : ∀ (g : S → Fin 5),
      (∀ x : S, (-(g x) : Fin 5) = x.1) →
      ∀ x : S, cycle5Refl x.1 = g x := fun g hneg x ↦ by
    change -(x.1) = g x
    rw [← hneg x, neg_neg]
  by_cases hswap :
      (∃ x : S, x.1 = 1 ∧ f x = 4) ∨
      (∃ x : S, x.1 = 4 ∧ f x = 1) ∨
      (∃ x : S, x.1 = 2 ∧ f x = 3) ∨
      (∃ x : S, x.1 = 3 ∧ f x = 2)
  · let f' : S → Fin 5 := fun x ↦ -(f x)
    have hf'inj : Function.Injective f' := fun x y h ↦ hinj (neg_inj.mp h)
    have hf'adj : ∀ x y : S,
        (cycleGraph 5).Adj (f' x) (f' y) ↔ (cycleGraph 5).Adj x.1 y.1 := fun x y ↦ by
      change (cycleGraph 5).Adj (cycle5Refl (f x)) (cycle5Refl (f y)) ↔ (cycleGraph 5).Adj x.1 y.1
      rw [cycle5Refl.map_adj_iff, hf x y]
    have hf'0 : ∃ h : (0 : Fin 5) ∈ S, f' ⟨0, h⟩ = 0 :=
      ⟨h0.1, by simp [f', h0.2]⟩
    have hno14 : ¬ ∃ x : S, x.1 = 1 ∧ f' x = 4 := by
      rintro ⟨x, hx1, hfx4⟩
      have hfx1 : f x = 1 := by
        have h1 : -(f x) = 4 := hfx4
        have h2 := congrArg Neg.neg h1
        rw [neg_neg] at h2; exact h2.trans (by decide)
      rcases hswap with ⟨y, hy1, hfy4⟩ | ⟨y, hy4, hfy1⟩ | ⟨y, hy2, hfy3⟩ | ⟨y, hy3, hfy2⟩
      · have : x = y := Subtype.ext (hx1.trans hy1.symm)
        rw [this, hfy4] at hfx1; exact absurd hfx1 (by decide)
      · have := congrArg Subtype.val (hinj (hfx1.trans hfy1.symm))
        rw [hx1, hy4] at this; exact absurd this (by decide)
      · have hadj : (cycleGraph 5).Adj x.1 y.1 := by rw [hx1, hy2]; decide
        have hadj' := (hf x y).mpr hadj
        rw [hfx1, hfy3] at hadj'; exact absurd hadj' (by decide)
      · have hadj : ¬ (cycleGraph 5).Adj x.1 y.1 := by rw [hx1, hy3]; decide
        have hadj' := mt (hf x y).mp hadj
        rw [hfx1, hfy2] at hadj'; exact absurd (by decide) hadj'
    have hno41 : ¬ ∃ x : S, x.1 = 4 ∧ f' x = 1 := by
      rintro ⟨x, hx4, hfx1⟩
      have hfx4 : f x = 4 := by
        have h1 : -(f x) = 1 := hfx1
        have h2 := congrArg Neg.neg h1
        rw [neg_neg] at h2; exact h2.trans (by decide)
      rcases hswap with ⟨y, hy1, hfy4⟩ | ⟨y, hy4, hfy1⟩ | ⟨y, hy2, hfy3⟩ | ⟨y, hy3, hfy2⟩
      · have := congrArg Subtype.val (hinj (hfx4.trans hfy4.symm))
        rw [hx4, hy1] at this; exact absurd this (by decide)
      · have : x = y := Subtype.ext (hx4.trans hy4.symm)
        rw [this, hfy1] at hfx4; exact absurd hfx4 (by decide)
      · have hadj : ¬ (cycleGraph 5).Adj x.1 y.1 := by rw [hx4, hy2]; decide
        have hadj' := mt (hf x y).mp hadj
        rw [hfx4, hfy3] at hadj'; exact absurd (by decide) hadj'
      · have hadj : (cycleGraph 5).Adj x.1 y.1 := by rw [hx4, hy3]; decide
        have hadj' := (hf x y).mpr hadj
        rw [hfx4, hfy2] at hadj'; exact absurd hadj' (by decide)
    have hno23 : ¬ ∃ x : S, x.1 = 2 ∧ f' x = 3 := by
      rintro ⟨x, hx2, hfx3⟩
      have hfx2 : f x = 2 := by
        have h1 : -(f x) = 3 := hfx3
        have h2 := congrArg Neg.neg h1
        rw [neg_neg] at h2; exact h2.trans (by decide)
      rcases hswap with ⟨y, hy1, hfy4⟩ | ⟨y, hy4, hfy1⟩ | ⟨y, hy2, hfy3⟩ | ⟨y, hy3, hfy2⟩
      · have hadj : (cycleGraph 5).Adj x.1 y.1 := by rw [hx2, hy1]; decide
        have hadj' := (hf x y).mpr hadj
        rw [hfx2, hfy4] at hadj'; exact absurd hadj' (by decide)
      · have hadj : ¬ (cycleGraph 5).Adj x.1 y.1 := by rw [hx2, hy4]; decide
        have hadj' := mt (hf x y).mp hadj
        rw [hfx2, hfy1] at hadj'; exact absurd (by decide) hadj'
      · have : x = y := Subtype.ext (hx2.trans hy2.symm)
        rw [this, hfy3] at hfx2; exact absurd hfx2 (by decide)
      · have := congrArg Subtype.val (hinj (hfx2.trans hfy2.symm))
        rw [hx2, hy3] at this; exact absurd this (by decide)
    have hno32 : ¬ ∃ x : S, x.1 = 3 ∧ f' x = 2 := by
      rintro ⟨x, hx3, hfx2⟩
      have hfx3 : f x = 3 := by
        have h1 : -(f x) = 2 := hfx2
        have h2 := congrArg Neg.neg h1
        rw [neg_neg] at h2; exact h2.trans (by decide)
      rcases hswap with ⟨y, hy1, hfy4⟩ | ⟨y, hy4, hfy1⟩ | ⟨y, hy2, hfy3⟩ | ⟨y, hy3, hfy2⟩
      · have hadj : ¬ (cycleGraph 5).Adj x.1 y.1 := by rw [hx3, hy1]; decide
        have hadj' := mt (hf x y).mp hadj
        rw [hfx3, hfy4] at hadj'; exact absurd (by decide) hadj'
      · have hadj : (cycleGraph 5).Adj x.1 y.1 := by rw [hx3, hy4]; decide
        have hadj' := (hf x y).mpr hadj
        rw [hfx3, hfy1] at hadj'; exact absurd hadj' (by decide)
      · have := congrArg Subtype.val (hinj (hfx3.trans hfy3.symm))
        rw [hx3, hy2] at this; exact absurd this (by decide)
      · have : x = y := Subtype.ext (hx3.trans hy3.symm)
        rw [this, hfy2] at hfx3; exact absurd hfx3 (by decide)
    refine ⟨cycle5Refl, flip_iff f ?_⟩
    exact cycleGraph_five_homog_of_fix0_oriented f' hf'inj hf'adj hf'0 hno14 hno41 hno23 hno32
  · push Not at hswap
    obtain ⟨hn14, hn41, hn23, hn32⟩ := hswap
    exact ⟨_root_.SimpleGraph.Iso.refl, fun x ↦ (cycleGraph_five_homog_of_fix0_oriented f hinj hf h0
      (fun ⟨a, ha1, hfa4⟩ ↦ hn14 a ha1 hfa4)
      (fun ⟨a, ha4, hfa1⟩ ↦ hn41 a ha4 hfa1)
      (fun ⟨a, ha2, hfa3⟩ ↦ hn23 a ha2 hfa3)
      (fun ⟨a, ha3, hfa2⟩ ↦ hn32 a ha3 hfa2) x).symm⟩

/-- `cycleGraph 5` is `FirstOrder.Language.graph`-ultrahomogeneous (demonstrating sharpness of
`[Infinite V]` in the Lachlan–Woodrow classification). -/
theorem isUltrahomogeneous_cycleGraph_five :
    @Language.IsUltrahomogeneous Language.graph (Fin 5) (cycleGraph 5).structure := by
  let _ := (cycleGraph 5).structure
  refine eq_equiv_of_isUltrahomogeneous_graph fun S _ φ ↦ ?_
  by_cases hSne : (S : Set (Fin 5)).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hSne
    let rot1 := cycle5Rot (-a₀)
    let rot2 := cycle5Rot (-(φ ⟨a₀, ha₀⟩))
    let S' : Set (Fin 5) := {x : Fin 5 | x + a₀ ∈ (S : Set (Fin 5))}
    let f' : S' → Fin 5 := fun x ↦ rot2 (φ ⟨x.1 + a₀, x.2⟩)
    have hf'inj : Function.Injective f' := fun x y h ↦ by
      have h0 : rot2 (φ ⟨x.1 + a₀, x.2⟩) = rot2 (φ ⟨y.1 + a₀, y.2⟩) := h
      have h1 : (⟨x.1 + a₀, x.2⟩ : S) = ⟨y.1 + a₀, y.2⟩ := φ.injective (rot2.injective h0)
      exact Subtype.ext (add_right_cancel (congrArg Subtype.val h1))
    have hf'adj : ∀ x y : S',
        (cycleGraph 5).Adj (f' x) (f' y) ↔ (cycleGraph 5).Adj x.1 y.1 := fun x y ↦ by
      dsimp only [f']
      rw [rot2.map_adj_iff]
      have h1 := φ.map_rel Language.adj ![⟨x.1 + a₀, x.2⟩, ⟨y.1 + a₀, y.2⟩]
      change (cycleGraph 5).Adj (φ ⟨x.1 + a₀, x.2⟩) (φ ⟨y.1 + a₀, y.2⟩) ↔
        (cycleGraph 5).Adj (x.1 + a₀) (y.1 + a₀) at h1
      rwa [show (cycleGraph 5).Adj (x.1 + a₀) (y.1 + a₀) ↔ (cycleGraph 5).Adj x.1 y.1 from
        (cycle5Rot a₀).map_adj_iff] at h1
    have h0S' : (0 : Fin 5) ∈ S' := by simpa [S'] using ha₀
    have hf'0 : f' ⟨0, h0S'⟩ = 0 := by
      have hsub : (⟨(0 : Fin 5) + a₀, h0S'⟩ : S) = ⟨a₀, ha₀⟩ := Subtype.ext (zero_add a₀)
      change (φ ⟨0 + a₀, h0S'⟩) + (-(φ ⟨a₀, ha₀⟩)) = 0
      rw [hsub, add_neg_cancel]
    obtain ⟨σ, hσ⟩ := cycleGraph_five_homog_of_fix0 f' hf'inj hf'adj ⟨h0S', hf'0⟩
    refine ⟨(rot1.trans σ).trans rot2.symm, fun s ↦ ?_⟩
    let s' : S' := ⟨rot1 s.1, by
      change s.1 + (-a₀) + a₀ ∈ (S : Set (Fin 5))
      rw [neg_add_cancel_right]; exact s.2⟩
    have hs'_eq : (⟨s'.1 + a₀, s'.2⟩ : S) = s := Subtype.ext (neg_add_cancel_right s.1 a₀)
    have h0 := hσ s'
    change σ (rot1 s.1) = f' s' at h0
    change rot2.symm (σ (rot1 s.1)) = φ s
    rw [h0]
    dsimp only [f']
    rw [hs'_eq, rot2.symm_apply_apply]
  · exact ⟨_root_.SimpleGraph.Iso.refl, fun s ↦ False.elim (hSne ⟨s.1, s.2⟩)⟩

/-- `(cycleGraph 5)ᶜ` is `FirstOrder.Language.graph`-ultrahomogeneous. -/
theorem isUltrahomogeneous_cycleGraph_five_compl :
    @Language.IsUltrahomogeneous Language.graph (Fin 5) (cycleGraph 5)ᶜ.structure :=
  (compl_isUltrahomogeneous_graph_iff (cycleGraph 5)).mpr isUltrahomogeneous_cycleGraph_five

/-- `cycleGraph 5` is not isomorphic to any disjoint union of complete graphs. -/
theorem not_cycleGraph_five_iso_disjointUnion_top (ι κ : Type*) :
    IsEmpty (cycleGraph 5 ≃g disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))) := by
  refine ⟨fun e ↦ ?_⟩
  have hadj01 : (cycleGraph 5).Adj 0 1 := by decide
  have hadj12 : (cycleGraph 5).Adj 1 2 := by decide
  have hadj02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
  have h1 := e.map_adj_iff.mpr hadj01
  have h2 := e.map_adj_iff.mpr hadj12
  rw [disjointUnion_adj] at h1 h2
  obtain ⟨hi01, _⟩ := h1
  obtain ⟨hi12, _⟩ := h2
  have hne : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hadj02' : (disjointUnion (fun _ : ι ↦ (⊤ : SimpleGraph κ))).Adj (e 0) (e 2) := by
    rw [disjointUnion_adj]
    refine ⟨hi01.trans hi12, fun h ↦ hne (Sigma.ext (hi01.trans hi12) ?_)⟩
    simpa using h
  exact hadj02 (e.map_adj_iff.mp hadj02')

/-- `cycleGraph 5` is not isomorphic to any symmetric complete multipartite graph
`completeMultipartiteGraph (fun _ : ι ↦ κ)`. -/
theorem not_cycleGraph_five_iso_completeMultipartiteGraph (ι κ : Type*) :
    IsEmpty (cycleGraph 5 ≃g completeMultipartiteGraph (fun _ : ι ↦ κ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hadj13 : ¬ (cycleGraph 5).Adj 1 3 := by decide
  have hadj14 : ¬ (cycleGraph 5).Adj 1 4 := by decide
  have hadj34 : (cycleGraph 5).Adj 3 4 := by decide
  have h13 : (e 1).1 = (e 3).1 := by
    by_contra h
    exact hadj13 (e.map_adj_iff.mp h)
  have h14 : (e 1).1 = (e 4).1 := by
    by_contra h
    exact hadj14 (e.map_adj_iff.mp h)
  exact (e.map_adj_iff.mpr hadj34) (h13.symm.trans h14)

end BaseCasesAndSharpness

section ClassificationAndReducts

/-- **Lachlan–Woodrow Classification Theorem** (Lachlan–Woodrow 1980, *Countable
ultrahomogeneous undirected graphs*, Trans. Amer. Math. Soc. 262, no. 1, 51–94,
DOI:10.1090/s0002-9947-1980-0583847-2): every countably infinite
`FirstOrder.Language.graph`-ultrahomogeneous simple graph `G` on `V` is isomorphic
(either directly or after taking complements) to one of:
1. the empty graph `⊥ : SimpleGraph ℕ`,
2. a disjoint union of `ω` finite cliques `K_m` (`m ≥ 2`),
3. a disjoint union of `n ≥ 2` infinite cliques `K_ω`,
4. a disjoint union of `ω` infinite cliques `K_ω`,
5. Henson's universal `K_n`-free graph `H_n` (`n ≥ 3`), or
6. the Rado graph `TauCeti.radoGraph`. -/
megatheorem lachlanWoodrow_ultrahomogeneous_classification
    {V : Type u} [Countable V] [Infinite V] (G : SimpleGraph V)
    (hG : @Language.IsUltrahomogeneous Language.graph V G.structure) :
    (Nonempty (G ≃g (⊥ : SimpleGraph ℕ)) ∨ Nonempty (Gᶜ ≃g (⊥ : SimpleGraph ℕ))) ∨
    (∃ m : ℕ, 2 ≤ m ∧
      (Nonempty (G ≃g disjointUnion (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin m)))) ∨
       Nonempty (Gᶜ ≃g disjointUnion (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin m)))))) ∨
    (∃ n : ℕ, 2 ≤ n ∧
      (Nonempty (G ≃g disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph ℕ))) ∨
       Nonempty (Gᶜ ≃g disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph ℕ))))) ∨
    (Nonempty (G ≃g disjointUnion (fun _ : ℕ ↦ (⊤ : SimpleGraph ℕ))) ∨
     Nonempty (Gᶜ ≃g disjointUnion (fun _ : ℕ ↦ (⊤ : SimpleGraph ℕ)))) ∨
    (∃ n : ℕ, 3 ≤ n ∧ (IsUniversalCliqueFree n G ∨ IsUniversalCliqueFree n Gᶜ)) ∨
    Nonempty (G ≃g TauCeti.radoGraph)

/-- **Henson Graph Reduct Rigidity** (Thomas 1991; Bennett 1997, *The reducts of some infinite
homogeneous graphs and tournaments*, J. Symbolic Logic 62, 783–800; Agarwal–Kompatscher 2018,
*Pairwise nonisomorphic maximal-closed subgroups of `Sym(ℕ)` via the classification of the reducts
of the Henson digraphs*, J. Symbolic Logic 83, no. 2, 395–415): for every `n ≥ 3` and universal
`K_n`-free simple graph `G` on `V`, `Aut(G)` is a maximal closed subgroup of `Equiv.Perm V`,
so any first-order structure `(V, L0)` preserved by all graph automorphisms of `G` has
automorphism group equal either to `Aut(G)` or to `Equiv.Perm V` (all permutations). -/
theorem henson_cliqueFree_no_proper_nontrivial_reduct
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} (G : SimpleGraph V)
    (hG : IsUniversalCliqueFree n G)
    (L0 : Language.{u, v}) (S0 : L0.Structure V)
    (hRed : ∀ f : G ≃g G, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = f.toEquiv) :
    (∀ g : @Language.Equiv L0 V V S0 S0, ∃ f : G ≃g G, f.toEquiv = g.toEquiv) ∨
    (∀ p : Equiv.Perm V, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = p) :=
  reduct_dichotomy_of_universal_cliqueFree hn G hG.1 hG.2.1 hG.2.2 L0 S0 hRed

/-- Complement form of `PaperLib.SimpleGraph.henson_cliqueFree_no_proper_nontrivial_reduct`: for
`n ≥ 3`, the complement of any universal `K_n`-free graph also admits no proper nontrivial general
reduct. -/
theorem henson_cliqueFree_compl_no_proper_nontrivial_reduct
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} (G : SimpleGraph V)
    (hG : IsUniversalCliqueFree n Gᶜ)
    (L₀ : Language.{u, v}) (S₀ : L₀.Structure V)
    (hRed : ∀ σ : G ≃g G, ∃ ψ : @Language.Equiv L₀ V V S₀ S₀, ψ.toEquiv = σ.toEquiv) :
    (∀ ψ : @Language.Equiv L₀ V V S₀ S₀, ∃ σ : G ≃g G, σ.toEquiv = ψ.toEquiv) ∨
    (∀ τ : Equiv.Perm V, ∃ ψ : @Language.Equiv L₀ V V S₀ S₀, ψ.toEquiv = τ) := by
  have hRed' : ∀ σ : Gᶜ ≃g Gᶜ, ∃ ψ : @Language.Equiv L₀ V V S₀ S₀, ψ.toEquiv = σ.toEquiv := by
    intro σ
    let σ' : G ≃g G :=
      { toEquiv := σ.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          by_cases hab : a = b
          · subst hab; simp
          · have hσab : σ a ≠ σ b := σ.injective.ne hab
            have h := σ.map_adj_iff (v := a) (w := b)
            simp only [compl_adj, ne_eq, hσab, not_false_eq_true, true_and, hab] at h
            exact not_iff_not.mp h }
    exact hRed σ'
  rcases henson_cliqueFree_no_proper_nontrivial_reduct hn Gᶜ hG L₀ S₀ hRed' with h1 | h2
  · refine Or.inl fun ψ ↦ ?_
    obtain ⟨σ, hσ⟩ := h1 ψ
    refine ⟨{ toEquiv := σ.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }, hσ⟩
    by_cases hab : a = b
    · subst hab; simp
    · have hσab : σ a ≠ σ b := σ.injective.ne hab
      have h := σ.map_adj_iff (v := a) (w := b)
      simp only [compl_adj, ne_eq, hσab, not_false_eq_true, true_and, hab] at h
      exact not_iff_not.mp h
  · exact Or.inr h2

end ClassificationAndReducts

end PaperLib.SimpleGraph

