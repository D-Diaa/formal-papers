module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.Combinatorics.SimpleGraph.CliqueGraph.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.FaceCount
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Simplicial Collapse, Dowker Clique Nerves, and Graph Homotopy Equivalence

Topological combinatorics of Whitney clique complexes and iterated clique graphs $K^n(G)$ on
canonical Mathlib `SimpleGraph` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): graph homotopy equivalence via geometric realizations, homotopy $K$-invariance and
$K$-permanence, Prisner's dominated-vertex removal and dismantlability contractibility theorems,
Boulet–Fieux–Jouve / Larrión–Pizaña–Villarroel-Flores edge-removal homotopy invariance, the Dowker
clique-nerve homotopy equivalence, Prisner's Helly $K$-permanence theorem, the
Larrión–Pizaña–Villarroel-Flores unique-clique-triangle collapse theorem, and concrete witnesses.

## Main definitions

- `PaperLib.SimpleGraph.GraphHomotopyEquiv`: graph homotopy equivalence $G \simeq H$ via
  geometric realizations of Whitney clique complexes.
- `PaperLib.SimpleGraph.IsHomotopyKInvariant`: homotopy $K$-invariance $G \simeq K(G)$.
- `PaperLib.SimpleGraph.IsHomotopyKPermanent`: homotopy $K$-permanence $G \simeq K^n(G)$ for all
  $n \ge 1$.
- `PaperLib.SimpleGraph.cliqueNerve`: Dowker clique nerve $\mathcal{N}(G)$ on maximal cliques of
  `G`.

## Main results

- **Graph homotopy equivalence & $K$-invariance**:
  `PaperLib.SimpleGraph.graphHomotopyEquiv_def`, `PaperLib.SimpleGraph.graphHomotopyEquiv_iff`,
  `PaperLib.SimpleGraph.GraphHomotopyEquiv.refl`,
  `PaperLib.SimpleGraph.GraphHomotopyEquiv.symm`,
  `PaperLib.SimpleGraph.GraphHomotopyEquiv.trans`,
  `PaperLib.SimpleGraph.Iso.graphHomotopyEquiv`,
  `PaperLib.SimpleGraph.GraphHomotopyEquiv.contractibleSpace_iff`,
  `PaperLib.SimpleGraph.isHomotopyKInvariant_def`,
  `PaperLib.SimpleGraph.isHomotopyKInvariant_iff`,
  `PaperLib.SimpleGraph.Iso.isHomotopyKInvariant_iff`,
  `PaperLib.SimpleGraph.isHomotopyKPermanent_def`,
  `PaperLib.SimpleGraph.isHomotopyKPermanent_iff`,
  `PaperLib.SimpleGraph.IsHomotopyKPermanent.isHomotopyKInvariant`,
  `PaperLib.SimpleGraph.IsHomotopyKPermanent.forall`,
  `PaperLib.SimpleGraph.Iso.isHomotopyKPermanent_iff`.
- **Prisner's dominated-vertex & dismantlability theorems**:
  `PaperLib.SimpleGraph.IsClosedDominatedBy.graphHomotopyEquiv_induce_compl`,
  `PaperLib.SimpleGraph.HasDominationSubgraph.graphHomotopyEquiv`,
  `PaperLib.SimpleGraph.IsDismantlable.contractibleSpace`.
- **Edge-removal homotopy invariance**:
  `PaperLib.SimpleGraph.graphHomotopyEquiv_deleteEdges_singleton`.
- **Dowker clique nerve & Prisner's Helly theorem**: `PaperLib.SimpleGraph.cliqueNerve_def`,
  `PaperLib.SimpleGraph.mem_cliqueNerve_iff`,
  `PaperLib.SimpleGraph.cliqueNerve_le_maxCliqueGraph`,
  `PaperLib.SimpleGraph.sameContiguityClass_orderComplexMap_of_le`,
  `PaperLib.SimpleGraph.cliqueComplexHomotopyEquivCliqueNerve`,
  `PaperLib.SimpleGraph.IsCliqueHelly.isHomotopyKInvariant`,
  `PaperLib.SimpleGraph.IsCliqueHelly.isHomotopyKPermanent`.
- **Unique-clique-triangle collapse (Larrión–Pizaña–Villarroel-Flores)**:
  `PaperLib.SimpleGraph.isHomotopyKInvariant_of_octahedronFree_of_unique_clique_triangle`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.contractibleSpace_top_fin_three`,
  `PaperLib.SimpleGraph.isHomotopyKPermanent_cycleGraph_four`,
  `PaperLib.SimpleGraph.graphHomotopyEquiv_diamond_delete_chord`.

## References

- J. A. Barmak and E. G. Minian, "Strong homotopy types, nerves and collapses," *Discrete Comput.
  Geom.* (2011), `doi:10.1007/s00454-011-9357-5`.
- R. Boulet, É. Fieux, and B. Jouve (2010), simplicial simple-homotopy edge removal in flag
  complexes.
- C. H. Dowker, "Homology groups of relations," *Ann. of Math.* (1952), `doi:10.2307/1969768`.
- M. E. Frías-Armenta, V. Neumann-Lara, and M. A. Pizaña, "Dismantlings and iterated clique
  graphs," *Discrete Math.* **282** (2004), no. 1–3, 263–265,
  `doi:10.1016/j.disc.2003.12.011`.
- F. Larrión, M. A. Pizaña, and R. Villarroel-Flores (2009, 2013), homotopy $K$-invariance via
  unique-clique-triangle collapse and complete-neighborhood edge removal.
- E. Prisner, "Convergence of iterated clique graphs," *Discrete Math.* **103** (1992), no. 2,
  199–207, `doi:10.1016/0012-365x(92)90270-p`.
- D. Quillen, "Homotopy properties of the poset of nontrivial $p$-subgroups of a group,"
  *Adv. Math.* **28** (1978), 101–128.
-/

public section

open ContinuousMap SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Graph Homotopy Equivalence, $K$-Invariance, and $K$-Permanence -/

section GraphHomotopyEquiv

variable {V W U : Type*}

/-- Two simple graphs `G` and `H` are **homotopy equivalent** ($G \simeq H$) when the geometric
realizations of their Whitney clique complexes are homotopy equivalent. -/
def GraphHomotopyEquiv (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
    AbstractSimplicialComplex.Realization H.cliqueComplex)

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphHomotopyEquiv`. -/
lemma graphHomotopyEquiv_def (G : SimpleGraph V) (H : SimpleGraph W) :
    GraphHomotopyEquiv G H =
      Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
        AbstractSimplicialComplex.Realization H.cliqueComplex) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.GraphHomotopyEquiv`. -/
@[simp, grind =]
theorem graphHomotopyEquiv_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    GraphHomotopyEquiv G H ↔
      Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
        AbstractSimplicialComplex.Realization H.cliqueComplex) := Iff.rfl

/-- Graph homotopy equivalence is reflexive. -/
@[refl]
theorem GraphHomotopyEquiv.refl (G : SimpleGraph V) : GraphHomotopyEquiv G G :=
  ⟨ContinuousMap.HomotopyEquiv.refl _⟩

/-- Graph homotopy equivalence is symmetric. -/
@[symm]
theorem GraphHomotopyEquiv.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : GraphHomotopyEquiv G H) : GraphHomotopyEquiv H G :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Graph homotopy equivalence is transitive. -/
@[trans]
theorem GraphHomotopyEquiv.trans {G : SimpleGraph V} {H : SimpleGraph W} {P : SimpleGraph U}
    (hGH : GraphHomotopyEquiv G H) (hHP : GraphHomotopyEquiv H P) : GraphHomotopyEquiv G P :=
  let ⟨e₁⟩ := hGH; let ⟨e₂⟩ := hHP; ⟨e₁.trans e₂⟩

/-- Every graph isomorphism induces a graph homotopy equivalence via homeomorphism of Whitney
clique complexes. -/
theorem Iso.graphHomotopyEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    GraphHomotopyEquiv G H := by
  classical
  let f := e.toHom.cliqueComplexMap
  let g := e.symm.toHom.cliqueComplexMap
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro v; simp [f, g]
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro w; simp [f, g]
  exact ⟨(f.realizationHomeomorph g hgf hfg).toHomotopyEquiv⟩

/-- Graph homotopy equivalence preserves and reflects contractibility of Whitney clique
complexes. -/
theorem GraphHomotopyEquiv.contractibleSpace_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (h : GraphHomotopyEquiv G H) :
    ContractibleSpace (AbstractSimplicialComplex.Realization G.cliqueComplex) ↔
      ContractibleSpace (AbstractSimplicialComplex.Realization H.cliqueComplex) :=
  let ⟨e⟩ := h; e.contractibleSpace_iff

/-- A simple graph `G` is **homotopy $K$-invariant** if $G \simeq K(G)$. -/
def IsHomotopyKInvariant (G : SimpleGraph V) : Prop :=
  GraphHomotopyEquiv G (maxCliqueGraph G)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHomotopyKInvariant`. -/
lemma isHomotopyKInvariant_def (G : SimpleGraph V) :
    IsHomotopyKInvariant G = GraphHomotopyEquiv G (maxCliqueGraph G) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHomotopyKInvariant`. -/
@[simp, grind =]
theorem isHomotopyKInvariant_iff {G : SimpleGraph V} :
    IsHomotopyKInvariant G ↔ GraphHomotopyEquiv G (maxCliqueGraph G) := Iff.rfl

/-- Homotopy $K$-invariance is preserved and reflected by graph isomorphisms. -/
theorem Iso.isHomotopyKInvariant_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHomotopyKInvariant G ↔ IsHomotopyKInvariant H :=
  ⟨fun h ↦ (Iso.graphHomotopyEquiv e.symm).trans
      (h.trans (Iso.graphHomotopyEquiv (Iso.maxCliqueGraph e))),
   fun h ↦ (Iso.graphHomotopyEquiv e).trans
      (h.trans (Iso.graphHomotopyEquiv (Iso.maxCliqueGraph e.symm)))⟩

/-- A simple graph `G` is **homotopy $K$-permanent** if $G \simeq K^n(G)$ for all $n \ge 1$. -/
def IsHomotopyKPermanent (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 1 ≤ n → GraphHomotopyEquiv G (iterMaxCliqueGraph G n)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHomotopyKPermanent`. -/
lemma isHomotopyKPermanent_def (G : SimpleGraph V) :
    IsHomotopyKPermanent G =
      (∀ n : ℕ, 1 ≤ n → GraphHomotopyEquiv G (iterMaxCliqueGraph G n)) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHomotopyKPermanent`. -/
@[grind =]
theorem isHomotopyKPermanent_iff {G : SimpleGraph V} :
    IsHomotopyKPermanent G ↔
      ∀ n : ℕ, 1 ≤ n → GraphHomotopyEquiv G (iterMaxCliqueGraph G n) := Iff.rfl

/-- Every homotopy $K$-permanent graph is homotopy $K$-invariant ($n = 1$). -/
theorem IsHomotopyKPermanent.isHomotopyKInvariant {G : SimpleGraph V}
    (h : IsHomotopyKPermanent G) : IsHomotopyKInvariant G :=
  h 1 le_rfl

/-- Every homotopy $K$-permanent graph `G` satisfies $G \simeq K^n(G)$ for all `n : ℕ` (including
`n = 0`). -/
theorem IsHomotopyKPermanent.forall {G : SimpleGraph V} (h : IsHomotopyKPermanent G) (n : ℕ) :
    GraphHomotopyEquiv G (iterMaxCliqueGraph G n) := by
  rcases n with _ | n
  · exact GraphHomotopyEquiv.refl G
  · exact h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Homotopy $K$-permanence is preserved and reflected by graph isomorphisms. -/
theorem Iso.isHomotopyKPermanent_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHomotopyKPermanent G ↔ IsHomotopyKPermanent H :=
  ⟨fun h n hn ↦ (Iso.graphHomotopyEquiv e.symm).trans
      ((h n hn).trans (Iso.graphHomotopyEquiv (Iso.iterMaxCliqueGraph e n))),
   fun h n hn ↦ (Iso.graphHomotopyEquiv e).trans
      ((h n hn).trans (Iso.graphHomotopyEquiv (Iso.iterMaxCliqueGraph e.symm n)))⟩

end GraphHomotopyEquiv

/-! ### 2. Prisner's Dominated-Vertex and Dismantlability Theorems, and Edge Removal -/

section CollapseAndPrisner

private lemma card_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
  have heq : ({x}ᶜ : Set V) ≃ {z : V // ¬ (z = x)} :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff
  have h1 : Fintype.card {z : V // z = x} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hz⟩ ↦ Subtype.ext hz⟩
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl (fun z : V ↦ z = x), h1]

private lemma realization_homotopyEquiv_set_of_collapsesTo {α : Type*}
    {A : AbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex α}
    (hcol : PreAbstractSimplicialComplex.CollapsesTo A.toPreAbstractSimplicialComplex L) :
    Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ
      {z : AbstractSimplicialComplex.Realization A // z.1.support ∈ L}) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hcol.exists_strong_deformation_retraction (A := A) le_rfl
  let X : Set (AbstractSimplicialComplex.Realization A) :=
    {z | z.1.support ∈ A.toPreAbstractSimplicialComplex}
  let Y : Set (AbstractSimplicialComplex.Realization A) := {z | z.1.support ∈ L}
  have hXuniv : X = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ AbstractSimplicialComplex.support_mem A z
  let eX : AbstractSimplicialComplex.Realization A ≃ₜ X :=
    (Homeomorph.Set.univ (AbstractSimplicialComplex.Realization A)).symm.trans
      (Homeomorph.setCongr hXuniv.symm)
  let eDef : Y ≃ₕ X :=
    ContinuousMap.HomotopyEquiv.ofRetraction (fun _ hz ↦ hcol.le hz) r hr H.toHomotopy.symm
  exact ⟨eX.toHomotopyEquiv.trans eDef.symm⟩

private lemma realization_homotopyEquiv_of_collapsesTo {α : Type*}
    {A B : AbstractSimplicialComplex α}
    (hcol : PreAbstractSimplicialComplex.CollapsesTo A.toPreAbstractSimplicialComplex
      B.toPreAbstractSimplicialComplex) :
    Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ
      AbstractSimplicialComplex.Realization B) := by
  classical
  obtain ⟨e₁⟩ := realization_homotopyEquiv_set_of_collapsesTo hcol
  have hBA : B ≤ A := fun σ hσ ↦ hcol.le hσ
  have hYeq : Set.range (AbstractSimplicialComplex.realizationMap hBA) =
      {z : AbstractSimplicialComplex.Realization A |
        z.1.support ∈ B.toPreAbstractSimplicialComplex} := by
    ext z; exact AbstractSimplicialComplex.mem_range_realizationMap hBA z
  let eB : AbstractSimplicialComplex.Realization B ≃ₜ
      {z : AbstractSimplicialComplex.Realization A //
        z.1.support ∈ B.toPreAbstractSimplicialComplex} :=
    (AbstractSimplicialComplex.realizationRangeHomeomorph hBA).trans (Homeomorph.setCongr hYeq)
  exact ⟨e₁.trans eB.symm.toHomotopyEquiv⟩

private lemma collapsesTo_of_pairing {α : Type*} [DecidableEq α]
    {K L : AbstractSimplicialComplex α} (hLK : L ≤ K) (hfin : K.faces.Finite)
    (vOf : Finset α → α)
    (hins : ∀ σ ∈ K, σ ∉ L → insert (vOf σ) σ ∈ K)
    (herase : ∀ σ ∈ K, σ ∉ L → vOf σ ∈ σ → σ.erase (vOf σ) ∈ K ∧ σ.erase (vOf σ) ∉ L)
    (hconst : ∀ σ ∈ K, σ ∉ L → ∀ τ ∈ K, τ ∉ L → σ ⊆ τ → vOf σ = vOf τ) :
    PreAbstractSimplicialComplex.CollapsesTo K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex := by
  let Kp := K.toPreAbstractSimplicialComplex
  let Lp := L.toPreAbstractSimplicialComplex
  suffices haux : ∀ (n : ℕ) (M : PreAbstractSimplicialComplex α),
      Lp ≤ M → M ≤ Kp → M.faces.ncard ≤ n →
      (∀ σ ∈ M, σ ∉ L → vOf σ ∉ σ → insert (vOf σ) σ ∈ M) →
      (∀ τ ∈ K, τ ∉ L → vOf τ ∈ τ → τ ∉ M → τ.erase (vOf τ) ∉ M) →
      PreAbstractSimplicialComplex.CollapsesTo M Lp by
    refine haux Kp.faces.ncard Kp hLK le_rfl le_rfl (fun σ hσ hσL _ ↦ hins σ hσ hσL) ?_
    intro τ hτK _ _ hτnK; exact absurd hτK hτnK
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hLM hMK hcard hMinsert hMerase
    have hMfin : M.faces.Finite := hfin.subset hMK
    by_cases hML : M ≤ Lp
    · exact le_antisymm hML hLM ▸ PreAbstractSimplicialComplex.CollapsesTo.refl M
    · have hex : (M.faces \ Lp.faces).Nonempty := by
        by_contra! hempty
        exact hML fun ρ hρM ↦ by
          by_contra hρL; exact Set.notMem_empty ρ (hempty ▸ ⟨hρM, hρL⟩)
      have hsub_fin : (M.faces \ Lp.faces).Finite := hMfin.sdiff
      let S : Finset (Finset α) := hsub_fin.toFinset
      have hSne : S.Nonempty := let ⟨ρ, hρ⟩ := hex; ⟨ρ, hsub_fin.mem_toFinset.mpr hρ⟩
      obtain ⟨ω, hωS, hωmax⟩ := S.exists_max_image Finset.card hSne
      obtain ⟨hωM, hωL⟩ : ω ∈ M ∧ ω ∉ L := hsub_fin.mem_toFinset.mp hωS
      have hωK : ω ∈ K := hMK hωM
      have hmaxM : ∀ τ ∈ M, ω ⊂ τ → False := fun τ hτM hωτ ↦ by
        have hτL : τ ∉ L := fun hτL ↦
          hωL ((L.isRelLowerSet_faces hτL).2 hωτ.subset (M.isRelLowerSet_faces hωM).1)
        have hle := hωmax τ (hsub_fin.mem_toFinset.mpr ⟨hτM, hτL⟩)
        have hlt := Finset.card_lt_card hωτ; omega
      have hvω : vOf ω ∈ ω := by
        by_contra hnv
        exact hmaxM (insert (vOf ω) ω) (hMinsert ω hωM hωL hnv) (Finset.ssubset_insert hnv)
      let σ := ω.erase (vOf ω)
      obtain ⟨hσK, hσL⟩ := herase ω hωK hωL hvω
      have hσM : σ ∈ M :=
        (M.isRelLowerSet_faces hωM).2 (Finset.erase_subset _ _) (K.isRelLowerSet_faces hσK).1
      have hv_eq : vOf σ = vOf ω := hconst σ hσK hσL ω hωK hωL (Finset.erase_subset _ _)
      have hnvσ : vOf ω ∉ σ := Finset.notMem_erase _ _
      have hω_eq : ω = insert (vOf ω) σ := (Finset.insert_erase hvω).symm
      have hfree : PreAbstractSimplicialComplex.IsFreePair M σ ω := by
        refine ⟨hσM, hωM, Finset.erase_ssubset hvω, fun τ hτM hστ ↦ ?_⟩
        have hτK : τ ∈ K := hMK hτM
        have hτL : τ ∉ L := fun hτL ↦
          hσL ((L.isRelLowerSet_faces hτL).2 hστ (K.isRelLowerSet_faces hσK).1)
        have hvτ_eq : vOf τ = vOf ω := (hconst σ hσK hσL τ hτK hτL hστ).symm.trans hv_eq
        by_cases hvτ : vOf ω ∈ τ
        · refine Or.inr ?_
          have hsub_ωτ : ω ⊆ τ := by rw [hω_eq]; exact Finset.insert_subset hvτ hστ
          by_cases heq_ωτ : ω = τ
          · exact heq_ωτ.symm
          · exact False.elim (hmaxM τ hτM (lt_of_le_of_ne hsub_ωτ heq_ωτ))
        · refine Or.inl ?_
          have hnvτ : vOf τ ∉ τ := hvτ_eq ▸ hvτ
          have hinsτM : insert (vOf τ) τ ∈ M := hMinsert τ hτM hτL hnvτ
          by_cases heq_στ : σ = τ
          · exact heq_στ.symm
          · have hlt_στ : σ.card < τ.card := Finset.card_lt_card (lt_of_le_of_ne hστ heq_στ)
            have hω_card : ω.card = σ.card + 1 := by
              rw [hω_eq, Finset.card_insert_of_notMem hnvσ]
            have hins_card : (insert (vOf τ) τ).card = τ.card + 1 :=
              Finset.card_insert_of_notMem hnvτ
            have hins_L : insert (vOf τ) τ ∉ L := fun hL ↦
              hτL ((L.isRelLowerSet_faces hL).2 (Finset.subset_insert _ _)
                (K.isRelLowerSet_faces hτK).1)
            have hle_max := hωmax (insert (vOf τ) τ)
              (hsub_fin.mem_toFinset.mpr ⟨hinsτM, hins_L⟩)
            omega
      have hstep : PreAbstractSimplicialComplex.ElementaryCollapsesTo M
          (PreAbstractSimplicialComplex.deletion M σ) :=
        PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hfree rfl
      let M' := PreAbstractSimplicialComplex.deletion M σ
      have hLM' : Lp ≤ M' := fun ρ hρ ↦
        PreAbstractSimplicialComplex.mem_deletion.mpr
          ⟨hLM hρ, fun hσρ ↦ hσL ((L.isRelLowerSet_faces hρ).2 hσρ (K.isRelLowerSet_faces hσK).1)⟩
      refine PreAbstractSimplicialComplex.CollapsesTo.head hstep
        (ih M'.faces.ncard ((hstep.ncard_faces_lt hMfin).trans_le hcard) M' hLM'
          (PreAbstractSimplicialComplex.deletion_le.trans hMK) le_rfl ?_ ?_)
      · intro ρ hρM' hρL hnvρ
        obtain ⟨hρM, hnσρ⟩ := PreAbstractSimplicialComplex.mem_deletion.mp hρM'
        have hinsρM : insert (vOf ρ) ρ ∈ M := hMinsert ρ hρM hρL hnvρ
        refine PreAbstractSimplicialComplex.mem_deletion.mpr
          ((PreAbstractSimplicialComplex.mem_deletion_of_isFreePair M hfree).mpr ⟨hinsρM, ?_, ?_⟩)
        · intro heq
          have hv_in : vOf ρ ∈ σ := heq ▸ Finset.mem_insert_self _ _
          have hv_eq' : vOf ρ = vOf σ :=
            hconst ρ (hMK hρM) hρL σ hσK hσL (heq ▸ Finset.subset_insert _ _)
          exact hnvσ (hv_eq ▸ hv_eq' ▸ hv_in)
        · intro heq
          have hv_eq' : vOf ρ = vOf ω :=
            hconst ρ (hMK hρM) hρL ω hωK hωL (heq ▸ Finset.subset_insert _ _)
          have hρ_eq_σ : ρ = σ := by
            have h1 := congrArg (fun s ↦ s.erase (vOf ρ)) heq
            rwa [Finset.erase_insert hnvρ, hv_eq'] at h1
          exact hnσρ hρ_eq_σ.ge
      · intro τ hτK hτL hvτ hτnM'
        by_cases hτM : τ ∈ M
        · have hnot_del : ¬ (τ ∈ M ∧ τ ≠ σ ∧ τ ≠ ω) := fun h ↦
            hτnM' (PreAbstractSimplicialComplex.mem_deletion.mpr
              ((PreAbstractSimplicialComplex.mem_deletion_of_isFreePair M hfree).mpr h))
          push Not at hnot_del
          rcases eq_or_ne τ σ with rfl | hne_σ
          · exact absurd hvτ (hv_eq.symm ▸ hnvσ)
          · have hτ_eq_ω : τ = ω := hnot_del hτM hne_σ
            subst hτ_eq_ω
            exact fun hσM' ↦ (PreAbstractSimplicialComplex.mem_deletion.mp hσM').2 le_rfl
        · exact fun h_er_M' ↦ hMerase τ hτK hτL hvτ hτM
            (PreAbstractSimplicialComplex.deletion_le h_er_M')

variable {V W : Type*}

/-- Prisner (1992): if vertex `x` is dominated by `y ≠ x` in a finite simple graph `G`, then
deleting `x` preserves the homotopy type of `G` ($G \simeq G - x$). -/
theorem IsClosedDominatedBy.graphHomotopyEquiv_induce_compl {G : SimpleGraph V} [Finite V] {x y : V}
    (hyx : y ≠ x) (hdom : IsClosedDominatedBy G x y) :
    GraphHomotopyEquiv G (G.induce ({x}ᶜ : Set V)) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let K := G.cliqueComplex.toPreAbstractSimplicialComplex
  have hcol := PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_dominated
    (K := K) hyx (Set.toFinite _) fun σ hσ hxσ ↦ by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
        at hσ ⊢
      refine ⟨Finset.insert_nonempty y σ, ?_⟩
      rw [Finset.coe_insert, isClique_insert]
      refine ⟨hσ.2, fun w hw hyw ↦ ?_⟩
      have hwx : w ∈ G.closedNeighborSet x := by
        rw [mem_closedNeighborSet]
        by_cases hweq : w = x; · exact Or.inl hweq
        · exact Or.inr (hσ.2 hxσ hw (Ne.symm hweq))
      rcases (G.mem_closedNeighborSet y w).mp (isClosedDominatedBy_iff.mp hdom hwx) with
        rfl | hadj
      · exact absurd rfl hyw
      · exact hadj
  obtain ⟨e₁⟩ := realization_homotopyEquiv_set_of_collapsesTo (A := G.cliqueComplex) hcol
  let Del := PreAbstractSimplicialComplex.deletion K {x}
  let Ind := (G.induce ({x}ᶜ : Set V)).cliqueComplex
  let eL : AbstractSimplicialComplex.Realization Del.vertexComplex ≃ₜ
      {z : AbstractSimplicialComplex.Realization G.cliqueComplex // z.1.support ∈ Del} :=
    AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph hcol.le
  have hv_mem_iff : ∀ v : V, v ∈ Del.vertices ↔ v ∈ ({x}ᶜ : Set V) := fun v ↦ by
    rw [PreAbstractSimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_deletion,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      Finset.singleton_subset_iff, Finset.mem_singleton, Set.mem_compl_singleton_iff]
    exact ⟨fun ⟨_, hne⟩ ↦ Ne.symm hne, fun hne ↦ ⟨G.cliqueComplex.singleton_mem v, Ne.symm hne⟩⟩
  let f : PreAbstractSimplicialComplex.SimplicialMap
      Del.vertexComplex.toPreAbstractSimplicialComplex Ind.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v.1, (hv_mem_iff v.1).mp v.2⟩
      map_face' := fun σ hσ ↦ by
        change σ.image Subtype.val ∈ Del at hσ
        rw [PreAbstractSimplicialComplex.mem_deletion,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
          at hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
          Finset.image_nonempty, isClique_induce_iff, Finset.coe_image]
        refine ⟨Finset.image_nonempty.mp hσ.1.1, ?_⟩
        have heq : (Subtype.val : ({x}ᶜ : Set V) → V) ''
            ((fun v : Del.vertices ↦ (⟨v.1, (hv_mem_iff v.1).mp v.2⟩ : ({x}ᶜ : Set V))) ''
              (σ : Set Del.vertices)) = (σ.image Subtype.val : Finset V) := by
          rw [← Set.image_comp, Finset.coe_image]; rfl
        rw [heq]; exact hσ.1.2 }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      Ind.toPreAbstractSimplicialComplex Del.vertexComplex.toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v.1, (hv_mem_iff v.1).mpr v.2⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
          isClique_induce_iff] at hσ
        change (σ.image fun v : ({x}ᶜ : Set V) ↦
          (⟨v.1, (hv_mem_iff v.1).mpr v.2⟩ : Del.vertices)).image Subtype.val ∈ Del
        rw [PreAbstractSimplicialComplex.mem_deletion,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
          Finset.singleton_subset_iff]
        have heq : ((σ.image fun v : ({x}ᶜ : Set V) ↦
            (⟨v.1, (hv_mem_iff v.1).mpr v.2⟩ : Del.vertices)).image Subtype.val : Finset V) =
            σ.image Subtype.val := by rw [Finset.image_image]; rfl
        rw [heq, Finset.image_nonempty, Finset.coe_image]
        refine ⟨⟨hσ.1, hσ.2⟩, fun hx_in ↦ ?_⟩
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx_in; exact w.2 hw }
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro v; apply Subtype.ext; simp [f, g]
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro v; apply Subtype.ext; simp [f, g]
  exact ⟨e₁.trans (eL.symm.trans (f.realizationHomeomorph g hgf hfg)).toHomotopyEquiv⟩

private lemma hasDominationSubgraph_graphHomotopyEquiv_aux {W : Type*} {H : SimpleGraph W} :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → HasDominationSubgraph G H → GraphHomotopyEquiv G H := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard hGH
    obtain ⟨S, ⟨e⟩, _⟩ := hasDominationSubgraph_iff.mp hGH
    have hemptyV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hbij : Set.BijOn id S Set.univ :=
      ⟨fun v _ ↦ Set.mem_univ v, Function.injective_id.injOn, fun v _ ↦ isEmptyElim v⟩
    let isoG : G ≃g G.induce S :=
      ((_root_.SimpleGraph.Iso.refl.induce hbij).trans G.induceUnivIso).symm
    exact (Iso.graphHomotopyEquiv isoG).trans (Iso.graphHomotopyEquiv e.symm)
  | succ n ih =>
    intro V _ G hcard hGH
    obtain ⟨S, ⟨e⟩, hdom⟩ := hasDominationSubgraph_iff.mp hGH
    classical
    by_cases hS : ∀ v : V, v ∈ S
    · have hSU : S = Set.univ := Set.eq_univ_iff_forall.mpr hS
      have hbij : Set.BijOn id S Set.univ := by rw [hSU]; exact Set.bijOn_id Set.univ
      let isoG : G ≃g G.induce S :=
        ((_root_.SimpleGraph.Iso.refl.induce hbij).trans G.induceUnivIso).symm
      exact (Iso.graphHomotopyEquiv isoG).trans (Iso.graphHomotopyEquiv e.symm)
    · push Not at hS
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy, hxy⟩ := hdom x hx
      have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
      let S' : Set ({x}ᶜ : Set V) := Subtype.val ⁻¹' S
      let gSub : (G.induce ({x}ᶜ : Set V)).induce S' ≃g G.induce S :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨z.1.1, z.2⟩
              invFun := fun z ↦ ⟨⟨z.1, fun hzx ↦ hx (hzx ▸ z.2)⟩, z.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      have hdom' : HasDominationSubgraph (G.induce ({x}ᶜ : Set V)) H := by
        rw [hasDominationSubgraph_iff]
        refine ⟨S', ⟨e.trans gSub.symm⟩, fun u hu ↦ ?_⟩
        obtain ⟨h, hhS, huh⟩ := hdom u.1 hu
        have hhx : h ≠ x := fun heq ↦ hx (heq ▸ hhS)
        refine ⟨⟨h, hhx⟩, hhS, isClosedDominatedBy_iff.mpr fun w hw ↦ ?_⟩
        have hwu : w.1 ∈ G.closedNeighborSet u.1 := by
          rcases ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet u w).mp hw with hwu | hadj
          · exact (G.mem_closedNeighborSet u.1 w.1).mpr (Or.inl (congrArg Subtype.val hwu))
          · exact (G.mem_closedNeighborSet u.1 w.1).mpr (Or.inr hadj)
        rcases (G.mem_closedNeighborSet h w.1).mp (isClosedDominatedBy_iff.mp huh hwu) with
          heq | hadjh
        · exact ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet ⟨h, hhx⟩ w).mpr
            (Or.inl (Subtype.ext heq))
        · exact ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet ⟨h, hhx⟩ w).mpr (Or.inr hadjh)
      have hcard' : Fintype.card ({x}ᶜ : Set V) = n := by
        rw [card_compl_singleton_eq, hcard]; omega
      exact (IsClosedDominatedBy.graphHomotopyEquiv_induce_compl hyx hxy).trans
        (ih (G.induce ({x}ᶜ : Set V)) hcard' hdom')

/-- Parallel domination reduction preserves graph homotopy type: if $G \xrightarrow{\#} H$ and
`V` is finite, then $G \simeq H$. -/
theorem HasDominationSubgraph.graphHomotopyEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] (h : HasDominationSubgraph G H) : GraphHomotopyEquiv G H := by
  have hfinV : Fintype V := Fintype.ofFinite V
  exact hasDominationSubgraph_graphHomotopyEquiv_aux (Fintype.card V) G rfl h

private lemma contractibleSpace_realization_of_card_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h1 : Fintype.card V = 1) :
    ContractibleSpace (AbstractSimplicialComplex.Realization G.cliqueComplex) := by
  classical
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp h1
  have htop : G = ⊤ := by ext u w; rw [hv₀ u, hv₀ w]; simp
  rw [htop, cliqueComplex_top]
  exact AbstractSimplicialComplex.contractibleSpace_realization_of_isCone
    (v := v₀) ⟨Finset.singleton_nonempty v₀, fun _ _ ↦ Finset.insert_nonempty v₀ _⟩

private lemma isDismantlable_contractibleSpace_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsDismantlable G →
      ContractibleSpace (AbstractSimplicialComplex.Realization G.cliqueComplex) := by
  intro n
  induction n with
  | zero =>
    intro V _ G h0 hdism
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact absurd hdism.nonempty (not_nonempty_iff.mpr hempty)
  | succ n ih =>
    intro V _ G hcard hdism
    classical
    rcases (isDismantlable_iff G).mp hdism with h1 | ⟨x, y, hyx, hdom, hsub⟩
    · exact contractibleSpace_realization_of_card_eq_one G h1
    · have hcard' : Fintype.card ({x}ᶜ : Set V) = n := by
        rw [card_compl_singleton_eq, hcard]; omega
      exact ((hdom.graphHomotopyEquiv_induce_compl hyx).contractibleSpace_iff).mpr
        (ih (G.induce ({x}ᶜ : Set V)) hcard' hsub)

/-- Prisner (1992): the Whitney clique complex of every finite dismantlable graph has a
contractible geometric realization. -/
theorem IsDismantlable.contractibleSpace {G : SimpleGraph V} [Fintype V]
    (h : IsDismantlable G) :
    ContractibleSpace (AbstractSimplicialComplex.Realization G.cliqueComplex) :=
  isDismantlable_contractibleSpace_aux (Fintype.card V) G rfl h

/-- Boulet–Fieux–Jouve (2010) and Larrión–Pizaña–Villarroel-Flores (2013): if `e = {x, y}` is an
edge of a finite graph `G` such that $N_G[x] \cap N_G[y]$ properly contains `{x, y}` and forms a
clique in `G`, then deleting `e` preserves the homotopy type of `G` ($G \simeq G - e$). -/
theorem graphHomotopyEquiv_deleteEdges_singleton {G : SimpleGraph V} [Finite V] {x y : V}
    (hadj : G.Adj x y)
    (hprop : ∃ z : V, z ≠ x ∧ z ≠ y ∧ z ∈ G.closedNeighborSet x ∩ G.closedNeighborSet y)
    (hcl : G.IsClique (G.closedNeighborSet x ∩ G.closedNeighborSet y)) :
    GraphHomotopyEquiv G (G.deleteEdges {s(x, y)}) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  obtain ⟨z, hzx, hzy, hzN⟩ := hprop
  let K := G.cliqueComplex
  let L := (G.deleteEdges {s(x, y)}).cliqueComplex
  have hnotL_iff : ∀ σ ∈ K, σ ∉ L ↔ x ∈ σ ∧ y ∈ σ := by
    intro σ hσK
    rw [mem_cliqueComplex_iff] at hσK
    rw [mem_cliqueComplex_iff]
    refine ⟨fun hnotL ↦ ?_, fun ⟨hxσ, hyσ⟩ hL ↦ ?_⟩
    · by_contra hnot_both
      refine hnotL ⟨hσK.1, fun u hu v hv huv ↦ ?_⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hσK.2 hu hv huv, fun heq ↦ hnot_both ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    · have hadj' := hL.2 hxσ hyσ hadj.ne
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj'
      exact hadj'.2 rfl
  refine realization_homotopyEquiv_of_collapsesTo
    (collapsesTo_of_pairing (cliqueComplex_mono (G.deleteEdges_le {s(x, y)}))
      (Set.toFinite _) (fun _ ↦ z) ?_ ?_ (fun _ _ _ _ _ _ _ ↦ rfl))
  · intro σ hσK hσL
    obtain ⟨hxσ, hyσ⟩ := (hnotL_iff σ hσK).mp hσL
    rw [mem_cliqueComplex_iff] at hσK ⊢
    refine ⟨Finset.insert_nonempty z σ, hcl.subset ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨hzN, fun w hw ↦ ⟨?_, ?_⟩⟩
    · rw [mem_closedNeighborSet]
      by_cases hwx : w = x; · exact Or.inl hwx
      · exact Or.inr (hσK.2 hxσ hw (Ne.symm hwx))
    · rw [mem_closedNeighborSet]
      by_cases hwy : w = y; · exact Or.inl hwy
      · exact Or.inr (hσK.2 hyσ hw (Ne.symm hwy))
  · intro σ hσK hσL _
    obtain ⟨hxσ, hyσ⟩ := (hnotL_iff σ hσK).mp hσL
    have hx_er : x ∈ σ.erase z := Finset.mem_erase.mpr ⟨hzx.symm, hxσ⟩
    have hy_er : y ∈ σ.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hyσ⟩
    have hσ_er_K : σ.erase z ∈ K :=
      (K.isRelLowerSet_faces hσK).2 (Finset.erase_subset _ _) ⟨x, hx_er⟩
    exact ⟨hσ_er_K, (hnotL_iff (σ.erase z) hσ_er_K).mpr ⟨hx_er, hy_er⟩⟩

end CollapseAndPrisner

/-! ### 3. Dowker Clique-Nerve Theorem and Prisner's Helly $K$-Permanence Theorem -/

section DowkerAndHelly

variable {V : Type*}

/-- The **clique nerve** $\mathcal{N}(G)$ of a simple graph `G`: the abstract simplicial complex on
`MaxCliqueVertex G` whose faces are the nonempty finite sets of maximal cliques with nonempty
common intersection. -/
def cliqueNerve (G : SimpleGraph V) : AbstractSimplicialComplex (MaxCliqueVertex G) where
  faces := {S : Finset (MaxCliqueVertex G) | S.Nonempty ∧ ∃ v : V, ∀ q ∈ S, v ∈ q.1}
  isRelLowerSet_faces := fun {_} ⟨hSne, v, hv⟩ ↦
    ⟨hSne, fun _ hTS hTne ↦ ⟨hTne, v, fun q hq ↦ hv q (hTS hq)⟩⟩
  singleton_mem q := by
    obtain ⟨v, hv⟩ := q.nonempty
    exact ⟨Finset.singleton_nonempty q, v, fun r hr ↦ Finset.mem_singleton.mp hr ▸ hv⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.cliqueNerve`. -/
lemma cliqueNerve_def (G : SimpleGraph V) :
    (cliqueNerve G).faces =
      {S : Finset (MaxCliqueVertex G) | S.Nonempty ∧ ∃ v : V, ∀ q ∈ S, v ∈ q.1} := by rfl

/-- Membership characterization for `PaperLib.SimpleGraph.cliqueNerve`. -/
@[grind =]
theorem mem_cliqueNerve_iff {G : SimpleGraph V} {S : Finset (MaxCliqueVertex G)} :
    S ∈ cliqueNerve G ↔ S.Nonempty ∧ ∃ v : V, ∀ q ∈ S, v ∈ q.1 := Iff.rfl

/-- Every face of the clique nerve `cliqueNerve G` is a clique in `maxCliqueGraph G` (the clique
nerve is a subcomplex of the Vietoris–Rips complex `(maxCliqueGraph G).cliqueComplex`). -/
theorem cliqueNerve_le_maxCliqueGraph (G : SimpleGraph V) :
    cliqueNerve G ≤ (maxCliqueGraph G).cliqueComplex := by
  intro S hS
  obtain ⟨hSne, v, hv⟩ := mem_cliqueNerve_iff.mp hS
  exact mem_cliqueComplex_iff.mpr ⟨hSne, fun q₁ hq₁ q₂ hq₂ hne ↦
    (maxCliqueGraph_adj G q₁ q₂).mpr ⟨hne, v, hv q₁ hq₁, hv q₂ hq₂⟩⟩

private lemma areContiguous_orderComplexMap_of_le_and_ge {P : Type*} [Preorder P] [DecidableEq P]
    {f g : P →o P} (hfg : ∀ x : P, f x ≤ g x) (hgf : ∀ x : P, g x ≤ f x) :
    PreAbstractSimplicialComplex.AreContiguous
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
      (TauCeti.AbstractSimplicialComplex.orderComplexMap g) := by
  intro σ hσ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
  refine ⟨((hσ.1.image _).mono Finset.subset_union_left), fun a ha b hb ↦ ?_⟩
  have hex_mem : ∀ w ∈ σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap f) ∪
      σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap g),
      ∃ x ∈ σ, w ≤ f x ∧ f x ≤ w := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]
      exact ⟨x, hx, le_rfl, le_rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]
      exact ⟨x, hx, hgf x, hfg x⟩
  obtain ⟨x, hx, haf, hfa⟩ := hex_mem a ha
  obtain ⟨y, hy, hbf, hfb⟩ := hex_mem b hb
  rcases hσ.2 x hx y hy with hxy | hyx
  · exact Or.inl (haf.trans ((f.monotone hxy).trans hfb))
  · exact Or.inr (hbf.trans ((f.monotone hyx).trans hfa))

private lemma sameContiguityClass_orderComplexMap_aux {P : Type*} [Preorder P] [DecidableEq P]
    [Finite P] :
    ∀ (n : ℕ) (f c : P →o P),
      (∀ x : P, f x ≤ c x) →
      Set.ncard {x : P | f x < c x} ≤ n →
      PreAbstractSimplicialComplex.SameContiguityClass
        (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
        (TauCeti.AbstractSimplicialComplex.orderComplexMap c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f c hle hcard
    classical
    let D : Set P := {x : P | f x < c x}
    have hDfin : D.Finite := Set.toFinite D
    by_cases hDne : D.Nonempty
    · obtain ⟨x₀, hx₀max⟩ := hDfin.exists_maximal hDne
      have hx₀D : x₀ ∈ D := hx₀max.prop
      have hx₀_max_prop : ∀ y : P, x₀ ≤ y → y ≤ x₀ ∨ ¬ f y < c y := fun y hxy ↦
        if hyD : y ∈ D then Or.inl (hx₀max.2 hyD hxy) else Or.inr hyD
      let f' : P →o P :=
        { toFun := fun x ↦ if x₀ ≤ x then c x else f x
          monotone' := fun x y hxy ↦ by
            dsimp only
            split_ifs with hx hy hy
            · exact c.monotone hxy
            · exact absurd (hx.trans hxy) hy
            · exact (f.monotone hxy).trans (hle y)
            · exact f.monotone hxy }
      have hval_f' : ∀ z : P, f' z = if x₀ ≤ z then c z else f z := fun _ ↦ rfl
      have hff'_contig : PreAbstractSimplicialComplex.AreContiguous
          (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
          (TauCeti.AbstractSimplicialComplex.orderComplexMap f') := by
        intro σ hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
        refine ⟨((hσ.1.image _).mono Finset.subset_union_left), fun a ha b hb ↦ ?_⟩
        have step_le : ∀ {u v : P}, u ≤ v →
            ∀ {p q : P}, (p = f u ∨ p = f' u) → (q = f v ∨ q = f' v) → p ≤ q ∨ q ≤ p := by
          intro u v huv p q hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact Or.inl (f.monotone huv)
          · refine Or.inl ((f.monotone huv).trans ?_)
            rw [hval_f']
            by_cases hxv : x₀ ≤ v
            · rw [ite_eq_left hxv]; exact hle v
            · rw [ite_eq_right hxv]
          · rw [hval_f']
            by_cases hxu : x₀ ≤ u
            · rw [ite_eq_left hxu]
              rcases hx₀_max_prop u hxu with _ | hnot_lt
              · have hx₀v : x₀ ≤ v := hxu.trans huv
                rcases hx₀_max_prop v hx₀v with hvx₀ | hnot_lt_v
                · exact Or.inr ((f.monotone (hvx₀.trans hxu)).trans (hle u))
                · have hcv : c v ≤ f v := by
                    by_contra hnc; exact hnot_lt_v (lt_of_le_not_ge (hle v) hnc)
                  exact Or.inl ((c.monotone huv).trans hcv)
              · have hcu : c u ≤ f u := by
                  by_contra hnc; exact hnot_lt (lt_of_le_not_ge (hle u) hnc)
                exact Or.inl (hcu.trans (f.monotone huv))
            · rw [ite_eq_right hxu]
              exact Or.inl (f.monotone huv)
          · exact Or.inl (f'.monotone huv)
        have hex_mem : ∀ w ∈ σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap f) ∪
            σ.image (TauCeti.AbstractSimplicialComplex.orderComplexMap f'),
            ∃ x ∈ σ, w = f x ∨ w = f' x := fun w hw ↦ by
          rcases Finset.mem_union.mp hw with h | h
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
            rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]; exact ⟨x, hx, Or.inl rfl⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
            rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_apply]; exact ⟨x, hx, Or.inr rfl⟩
        obtain ⟨x, hx, hax⟩ := hex_mem a ha
        obtain ⟨y, hy, hby⟩ := hex_mem b hb
        rcases hσ.2 x hx y hy with hxy | hyx
        · exact step_le hxy hax hby
        · exact (step_le hyx hby hax).symm
      have hf'c_le : ∀ x : P, f' x ≤ c x := fun x ↦ by
        rw [hval_f']
        by_cases hx : x₀ ≤ x
        · rw [ite_eq_left hx]
        · rw [ite_eq_right hx]; exact hle x
      let D' : Set P := {x : P | f' x < c x}
      have hD'_lt : D'.ncard < D.ncard := by
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
          hDfin
        · have hx' : f' x < c x := hx
          rw [hval_f'] at hx'
          split_ifs at hx' with hx₀x
          · exact absurd hx' (lt_irrefl _)
          · exact hx'
        · have hx₀D' : x₀ ∈ D' := heq ▸ hx₀D
          have hx₀' : f' x₀ < c x₀ := hx₀D'
          rw [hval_f', ite_eq_left le_rfl] at hx₀'
          exact lt_irrefl _ hx₀'
      exact (PreAbstractSimplicialComplex.SameContiguityClass.of_areContiguous hff'_contig).trans
        (ih D'.ncard (hD'_lt.trans_le hcard) f' c hf'c_le le_rfl)
    · rw [Set.not_nonempty_iff_eq_empty] at hDne
      refine PreAbstractSimplicialComplex.SameContiguityClass.of_areContiguous
        (areContiguous_orderComplexMap_of_le_and_ge hle fun x ↦ ?_)
      by_contra hnc
      exact Set.notMem_empty x (hDne ▸ (lt_of_le_not_ge (hle x) hnc : x ∈ D))

/-- Quillen–Barmak–Minian order-homotopy lemma: on a finite preordered type `P`, if monotone
self-maps `f, c : P →o P` satisfy `∀ x, f x ≤ c x`, then `orderComplexMap f` and `orderComplexMap c`
lie in the same contiguity class. -/
theorem sameContiguityClass_orderComplexMap_of_le {P : Type*} [Finite P] [Preorder P]
    [DecidableEq P] {f c : P →o P} (hle : ∀ x : P, f x ≤ c x) :
    PreAbstractSimplicialComplex.SameContiguityClass
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f)
      (TauCeti.AbstractSimplicialComplex.orderComplexMap c) :=
  sameContiguityClass_orderComplexMap_aux (Set.ncard {x : P | f x < c x}) f c hle le_rfl

private lemma orderComplex_orderDual_homeomorph (Q : Type*) [Preorder Q] :
    Nonempty (AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex Qᵒᵈ) ≃ₜ
      AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex Q)) := by
  classical
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex Qᵒᵈ).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex Q).toPreAbstractSimplicialComplex :=
    { toFun := OrderDual.ofDual
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact (hσ.2 x hx y hy).symm }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex Q).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex Qᵒᵈ).toPreAbstractSimplicialComplex :=
    { toFun := OrderDual.toDual
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact (hσ.2 x hx y hy).symm }
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro x; simp [f, g]
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    apply DFunLike.ext; intro x; simp [f, g]
  exact ⟨f.realizationHomeomorph g hgf hfg⟩

/-- Dowker clique-nerve theorem: for every finite simple graph `G`, the geometric realization of
its Whitney clique complex `G.cliqueComplex` is homotopy equivalent to the geometric realization
of its clique nerve `cliqueNerve G`. -/
theorem cliqueComplexHomotopyEquivCliqueNerve [Finite V] (G : SimpleGraph V) :
    Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
      AbstractSimplicialComplex.Realization (cliqueNerve G)) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let P := TauCeti.SetLike.Face G.cliqueComplex.toPreAbstractSimplicialComplex
  let Q := TauCeti.SetLike.Face (cliqueNerve G).toPreAbstractSimplicialComplex
  let starFace : P → Q := fun σ ↦
    ⟨Finset.univ.filter fun q : MaxCliqueVertex G ↦ σ.1 ⊆ q.1, by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueNerve_iff]
      obtain ⟨hσne, hσcl⟩ := mem_cliqueComplex_iff.mp σ.2
      obtain ⟨q, hqmax, hsub⟩ := exists_subset_isMaximalClique G hσne hσcl
      obtain ⟨v, hv⟩ := hσne
      refine ⟨⟨⟨q, hqmax⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩, v,
        fun r hr ↦ (Finset.mem_filter.mp hr).2 hv⟩⟩
  let interFace : Q → P := fun S ↦
    ⟨Finset.univ.filter fun v : V ↦ ∀ q ∈ S.1, v ∈ q.1, by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
      obtain ⟨⟨q₀, hq₀S⟩, v₀, hv₀⟩ := mem_cliqueNerve_iff.mp S.2
      refine ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩, fun u hu w hw huw ↦ ?_⟩
      have huq₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2 q₀ hq₀S
      have hwq₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2 q₀ hq₀S
      exact q₀.isClique huq₀ hwq₀ huw⟩
  have hgalois : ∀ (σ : P) (S : Q), σ ≤ interFace S ↔ S ≤ starFace σ := fun σ S ↦ by
    rw [TauCeti.SetLike.face_le_iff, TauCeti.SetLike.face_le_iff, Finset.subset_iff,
      Finset.subset_iff]
    refine ⟨fun h q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun v hv ↦
        (Finset.mem_filter.mp (h hv)).2 q hq⟩,
      fun h v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun q hq ↦
        (Finset.mem_filter.mp (h hq)).2 hv⟩⟩
  have hσ_le : ∀ σ : P, σ ≤ interFace (starFace σ) :=
    fun σ ↦ (hgalois σ (starFace σ)).mpr le_rfl
  have hS_le : ∀ S : Q, S ≤ starFace (interFace S) :=
    fun S ↦ (hgalois (interFace S) S).mp le_rfl
  have hstar_anti : Antitone starFace := fun σ₁ σ₂ h₁₂ ↦
    (hgalois σ₁ (starFace σ₂)).mp (h₁₂.trans (hσ_le σ₂))
  have hinter_anti : Antitone interFace := fun S₁ S₂ h₁₂ ↦
    (hgalois (interFace S₂) S₁).mpr (h₁₂.trans (hS_le S₂))
  let fHom : P →o Qᵒᵈ := ⟨fun σ ↦ OrderDual.toDual (starFace σ), fun _ _ h ↦ hstar_anti h⟩
  let gHom : Qᵒᵈ →o P := ⟨fun S ↦ interFace (OrderDual.ofDual S), fun _ _ h ↦ hinter_anti h⟩
  let φ := TauCeti.AbstractSimplicialComplex.orderComplexMap fHom
  let ψ := TauCeti.AbstractSimplicialComplex.orderComplexMap gHom
  have hshe : PreAbstractSimplicialComplex.IsStrongHomotopyEquiv φ := by
    refine ⟨ψ, ?_, ?_⟩
    · rw [← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp,
        ← TauCeti.AbstractSimplicialComplex.orderComplexMap_id]
      exact (sameContiguityClass_orderComplexMap_of_le (P := P) hσ_le).symm
    · rw [← TauCeti.AbstractSimplicialComplex.orderComplexMap_comp,
        ← TauCeti.AbstractSimplicialComplex.orderComplexMap_id]
      exact sameContiguityClass_orderComplexMap_of_le (P := Qᵒᵈ) fun S ↦ hS_le (OrderDual.ofDual S)
  let eSdC := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph G.cliqueComplex
  let eSdN :=
    AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph (cliqueNerve G)
  rw [TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision_eq_orderComplex] at eSdC eSdN
  obtain ⟨eDual⟩ := orderComplex_orderDual_homeomorph Q
  exact ⟨eSdC.symm.toHomotopyEquiv.trans
    (hshe.realizationHomotopyEquiv.trans (eDual.toHomotopyEquiv.trans eSdN.toHomotopyEquiv))⟩

/-- Prisner (1992): every finite clique-Helly graph is homotopy $K$-invariant ($G \simeq K(G)$). -/
theorem IsCliqueHelly.isHomotopyKInvariant {G : SimpleGraph V} [Finite V] (hG : IsCliqueHelly G) :
    IsHomotopyKInvariant G := by
  have heq : cliqueNerve G = (PaperLib.SimpleGraph.maxCliqueGraph G).cliqueComplex := by
    refine le_antisymm (cliqueNerve_le_maxCliqueGraph G) fun S hS ↦ ?_
    obtain ⟨hSne, hScl⟩ := mem_cliqueComplex_iff.mp hS
    refine mem_cliqueNerve_iff.mpr ⟨hSne, (isCliqueHelly_iff_forall_finset.mp hG) S hSne ?_⟩
    intro q₁ hq₁ q₂ hq₂
    by_cases hne : q₁ = q₂
    · subst hne; obtain ⟨w, hw⟩ := q₁.nonempty; exact ⟨w, hw, hw⟩
    · exact ((maxCliqueGraph_adj G q₁ q₂).mp (hScl hq₁ hq₂ hne)).2
  obtain ⟨e⟩ := cliqueComplexHomotopyEquivCliqueNerve G
  exact ⟨heq ▸ e⟩

/-- Prisner (1992) + Escalante (1973): every finite clique-Helly graph is homotopy $K$-permanent
($G \simeq K^n(G)$ for all $n \ge 1$). -/
theorem IsCliqueHelly.isHomotopyKPermanent {G : SimpleGraph V} [Finite V] (hG : IsCliqueHelly G) :
    IsHomotopyKPermanent G := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _
    rcases m with _ | m'
    · exact hG.isHomotopyKInvariant
    · exact (ih (Nat.succ_le_succ (Nat.zero_le m'))).trans
        (hG.iterMaxCliqueGraph (m' + 1)).isHomotopyKInvariant

end DowkerAndHelly

/-! ### 4. Larrión–Pizaña–Villarroel-Flores Unique-Clique-Triangle Theorem -/

section UniqueCliqueTriangle

variable {V : Type*}

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [Finset.card_insert_of_notMem ha, Finset.card_pair hbc]

private def IsNonHellyTriple (G : SimpleGraph V)
    (q₁ q₂ q₃ : MaxCliqueVertex G) (x y z : V) : Prop :=
  x ∉ q₁.1 ∧ x ∈ q₂.1 ∧ x ∈ q₃.1 ∧
    y ∈ q₁.1 ∧ y ∉ q₂.1 ∧ y ∈ q₃.1 ∧
    z ∈ q₁.1 ∧ z ∈ q₂.1 ∧ z ∉ q₃.1 ∧
    ¬ ∃ v : V, v ∈ q₁.1 ∧ v ∈ q₂.1 ∧ v ∈ q₃.1

private lemma isNonHellyTriple_rot1 {G : SimpleGraph V} {q₁ q₂ q₃ : MaxCliqueVertex G} {x y z : V}
    (h : IsNonHellyTriple G q₁ q₂ q₃ x y z) : IsNonHellyTriple G q₂ q₃ q₁ y z x := by
  rcases h with ⟨hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, hno⟩
  exact ⟨hy2, hy3, hy1, hz2, hz3, hz1, hx2, hx3, hx1,
    fun ⟨v, h2, h3, h1⟩ ↦ hno ⟨v, h1, h2, h3⟩⟩

private lemma isNClique_triple_of_nonHellyTriple {G : SimpleGraph V}
    {q₁ q₂ q₃ : MaxCliqueVertex G} {x y z : V} [DecidableEq V]
    (h : IsNonHellyTriple G q₁ q₂ q₃ x y z) :
    G.IsNClique 3 ({x, y, z} : Finset V) := by
  rcases h with ⟨hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, _⟩
  have hxy : x ≠ y := fun heq ↦ hx1 (heq ▸ hy1)
  have hxz : x ≠ z := fun heq ↦ hx1 (heq ▸ hz1)
  have hyz : y ≠ z := fun heq ↦ hy2 (heq ▸ hz2)
  refine ⟨?_, card_triple_of_ne hxy hxz hyz⟩
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact absurd rfl huv | exact q₃.isClique ‹_› ‹_› huv |
    exact q₂.isClique ‹_› ‹_› huv | exact q₁.isClique ‹_› ‹_› huv

private lemma false_of_k4_and_triangle_in_clique {G : SimpleGraph V} [Finite V] [DecidableEq V]
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1)
    {x y z w : V} {q : MaxCliqueVertex G}
    (hcl : G.IsClique (({x, y, z} : Finset V) : Set V))
    (hxy : x ≠ y) (hwq : w ∈ q.1) (hxq : x ∈ q.1) (hyq : y ∈ q.1) (hzq : z ∉ q.1)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : G.Adj w z) : False := by
  have hcl4 : G.IsClique (({w, x, y, z} : Finset V) : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨hcl, fun u hu _ ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact q.isClique hwq hxq hwx
    · exact q.isClique hwq hyq hwy
    · exact hwz
  obtain ⟨q₀, hq₀max, hsub0⟩ := exists_subset_isMaximalClique G (Finset.insert_nonempty _ _) hcl4
  let q₀v : MaxCliqueVertex G := ⟨q₀, hq₀max⟩
  have hwxy_cl : G.IsNClique 3 ({w, x, y} : Finset V) := by
    refine ⟨hcl4.subset (Finset.coe_subset.mpr ?_), card_triple_of_ne hwx hwy hxy⟩
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto
  obtain ⟨_, _, hwxyu⟩ := htri {w, x, y} hwxy_cl
  have hq0_sub : ({w, x, y} : Finset V) ⊆ q₀v.1 := fun a ha ↦
    hsub0 (by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto)
  have hq_sub : ({w, x, y} : Finset V) ⊆ q.1 := fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hwq
    · exact hxq
    · exact hyq
  have hq0_eq : q₀v = q := (hwxyu q₀v hq0_sub).trans (hwxyu q hq_sub).symm
  exact hzq (hq0_eq ▸ hsub0 (by simp))

private lemma inter_eq_singleton_of_nonHellyTriple {G : SimpleGraph V} [Finite V] [DecidableEq V]
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1)
    {q₁ q₂ q₃ : MaxCliqueVertex G} {x y z : V}
    (h : IsNonHellyTriple G q₁ q₂ q₃ x y z) : q₂.1 ∩ q₃.1 = {x} := by
  have hT := isNClique_triple_of_nonHellyTriple h
  rcases h with ⟨hx1, hx2, hx3, hy1, hy2, hy3, _, hz2, hz3, _⟩
  ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hw2, hw3⟩ ↦ ?_, fun hwx ↦ hwx ▸ ⟨hx2, hx3⟩⟩
  by_contra hwx
  have hwy : w ≠ y := fun heq ↦ hy2 (heq ▸ hw2)
  have hwz : w ≠ z := fun heq ↦ hz3 (heq ▸ hw3)
  exact false_of_k4_and_triangle_in_clique htri hT.isClique
    (fun heq ↦ hx1 (heq ▸ hy1)) hw3 hx3 hy3 hz3 hwx hwy (q₂.isClique hw2 hz2 hwz)

private lemma exists_nonHellyTriple_of_not_mem_cliqueNerve {G : SimpleGraph V} [Finite V]
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1)
    {S : Finset (MaxCliqueVertex G)} (hS : S ∈ (maxCliqueGraph G).cliqueComplex)
    (hSn : S ∉ cliqueNerve G) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, ∃ x y z : V, IsNonHellyTriple G q₁ q₂ q₃ x y z := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  obtain ⟨hSne, hScl⟩ := mem_cliqueComplex_iff.mp hS
  have hSn_ex : ¬ ∃ v : V, ∀ q ∈ S, v ∈ q.1 := fun h ↦ hSn (mem_cliqueNerve_iff.mpr ⟨hSne, h⟩)
  let cands := S.powerset.filter fun M ↦ M.Nonempty ∧ ¬ ∃ v : V, ∀ q ∈ M, v ∈ q.1
  have hS_cand : S ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hSne, hSn_ex⟩
  obtain ⟨M, hMcand, hMmin⟩ := cands.exists_min_image Finset.card ⟨S, hS_cand⟩
  obtain ⟨hMS, hMne, hMno⟩ := Finset.mem_filter.mp hMcand
  rw [Finset.mem_powerset] at hMS
  have hMpair : ∀ q₁ ∈ M, ∀ q₂ ∈ M, ∃ v : V, v ∈ q₁.1 ∧ v ∈ q₂.1 := fun q₁ hq₁ q₂ hq₂ ↦ by
    by_cases heq : q₁ = q₂
    · subst heq; obtain ⟨v, hv⟩ := q₁.nonempty; exact ⟨v, hv, hv⟩
    · exact ((maxCliqueGraph_adj G q₁ q₂).mp (hScl (hMS hq₁) (hMS hq₂) heq)).2
  have hMge3 : 3 ≤ M.card := by
    by_contra! hlt3
    have hpos : 0 < M.card := Finset.card_pos.mpr hMne
    rcases (by omega : M.card = 1 ∨ M.card = 2) with h1 | h2
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨v, hv⟩ := q.nonempty
      exact hMno ⟨v, fun p hp ↦ Finset.mem_singleton.mp hp ▸ hv⟩
    · obtain ⟨q₁, q₂, _, rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨v, hv₁, hv₂⟩ := hMpair q₁ (by simp) q₂ (by simp)
      exact hMno ⟨v, fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hv₁
        · exact Finset.mem_singleton.mp hp' ▸ hv₂⟩
  have hwit : ∀ q ∈ M, ∃ v : V, v ∉ q.1 ∧ ∀ p ∈ M, p ≠ q → v ∈ p.1 := fun q hq ↦ by
    have hM'ne : (M.erase q).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hq]; omega)
    have hM'not : M.erase q ∉ cands := fun hc ↦ by
      have hle := hMmin (M.erase q) hc; have hlt := Finset.card_erase_lt_of_mem hq; omega
    simp only [cands, Finset.mem_filter, Finset.mem_powerset, not_and, not_not] at hM'not
    obtain ⟨v, hv⟩ := hM'not ((Finset.erase_subset _ _).trans hMS) hM'ne
    refine ⟨v, fun hvq ↦ hMno ⟨v, fun p hp ↦ ?_⟩,
      fun p hp hne ↦ hv p (Finset.mem_erase.mpr ⟨hne, hp⟩)⟩
    by_cases hpq : p = q
    · exact hpq ▸ hvq
    · exact hv p (Finset.mem_erase.mpr ⟨hpq, hp⟩)
  have hM3 : M.card = 3 := by
    by_contra hne3
    obtain ⟨M₄, hM₄sub, hM₄card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ M.card)
    obtain ⟨q₁, N₃, hq₁n, hM₄eq, hN₃card⟩ := Finset.card_eq_succ.mp hM₄card
    subst hM₄eq
    obtain ⟨q₂, N₂, hq₂n, hN₃eq, hN₂card⟩ := Finset.card_eq_succ.mp hN₃card
    subst hN₃eq
    obtain ⟨q₃, q₄, h34q, rfl⟩ := Finset.card_eq_two.mp hN₂card
    have hq₁ : q₁ ∈ M := hM₄sub (by simp)
    have hq₂ : q₂ ∈ M := hM₄sub (by simp)
    have hq₃ : q₃ ∈ M := hM₄sub (by simp)
    have hq₄ : q₄ ∈ M := hM₄sub (by simp)
    have h12q : q₁ ≠ q₂ := fun heq ↦ hq₁n (by simp [heq])
    have h13q : q₁ ≠ q₃ := fun heq ↦ hq₁n (by simp [heq])
    have h14q : q₁ ≠ q₄ := fun heq ↦ hq₁n (by simp [heq])
    have h23q : q₂ ≠ q₃ := fun heq ↦ hq₂n (by simp [heq])
    have h24q : q₂ ≠ q₄ := fun heq ↦ hq₂n (by simp [heq])
    obtain ⟨v₁, hv₁n, hv₁⟩ := hwit q₁ hq₁
    obtain ⟨v₂, hv₂n, hv₂⟩ := hwit q₂ hq₂
    obtain ⟨v₃, hv₃n, hv₃⟩ := hwit q₃ hq₃
    obtain ⟨v₄, hv₄n, hv₄⟩ := hwit q₄ hq₄
    have h34 : v₃ ≠ v₄ := fun heq ↦ hv₄n (heq ▸ hv₃ q₄ hq₄ h34q.symm)
    have h23 : v₂ ≠ v₃ := fun heq ↦ hv₃n (heq ▸ hv₂ q₃ hq₃ h23q.symm)
    have h24 : v₂ ≠ v₄ := fun heq ↦ hv₄n (heq ▸ hv₂ q₄ hq₄ h24q.symm)
    have h14 : v₁ ≠ v₄ := fun heq ↦ hv₄n (heq ▸ hv₁ q₄ hq₄ h14q.symm)
    have hcl3 : G.IsClique (({v₃, v₄, v₁} : Finset V) : Set V) :=
      q₂.isClique.subset (Finset.coe_subset.mpr fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hv₃ q₂ hq₂ h23q
        · exact hv₄ q₂ hq₂ h24q
        · exact hv₁ q₂ hq₂ h12q.symm)
    exact false_of_k4_and_triangle_in_clique htri hcl3 h34
      (hv₂ q₁ hq₁ h12q) (hv₃ q₁ hq₁ h13q) (hv₄ q₁ hq₁ h14q) hv₁n
      h23 h24 (q₃.isClique (hv₂ q₃ hq₃ h23q.symm) (hv₁ q₃ hq₃ h13q.symm)
        (fun heq ↦ hv₂n (heq ▸ hv₁ q₂ hq₂ h12q.symm)))
  obtain ⟨q₁, q₂, q₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hM3
  obtain ⟨x, hx1, hx⟩ := hwit q₁ (by simp)
  obtain ⟨y, hy2, hy⟩ := hwit q₂ (by simp)
  obtain ⟨z, hz3, hz⟩ := hwit q₃ (by simp)
  refine ⟨q₁, hMS (by simp), q₂, hMS (by simp), q₃, hMS (by simp), x, y, z,
    hx1, hx q₂ (by simp) h12.symm, hx q₃ (by simp) h13.symm,
    hy q₁ (by simp) h12, hy2, hy q₃ (by simp) h23.symm,
    hz q₁ (by simp) h13, hz q₂ (by simp) h23, hz3, ?_⟩
  rintro ⟨v, hv1, hv2, hv3⟩
  exact hMno ⟨v, fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hv1
    · exact hv2
    · exact hv3⟩

private lemma two_le_card_inter_triangle {G : SimpleGraph V} [Finite V] [DecidableEq V]
    (hO3 : IsInducedOctahedronFree G)
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1)
    {q₁ q₂ q₃ q : MaxCliqueVertex G} {x y z : V}
    (h : IsNonHellyTriple G q₁ q₂ q₃ x y z)
    (hi1 : ∃ v : V, v ∈ q.1 ∧ v ∈ q₁.1)
    (hi2 : ∃ v : V, v ∈ q.1 ∧ v ∈ q₂.1)
    (hi3 : ∃ v : V, v ∈ q.1 ∧ v ∈ q₃.1) :
    2 ≤ (q.1 ∩ ({x, y, z} : Finset V)).card := by
  by_contra! hlt2
  have hT := isNClique_triple_of_nonHellyTriple h
  have hrot1 := isNonHellyTriple_rot1 h
  have hrot2 := isNonHellyTriple_rot1 hrot1
  have hT1 := isNClique_triple_of_nonHellyTriple hrot1
  have hT2 := isNClique_triple_of_nonHellyTriple hrot2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
  · have hdisj : Disjoint q.1 {x, y, z} :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hxq : x ∉ q.1 := fun hx ↦ Finset.disjoint_left.mp hdisj hx (by simp)
    have hyq : y ∉ q.1 := fun hy ↦ Finset.disjoint_left.mp hdisj hy (by simp)
    have hzq : z ∉ q.1 := fun hz ↦ Finset.disjoint_left.mp hdisj hz (by simp)
    obtain ⟨a, haq, ha1⟩ := hi1
    obtain ⟨b, hbq, hb2⟩ := hi2
    obtain ⟨c, hcq, hc3⟩ := hi3
    have hint23 := inter_eq_singleton_of_nonHellyTriple htri h
    have hint31 := inter_eq_singleton_of_nonHellyTriple htri hrot1
    have hint12 := inter_eq_singleton_of_nonHellyTriple htri hrot2
    have hax : a ≠ x := fun heq ↦ hxq (heq ▸ haq)
    have hay : a ≠ y := fun heq ↦ hyq (heq ▸ haq)
    have haz : a ≠ z := fun heq ↦ hzq (heq ▸ haq)
    have hbx : b ≠ x := fun heq ↦ hxq (heq ▸ hbq)
    have hby : b ≠ y := fun heq ↦ hyq (heq ▸ hbq)
    have hbz : b ≠ z := fun heq ↦ hzq (heq ▸ hbq)
    have hcx : c ≠ x := fun heq ↦ hxq (heq ▸ hcq)
    have hcy : c ≠ y := fun heq ↦ hyq (heq ▸ hcq)
    have hab : a ≠ b := fun heq ↦ by
      have hzmem : a ∈ q₁.1 ∩ q₂.1 := Finset.mem_inter.mpr ⟨ha1, heq ▸ hb2⟩
      rw [hint12, Finset.mem_singleton] at hzmem; exact haz hzmem
    have hbc : b ≠ c := fun heq ↦ by
      have hxmem : b ∈ q₂.1 ∩ q₃.1 := Finset.mem_inter.mpr ⟨hb2, heq ▸ hc3⟩
      rw [hint23, Finset.mem_singleton] at hxmem; exact hbx hxmem
    have hac : a ≠ c := fun heq ↦ by
      have hymem : a ∈ q₃.1 ∩ q₁.1 := Finset.mem_inter.mpr ⟨heq ▸ hc3, ha1⟩
      rw [hint31, Finset.mem_singleton] at hymem; exact hay hymem
    rcases h with ⟨hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, _⟩
    have hxy : x ≠ y := fun heq ↦ hx1 (heq ▸ hy1)
    have hxz : x ≠ z := fun heq ↦ hx1 (heq ▸ hz1)
    have hyz : y ≠ z := fun heq ↦ hy2 (heq ▸ hz2)
    have hn_ax : ¬ G.Adj a x := fun hadj ↦
      false_of_k4_and_triangle_in_clique htri hT1.isClique hyz ha1 hy1 hz1 hx1 hay haz hadj
    have hn_by : ¬ G.Adj b y := fun hadj ↦
      false_of_k4_and_triangle_in_clique htri hT2.isClique hxz.symm hb2 hz2 hx2 hy2 hbz hbx hadj
    have hn_cz : ¬ G.Adj c z := fun hadj ↦
      false_of_k4_and_triangle_in_clique htri hT.isClique hxy hc3 hx3 hy3 hz3 hcx hcy hadj
    have hcz : c ≠ z := fun heq ↦ hzq (heq ▸ hcq)
    let f : Fin 3 × Fin 2 → V := fun p ↦
      match p.1, p.2 with
      | 0, 0 => a | 0, 1 => x
      | 1, 0 => b | 1, 1 => y
      | 2, 0 => c | 2, 1 => z
    have hf_inj : Function.Injective f := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
      all_goals
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    have hf_map : ∀ {u v : Fin 3 × Fin 2}, G.Adj (f u) (f v) ↔ (octahedralGraph 3).Adj u v := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp only [f, octahedralGraph_adj]
      all_goals
        refine ⟨fun hadj ↦ ?_, fun hne ↦ ?_⟩
        · first | exact absurd hadj (G.loopless.irrefl _) | exact absurd hadj hn_ax |
            exact absurd hadj.symm hn_ax | exact absurd hadj hn_by |
            exact absurd hadj.symm hn_by | exact absurd hadj hn_cz |
            exact absurd hadj.symm hn_cz | decide
        · first | exact absurd rfl hne |
            exact q.isClique ‹_› ‹_› (by first | assumption | exact Ne.symm ‹_›) |
            exact q₁.isClique ‹_› ‹_› (by first | assumption | exact Ne.symm ‹_›) |
            exact q₂.isClique ‹_› ‹_› (by first | assumption | exact Ne.symm ‹_›) |
            exact q₃.isClique ‹_› ‹_› (by first | assumption | exact Ne.symm ‹_›)
    exact (isInducedOctahedronFree_iff.mp hO3).false ⟨⟨f, hf_inj⟩, hf_map⟩
  · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hw_mem : w ∈ q.1 ∩ {x, y, z} := hw_eq ▸ Finset.mem_singleton_self w
    obtain ⟨hwq, hwt⟩ := Finset.mem_inter.mp hw_mem
    have hnot_other : ∀ u ∈ ({x, y, z} : Finset V), u ≠ w → u ∉ q.1 := fun u hu hne huq ↦ by
      have hu_mem : u ∈ q.1 ∩ {x, y, z} := Finset.mem_inter.mpr ⟨huq, hu⟩
      rw [hw_eq, Finset.mem_singleton] at hu_mem; exact hne hu_mem
    rcases h with ⟨hx1, hx2, hx3, hy1, hy2, hy3, hz1, hz2, hz3, _⟩
    have hxy : x ≠ y := fun heq ↦ hx1 (heq ▸ hy1)
    have hxz : x ≠ z := fun heq ↦ hx1 (heq ▸ hz1)
    have hyz : y ≠ z := fun heq ↦ hy2 (heq ▸ hz2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
    rcases hwt with rfl | rfl | rfl
    · obtain ⟨u, huq, hu1⟩ := hi1
      exact false_of_k4_and_triangle_in_clique htri hT1.isClique hyz hu1 hy1 hz1 hx1
        (fun heq ↦ hnot_other y (by simp) hxy.symm (heq ▸ huq))
        (fun heq ↦ hnot_other z (by simp) hxz.symm (heq ▸ huq))
        (q.isClique huq hwq (fun heq ↦ hx1 (heq ▸ hu1)))
    · obtain ⟨u, huq, hu2⟩ := hi2
      exact false_of_k4_and_triangle_in_clique htri hT2.isClique hxz.symm hu2 hz2 hx2 hy2
        (fun heq ↦ hnot_other z (by simp) hyz.symm (heq ▸ huq))
        (fun heq ↦ hnot_other x (by simp) hxy (heq ▸ huq))
        (q.isClique huq hwq (fun heq ↦ hy2 (heq ▸ hu2)))
    · obtain ⟨u, huq, hu3⟩ := hi3
      exact false_of_k4_and_triangle_in_clique htri hT.isClique hxy hu3 hx3 hy3 hz3
        (fun heq ↦ hnot_other x (by simp) hxz (heq ▸ huq))
        (fun heq ↦ hnot_other y (by simp) hyz (heq ▸ huq))
        (q.isClique huq hwq (fun heq ↦ hz3 (heq ▸ hu3)))

private def IsCenterVertex (G : SimpleGraph V) (S : Finset (MaxCliqueVertex G))
    (q₀ : MaxCliqueVertex G) : Prop :=
  ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, ∃ x y z : V,
    IsNonHellyTriple G q₁ q₂ q₃ x y z ∧ x ∈ q₀.1 ∧ y ∈ q₀.1 ∧ z ∈ q₀.1

private lemma existsUnique_isCenterVertex {G : SimpleGraph V} [Finite V]
    (hO3 : IsInducedOctahedronFree G)
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1)
    {S : Finset (MaxCliqueVertex G)} (hS : S ∈ (maxCliqueGraph G).cliqueComplex)
    (hSn : S ∉ cliqueNerve G) :
    ∃! q₀ : MaxCliqueVertex G, IsCenterVertex G S q₀ := by
  classical
  have hS_inter : ∀ p ∈ S, ∀ r ∈ S, ∃ v : V, v ∈ p.1 ∧ v ∈ r.1 := fun p hp r hr ↦ by
    by_cases hpr : p = r
    · subst hpr; obtain ⟨v, hv⟩ := p.nonempty; exact ⟨v, hv, hv⟩
    · exact ((maxCliqueGraph_adj G p r).mp ((mem_cliqueComplex_iff.mp hS).2 hp hr hpr)).2
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, x, y, z, h⟩ :=
    exists_nonHellyTriple_of_not_mem_cliqueNerve htri hS hSn
  have hT := isNClique_triple_of_nonHellyTriple h
  obtain ⟨q₀, hq₀sub, _⟩ := htri {x, y, z} hT
  refine ⟨q₀, ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, x, y, z, h,
    hq₀sub (by simp), hq₀sub (by simp), hq₀sub (by simp)⟩, ?_⟩
  rintro q₀' ⟨q₁', hq₁', q₂', hq₂', q₃', hq₃', x', y', z', h', hx', hy', hz'⟩
  have hT' := isNClique_triple_of_nonHellyTriple h'
  have hrot1' := isNonHellyTriple_rot1 h'
  have hrot2' := isNonHellyTriple_rot1 hrot1'
  have hint23' := inter_eq_singleton_of_nonHellyTriple htri h'
  have hint31' := inter_eq_singleton_of_nonHellyTriple htri hrot1'
  have hint12' := inter_eq_singleton_of_nonHellyTriple htri hrot2'
  have hT_sub_T' : ({x, y, z} : Finset V) ⊆ ({x', y', z'} : Finset V) := by
    intro v hv
    have hc1 := two_le_card_inter_triangle hO3 htri h (hS_inter q₁' hq₁' q₁ hq₁)
      (hS_inter q₁' hq₁' q₂ hq₂) (hS_inter q₁' hq₁' q₃ hq₃)
    have hc2 := two_le_card_inter_triangle hO3 htri h (hS_inter q₂' hq₂' q₁ hq₁)
      (hS_inter q₂' hq₂' q₂ hq₂) (hS_inter q₂' hq₂' q₃ hq₃)
    have hc3 := two_le_card_inter_triangle hO3 htri h (hS_inter q₃' hq₃' q₁ hq₁)
      (hS_inter q₃' hq₃' q₂ hq₂) (hS_inter q₃' hq₃' q₃ hq₃)
    have hpair_miss : ∀ {a b : MaxCliqueVertex G} {w : V},
        2 ≤ (a.1 ∩ {x, y, z}).card → 2 ≤ (b.1 ∩ {x, y, z}).card →
        a.1 ∩ b.1 = {w} → v ∈ a.1 ∨ v ∈ b.1 := by
      intro a b w ha hb hab
      by_contra! hmiss
      have ha_sub : a.1 ∩ {x, y, z} ⊆ ({x, y, z} : Finset V).erase v :=
        fun u hu ↦ Finset.mem_erase.mpr
          ⟨fun huv ↦ hmiss.1 (huv ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
      have hb_sub : b.1 ∩ {x, y, z} ⊆ ({x, y, z} : Finset V).erase v :=
        fun u hu ↦ Finset.mem_erase.mpr
          ⟨fun huv ↦ hmiss.2 (huv ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
      have hcard_er : (({x, y, z} : Finset V).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv, hT.card_eq]
      have ha_eq : a.1 ∩ {x, y, z} = ({x, y, z} : Finset V).erase v :=
        Finset.eq_of_subset_of_card_le ha_sub (by omega)
      have hb_eq : b.1 ∩ {x, y, z} = ({x, y, z} : Finset V).erase v :=
        Finset.eq_of_subset_of_card_le hb_sub (by omega)
      have hsub_ab : ({x, y, z} : Finset V).erase v ⊆ a.1 ∩ b.1 := fun u hu ↦
        Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (ha_eq.symm ▸ hu)).1, (Finset.mem_inter.mp (hb_eq.symm ▸ hu)).1⟩
      have hle1 : (({x, y, z} : Finset V).erase v).card ≤ 1 := by
        have := Finset.card_le_card (hsub_ab.trans hab.subset); simpa using this
      omega
    have hv12 := hpair_miss hc1 hc2 hint12'
    have hv23 := hpair_miss hc2 hc3 hint23'
    have hv31 := hpair_miss hc3 hc1 hint31'
    by_cases hv1 : v ∈ q₁'.1
    · by_cases hv2 : v ∈ q₂'.1
      · have hmem : v ∈ q₁'.1 ∩ q₂'.1 := Finset.mem_inter.mpr ⟨hv1, hv2⟩
        rw [hint12', Finset.mem_singleton] at hmem; simp [hmem]
      · have hv3 : v ∈ q₃'.1 := hv23.resolve_left hv2
        have hmem : v ∈ q₃'.1 ∩ q₁'.1 := Finset.mem_inter.mpr ⟨hv3, hv1⟩
        rw [hint31', Finset.mem_singleton] at hmem; simp [hmem]
    · have hv2 : v ∈ q₂'.1 := hv12.resolve_left hv1
      have hv3 : v ∈ q₃'.1 := hv31.resolve_right hv1
      have hmem : v ∈ q₂'.1 ∩ q₃'.1 := Finset.mem_inter.mpr ⟨hv2, hv3⟩
      rw [hint23', Finset.mem_singleton] at hmem; simp [hmem]
  have hT_eq_T' : ({x, y, z} : Finset V) = {x', y', z'} :=
    Finset.eq_of_subset_of_card_le hT_sub_T' (by rw [hT.card_eq, hT'.card_eq])
  obtain ⟨_, _, hTu⟩ := htri {x, y, z} hT
  have hq0'_sub : ({x, y, z} : Finset V) ⊆ q₀'.1 := by
    rw [hT_eq_T']
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx'
    · exact hy'
    · exact hz'
  exact (hTu q₀' hq0'_sub).trans (hTu q₀ hq₀sub).symm

/-- Larrión–Pizaña–Villarroel-Flores (2009): if `G` is a finite induced-$O_3$-free graph such
that every triangle in `G` is contained in a unique maximal clique, then `G` is homotopy
$K$-invariant ($G \simeq K(G)$). -/
theorem isHomotopyKInvariant_of_octahedronFree_of_unique_clique_triangle
    {G : SimpleGraph V} [Finite V] (hO3 : IsInducedOctahedronFree G)
    (htri : ∀ t : Finset V, G.IsNClique 3 t → ∃! q : MaxCliqueVertex G, t ⊆ q.1) :
    IsHomotopyKInvariant G := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let K := (maxCliqueGraph G).cliqueComplex
  let L := cliqueNerve G
  by_cases hKL : K ≤ L
  · have heq : cliqueNerve G = (maxCliqueGraph G).cliqueComplex :=
      le_antisymm (cliqueNerve_le_maxCliqueGraph G) hKL
    obtain ⟨e⟩ := cliqueComplexHomotopyEquivCliqueNerve G
    rw [heq] at e
    exact ⟨e⟩
  · have hex_S : ∃ S₀, S₀ ∈ K ∧ S₀ ∉ L := by
      by_contra! hall; exact hKL fun S hS ↦ hall S hS
    obtain ⟨S₀, hS₀K, _⟩ := hex_S
    obtain ⟨q_def, _⟩ := (mem_cliqueComplex_iff.mp hS₀K).1
    let vOf : Finset (MaxCliqueVertex G) → MaxCliqueVertex G := fun S ↦
      if h : ∃ q₀ : MaxCliqueVertex G, IsCenterVertex G S q₀ then Classical.choose h else q_def
    have hvOf_spec : ∀ S ∈ K, S ∉ L → IsCenterVertex G S (vOf S) := fun S hSK hSL ↦ by
      obtain ⟨q₀, hq₀, _⟩ := existsUnique_isCenterVertex hO3 htri hSK hSL
      have hex : ∃ q₀ : MaxCliqueVertex G, IsCenterVertex G S q₀ := ⟨q₀, hq₀⟩
      have heq_v : vOf S = Classical.choose hex := dite_eq_left hex
      rw [heq_v]
      exact Classical.choose_spec hex
    have hcol : PreAbstractSimplicialComplex.CollapsesTo K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex := by
      refine collapsesTo_of_pairing (cliqueNerve_le_maxCliqueGraph G) (Set.toFinite _) vOf ?_ ?_ ?_
      · intro S hSK hSL
        obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, x, y, z, h, hx, hy, hz⟩ := hvOf_spec S hSK hSL
        obtain ⟨_, hScl⟩ := mem_cliqueComplex_iff.mp hSK
        refine mem_cliqueComplex_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.coe_insert, isClique_insert]
        refine ⟨hScl, fun q hq hne ↦ ?_⟩
        have hinter : ∀ p ∈ S, ∃ v : V, v ∈ q.1 ∧ v ∈ p.1 := fun p hp ↦ by
          by_cases hqp : q = p
          · subst hqp; obtain ⟨v, hv⟩ := q.nonempty; exact ⟨v, hv, hv⟩
          · exact ((maxCliqueGraph_adj G q p).mp (hScl hq hp hqp)).2
        have hc2 := two_le_card_inter_triangle hO3 htri h
          (hinter q₁ hq₁) (hinter q₂ hq₂) (hinter q₃ hq₃)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (q.1 ∩ {x, y, z}).card)
        obtain ⟨hvq, hvt⟩ := Finset.mem_inter.mp hv
        refine (maxCliqueGraph_adj G (vOf S) q).mpr ⟨hne, v, ?_, hvq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
      · intro S hSK hSL _
        obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, x, y, z, h, hx, hy, hz⟩ := hvOf_spec S hSK hSL
        rcases h with ⟨hx1, _, _, _, hy2, _, _, _, hz3, hno⟩
        have hne1 : q₁ ≠ vOf S := fun heq ↦ hx1 (heq ▸ hx)
        have hne2 : q₂ ≠ vOf S := fun heq ↦ hy2 (heq ▸ hy)
        have hne3 : q₃ ≠ vOf S := fun heq ↦ hz3 (heq ▸ hz)
        have hq₁' : q₁ ∈ S.erase (vOf S) := Finset.mem_erase.mpr ⟨hne1, hq₁⟩
        have hq₂' : q₂ ∈ S.erase (vOf S) := Finset.mem_erase.mpr ⟨hne2, hq₂⟩
        have hq₃' : q₃ ∈ S.erase (vOf S) := Finset.mem_erase.mpr ⟨hne3, hq₃⟩
        have hSerK : S.erase (vOf S) ∈ K :=
          (K.isRelLowerSet_faces hSK).2 (Finset.erase_subset _ _) ⟨q₁, hq₁'⟩
        refine ⟨hSerK, fun hL ↦ ?_⟩
        obtain ⟨_, v, hv⟩ := mem_cliqueNerve_iff.mp hL
        exact hno ⟨v, hv q₁ hq₁', hv q₂ hq₂', hv q₃ hq₃'⟩
      · intro σ hσK hσL τ hτK hτL hστ
        obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, x, y, z, h, hx, hy, hz⟩ := hvOf_spec σ hσK hσL
        have hτ_cen : IsCenterVertex G τ (vOf σ) :=
          ⟨q₁, hστ hq₁, q₂, hστ hq₂, q₃, hστ hq₃, x, y, z, h, hx, hy, hz⟩
        obtain ⟨_, _, hu⟩ := existsUnique_isCenterVertex hO3 htri hτK hτL
        exact (hu (vOf σ) hτ_cen).trans (hu (vOf τ) (hvOf_spec τ hτK hτL)).symm
    obtain ⟨e₁⟩ := cliqueComplexHomotopyEquivCliqueNerve G
    obtain ⟨e₂⟩ := realization_homotopyEquiv_of_collapsesTo hcol
    exact ⟨e₁.trans e₂.symm⟩

end UniqueCliqueTriangle

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the Whitney clique complex of `K₃` is contractible. -/
theorem contractibleSpace_top_fin_three :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization (⊤ : SimpleGraph (Fin 3)).cliqueComplex) :=
  isDismantlable_top_fin_three.contractibleSpace

/-- Concrete witness: `cycleGraph 4` is homotopy $K$-permanent. -/
theorem isHomotopyKPermanent_cycleGraph_four : IsHomotopyKPermanent (cycleGraph 4) :=
  isCliqueHelly_cycleGraph_four.isHomotopyKPermanent

/-- Concrete witness: removing an outer edge of the diamond graph
`(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}` (`K₄ - e`) preserves its homotopy type via
`graphHomotopyEquiv_deleteEdges_singleton` (whereas deleting the chord `s(1, 3)` leaves
`cycleGraph 4`). -/
theorem graphHomotopyEquiv_diamond_delete_chord :
    let D := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2)}
    GraphHomotopyEquiv D (D.deleteEdges {s((0 : Fin 4), 1)}) ∧
      D.deleteEdges {s((1 : Fin 4), 3)} = cycleGraph 4 := by
  intro D
  refine ⟨?_, by ext u v; fin_cases u <;> fin_cases v <;> decide⟩
  refine graphHomotopyEquiv_deleteEdges_singleton (by decide) ⟨3, by decide, by decide, ?_⟩ ?_
  · rw [Set.mem_inter_iff, mem_closedNeighborSet, mem_closedNeighborSet]; decide
  · intro u hu v hv huv
    rw [Set.mem_inter_iff, mem_closedNeighborSet, mem_closedNeighborSet] at hu hv
    fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide

end Witnesses

end PaperLib.SimpleGraph
