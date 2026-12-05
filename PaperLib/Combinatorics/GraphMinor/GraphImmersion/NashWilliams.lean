module

public import PaperLib.Combinatorics.GraphImmersion.Cutwidth
public import PaperLib.Meta.Megatheorem
public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis

import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
import PaperLib.Order.WellQuasiOrder.Basic

/-!
# Nash–Williams Multigraph Immersion Well-Quasi-Ordering Theorem

Develops the well-quasi-ordering (WQO) theory for finite loopless multigraphs under
`Graph.HasImmersion` on the canonical skeleton carrier `Graph.FinLooplessGraph`:

1. **Immersion relations, immersion-closed classes, and equivalences under standard Lean axioms**:
   `PaperLib.Graph.finMultigraphImmersionRel`, `PaperLib.Graph.strictFinMultigraphImmersionRel`
   (with `WellFounded` proved under standard Lean axioms), `PaperLib.Graph.IsImmersionClosed`
   (closure under empty/univ/inter/union/indexed operations/exclusion, bounded cutwidth
   `{cutwidth ≤ k}`, bounded edge-degree `{edgeDegree ≤ k}`), `PaperLib.Graph.finMultigraphCopyRel`,
   and WQO equivalences under standard Lean axioms with `Graph.FinLooplessGraphIso` and universe-`u`
   finite loopless multigraph sequences.
2. **WQO base cases and sharpness under standard Lean axioms**:
   `partiallyWellOrderedOn_bounded_numVerts_numEdges`, `partiallyWellOrderedOn_edgeless`,
   `partiallyWellOrderedOn_bounded_numEdges`, and sharpness separating immersions from injective
   multigraph homomorphisms (`not_wellQuasiOrdered_finMultigraphCopyRel` via cycle graphs).
3. **Nash–Williams Multigraph Immersion Theorem (`megatheorem`) and corollaries**:
   `PaperLib.Graph.wellQuasiOrdered_finMultigraphImmersionRel`, together with
   `@[megatheorem_corollary]` consequences `wellQuasiOrderedLE_finLooplessGraphIso` (strictly a
   `theorem`), universe-`u` sequence goods (`exists_hasImmersion_of_seq`), monotone subsequences,
   finite antichains, finite minimal forbidden-immersion bases (including `cutwidth ≤ k` and
   `edgeDegree ≤ k`), descending chain stabilization (DCC), countability of immersion-closed
   classes, and WQO for `SimpleGraph.HasImmersion`.

## Main definitions

* `PaperLib.Graph.finMultigraphImmersionRel`, `PaperLib.Graph.strictFinMultigraphImmersionRel`:
  immersion preorder and strict immersion relation on `Graph.FinLooplessGraph`.
* `PaperLib.Graph.IsImmersionClosed`: downward-closure predicate under multigraph immersion.
* `PaperLib.Graph.finMultigraphCopyRel`: injective multigraph homomorphism (subgraph copy) relation
  on `Graph.FinLooplessGraph`.

## Main results

* `PaperLib.Graph.wellFounded_strictFinMultigraphImmersionRel`,
  `PaperLib.Graph.isImmersionClosed_cutwidth_le`, `PaperLib.Graph.isImmersionClosed_edgeDegree_le`:
  well-foundedness and immersion-closedness results under standard Lean axioms.
* `PaperLib.Graph.wellQuasiOrdered_finMultigraphImmersionRel_iff_wellQuasiOrderedLE`,
  `PaperLib.Graph.wellQuasiOrdered_finMultigraphImmersionRel_iff_forall_seq`: WQO equivalences under
  standard Lean axioms.
* `PaperLib.Graph.partiallyWellOrderedOn_bounded_numVerts_numEdges`,
  `PaperLib.Graph.partiallyWellOrderedOn_edgeless`,
  `PaperLib.Graph.partiallyWellOrderedOn_bounded_numEdges`,
  `PaperLib.Graph.not_wellQuasiOrdered_finMultigraphCopyRel`: WQO base cases and subgraph-copy
  sharpness under standard Lean axioms.
* `PaperLib.Graph.wellQuasiOrdered_finMultigraphImmersionRel`: Nash–Williams multigraph immersion
  well-quasi-ordering theorem (`megatheorem`).
* `PaperLib.Graph.wellQuasiOrderedLE_finLooplessGraphIso`,
  `PaperLib.Graph.exists_hasImmersion_of_seq`,
  `PaperLib.Graph.exists_monotone_subseq_finMultigraphImmersionRel`,
  `PaperLib.Graph.finite_of_isAntichain_finMultigraphImmersionRel`,
  `PaperLib.Graph.finite_minimalObstructions_finLooplessGraphIso`,
  `PaperLib.Graph.exists_finset_minimal_forbidden_immersions`,
  `PaperLib.Graph.exists_finset_minimal_forbidden_immersions_cutwidth_le`,
  `PaperLib.Graph.exists_finset_minimal_forbidden_immersions_edgeDegree_le`,
  `PaperLib.Graph.exists_eq_of_antitone_isImmersionClosed`,
  `PaperLib.Graph.countable_isImmersionClosed`,
  `PaperLib.SimpleGraph.wellQuasiOrdered_simpleGraph_hasImmersion`: `@[megatheorem_corollary]`
  consequences.

## References

* N. Robertson and P. D. Seymour, *Graph Minors. XXIII. Nash-Williams' immersion conjecture*,
  J. Combin. Theory Ser. B **100** (2010), no. 2, 181–205, DOI: 10.1016/j.jctb.2009.07.003.
* P. Wollan, *The structure of graphs not admitting a fixed immersion*, J. Combin. Theory Ser. B
  **110** (2015), 47–66, DOI: 10.1016/j.jctb.2014.07.003.
* M. Chudnovsky, A. Fradkin, and P. Seymour, *Tournament immersion and cutwidth*, J. Combin.
  Theory Ser. B **102** (2012), no. 1, 93–101, DOI: 10.1016/j.jctb.2011.05.001.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, 6th ed., Springer, 2025,
  DOI: 10.1007/978-3-662-70107-2.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  DOI: 10.1007/978-1-4612-0619-4.
-/

public section

open Set
open _root_.Graph
open scoped _root_.Graph

namespace PaperLib.Graph

universe u

/-! ### Section 1: Immersion Relations, Immersion-Closed Classes, and Equivalences -/

section RelationsAndClosed

/-- Multigraph immersion preorder on canonical finite loopless skeletons `Graph.FinLooplessGraph`.
-/
@[expose] def finMultigraphImmersionRel (H G : FinLooplessGraph) : Prop :=
  G.graph.HasImmersion H.graph

theorem finMultigraphImmersionRel_def (H G : FinLooplessGraph) :
    finMultigraphImmersionRel H G = G.graph.HasImmersion H.graph := rfl

@[simp, grind =] theorem finMultigraphImmersionRel_iff {H G : FinLooplessGraph} :
    finMultigraphImmersionRel H G ↔ G.graph.HasImmersion H.graph := Iff.rfl

instance instIsPreorderFinMultigraphImmersionRel :
    IsPreorder FinLooplessGraph finMultigraphImmersionRel where
  refl G := HasImmersion.refl G.graph
  trans _ _ _ h₁ h₂ := h₂.trans h₁

/-- Strict multigraph immersion relation on `Graph.FinLooplessGraph`. -/
@[expose] def strictFinMultigraphImmersionRel (H G : FinLooplessGraph) : Prop :=
  finMultigraphImmersionRel H G ∧ ¬ finMultigraphImmersionRel G H

theorem strictFinMultigraphImmersionRel_def (H G : FinLooplessGraph) :
    strictFinMultigraphImmersionRel H G =
      (finMultigraphImmersionRel H G ∧ ¬ finMultigraphImmersionRel G H) := rfl

@[simp, grind =] theorem strictFinMultigraphImmersionRel_iff {H G : FinLooplessGraph} :
    strictFinMultigraphImmersionRel H G ↔
      G.graph.HasImmersion H.graph ∧ ¬ H.graph.HasImmersion G.graph := Iff.rfl

/-- Unconditional well-foundedness of `PaperLib.Graph.strictFinMultigraphImmersionRel` under
standard Lean axioms. -/
theorem wellFounded_strictFinMultigraphImmersionRel :
    WellFounded strictFinMultigraphImmersionRel := by
  refine Subrelation.wf (r := InvImage (· < ·) fun G : FinLooplessGraph ↦ G.numVerts + G.numEdges)
    ?_ (InvImage.wf _ wellFounded_lt)
  rintro H G ⟨hHG, hnGH⟩
  have hniso : ¬ Nonempty (H.graph.Iso G.graph) := fun ⟨e⟩ ↦ hnGH e.symm.hasImmersion
  have hcard := hHG.natCard_add_lt_of_not_iso hniso
  rwa [H.natCard_vertexSet, H.natCard_edgeSet, G.natCard_vertexSet, G.natCard_edgeSet] at hcard

/-- A class `ℱ : Set FinLooplessGraph` is *immersion-closed* if it is downward-closed under
multigraph immersion. -/
@[expose] def IsImmersionClosed (ℱ : Set FinLooplessGraph) : Prop :=
  ∀ ⦃H G : FinLooplessGraph⦄, G ∈ ℱ → G.graph.HasImmersion H.graph → H ∈ ℱ

theorem isImmersionClosed_def (ℱ : Set FinLooplessGraph) :
    IsImmersionClosed ℱ =
      ∀ ⦃H G : FinLooplessGraph⦄, G ∈ ℱ → G.graph.HasImmersion H.graph → H ∈ ℱ := rfl

@[grind =] theorem isImmersionClosed_iff {ℱ : Set FinLooplessGraph} :
    IsImmersionClosed ℱ ↔
      ∀ ⦃H G : FinLooplessGraph⦄, G ∈ ℱ → G.graph.HasImmersion H.graph → H ∈ ℱ := Iff.rfl

@[simp] theorem isImmersionClosed_empty : IsImmersionClosed ∅ := fun _ _ h _ ↦ h.elim

@[simp] theorem isImmersionClosed_univ : IsImmersionClosed Set.univ := fun _ _ _ _ ↦ Set.mem_univ _

theorem IsImmersionClosed.inter {ℱ₁ ℱ₂ : Set FinLooplessGraph}
    (h₁ : IsImmersionClosed ℱ₁) (h₂ : IsImmersionClosed ℱ₂) : IsImmersionClosed (ℱ₁ ∩ ℱ₂) :=
  fun _ _ hG hHG ↦ ⟨h₁ hG.1 hHG, h₂ hG.2 hHG⟩

theorem IsImmersionClosed.union {ℱ₁ ℱ₂ : Set FinLooplessGraph}
    (h₁ : IsImmersionClosed ℱ₁) (h₂ : IsImmersionClosed ℱ₂) : IsImmersionClosed (ℱ₁ ∪ ℱ₂) :=
  fun _ _ hG hHG ↦ hG.imp (fun h ↦ h₁ h hHG) (fun h ↦ h₂ h hHG)

theorem isImmersionClosed_iInter {ι : Type*} {ℱ : ι → Set FinLooplessGraph}
    (h : ∀ i, IsImmersionClosed (ℱ i)) : IsImmersionClosed (⋂ i, ℱ i) :=
  fun _ _ hG hHG ↦ Set.mem_iInter.mpr fun i ↦ h i (Set.mem_iInter.mp hG i) hHG

theorem isImmersionClosed_iUnion {ι : Type*} {ℱ : ι → Set FinLooplessGraph}
    (h : ∀ i, IsImmersionClosed (ℱ i)) : IsImmersionClosed (⋃ i, ℱ i) := fun _ _ hG hHG ↦ by
  rcases Set.mem_iUnion.mp hG with ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, h i hi hHG⟩

/-- Excluding a fixed pattern `F` as an immersion defines an immersion-closed class. -/
theorem isImmersionClosed_not_hasImmersion (F : FinLooplessGraph) :
    IsImmersionClosed {G : FinLooplessGraph | ¬ G.graph.HasImmersion F.graph} :=
  fun _ _ hG hHG hHF ↦ hG (hHG.trans hHF)

/-- Excluding all patterns in `𝒪` as immersions defines an immersion-closed class. -/
theorem isImmersionClosed_forall_not_hasImmersion (𝒪 : Set FinLooplessGraph) :
    IsImmersionClosed {G : FinLooplessGraph | ∀ F ∈ 𝒪, ¬ G.graph.HasImmersion F.graph} :=
  fun _ _ hG hHG F hF hHF ↦ hG F hF (hHG.trans hHF)

/-- Bounded cutwidth (`cutwidth ≤ k`) is immersion-closed under standard Lean axioms. -/
theorem isImmersionClosed_cutwidth_le (k : ℕ) :
    IsImmersionClosed {G : FinLooplessGraph | G.graph.cutwidth ≤ k} :=
  fun _ _ hG hHG ↦ hHG.cutwidth_le.trans hG

/-- Bounded edge-degree (`edgeDegree ≤ k`) is immersion-closed under standard Lean axioms. -/
theorem isImmersionClosed_edgeDegree_le (k : ℕ) :
    IsImmersionClosed {G : FinLooplessGraph | G.graph.edgeDegree ≤ k} :=
  fun _ _ hG hHG ↦ hHG.edgeDegree_le.trans hG

/-- Injective multigraph homomorphism (subgraph copy) relation on `Graph.FinLooplessGraph`. -/
@[expose] def finMultigraphCopyRel (H G : FinLooplessGraph) : Prop :=
  ∃ φ : H.graph.Hom G.graph, Function.Injective φ.vertexFun ∧ Function.Injective φ.edgeFun

theorem finMultigraphCopyRel_def (H G : FinLooplessGraph) :
    finMultigraphCopyRel H G =
      ∃ φ : H.graph.Hom G.graph, Function.Injective φ.vertexFun ∧ Function.Injective φ.edgeFun :=
  rfl

@[grind =] theorem finMultigraphCopyRel_iff {H G : FinLooplessGraph} :
    finMultigraphCopyRel H G ↔
      ∃ φ : H.graph.Hom G.graph, Function.Injective φ.vertexFun ∧ Function.Injective φ.edgeFun :=
  Iff.rfl

/-- Every injective multigraph homomorphism induces a multigraph immersion. -/
theorem finMultigraphImmersionRel_of_copyRel {H G : FinLooplessGraph}
    (h : finMultigraphCopyRel H G) : finMultigraphImmersionRel H G :=
  let ⟨φ, hV, hE⟩ := h; φ.hasImmersion hV hE

private def liftFinGraph (G : FinLooplessGraph) :
    Graph (ULift.{u} (Fin G.numVerts)) (ULift.{u} (Fin G.numEdges)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := G.graph.IsLink e.down x.down y.down
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (h₁.left_eq_or_eq h₂).imp (fun h ↦ ULift.ext h) (fun h ↦ ULift.ext h)
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ let ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet (G.mem_edgeSet e.down)
      ⟨ULift.up x, ULift.up y, hxy⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma loopless_liftFinGraph (G : FinLooplessGraph) : (liftFinGraph.{u} G).Loopless :=
  ⟨fun e x h ↦ G.graph.not_isLoopAt e.down x.down h⟩

private def isoLiftFinGraph (G : FinLooplessGraph) : (liftFinGraph.{u} G).Iso G.graph where
  vertexEquiv :=
    (Equiv.Set.univ _).trans (Equiv.ulift.trans (Equiv.subtypeUnivEquiv G.mem_vertexSet).symm)
  edgeEquiv :=
    (Equiv.Set.univ _).trans (Equiv.ulift.trans (Equiv.subtypeUnivEquiv G.mem_edgeSet).symm)
  map_isLink_iff _ _ _ := Iff.rfl

/-- Equivalence under standard Lean axioms: `WellQuasiOrdered finMultigraphImmersionRel` holds iff
`WellQuasiOrderedLE FinLooplessGraphIso` holds on isomorphism classes. -/
theorem wellQuasiOrdered_finMultigraphImmersionRel_iff_wellQuasiOrderedLE :
    WellQuasiOrdered finMultigraphImmersionRel ↔ WellQuasiOrderedLE FinLooplessGraphIso := by
  rw [Order.wellQuasiOrderedLE_iff_forall_isGoodSeq]
  refine ⟨fun hwqo q ↦ ?_, fun hwqo f ↦ ?_⟩
  · obtain ⟨i, j, hij, himm⟩ := hwqo fun n ↦ (q n).out
    refine ⟨i, j, hij, ?_⟩
    rw [← Quotient.out_eq (q i), ← Quotient.out_eq (q j)]
    exact mk_le_mk_finLooplessGraphIso_iff.mpr himm
  · obtain ⟨i, j, hij, hle⟩ := hwqo fun n ↦ FinLooplessGraphIso.mk (f n)
    exact ⟨i, j, hij, mk_le_mk_finLooplessGraphIso_iff.mp hle⟩

/-- Equivalence under standard Lean axioms: `WellQuasiOrdered finMultigraphImmersionRel` holds iff
every sequence of finite loopless multigraphs on arbitrary finite types in universe `u` has indices
`i < j` with `(G j).HasImmersion (G i)`. -/
theorem wellQuasiOrdered_finMultigraphImmersionRel_iff_forall_seq :
    WellQuasiOrdered finMultigraphImmersionRel ↔
      ∀ (V E : ℕ → Type u) [∀ n, Finite (V n)] [∀ n, Finite (E n)]
        (G : ∀ n, Graph (V n) (E n)) [∀ n, (G n).Loopless],
        ∃ i j : ℕ, i < j ∧ (G j).HasImmersion (G i) := by
  refine ⟨fun hwqo V E _ _ G _ ↦ ?_, fun hall f ↦ ?_⟩
  · have hfinV : ∀ n, Finite V(G n) := fun _ ↦ inferInstance
    have hfinE : ∀ n, Finite E(G n) := fun _ ↦ inferInstance
    obtain ⟨i, j, hij, himm⟩ := hwqo fun n ↦ toFinLooplessGraph (G n)
    exact ⟨i, j, hij, ((isoToFinLooplessGraph (G i)).hasImmersion_congr_left.trans
      (isoToFinLooplessGraph (G j)).hasImmersion_congr_right).mpr himm⟩
  · have _ : ∀ n, (liftFinGraph.{u} (f n)).Loopless := fun n ↦ loopless_liftFinGraph (f n)
    obtain ⟨i, j, hij, himm⟩ := hall (fun n ↦ ULift.{u} (Fin (f n).numVerts))
      (fun n ↦ ULift.{u} (Fin (f n).numEdges)) (fun n ↦ liftFinGraph.{u} (f n))
    exact ⟨i, j, hij, ((isoLiftFinGraph.{u} (f i)).hasImmersion_congr_left.trans
      (isoLiftFinGraph.{u} (f j)).hasImmersion_congr_right).mp himm⟩

end RelationsAndClosed

/-! ### Section 2: WQO Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

section BaseCasesAndSharpness

private lemma finite_bounded_finLooplessGraph (N M : ℕ) :
    {G : FinLooplessGraph | G.numVerts ≤ N ∧ G.numEdges ≤ M}.Finite := by
  classical
  let enc : {G : FinLooplessGraph // G.numVerts ≤ N ∧ G.numEdges ≤ M} →
      Σ (n : Fin (N + 1)) (m : Fin (M + 1)), Fin m.1 → Fin n.1 → Fin n.1 → Bool :=
    fun ⟨G, hV, hE⟩ ↦ ⟨⟨G.numVerts, Nat.lt_succ_of_le hV⟩, ⟨G.numEdges, Nat.lt_succ_of_le hE⟩,
      fun e x y ↦ decide (G.graph.IsLink e x y)⟩
  have hinj : Function.Injective enc := fun ⟨G, hVG, hEG⟩ ⟨H, hVH, hEH⟩ hGH ↦ by
    have hV : G.numVerts = H.numVerts := congrArg (fun s ↦ s.1.1) hGH
    rcases G with ⟨⟨n₁, m₁, g₁⟩, hV₁, hE₁, hL₁⟩; rcases H with ⟨⟨n₂, m₂, g₂⟩, hV₂, hE₂, hL₂⟩
    change n₁ = n₂ at hV; subst hV
    have h1 : (⟨⟨m₁, Nat.lt_succ_of_le hEG⟩, fun e x y ↦ decide (g₁.IsLink e x y)⟩ :
        Σ m : Fin (M + 1), Fin m.1 → Fin n₁ → Fin n₁ → Bool) =
        ⟨⟨m₂, Nat.lt_succ_of_le hEH⟩, fun e x y ↦ decide (g₂.IsLink e x y)⟩ :=
      eq_of_heq (Sigma.ext_iff.mp hGH).2
    have hE : m₁ = m₂ := congrArg (fun s ↦ s.1.1) h1; subst hE
    have hfun : (fun e x y ↦ decide (g₁.IsLink e x y)) =
        (fun e x y ↦ decide (g₂.IsLink e x y)) := eq_of_heq (Sigma.ext_iff.mp h1).2
    refine Subtype.ext (FinLooplessGraph.ext_isLink rfl rfl fun e x y ↦ ?_)
    simpa using congrArg (· = true) (congrFun (congrFun (congrFun hfun e) x) y)
  exact Set.finite_coe_iff.mp (Finite.of_injective enc hinj)

/-- WQO base case under standard Lean axioms: finite loopless multigraphs with uniformly bounded
vertex and edge counts are partially well-ordered under
`PaperLib.Graph.finMultigraphImmersionRel`. -/
theorem partiallyWellOrderedOn_bounded_numVerts_numEdges (N M : ℕ) :
    {G : FinLooplessGraph | G.numVerts ≤ N ∧ G.numEdges ≤ M}.PartiallyWellOrderedOn
      finMultigraphImmersionRel :=
  (finite_bounded_finLooplessGraph N M).partiallyWellOrderedOn

/-- WQO base case under standard Lean axioms: edgeless finite loopless multigraphs are partially
well-ordered under `PaperLib.Graph.finMultigraphImmersionRel`. -/
theorem partiallyWellOrderedOn_edgeless :
    {G : FinLooplessGraph | G.numEdges = 0}.PartiallyWellOrderedOn finMultigraphImmersionRel := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  obtain ⟨i, j, hij, hV⟩ := Nat.isGoodSeq fun n ↦ (f n).numVerts
  refine ⟨i, j, hij, ?_⟩
  have he0 : (f i).numEdges = 0 := hf i
  let φ : (f i).graph.Hom (f j).graph :=
    { vertexFun := fun x ↦ ⟨Fin.castLE hV x.1, (f j).mem_vertexSet _⟩
      edgeFun := fun e ↦ False.elim (by have := e.1.isLt; omega)
      map_isLink := fun {e _ _} _ ↦ False.elim (by have := e.isLt; omega) }
  exact φ.hasImmersion (fun _ _ h ↦ Subtype.ext (Fin.castLE_injective hV (Subtype.mk.inj h)))
    (fun e ↦ False.elim (by have := e.1.isLt; omega))

private noncomputable def activeSet (G : FinLooplessGraph) : Finset (Fin G.numVerts) := by
  classical exact Finset.univ.filter fun v ↦ ∃ e : Fin G.numEdges, G.graph.Inc e v

private lemma card_activeSet_le_two_mul (G : FinLooplessGraph) :
    (activeSet G).card ≤ 2 * G.numEdges := by
  classical
  let u₀ : Fin G.numEdges → Fin G.numVerts := fun e ↦
    (G.graph.exists_isLink_of_mem_edgeSet (G.mem_edgeSet e)).choose
  let u₁ : Fin G.numEdges → Fin G.numVerts := fun e ↦
    (G.graph.exists_isLink_of_mem_edgeSet (G.mem_edgeSet e)).choose_spec.choose
  have hsub : activeSet G ⊆ Finset.univ.image u₀ ∪ Finset.univ.image u₁ := fun v hv ↦ by
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨e, w, hevw⟩ := hv
    have hspec := (G.graph.exists_isLink_of_mem_edgeSet (G.mem_edgeSet e)).choose_spec.choose_spec
    rcases hevw.left_eq_or_eq hspec with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem u₀ (Finset.mem_univ e))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem u₁ (Finset.mem_univ e))
  calc (activeSet G).card
      ≤ (Finset.univ.image u₀ ∪ Finset.univ.image u₁).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image u₀).card + (Finset.univ.image u₁).card := Finset.card_union_le _ _
    _ ≤ G.numEdges + G.numEdges := Nat.add_le_add
        ((Finset.card_image_le).trans (by simp)) ((Finset.card_image_le).trans (by simp))
    _ = 2 * G.numEdges := (two_mul _).symm

private noncomputable def activeEquiv (G : FinLooplessGraph) :
    Fin (activeSet G).card ≃ activeSet G :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (activeSet G))).symm

private noncomputable def activeSkeleton (G : FinLooplessGraph) : FinLooplessGraph :=
  FinLooplessGraph.mk (activeSet G).card G.numEdges
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e i j ↦ G.graph.IsLink e (activeEquiv G i).1 (activeEquiv G j).1
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦
        (h₁.left_eq_or_eq h₂).imp (fun h ↦ (activeEquiv G).injective (Subtype.ext h))
          (fun h ↦ (activeEquiv G).injective (Subtype.ext h))
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ by
          obtain ⟨x, y, hxy⟩ := G.graph.exists_isLink_of_mem_edgeSet (G.mem_edgeSet e)
          have hx : x ∈ activeSet G := by
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨e, hxy.inc_left⟩⟩
          have hy : y ∈ activeSet G := by
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨e, hxy.inc_right⟩⟩
          refine ⟨(activeEquiv G).symm ⟨x, hx⟩, (activeEquiv G).symm ⟨y, hy⟩, ?_⟩
          simpa only [Equiv.apply_symm_apply] using hxy,
         fun _ ↦ Set.mem_univ e⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    rfl rfl ⟨fun e i h ↦ G.graph.not_isLoopAt e (activeEquiv G i).1 h⟩

/-- WQO base case under standard Lean axioms: finite loopless multigraphs with uniformly bounded
edge count `G.numEdges ≤ M` are partially well-ordered under
`PaperLib.Graph.finMultigraphImmersionRel`. -/
theorem partiallyWellOrderedOn_bounded_numEdges (M : ℕ) :
    {G : FinLooplessGraph | G.numEdges ≤ M}.PartiallyWellOrderedOn finMultigraphImmersionRel := by
  classical
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  let B := {H : FinLooplessGraph // H.numVerts ≤ 2 * M ∧ H.numEdges ≤ M}
  have _ : Finite B := Set.finite_coe_iff.mp (finite_bounded_finLooplessGraph (2 * M) M)
  let pairSeq : ℕ → B × ℕ := fun n ↦
    (⟨activeSkeleton (f n),
        (card_activeSet_le_two_mul (f n)).trans (Nat.mul_le_mul_left 2 (hf n)), hf n⟩,
      (activeSet (f n))ᶜ.card)
  obtain ⟨i, j, hij, heqB, hiso_le⟩ := Order.exists_lt_fst_eq_and_snd_le_of_finite pairSeq
  have heq_skel : activeSkeleton (f i) = activeSkeleton (f j) := congrArg Subtype.val heqB
  let Φ : (activeSkeleton (f i)).graph.Iso (activeSkeleton (f j)).graph :=
    Eq.rec (Iso.refl (activeSkeleton (f i)).graph) heq_skel
  let ci := (activeSet (f i))ᶜ.card
  let cj := (activeSet (f j))ᶜ.card
  let eCi : Fin ci ≃ ↥((activeSet (f i))ᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let eCj : Fin cj ≃ ↥((activeSet (f j))ᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let vMap : Fin (f i).numVerts → Fin (f j).numVerts := fun x ↦
    if hx : x ∈ activeSet (f i) then
      (activeEquiv (f j) (Φ.vertexEquiv ⟨(activeEquiv (f i)).symm ⟨x, hx⟩, Set.mem_univ _⟩).1).1
    else
      (eCj (Fin.castLE hiso_le (eCi.symm ⟨x, Finset.mem_compl.mpr hx⟩))).1
  have hvMap_inj : Function.Injective vMap := fun x y hxy ↦ by
    dsimp only [vMap] at hxy
    split_ifs at hxy with hx hy hy
    · have h1 := (activeEquiv (f j)).injective (Subtype.ext hxy)
      have h2 := Φ.vertexEquiv.injective (Subtype.ext h1)
      have h3 := (activeEquiv (f i)).symm.injective (Subtype.mk.inj h2)
      exact Subtype.mk.inj h3
    · exfalso
      have hmem :=
        (activeEquiv (f j) (Φ.vertexEquiv ⟨(activeEquiv (f i)).symm ⟨x, hx⟩, Set.mem_univ _⟩).1).2
      rw [hxy] at hmem
      exact (Finset.mem_compl.mp (eCj _).2) hmem
    · exfalso
      have hmem :=
        (activeEquiv (f j) (Φ.vertexEquiv ⟨(activeEquiv (f i)).symm ⟨y, hy⟩, Set.mem_univ _⟩).1).2
      rw [← hxy] at hmem
      exact (Finset.mem_compl.mp (eCj _).2) hmem
    · have h1 := eCj.injective (Subtype.ext hxy)
      have h2 := Fin.castLE_injective hiso_le h1
      exact Subtype.mk.inj (eCi.symm.injective h2)
  let φ : (f i).graph.Hom (f j).graph :=
    { vertexFun := fun x ↦ ⟨vMap x.1, (f j).mem_vertexSet _⟩
      edgeFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.1, Set.mem_univ _⟩).1, (f j).mem_edgeSet _⟩
      map_isLink := fun {e x y} h ↦ by
        have hx : x ∈ activeSet (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, h.inc_left⟩⟩
        have hy : y ∈ activeSet (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, h.inc_right⟩⟩
        have hact : (activeSkeleton (f i)).graph.IsLink e
            ((activeEquiv (f i)).symm ⟨x, hx⟩) ((activeEquiv (f i)).symm ⟨y, hy⟩) := by
          change (f i).graph.IsLink e _ _; simpa only [Equiv.apply_symm_apply] using h
        have hmap := Φ.map_isLink hact
        change (f j).graph.IsLink _ _ _ at hmap
        have hx_d : vMap x = (activeEquiv (f j)
            (Φ.vertexEquiv ⟨(activeEquiv (f i)).symm ⟨x, hx⟩, Set.mem_univ _⟩).1).1 := by
          simp only [vMap, hx, ↓reduceDIte]
        have hy_d : vMap y = (activeEquiv (f j)
            (Φ.vertexEquiv ⟨(activeEquiv (f i)).symm ⟨y, hy⟩, Set.mem_univ _⟩).1).1 := by
          simp only [vMap, hy, ↓reduceDIte]
        simpa only [hx_d, hy_d] using hmap }
  refine ⟨i, j, hij, φ.hasImmersion (fun _ _ h ↦ Subtype.ext (hvMap_inj (Subtype.mk.inj h)))
    (fun _ _ h ↦ Subtype.ext ?_)⟩
  have h1 := Φ.edgeEquiv.injective (Subtype.ext (Subtype.mk.inj h))
  exact Subtype.mk.inj h1

/-- Sharpness counterexample: the injective-homomorphism (subgraph copy) relation
`PaperLib.Graph.finMultigraphCopyRel` is not a well-quasi-order on finite loopless multigraphs, as
witnessed by the cycle family `ofSimpleGraphFin (SimpleGraph.cycleGraph (k + 3))`. -/
theorem not_wellQuasiOrdered_finMultigraphCopyRel :
    ¬ WellQuasiOrdered finMultigraphCopyRel := by
  intro hwqo
  obtain ⟨i, j, hij, ⟨φ, hV, _⟩⟩ := hwqo fun k ↦ ofSimpleGraphFin (SimpleGraph.cycleGraph (k + 3))
  let isoI := isoOfSimpleGraphFin (SimpleGraph.cycleGraph (i + 3))
  let isoJ := isoOfSimpleGraphFin (SimpleGraph.cycleGraph (j + 3))
  let f : Fin (i + 3) → Fin (j + 3) := fun u ↦
    (isoJ.symm.vertexEquiv (φ.vertexFun (isoI.vertexEquiv ⟨u, Set.mem_univ u⟩))).1
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have h1 := isoJ.symm.vertexEquiv.injective (Subtype.ext huv)
    have h2 := hV h1
    exact Subtype.mk.inj (isoI.vertexEquiv.injective h2)
  have hf_adj : ∀ ⦃u v : Fin (i + 3)⦄,
      (SimpleGraph.cycleGraph (i + 3)).Adj u v →
        (SimpleGraph.cycleGraph (j + 3)).Adj (f u) (f v) := fun {u v} huv ↦ by
    have hlink : (_root_.Graph.ofSimpleGraph (SimpleGraph.cycleGraph (i + 3))).IsLink
        s(u, v) u v := ⟨rfl, huv⟩
    have hlinkI := isoI.map_isLink hlink
    have hlinkφ := φ.map_isLink_coe hlinkI
    have hlinkJ := isoJ.symm.map_isLink hlinkφ
    rw [_root_.Graph.ofSimpleGraph_isLink] at hlinkJ
    have hadj : (SimpleGraph.cycleGraph (j + 3)).Adj _ _ :=
      (SimpleGraph.cycleGraph (j + 3)).mem_edgeSet.mp (hlinkJ.1 ▸ hlinkJ.2)
    simpa only [f, Subtype.coe_eta] using hadj
  let fcopy : (SimpleGraph.cycleGraph (i + 3)).Copy (SimpleGraph.cycleGraph (j + 3)) :=
    ⟨{ toFun := f, map_rel' := fun h ↦ hf_adj h }, hf_inj⟩
  exact (SimpleGraph.isEmpty_copy_cycleGraph_of_ne (by omega : 3 ≤ i + 3)
    (by omega : i + 3 ≠ j + 3)).false fcopy

end BaseCasesAndSharpness

/-! ### Section 3: Nash–Williams Multigraph Immersion Theorem and Corollaries -/

section NashWilliamsTheorem

/-- **Nash–Williams Multigraph Immersion Well-Quasi-Ordering Theorem** (conjectured by
C. St. J. A. Nash-Williams, 1965; proved by N. Robertson and P. D. Seymour, *Graph Minors. XXIII.
Nash-Williams' immersion conjecture*, *J. Combin. Theory Ser. B* **100** (2010), no. 2, 181–205,
DOI: 10.1016/j.jctb.2009.07.003): the immersion relation `PaperLib.Graph.finMultigraphImmersionRel`
on finite loopless multigraphs `Graph.FinLooplessGraph` is a well-quasi-order. -/
megatheorem wellQuasiOrdered_finMultigraphImmersionRel :
    WellQuasiOrdered finMultigraphImmersionRel

/-- **Nash–Williams WQO on `Graph.FinLooplessGraphIso`**: the poset of isomorphism classes of
finite loopless multigraphs is well-quasi-ordered under `≤`. Exposed strictly as a `theorem`
(never a global `instance`) to avoid silent megatheorem contagion into declarations proved under
standard Lean axioms. -/
@[megatheorem_corollary]
theorem wellQuasiOrderedLE_finLooplessGraphIso : WellQuasiOrderedLE FinLooplessGraphIso :=
  wellQuasiOrdered_finMultigraphImmersionRel_iff_wellQuasiOrderedLE.mp
    wellQuasiOrdered_finMultigraphImmersionRel

/-- Every infinite sequence of finite loopless multigraphs (on arbitrary finite vertex and edge
types in universe `u`) contains indices `i < j` with `(G j).HasImmersion (G i)`. -/
@[megatheorem_corollary]
theorem exists_hasImmersion_of_seq {V E : ℕ → Type u} [∀ i, Finite (V i)] [∀ i, Finite (E i)]
    (G : ∀ i, Graph (V i) (E i)) [∀ i, (G i).Loopless] :
    ∃ i j : ℕ, i < j ∧ (G j).HasImmersion (G i) :=
  wellQuasiOrdered_finMultigraphImmersionRel_iff_forall_seq.mp
    wellQuasiOrdered_finMultigraphImmersionRel V E G

/-- Every infinite sequence of finite loopless multigraphs contains an infinite monotone immersion
subsequence. -/
@[megatheorem_corollary]
theorem exists_monotone_subseq_finMultigraphImmersionRel (f : ℕ → FinLooplessGraph) :
    ∃ g : ℕ ↪o ℕ, ∀ m n : ℕ, m ≤ n → (f (g n)).graph.HasImmersion (f (g m)).graph :=
  wellQuasiOrdered_finMultigraphImmersionRel.exists_monotone_subseq f

/-- Every antichain of finite loopless multigraphs under `PaperLib.Graph.finMultigraphImmersionRel`
is finite. -/
@[megatheorem_corollary]
theorem finite_of_isAntichain_finMultigraphImmersionRel {s : Set FinLooplessGraph}
    (hs : IsAntichain finMultigraphImmersionRel s) : s.Finite :=
  hs.finite_of_wellQuasiOrdered wellQuasiOrdered_finMultigraphImmersionRel

/-- For every subset `C : Set FinLooplessGraphIso`, `Order.minimalObstructions C` is finite. -/
@[megatheorem_corollary]
theorem finite_minimalObstructions_finLooplessGraphIso (C : Set FinLooplessGraphIso) :
    (Order.minimalObstructions C).Finite := by
  have : WellQuasiOrderedLE FinLooplessGraphIso := wellQuasiOrderedLE_finLooplessGraphIso
  exact Order.finite_minimalObstructions C

/-- **Finite minimal forbidden-immersion basis theorem**: every immersion-closed class `ℱ` of
finite loopless multigraphs is characterized by a finite antichain `𝒪` of minimal forbidden
immersions outside `ℱ`. -/
@[megatheorem_corollary]
theorem exists_finset_minimal_forbidden_immersions {ℱ : Set FinLooplessGraph}
    (hℱ : IsImmersionClosed ℱ) :
    ∃ 𝒪 : Finset FinLooplessGraph,
      (∀ H ∈ 𝒪, H ∉ ℱ) ∧
      (∀ H ∈ 𝒪, ∀ K : FinLooplessGraph, strictFinMultigraphImmersionRel K H → K ∈ ℱ) ∧
      IsAntichain finMultigraphImmersionRel (𝒪 : Set FinLooplessGraph) ∧
      ∀ G : FinLooplessGraph, G ∈ ℱ ↔ ∀ H ∈ 𝒪, ¬ G.graph.HasImmersion H.graph := by
  classical
  let eqv : Setoid FinLooplessGraph := finLooplessGraphIsoSetoid
  let M : Set FinLooplessGraph :=
    {H | H ∉ ℱ ∧ ∀ K : FinLooplessGraph, strictFinMultigraphImmersionRel K H → K ∈ ℱ}
  let Q := {q : FinLooplessGraphIso // ∃ H ∈ M, FinLooplessGraphIso.mk H = q}
  let rep : Q → FinLooplessGraph := fun q ↦ q.2.choose
  have hrep_M : ∀ q : Q, rep q ∈ M := fun q ↦ q.2.choose_spec.1
  have hrep_mk : ∀ q : Q, FinLooplessGraphIso.mk (rep q) = q.1 := fun q ↦ q.2.choose_spec.2
  let S : Set FinLooplessGraph := Set.range rep
  have hS_anti : IsAntichain finMultigraphImmersionRel S := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hle
    by_cases hrev : finMultigraphImmersionRel (rep q₂) (rep q₁)
    · have hq : q₁ = q₂ := Subtype.ext (by
        rw [← hrep_mk q₁, ← hrep_mk q₂, mk_eq_mk_finLooplessGraphIso_iff]
        exact hle.nonempty_iso hrev)
      exact hne (congrArg rep hq)
    · exact (hrep_M q₁).1 ((hrep_M q₂).2 (rep q₁) ⟨hle, hrev⟩)
  have hS_fin : S.Finite := finite_of_isAntichain_finMultigraphImmersionRel hS_anti
  let 𝒪 : Finset FinLooplessGraph := hS_fin.toFinset
  refine ⟨𝒪, ?_, ?_, ?_, ?_⟩
  · intro H hH; rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩; exact (hrep_M q).1
  · intro H hH K hKH; rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩
    exact (hrep_M q).2 K hKH
  · rw [hS_fin.coe_toFinset]; exact hS_anti
  · intro G; refine ⟨fun hG H hH hHG ↦ ?_, fun hforb ↦ ?_⟩
    · rcases (hS_fin.mem_toFinset.mp hH : H ∈ S) with ⟨q, rfl⟩; exact (hrep_M q).1 (hℱ hG hHG)
    · by_contra hG
      obtain ⟨H₀, ⟨hH₀_not, hH₀_G⟩, hH₀_min⟩ :=
        wellFounded_strictFinMultigraphImmersionRel.has_min
          {K | K ∉ ℱ ∧ finMultigraphImmersionRel K G} ⟨G, hG, HasImmersion.refl G.graph⟩
      have hH₀_M : H₀ ∈ M := ⟨hH₀_not, fun K hKH₀ ↦ by
        by_contra hK_not; exact hH₀_min K ⟨hK_not, hH₀_G.trans hKH₀.1⟩ hKH₀⟩
      let q₀ : Q := ⟨FinLooplessGraphIso.mk H₀, ⟨H₀, hH₀_M, rfl⟩⟩
      have hmem : rep q₀ ∈ 𝒪 := hS_fin.mem_toFinset.mpr ⟨q₀, rfl⟩
      obtain ⟨e⟩ := mk_eq_mk_finLooplessGraphIso_iff.mp (hrep_mk q₀)
      exact hforb (rep q₀) hmem (hH₀_G.trans e.hasImmersion)

/-- Concrete finite forbidden-immersion basis for bounded cutwidth (`cutwidth ≤ k`). -/
@[megatheorem_corollary]
theorem exists_finset_minimal_forbidden_immersions_cutwidth_le (k : ℕ) :
    ∃ 𝒪 : Finset FinLooplessGraph,
      (∀ H ∈ 𝒪, ¬ H.graph.cutwidth ≤ k) ∧
      IsAntichain finMultigraphImmersionRel (𝒪 : Set FinLooplessGraph) ∧
      ∀ G : FinLooplessGraph, G.graph.cutwidth ≤ k ↔ ∀ H ∈ 𝒪, ¬ G.graph.HasImmersion H.graph :=
  let ⟨𝒪, hnot, _, hanti, hmem⟩ :=
    exists_finset_minimal_forbidden_immersions (isImmersionClosed_cutwidth_le k)
  ⟨𝒪, hnot, hanti, hmem⟩

/-- Concrete finite forbidden-immersion basis for bounded edge-degree (`edgeDegree ≤ k`). -/
@[megatheorem_corollary]
theorem exists_finset_minimal_forbidden_immersions_edgeDegree_le (k : ℕ) :
    ∃ 𝒪 : Finset FinLooplessGraph,
      (∀ H ∈ 𝒪, ¬ H.graph.edgeDegree ≤ k) ∧
      IsAntichain finMultigraphImmersionRel (𝒪 : Set FinLooplessGraph) ∧
      ∀ G : FinLooplessGraph, G.graph.edgeDegree ≤ k ↔ ∀ H ∈ 𝒪, ¬ G.graph.HasImmersion H.graph :=
  let ⟨𝒪, hnot, _, hanti, hmem⟩ :=
    exists_finset_minimal_forbidden_immersions (isImmersionClosed_edgeDegree_le k)
  ⟨𝒪, hnot, hanti, hmem⟩

/-- **Descending Chain Condition for `PaperLib.Graph.IsImmersionClosed`**: every antitone sequence
`ℱ 0 ⊇ ℱ 1 ⊇ ⋯` of immersion-closed subsets of `FinLooplessGraph` stabilizes. -/
@[megatheorem_corollary]
theorem exists_eq_of_antitone_isImmersionClosed {ℱ : ℕ → Set FinLooplessGraph}
    (hclosed : ∀ n, IsImmersionClosed (ℱ n)) (hanti : Antitone ℱ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ℱ n = ℱ N := by
  classical
  let C : ℕ → Set FinLooplessGraphIso := fun n ↦ {c : FinLooplessGraphIso | c.out ∈ ℱ n}
  have hC_mem : ∀ (n : ℕ) (G : FinLooplessGraph),
      FinLooplessGraphIso.mk G ∈ C n ↔ G ∈ ℱ n := fun n G ↦ by
    obtain ⟨e⟩ := mk_eq_mk_finLooplessGraphIso_iff.mp (Quotient.out_eq (FinLooplessGraphIso.mk G))
    exact ⟨fun h ↦ hclosed n h e.symm.hasImmersion, fun h ↦ hclosed n h e.hasImmersion⟩
  have hC_lower : ∀ n, IsLowerSet (C n) := fun n c₂ c₁ hle hc₂ ↦ by
    have h₁ : FinLooplessGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
    have h₂ : FinLooplessGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
    rw [← h₁, ← h₂, mk_le_mk_finLooplessGraphIso_iff] at hle; exact hclosed n hc₂ hle
  have hC_anti : Antitone C := fun _ _ hmn _ hc ↦ hanti hmn hc
  let Cinf : Set FinLooplessGraphIso := ⋂ n : ℕ, C n
  have hbasis := Order.isForbiddenBasis_minimalObstructions (isLowerSet_iInter hC_lower)
  have hfin := finite_minimalObstructions_finLooplessGraphIso Cinf
  have hex : ∀ c : hfin.toFinset, ∃ m : ℕ, c.1 ∉ C m := fun c ↦ by
    have hc : c.1 ∉ Cinf := (hfin.mem_toFinset.mp c.2).notMem
    simpa only [Cinf, Set.mem_iInter, not_forall] using hc
  let N : ℕ := hfin.toFinset.attach.sup fun c ↦ (hex c).choose
  refine ⟨N, fun n hn ↦ Set.ext fun G ↦ ?_⟩
  rw [← hC_mem n G, ← hC_mem N G]
  refine ⟨fun hGn ↦ hC_anti hn hGn, fun hGN ↦ ?_⟩
  have hxinf : FinLooplessGraphIso.mk G ∈ Cinf := hbasis.mem_iff.mpr fun c hc hcx ↦ by
    let cSub : hfin.toFinset := ⟨c, hfin.mem_toFinset.mpr hc⟩
    exact (hex cSub).choose_spec (hC_anti
      (Finset.le_sup (f := fun d ↦ (hex d).choose) (Finset.mem_attach _ cSub))
      (hC_lower N hcx hGN))
  exact Set.mem_iInter.mp hxinf n

/-- There are only countably many immersion-closed classes of finite loopless multigraphs. -/
@[megatheorem_corollary]
theorem countable_isImmersionClosed :
    {ℱ : Set FinLooplessGraph | IsImmersionClosed ℱ}.Countable := by
  let Φ : Finset FinLooplessGraph → Set FinLooplessGraph :=
    fun 𝒪 ↦ {G | ∀ H ∈ 𝒪, ¬ G.graph.HasImmersion H.graph}
  have hsub : {ℱ : Set FinLooplessGraph | IsImmersionClosed ℱ} ⊆ Set.range Φ := by
    intro ℱ hℱ
    obtain ⟨𝒪, _, _, _, h𝒪⟩ := exists_finset_minimal_forbidden_immersions hℱ
    exact ⟨𝒪, Set.ext fun G ↦ (h𝒪 G).symm⟩
  exact (Set.countable_range Φ).mono hsub

end NashWilliamsTheorem

end PaperLib.Graph

namespace PaperLib.SimpleGraph

/-- **Nash–Williams immersion WQO for finite simple graphs**: `SimpleGraph.HasImmersion` on
`Σ n : ℕ, SimpleGraph (Fin n)` is a well-quasi-order. -/
@[megatheorem_corollary]
theorem wellQuasiOrdered_simpleGraph_hasImmersion :
    WellQuasiOrdered (fun H G : Σ n : ℕ, SimpleGraph (Fin n) ↦ G.2.HasImmersion H.2) := by
  intro f
  obtain ⟨i, j, hij, himm⟩ := PaperLib.Graph.wellQuasiOrdered_finMultigraphImmersionRel fun k ↦
    ofSimpleGraphFin (f k).2
  exact ⟨i, j, hij, (hasImmersion_ofSimpleGraphFin_iff (f j).2 (f i).2).mp himm⟩

end PaperLib.SimpleGraph
