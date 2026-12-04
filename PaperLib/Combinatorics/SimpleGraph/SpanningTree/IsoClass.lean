module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.UniformSampling

/-!
# Isomorphism Classes of Spanning Trees and Sharp Anticoncentration Conjectures

Develops isomorphism invariance of `Set.ncard` vertex degrees and degree-level multiplicities,
the quotient `PaperLib.SimpleGraph.SpanningTree.IsoClass` of spanning trees modulo graph
isomorphism, the bridge from uniform spanning-tree anticoncentration to lower bounds on the number
of non-isomorphic spanning trees, and the canonical open conjectures of Bitonti, Michel, and
Scott (2026) on sharp polynomial anticoncentration and non-isomorphic spanning-tree counts.

All public vertex-degree hypotheses and conclusions are phrased via `(G.neighborSet v).ncard` so
that no `[DecidableRel G.Adj]` or `[DecidableEq V]` assumptions appear in public signatures.

## Main declarations

- **Isomorphism invariance of `ncard` degrees**: `PaperLib.SimpleGraph.Iso.ncard_neighborSet_eq`,
  `PaperLib.SimpleGraph.Iso.ncard_setOf_ncard_neighborSet_eq`,
  `PaperLib.SimpleGraph.Iso.ncard_setOf_intCast_ncard_neighborSet_eq`.
- **Spanning-tree isomorphism classes**: `PaperLib.SimpleGraph.SpanningTree.isoSetoid`,
  `PaperLib.SimpleGraph.SpanningTree.isoSetoid_rel`,
  `PaperLib.SimpleGraph.SpanningTree.IsoClass`, `PaperLib.SimpleGraph.SpanningTree.toIsoClass`,
  `PaperLib.SimpleGraph.SpanningTree.toIsoClass_def`,
  `PaperLib.SimpleGraph.SpanningTree.surjective_toIsoClass`,
  `PaperLib.SimpleGraph.SpanningTree.toIsoClass_eq_iff`,
  `PaperLib.SimpleGraph.SpanningTree.finite`, `PaperLib.SimpleGraph.instFiniteIsoClass`,
  `PaperLib.SimpleGraph.instFintypeIsoClass`,
  `PaperLib.SimpleGraph.Connected.nonempty_isoClass`.
- **Transport & small complete-graph evaluations**:
  `PaperLib.SimpleGraph.Iso.spanningTreeIsoClassEquiv`,
  `PaperLib.SimpleGraph.Iso.natCard_spanningTreeIsoClass_eq`,
  `PaperLib.SimpleGraph.natCard_spanningTreeIsoClass_top_fin_three`,
  `PaperLib.SimpleGraph.natCard_spanningTreeIsoClass_top_fin_four`.
- **Anticoncentration-to-count bridge**:
  `PaperLib.SimpleGraph.SpanningTree.pos_of_uniformOn_iso_le`,
  `PaperLib.SimpleGraph.SpanningTree.inv_le_natCard_isoClass_of_uniformOn_le`.
- **Canonical open conjectures**:
  `PaperLib.SimpleGraph.SpanningTreeSharpAnticoncentrationConjecture`,
  `PaperLib.SimpleGraph.spanningTreeSharpAnticoncentrationConjecture_def`,
  `PaperLib.SimpleGraph.spanningTreeSharpAnticoncentrationConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.SpanningTreeSharpAnticoncentrationConjecture.exists_nonIso_lower_bound`,
  `PaperLib.SimpleGraph.NonIsoSpanningTreeSharpCountConjecture`,
  `PaperLib.SimpleGraph.nonIsoSpanningTreeSharpCountConjecture_def`,
  `PaperLib.SimpleGraph.nonIsoSpanningTreeSharpCountConjecture_iff_forall_fintype`.

## References

- N. Alon, "The number of spanning trees in regular graphs," *Random Structures and
  Algorithms*, Wiley, 1990, `doi:10.1002/rsa.3240010204`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
- R. Diestel, *Graph Theory*, Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
- J. R. Griggs and M. Wu, "Spanning trees in graphs of minimum degree 4 or 5,"
  *Discrete Mathematics*, Elsevier, 1992, `doi:10.1016/0012-365x(92)90331-9`.
- A. V. Kostochka, "The number of spanning trees in graphs with a given degree sequence,"
  *Random Structures and Algorithms*, Wiley, 1995, `doi:10.1002/rsa.3240060214`.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Graph Isomorphism Invariance of `ncard` Degrees and Degree-Level Counts -/

section IsoDegrees

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve vertex degrees measured via `(G.neighborSet v).ncard`. -/
theorem Iso.ncard_neighborSet_eq (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  rw [← e.image_neighborSet, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the `Set.ncard` multiplicity of vertices of `ncard`-degree `k : ℕ`.
-/
theorem Iso.ncard_setOf_ncard_neighborSet_eq (e : G ≃g H) (k : ℕ) :
    {v : V | (G.neighborSet v).ncard = k}.ncard =
      {w : W | (H.neighborSet w).ncard = k}.ncard := by
  have himg :
      e '' {v : V | (G.neighborSet v).ncard = k} = {w : W | (H.neighborSet w).ncard = k} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ by rwa [← hvw, ← Iso.ncard_neighborSet_eq e],
      fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    rwa [Iso.ncard_neighborSet_eq e, e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the `Set.ncard` multiplicity of vertices whose integer-cast
`ncard`-degree equals `k : ℤ`. -/
theorem Iso.ncard_setOf_intCast_ncard_neighborSet_eq (e : G ≃g H) (k : ℤ) :
    {v : V | ((G.neighborSet v).ncard : ℤ) = k}.ncard =
      {w : W | ((H.neighborSet w).ncard : ℤ) = k}.ncard := by
  have himg :
      e '' {v : V | ((G.neighborSet v).ncard : ℤ) = k} =
        {w : W | ((H.neighborSet w).ncard : ℤ) = k} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ by rwa [← hvw, ← Iso.ncard_neighborSet_eq e],
      fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    rwa [Iso.ncard_neighborSet_eq e, e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

end IsoDegrees

/-! ### 2. Isomorphism Classes of Spanning Trees -/

section IsoClass

variable {V W : Type*}

/-- Setoid on `G.SpanningTree` identifying two spanning trees when their underlying simple graphs
are isomorphic (`Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)`). -/
@[expose] def SpanningTree.isoSetoid (G : SimpleGraph V) : Setoid G.SpanningTree where
  r S T := Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

@[simp, grind =]
theorem SpanningTree.isoSetoid_rel {G : SimpleGraph V} (S T : G.SpanningTree) :
    SpanningTree.isoSetoid G S T ↔ Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph) :=
  Iff.rfl

/-- Isomorphism classes of spanning trees of `G`, defined as the quotient of `G.SpanningTree` by
`PaperLib.SimpleGraph.SpanningTree.isoSetoid G`. -/
@[expose] def SpanningTree.IsoClass (G : SimpleGraph V) : Type _ :=
  Quotient (SpanningTree.isoSetoid G)

/-- Canonical quotient map sending a spanning tree `T : G.SpanningTree` to its isomorphism class. -/
@[expose] def SpanningTree.toIsoClass {G : SimpleGraph V} (T : G.SpanningTree) :
    SpanningTree.IsoClass G :=
  Quotient.mk'' T

/-- Definitional expansion of `PaperLib.SimpleGraph.SpanningTree.toIsoClass`. -/
theorem SpanningTree.toIsoClass_def {G : SimpleGraph V} (T : G.SpanningTree) :
    SpanningTree.toIsoClass T = Quotient.mk'' T :=
  rfl

/-- The quotient projection `PaperLib.SimpleGraph.SpanningTree.toIsoClass` is surjective. -/
theorem SpanningTree.surjective_toIsoClass {G : SimpleGraph V} :
    Function.Surjective (SpanningTree.toIsoClass (G := G)) :=
  fun q ↦ Quotient.inductionOn q fun T ↦ ⟨T, rfl⟩

@[simp, grind =]
theorem SpanningTree.toIsoClass_eq_iff {G : SimpleGraph V} {S T : G.SpanningTree} :
    SpanningTree.toIsoClass S = SpanningTree.toIsoClass T ↔
      Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph) :=
  Quotient.eq''

/-- On a finite vertex type `V`, `G.SpanningTree` is finite. -/
theorem SpanningTree.finite [Finite V] (G : SimpleGraph V) : Finite G.SpanningTree := by
  cases nonempty_fintype V
  infer_instance

/-- On a finite vertex type `V`, `SpanningTree.IsoClass G` is finite. -/
instance instFiniteIsoClass [Finite V] (G : SimpleGraph V) : Finite (SpanningTree.IsoClass G) :=
  have : Finite G.SpanningTree := SpanningTree.finite G
  Finite.of_surjective SpanningTree.toIsoClass SpanningTree.surjective_toIsoClass

/-- Noncomputable `Fintype` instance on `SpanningTree.IsoClass G` for `[Fintype V]`. -/
noncomputable instance instFintypeIsoClass [Fintype V] (G : SimpleGraph V) :
    Fintype (SpanningTree.IsoClass G) :=
  Fintype.ofFinite _

/-- Every connected simple graph has a nonempty set of spanning-tree isomorphism classes. -/
theorem Connected.nonempty_isoClass {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (SpanningTree.IsoClass G) :=
  let ⟨T⟩ := hG.nonempty_spanningTree; ⟨SpanningTree.toIsoClass T⟩

private def spanningTreeEquivIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : G.SpanningTree) :
    T.toSimpleGraph ≃g (e.spanningTreeEquiv T).toSimpleGraph :=
  (e.spanningTreeEquiv_apply T).symm ▸ (Iso.comap e.symm.toEquiv T.toSimpleGraph).symm

/-- Transport of spanning-tree isomorphism classes along an ambient graph isomorphism `e : G ≃g H`.
-/
def Iso.spanningTreeIsoClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    SpanningTree.IsoClass G ≃ SpanningTree.IsoClass H :=
  Quotient.congr e.spanningTreeEquiv fun S T ↦ by
    change SpanningTree.isoSetoid G S T ↔
      SpanningTree.isoSetoid H (e.spanningTreeEquiv S) (e.spanningTreeEquiv T)
    rw [SpanningTree.isoSetoid_rel, SpanningTree.isoSetoid_rel]
    exact ⟨fun ⟨φ⟩ ↦ ⟨((spanningTreeEquivIso e S).symm.trans φ).trans (spanningTreeEquivIso e T)⟩,
      fun ⟨φ⟩ ↦ ⟨((spanningTreeEquivIso e S).trans φ).trans (spanningTreeEquivIso e T).symm⟩⟩

@[simp]
theorem Iso.spanningTreeIsoClassEquiv_toIsoClass {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : G.SpanningTree) :
    Iso.spanningTreeIsoClassEquiv e (SpanningTree.toIsoClass T) =
      SpanningTree.toIsoClass (e.spanningTreeEquiv T) := by
  rfl

@[simp]
theorem Iso.spanningTreeIsoClassEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (Iso.spanningTreeIsoClassEquiv e).symm = Iso.spanningTreeIsoClassEquiv e.symm := by
  ext ⟨T⟩
  rfl

/-- Isomorphic ambient graphs have the same `Nat.card` of spanning-tree isomorphism classes. -/
theorem Iso.natCard_spanningTreeIsoClass_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    Nat.card (SpanningTree.IsoClass G) = Nat.card (SpanningTree.IsoClass H) :=
  Nat.card_congr (Iso.spanningTreeIsoClassEquiv e)

end IsoClass

/-! ### 3. Benchmark Evaluations on `K₃` and `K₄` -/

section Benchmarks

private def starGraphAt {V : Type*} (c : V) : SimpleGraph V where
  Adj x y := (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma isTree_starGraphAt {V : Type*} (c : V) : (starGraphAt c).IsTree := by
  classical
  have : Nonempty V := ⟨c⟩
  refine ⟨⟨fun x y ↦ ?_⟩, isAcyclic_iff_forall_not_isCycle.mpr fun u w hw ↦ ?_⟩
  · have hcx : ∀ z : V, (starGraphAt c).Reachable c z := fun z ↦ by
      by_cases hzc : z = c
      · subst z; exact Reachable.rfl
      · exact Adj.reachable (Or.inl ⟨rfl, hzc⟩)
    exact (hcx x).symm.trans (hcx y)
  · have hleaf : ∀ x : V, x ≠ c → ∀ y : V, (starGraphAt c).Adj x y → y = c := by
      intro x hxc y hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hxc rfl).elim
      · rfl
    rcases eq_or_ne u c with rfl | huc
    · cases w with
      | nil => exact hw.ne_nil rfl
      | @cons _ x _ hux rest =>
        have hxc : x ≠ u := by rcases hux with ⟨_, h⟩ | ⟨rfl, h⟩; exacts [h, (h rfl).elim]
        have hmem : x ∈ (Walk.cons hux rest).support := by simp [Walk.support_cons]
        let w' := (Walk.cons hux rest).rotate x hmem
        have hw' : w'.IsCycle := (Walk.isCycle_rotate hmem).mpr hw
        exact hw'.snd_ne_penultimate <|
          (hleaf x hxc _ (w'.adj_snd hw'.not_nil)).trans
            (hleaf x hxc _ (w'.adj_penultimate hw'.not_nil).symm).symm
    · exact hw.snd_ne_penultimate <|
        (hleaf u huc _ (w.adj_snd hw.not_nil)).trans
          (hleaf u huc _ (w.adj_penultimate hw.not_nil).symm).symm

private def starGraphAtIso {V : Type*} [DecidableEq V] (a b : V) :
    starGraphAt a ≃g starGraphAt b where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y
    by_cases hab : a = b
    · subst hab; simp
    · simp only [starGraphAt]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;>
        by_cases hya : y = a <;> by_cases hyb : y = b <;>
        simp_all [Equiv.swap_apply_of_ne_of_ne]

private lemma one_le_degree_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    (v : V) : 1 ≤ T.degree v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset T v w).mpr hadj⟩

private lemma sum_degree_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedg := hT.card_edgeFinset
  have : Nonempty V := hT.connected.nonempty
  have : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

private lemma not_triangle_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hT : T.IsAcyclic)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hca : T.Adj c a) : False := by
  let p₁ : T.Walk a c := Walk.cons hca.symm .nil
  let p₂ : T.Walk a c := Walk.cons hab (Walk.cons hbc .nil)
  have hp₁ : p₁.IsPath := Walk.IsPath.cons .nil (by simp [hca.ne'])
  have hp₂ : p₂.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hbc.ne]))
      (by simp [hab.ne, hca.ne'])
  have heq : (⟨p₁, hp₁⟩ : T.Path a c) = ⟨p₂, hp₂⟩ :=
    (hT.subsingleton_path a c).elim _ _
  have hlen := congrArg (fun p : T.Path a c ↦ p.1.length) heq
  simp [p₁, p₂] at hlen

private lemma eq_starGraphAt_of_isTree_of_degree_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {c : V}
    (hdeg : T.degree c = Fintype.card V - 1) :
    T = starGraphAt c := by
  classical
  have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_neighborFinset T c x).mp hx).ne', Finset.mem_univ x⟩
  have hcard_er : (Finset.univ.erase c).card = (T.neighborFinset c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      card_neighborFinset_eq_degree, hdeg]
  have hn : T.neighborFinset c = Finset.univ.erase c :=
    Finset.eq_of_subset_of_card_le hsub hcard_er.le
  have hadj_c : ∀ x : V, x ≠ c → T.Adj c x := fun x hxc ↦
    (mem_neighborFinset T c x).mp (hn ▸ Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x⟩)
  ext x y
  simp only [starGraphAt]
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · by_cases hxc : x = c
    · subst x; exact Or.inl ⟨rfl, hxy.ne'⟩
    · by_cases hyc : y = c
      · subst y; exact Or.inr ⟨rfl, hxc⟩
      · exact (not_triangle_of_isAcyclic hT.isAcyclic (hadj_c x hxc) hxy (hadj_c y hyc).symm).elim
  · rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact hadj_c y hy
    · exact (hadj_c x hx).symm

/-- The complete graph `K₃` on `Fin 3` has `1` isomorphism class of spanning trees. -/
theorem natCard_spanningTreeIsoClass_top_fin_three :
    Nat.card (SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 3))) = 1 := by
  classical
  have hne : Nonempty (SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 3))) :=
    Connected.nonempty_isoClass connected_top
  have hsub : Subsingleton (SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 3))) := by
    refine ⟨Quotient.ind₂ fun S T ↦ SpanningTree.toIsoClass_eq_iff.mpr ?_⟩
    have starIso : ∀ U : (⊤ : SimpleGraph (Fin 3)).SpanningTree,
        Nonempty (U.toSimpleGraph ≃g starGraphAt (0 : Fin 3)) := fun U ↦ by
      have hsum := sum_degree_of_isTree U.isTree
      simp only [Fintype.card_fin] at hsum
      have hle : ∀ v : Fin 3, U.toSimpleGraph.degree v ≤ 2 := fun v ↦ by
        have hlt := U.toSimpleGraph.degree_lt_card_verts v
        simp only [Fintype.card_fin] at hlt
        omega
      have h2 : ∃ c : Fin 3, U.toSimpleGraph.degree c = 2 := by
        by_contra hno; push Not at hno
        have hle1 : ∀ v : Fin 3, U.toSimpleGraph.degree v ≤ 1 := fun v ↦ by
          have := hle v; have := hno v; omega
        rw [Fin.sum_univ_three] at hsum
        have := hle1 0; have := hle1 1; have := hle1 2; omega
      obtain ⟨c, hc⟩ := h2
      have hEq := eq_starGraphAt_of_isTree_of_degree_eq U.isTree (c := c) (by simpa using hc)
      exact ⟨hEq ▸ starGraphAtIso c 0⟩
    obtain ⟨eS⟩ := starIso S
    obtain ⟨eT⟩ := starIso T
    exact ⟨eS.trans eT.symm⟩
  exact Nat.card_unique

private def pathFinFour : SimpleGraph (Fin 4) where
  Adj x y := (x.1 + 1 = y.1) ∨ (y.1 + 1 = x.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by omega⟩

private lemma walk_parity_pathFinFour {u v : Fin 4} (p : pathFinFour.Walk u v) :
    (u.1 + p.length) % 2 = v.1 % 2 := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    rw [Walk.length_cons]
    have hpar : (a.1 + 1) % 2 = b.1 % 2 := by
      rcases hab with h | h <;> omega
    omega

private lemma isTree_pathFinFour : pathFinFour.IsTree := by
  have h01 : pathFinFour.Adj 0 1 := Or.inl rfl
  have h12 : pathFinFour.Adj 1 2 := Or.inl rfl
  have h23 : pathFinFour.Adj 2 3 := Or.inl rfl
  refine ⟨⟨fun x y ↦ ?_⟩, isAcyclic_iff_forall_not_isCycle.mpr fun u c hc ↦ ?_⟩
  · have h0 : ∀ z : Fin 4, pathFinFour.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (h0 x).symm.trans (h0 y)
  · have h3 : 3 ≤ c.length := hc.three_le_length
    have hle4 : c.support.tail.length ≤ Fintype.card (Fin 4) := hc.support_nodup.length_le_card
    have hlen_eq : c.support.tail.length = c.length := by simp [Walk.length_support]
    have heven : c.length % 2 = 0 := by
      have hp := walk_parity_pathFinFour c
      omega
    have hlen4 : c.support.tail.length = 4 := by
      simp only [Fintype.card_fin] at hle4
      omega
    have hmem0 : (0 : Fin 4) ∈ c.support := by
      have hfull : c.support.tail.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [List.toFinset_card_of_nodup hc.support_nodup, hlen4, Finset.card_univ,
            Fintype.card_fin])
      have h0tail : (0 : Fin 4) ∈ c.support.tail :=
        List.mem_toFinset.mp (hfull ▸ Finset.mem_univ 0)
      exact List.mem_of_mem_tail h0tail
    let c' := c.rotate 0 hmem0
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hmem0).mpr hc
    have h0_only : ∀ y : Fin 4, pathFinFour.Adj 0 y → y = 1 := by
      intro y hy; fin_cases y <;> simp [pathFinFour] at hy ⊢
    exact hc'.snd_ne_penultimate <|
      (h0_only _ (c'.adj_snd hc'.not_nil)).trans
        (h0_only _ (c'.adj_penultimate hc'.not_nil).symm).symm

private def pathFourMap (a u v b : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => u
  | 2 => v
  | 3 => b

private lemma iso_pathFinFour_of_isTree_deg_le_two {T : SimpleGraph (Fin 4)}
    [DecidableRel T.Adj] (hT : T.IsTree) (hdeg_le : ∀ v : Fin 4, T.degree v ≤ 2) :
    Nonempty (pathFinFour ≃g T) := by
  classical
  have hdeg_ge : ∀ v : Fin 4, 1 ≤ T.degree v :=
    one_le_degree_of_isTree hT (by simp)
  have hsum := sum_degree_of_isTree hT
  simp only [Fintype.card_fin] at hsum
  have hex1 : ∃ a : Fin 4, T.degree a = 1 := by
    by_contra hno; push Not at hno
    have h2 : ∀ v : Fin 4, 2 ≤ T.degree v := fun v ↦ by
      have := hdeg_ge v; have := hno v; omega
    rw [Fin.sum_univ_four] at hsum
    have := h2 0; have := h2 1; have := h2 2; have := h2 3; omega
  obtain ⟨a, ha_deg⟩ := hex1
  obtain ⟨u, hau_singleton⟩ := Finset.card_eq_one.mp
    (by rwa [card_neighborFinset_eq_degree] : (T.neighborFinset a).card = 1)
  have hau : T.Adj a u :=
    (mem_neighborFinset T a u).mp (hau_singleton ▸ Finset.mem_singleton_self u)
  have ha_only : ∀ z : Fin 4, T.Adj a z ↔ z = u := fun z ↦ by
    rw [← mem_neighborFinset, hau_singleton, Finset.mem_singleton]
  have hanu : a ≠ u := hau.ne
  have hu_ne1 : T.degree u ≠ 1 := fun hu1 ↦ by
    obtain ⟨w, hwu_singleton⟩ := Finset.card_eq_one.mp
      (by rwa [card_neighborFinset_eq_degree] : (T.neighborFinset u).card = 1)
    have haw : a = w := Finset.mem_singleton.mp
      (hwu_singleton ▸ (mem_neighborFinset T u a).mpr hau.symm)
    subst w
    have hu_only : ∀ z : Fin 4, T.Adj u z ↔ z = a := fun z ↦ by
      rw [← mem_neighborFinset, hwu_singleton, Finset.mem_singleton]
    have hother_le1 : ∀ x : Fin 4, x ≠ a → x ≠ u → T.degree x ≤ 1 := fun x hxa hxu ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hsub : T.neighborFinset x ⊆ (((Finset.univ.erase a).erase u).erase x) := by
        intro z hz
        have hxz : T.Adj x z := (mem_neighborFinset T x z).mp hz
        refine Finset.mem_erase.mpr ⟨hxz.ne', Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
          ⟨?_, Finset.mem_univ z⟩⟩⟩
        · intro hzu; subst z; exact hxa ((hu_only x).mp hxz.symm)
        · intro hza; subst z; exact hxu ((ha_only x).mp hxz.symm)
      calc (T.neighborFinset x).card
        _ ≤ (((Finset.univ.erase a).erase u).erase x).card := Finset.card_le_card hsub
        _ = 1 := by
          rw [Finset.card_erase_of_mem (by simp [hxa, hxu]),
            Finset.card_erase_of_mem (by simp [hanu.symm]),
            Finset.card_erase_of_mem (Finset.mem_univ a)]
          simp
    have hle1_all : ∀ x : Fin 4, T.degree x ≤ 1 := fun x ↦ by
      by_cases hxa : x = a
      · subst x; omega
      · by_cases hxu : x = u
        · subst x; omega
        · exact hother_le1 x hxa hxu
    rw [Fin.sum_univ_four] at hsum
    have := hle1_all 0; have := hle1_all 1; have := hle1_all 2; have := hle1_all 3; omega
  have hu_deg2 : T.degree u = 2 := by have := hdeg_le u; have := hdeg_ge u; omega
  have hu_erase_card : ((T.neighborFinset u).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset T u a).mpr hau.symm),
      card_neighborFinset_eq_degree, hu_deg2]
  obtain ⟨v, huv_singleton⟩ := Finset.card_eq_one.mp hu_erase_card
  have hv_mem : v ∈ (T.neighborFinset u).erase a := huv_singleton ▸ Finset.mem_singleton_self v
  have hva : v ≠ a := Finset.ne_of_mem_erase hv_mem
  have huv : T.Adj u v := (mem_neighborFinset T u v).mp (Finset.mem_of_mem_erase hv_mem)
  have huv_ne : u ≠ v := huv.ne
  have hu_only : ∀ z : Fin 4, T.Adj u z ↔ z = a ∨ z = v := fun z ↦ by
    rw [← mem_neighborFinset]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hza : z = a
      · exact Or.inl hza
      · exact Or.inr (Finset.mem_singleton.mp (huv_singleton ▸ Finset.mem_erase.mpr ⟨hza, hz⟩))
    · rcases hz with hza | hzv
      · rw [hza]; exact (mem_neighborFinset T u a).mpr hau.symm
      · rw [hzv]; exact Finset.mem_of_mem_erase hv_mem
  have hrem_card : ((Finset.univ : Finset (Fin 4)) \ {a, u, v}).card = 1 := by
    have hsub : ({a, u, v} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({a, u, v} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hanu, hva.symm]),
        Finset.card_pair huv_ne]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard3]
  obtain ⟨b, hb_singleton⟩ := Finset.card_eq_one.mp hrem_card
  have hb_mem : b ∈ (Finset.univ : Finset (Fin 4)) \ {a, u, v} :=
    hb_singleton ▸ Finset.mem_singleton_self b
  have hb_not : b ≠ a ∧ b ≠ u ∧ b ≠ v := by simpa using (Finset.mem_sdiff.mp hb_mem).2
  rcases hb_not with ⟨hba, hbu, hbv⟩
  have hb_pos : 0 < (T.neighborFinset b).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg_ge b
  obtain ⟨w, hbw⟩ := Finset.card_pos.mp hb_pos
  have hadj_bw : T.Adj b w := (mem_neighborFinset T b w).mp hbw
  have hb_adj_imp : ∀ z : Fin 4, T.Adj b z → z = v := fun z hbz ↦ by
    by_cases hza : z = a
    · rw [hza] at hbz; exact (hbu ((ha_only b).mp hbz.symm)).elim
    · by_cases hzu : z = u
      · rw [hzu] at hbz
        rcases (hu_only b).mp hbz.symm with hba' | hbv'
        · exact (hba hba').elim
        · exact (hbv hbv').elim
      · by_cases hzv : z = v
        · exact hzv
        · have hz_in : z ∈ (Finset.univ : Finset (Fin 4)) \ {a, u, v} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza, hzu, hzv]⟩
          have hzb : z = b := Finset.mem_singleton.mp (hb_singleton ▸ hz_in)
          rw [hzb] at hbz
          exact (hbz.ne rfl).elim
  have hw_eq_v : w = v := hb_adj_imp w hadj_bw
  have hbv_adj : T.Adj b v := hw_eq_v ▸ hadj_bw
  have hvb : T.Adj v b := hbv_adj.symm
  have hb_only : ∀ z : Fin 4, T.Adj b z ↔ z = v :=
    fun z ↦ ⟨hb_adj_imp z, fun hzv ↦ hzv.symm ▸ hbv_adj⟩
  have hv_sub : ({u, b} : Finset (Fin 4)) ⊆ T.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzu | hzb
    · rw [hzu]; exact (mem_neighborFinset T v u).mpr huv.symm
    · rw [hzb]; exact (mem_neighborFinset T v b).mpr hvb
  have hv_eq : T.neighborFinset v = {u, b} :=
    (Finset.eq_of_subset_of_card_le hv_sub
      (by rw [card_neighborFinset_eq_degree, Finset.card_pair hbu.symm]; exact hdeg_le v)).symm
  have hv_only : ∀ z : Fin 4, T.Adj v z ↔ z = u ∨ z = b := fun z ↦ by
    rw [← mem_neighborFinset, hv_eq, Finset.mem_insert, Finset.mem_singleton]
  let f : Fin 4 → Fin 4 := pathFourMap a u v b
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp [f, pathFourMap] at hij <;>
      first | rfl | exact (hanu hij).elim | exact (hanu.symm hij).elim |
        exact (hva.symm hij).elim | exact (hva hij).elim |
        exact (hba.symm hij).elim | exact (hba hij).elim |
        exact (huv_ne hij).elim | exact (huv_ne.symm hij).elim |
        exact (hbu.symm hij).elim | exact (hbu hij).elim |
        exact (hbv.symm hij).elim | exact (hbv hij).elim
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  change T.Adj (f i) (f j) ↔ pathFinFour.Adj i j
  fin_cases i <;> fin_cases j <;> dsimp [f, pathFourMap]
  · simp [pathFinFour]
  · simp [pathFinFour, hau]
  · simp [pathFinFour, ha_only, huv_ne.symm]
  · simp [pathFinFour, ha_only, hbu]
  · simp [pathFinFour, hau.symm]
  · simp [pathFinFour]
  · simp [pathFinFour, huv]
  · simp [pathFinFour, hu_only, hba, hbv]
  · simp [pathFinFour, hv_only, hanu, hba.symm]
  · simp [pathFinFour, huv.symm]
  · simp [pathFinFour]
  · simp [pathFinFour, hvb]
  · simp [pathFinFour, hb_only, hva.symm]
  · simp [pathFinFour, hb_only, huv_ne]
  · simp [pathFinFour, hvb.symm]
  · simp [pathFinFour]

/-- The complete graph `K₄` on `Fin 4` has `2` isomorphism classes of spanning trees (the star
`K_{1,3}` and the `4`-vertex path `P₄`). -/
theorem natCard_spanningTreeIsoClass_top_fin_four :
    Nat.card (SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 4))) = 2 := by
  classical
  let Tstar : (⊤ : SimpleGraph (Fin 4)).SpanningTree :=
    ⟨starGraphAt 0, le_top, isTree_starGraphAt 0⟩
  let Tpath : (⊤ : SimpleGraph (Fin 4)).SpanningTree :=
    ⟨pathFinFour, le_top, isTree_pathFinFour⟩
  have hne : SpanningTree.toIsoClass Tstar ≠ SpanningTree.toIsoClass Tpath := by
    rw [ne_eq, SpanningTree.toIsoClass_eq_iff]
    rintro ⟨e⟩
    have hdeg : ((starGraphAt (0 : Fin 4)).neighborSet 0).ncard =
        (pathFinFour.neighborSet (e 0)).ncard := Iso.ncard_neighborSet_eq e 0
    have hstar0 : ((starGraphAt (0 : Fin 4)).neighborSet 0).ncard = 3 := by
      have hset : (starGraphAt (0 : Fin 4)).neighborSet 0 = {1, 2, 3} := by
        ext x; fin_cases x <;> simp [starGraphAt]
      rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton]
    have hpath_le : ∀ w : Fin 4, (pathFinFour.neighborSet w).ncard ≤ 2 := fun w ↦ by
      fin_cases w
      · change (pathFinFour.neighborSet 0).ncard ≤ 2
        have hset : pathFinFour.neighborSet 0 = {1} := by
          ext x; fin_cases x <;> simp [pathFinFour]
        rw [hset, Set.ncard_singleton]; omega
      · change (pathFinFour.neighborSet 1).ncard ≤ 2
        have hset : pathFinFour.neighborSet 1 = {0, 2} := by
          ext x; fin_cases x <;> simp [pathFinFour]
        rw [hset, Set.ncard_pair (by decide)]
      · change (pathFinFour.neighborSet 2).ncard ≤ 2
        have hset : pathFinFour.neighborSet 2 = {1, 3} := by
          ext x; fin_cases x <;> simp [pathFinFour]
        rw [hset, Set.ncard_pair (by decide)]
      · change (pathFinFour.neighborSet 3).ncard ≤ 2
        have hset : pathFinFour.neighborSet 3 = {2} := by
          ext x; fin_cases x <;> simp [pathFinFour]
        rw [hset, Set.ncard_singleton]; omega
    have := hpath_le (e 0)
    omega
  have hcover : ∀ c : SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 4)),
      c = SpanningTree.toIsoClass Tstar ∨ c = SpanningTree.toIsoClass Tpath := by
    intro q
    refine Quotient.inductionOn q fun U ↦ ?_
    change SpanningTree.toIsoClass U = SpanningTree.toIsoClass Tstar ∨
      SpanningTree.toIsoClass U = SpanningTree.toIsoClass Tpath
    have hle3 : ∀ v : Fin 4, U.toSimpleGraph.degree v ≤ 3 := fun v ↦ by
      have hlt := U.toSimpleGraph.degree_lt_card_verts v
      simp only [Fintype.card_fin] at hlt
      omega
    by_cases h3 : ∃ c : Fin 4, U.toSimpleGraph.degree c = 3
    · obtain ⟨c, hc⟩ := h3
      left
      rw [SpanningTree.toIsoClass_eq_iff]
      have hEq := eq_starGraphAt_of_isTree_of_degree_eq U.isTree (c := c) (by simpa using hc)
      exact ⟨hEq ▸ starGraphAtIso c 0⟩
    · push Not at h3
      right
      rw [SpanningTree.toIsoClass_eq_iff]
      have hle2 : ∀ v : Fin 4, U.toSimpleGraph.degree v ≤ 2 := fun v ↦ by
        have := hle3 v; have := h3 v; omega
      obtain ⟨e⟩ := iso_pathFinFour_of_isTree_deg_le_two U.isTree hle2
      exact ⟨e.symm⟩
  let equivBool : Bool ≃ SpanningTree.IsoClass (⊤ : SimpleGraph (Fin 4)) :=
    Equiv.ofBijective
      (fun b ↦ cond b (SpanningTree.toIsoClass Tstar) (SpanningTree.toIsoClass Tpath))
      ⟨fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact (hne h.symm).elim
        · exact (hne h).elim
        · rfl,
        fun c ↦ by
          rcases hcover c with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩⟩
  simpa using (Nat.card_congr equivBool.symm)

end Benchmarks

/-! ### 4. Uniform Anticoncentration-to-Isomorphism-Count Bridge -/

section AnticoncentrationBridge

/-- If every isomorphism class of spanning trees of a finite connected graph `G` has uniform
probability at most `p`, then `0 < p`. -/
theorem SpanningTree.pos_of_uniformOn_iso_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {p : ℝ}
    (hanti : ∀ T : G.SpanningTree,
      (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
        {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)}).toReal ≤ p) :
    0 < p := by
  have : Finite G.SpanningTree := SpanningTree.finite G
  obtain ⟨T₀⟩ := hG.nonempty_spanningTree
  let E : Set G.SpanningTree :=
    {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T₀.toSimpleGraph)}
  have hpos :
      0 < (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree) E).toReal := by
    rw [TauCeti.Probability.uniformOn_toReal]
    have hnum_ne : Nonempty {S : G.SpanningTree // S ∈ (Set.univ : Set G.SpanningTree) ∩ E} :=
      ⟨⟨T₀, trivial, ⟨Iso.refl⟩⟩⟩
    have hden_ne : Nonempty {S : G.SpanningTree // S ∈ (Set.univ : Set G.SpanningTree)} :=
      ⟨⟨T₀, trivial⟩⟩
    have hnum_pos : 0 < (Nat.card {S : G.SpanningTree // S ∈ Set.univ ∩ E} : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hden_pos :
        0 < (Nat.card {S : G.SpanningTree // S ∈ (Set.univ : Set G.SpanningTree)} : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    exact div_pos hnum_pos hden_pos
  exact hpos.trans_le (hanti T₀)

/-- **Uniform anticoncentration-to-count bridge**: if a uniformly random spanning tree of a finite
connected graph `G` lands in each isomorphism class with probability at most `p`, then `G` has at
least `p⁻¹` non-isomorphic spanning trees. -/
theorem SpanningTree.inv_le_natCard_isoClass_of_uniformOn_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {p : ℝ}
    (hanti : ∀ T : G.SpanningTree,
      (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
        {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)}).toReal ≤ p) :
    p⁻¹ ≤ (Nat.card (SpanningTree.IsoClass G) : ℝ) := by
  classical
  cases nonempty_fintype V
  have hp : 0 < p := SpanningTree.pos_of_uniformOn_iso_le hG hanti
  have : Nonempty G.SpanningTree := hG.nonempty_spanningTree
  let μ : MeasureTheory.Measure G.SpanningTree :=
    ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
  let F : SpanningTree.IsoClass G → Set G.SpanningTree :=
    fun c ↦ SpanningTree.toIsoClass ⁻¹' {c}
  have hF_le : ∀ c : SpanningTree.IsoClass G, (μ (F c)).toReal ≤ p := fun c ↦ by
    obtain ⟨T, rfl⟩ := SpanningTree.surjective_toIsoClass c
    have hEq : F (SpanningTree.toIsoClass T) =
        {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)} := by
      ext S
      simp [F]
    rw [hEq]
    exact hanti T
  have hunion : (⋃ c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), F c) = Set.univ := by
    ext S
    simp [F]
  have hμ_le : μ Set.univ ≤
      ∑ c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), μ (F c) := by
    rw [← hunion]
    exact MeasureTheory.measure_biUnion_finset_le Finset.univ F
  have hsum_ne_top :
      (∑ c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), μ (F c)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun c _ ↦ MeasureTheory.measure_lt_top μ (F c)).ne
  have h1_le : (1 : ℝ) ≤ (Nat.card (SpanningTree.IsoClass G) : ℝ) * p := by
    have hprob : (μ Set.univ).toReal = 1 := by simp [μ]
    calc (1 : ℝ)
      _ = (μ Set.univ).toReal := hprob.symm
      _ ≤ (∑ c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), μ (F c)).toReal :=
        ENNReal.toReal_mono hsum_ne_top hμ_le
      _ = ∑ c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), (μ (F c)).toReal :=
        ENNReal.toReal_sum fun c _ ↦ (MeasureTheory.measure_lt_top μ (F c)).ne
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (SpanningTree.IsoClass G)), p :=
        Finset.sum_le_sum fun c _ ↦ hF_le c
      _ = (Nat.card (SpanningTree.IsoClass G) : ℝ) * p := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact (inv_le_iff_one_le_mul₀' hp).mpr (by rwa [mul_comm])

end AnticoncentrationBridge

/-! ### 5. Canonical Open Conjectures of Bitonti, Michel, and Scott -/

section OpenConjectures

private lemma uniformOn_spanningTree_iso_toReal_eq {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eT : T₁ ≃g T₂) :
    (ProbabilityTheory.uniformOn (Set.univ : Set G₁.SpanningTree)
      {S : G₁.SpanningTree | Nonempty (S.toSimpleGraph ≃g T₁)}).toReal =
    (ProbabilityTheory.uniformOn (Set.univ : Set G₂.SpanningTree)
      {S : G₂.SpanningTree | Nonempty (S.toSimpleGraph ≃g T₂)}).toReal := by
  rw [TauCeti.Probability.uniformOn_toReal, TauCeti.Probability.uniformOn_toReal]
  let E₁ : Set G₁.SpanningTree := {S | Nonempty (S.toSimpleGraph ≃g T₁)}
  let E₂ : Set G₂.SpanningTree := {S | Nonempty (S.toSimpleGraph ≃g T₂)}
  have hmem : ∀ S : G₁.SpanningTree, S ∈ E₁ ↔ eG.spanningTreeEquiv S ∈ E₂ := fun S ↦
    ⟨fun ⟨φ⟩ ↦ ⟨((spanningTreeEquivIso eG S).symm.trans φ).trans eT⟩,
      fun ⟨φ⟩ ↦ ⟨((spanningTreeEquivIso eG S).trans φ).trans eT.symm⟩⟩
  let eqvNum :
      {S : G₁.SpanningTree // S ∈ Set.univ ∩ E₁} ≃
        {S : G₂.SpanningTree // S ∈ Set.univ ∩ E₂} :=
    { toFun := fun S ↦ ⟨eG.spanningTreeEquiv S.1, trivial, (hmem S.1).mp S.2.2⟩
      invFun := fun S ↦
        ⟨eG.spanningTreeEquiv.symm S.1, trivial, by
          have hS : eG.spanningTreeEquiv (eG.spanningTreeEquiv.symm S.1) ∈ E₂ := by
            rw [eG.spanningTreeEquiv.apply_symm_apply]
            exact S.2.2
          exact (hmem (eG.spanningTreeEquiv.symm S.1)).mpr hS⟩
      left_inv := fun S ↦ Subtype.ext (eG.spanningTreeEquiv.left_inv S.1)
      right_inv := fun S ↦ Subtype.ext (eG.spanningTreeEquiv.right_inv S.1) }
  let eqvDen :
      {S : G₁.SpanningTree // S ∈ (Set.univ : Set G₁.SpanningTree)} ≃
        {S : G₂.SpanningTree // S ∈ (Set.univ : Set G₂.SpanningTree)} :=
    (Equiv.Set.univ G₁.SpanningTree).trans
      (eG.spanningTreeEquiv.trans (Equiv.Set.univ G₂.SpanningTree).symm)
  rw [Nat.card_congr eqvNum, Nat.card_congr eqvDen]

/-- **Sharp Anticoncentration Conjecture for Random Spanning Trees** (Bitonti, Michel, and Scott,
2026): for all sufficiently large minimum degrees `d`, every `ε > 0`, and all sufficiently large
`n` relative to `d` and `ε`, if `G` is a connected simple graph on `n` vertices with minimum degree
at least `d` and `T` is any tree on `n` vertices, then a uniformly random spanning tree of `G` is
isomorphic to `T` with probability at most `n ^ (-(1 / 2 - ε) * (d - 1))`. -/
@[expose] def SpanningTreeSharpAnticoncentrationConjecture : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      G.Connected → (∀ v : Fin n, d ≤ (G.neighborSet v).ncard) →
      ∀ (T : SimpleGraph (Fin n)), T.IsTree →
        (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
          {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T)}).toReal ≤
          (n : ℝ) ^ (-(1 / 2 - ε) * ((d : ℝ) - 1))

/-- Definitional expansion of
`PaperLib.SimpleGraph.SpanningTreeSharpAnticoncentrationConjecture`. -/
theorem spanningTreeSharpAnticoncentrationConjecture_def :
    SpanningTreeSharpAnticoncentrationConjecture =
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
        ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
          G.Connected → (∀ v : Fin n, d ≤ (G.neighborSet v).ncard) →
          ∀ (T : SimpleGraph (Fin n)), T.IsTree →
            (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
              {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T)}).toReal ≤
              (n : ℝ) ^ (-(1 / 2 - ε) * ((d : ℝ) - 1))) :=
  rfl

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.SpanningTreeSharpAnticoncentrationConjecture` over arbitrary finite
vertex types `V : Type u` and `W : Type v`. -/
theorem spanningTreeSharpAnticoncentrationConjecture_iff_forall_fintype.{u, v} :
    SpanningTreeSharpAnticoncentrationConjecture ↔
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
          n₀ ≤ Fintype.card V → G.Connected → (∀ v : V, d ≤ (G.neighborSet v).ncard) →
          ∀ {W : Type v} [Fintype W] (T : SimpleGraph W), T.IsTree →
            (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
              {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T)}).toReal ≤
              (Fintype.card V : ℝ) ^ (-(1 / 2 - ε) * ((d : ℝ) - 1)) := by
  refine ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun d hd ε hε ↦ ?_⟩,
    fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun d hd ε hε ↦ ?_⟩⟩
  · obtain ⟨n₀, hn₀⟩ := hd₀ d hd ε hε
    refine ⟨n₀, fun {V} _ G hn hG hdeg {W} _ T hT ↦ ?_⟩
    by_cases hcard : Fintype.card W = Fintype.card V
    · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let eW : W ≃ Fin (Fintype.card V) := Fintype.equivFinOfCardEq hcard
      let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
      let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap eW.symm
      let isoG : G ≃g G' := (Iso.comap eV.symm G).symm
      let isoT : T ≃g T' := (Iso.comap eW.symm T).symm
      have hG' : G'.Connected := isoG.connected_iff.mp hG
      have hT' : T'.IsTree := isoT.isTree_iff.mp hT
      have hdeg' : ∀ u : Fin (Fintype.card V), d ≤ (G'.neighborSet u).ncard := fun u ↦ by
        simpa [Iso.ncard_neighborSet_eq isoG.symm u] using hdeg (isoG.symm u)
      rw [uniformOn_spanningTree_iso_toReal_eq isoG isoT]
      exact hn₀ (Fintype.card V) hn G' hG' hdeg' T' hT'
    · have hempty : {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T)} = ∅ := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨φ⟩
        exact hcard φ.card_eq.symm
      rw [hempty, ProbabilityTheory.uniformOn_empty, ENNReal.toReal_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · obtain ⟨n₀, hn₀⟩ := hd₀ d hd ε hε
    refine ⟨n₀, fun n hn G hG hdeg T hT ↦ ?_⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let T' : SimpleGraph (ULift.{v} (Fin n)) := T.comap Equiv.ulift.{v}
    let isoG : G ≃g G' := (Iso.comap Equiv.ulift.{u} G).symm
    let isoT : T ≃g T' := (Iso.comap Equiv.ulift.{v} T).symm
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hG' : G'.Connected := isoG.connected_iff.mp hG
    have hT' : T'.IsTree := isoT.isTree_iff.mp hT
    have hdeg' : ∀ u : ULift.{u} (Fin n), d ≤ (G'.neighborSet u).ncard := fun u ↦ by
      simpa [Iso.ncard_neighborSet_eq isoG.symm u] using hdeg (isoG.symm u)
    rw [uniformOn_spanningTree_iso_toReal_eq isoG isoT]
    simpa [hcard] using hn₀ G' (hcard.symm ▸ hn) hG' hdeg' T' hT'

/-- Conditional lower bound on non-isomorphic spanning trees from
`PaperLib.SimpleGraph.SpanningTreeSharpAnticoncentrationConjecture`: assuming the sharp
anticoncentration conjecture, every finite connected graph `G` on `n` vertices (`n ≥ n₀`) with
minimum degree at least `d` (`d ≥ d₀`) has at least `n ^ ((1 / 2 - ε) * (d - 1))`
non-isomorphic spanning trees. -/
theorem SpanningTreeSharpAnticoncentrationConjecture.exists_nonIso_lower_bound.{u}
    (h : SpanningTreeSharpAnticoncentrationConjecture) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V → G.Connected → (∀ v : V, d ≤ (G.neighborSet v).ncard) →
        (Fintype.card V : ℝ) ^ ((1 / 2 - ε) * ((d : ℝ) - 1)) ≤
          (Nat.card (SpanningTree.IsoClass G) : ℝ) := by
  obtain ⟨d₀, hd₀⟩ := spanningTreeSharpAnticoncentrationConjecture_iff_forall_fintype.{u, u}.mp h
  refine ⟨d₀, fun d hd ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hd₀ d hd ε hε
  refine ⟨n₀, fun {V} _ G hn hG hdeg ↦ ?_⟩
  have hanti : ∀ T : G.SpanningTree,
      (ProbabilityTheory.uniformOn (Set.univ : Set G.SpanningTree)
        {S : G.SpanningTree | Nonempty (S.toSimpleGraph ≃g T.toSimpleGraph)}).toReal ≤
        (Fintype.card V : ℝ) ^ (-(1 / 2 - ε) * ((d : ℝ) - 1)) :=
    fun T ↦ hn₀ G hn hG hdeg T.toSimpleGraph T.isTree
  have hinv := SpanningTree.inv_le_natCard_isoClass_of_uniformOn_le hG hanti
  have hrpow_inv :
      ((Fintype.card V : ℝ) ^ (-(1 / 2 - ε) * ((d : ℝ) - 1)))⁻¹ =
        (Fintype.card V : ℝ) ^ ((1 / 2 - ε) * ((d : ℝ) - 1)) := by
    rw [neg_mul, Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
  rwa [hrpow_inv] at hinv

/-- **Sharp Non-Isomorphic Spanning-Tree Count Conjecture** (Bitonti, Michel, and Scott, 2026):
for all sufficiently large minimum degrees `d`, there exists `c > 0` such that for all sufficiently
large `n` relative to `d`, every connected simple graph `G` on `n` vertices with minimum degree at
least `d` has at least `c * n ^ (d - 1)` non-isomorphic spanning trees. -/
@[expose] def NonIsoSpanningTreeSharpCountConjecture : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      G.Connected → (∀ v : Fin n, d ≤ (G.neighborSet v).ncard) →
      c * (n : ℝ) ^ (d - 1) ≤ (Nat.card (SpanningTree.IsoClass G) : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.NonIsoSpanningTreeSharpCountConjecture`. -/
theorem nonIsoSpanningTreeSharpCountConjecture_def :
    NonIsoSpanningTreeSharpCountConjecture =
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
        ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
          G.Connected → (∀ v : Fin n, d ≤ (G.neighborSet v).ncard) →
          c * (n : ℝ) ^ (d - 1) ≤ (Nat.card (SpanningTree.IsoClass G) : ℝ)) :=
  rfl

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.NonIsoSpanningTreeSharpCountConjecture` over arbitrary finite vertex types
`V : Type u`. -/
theorem nonIsoSpanningTreeSharpCountConjecture_iff_forall_fintype.{u} :
    NonIsoSpanningTreeSharpCountConjecture ↔
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
          n₀ ≤ Fintype.card V → G.Connected → (∀ v : V, d ≤ (G.neighborSet v).ncard) →
          c * (Fintype.card V : ℝ) ^ (d - 1) ≤ (Nat.card (SpanningTree.IsoClass G) : ℝ) := by
  refine ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun d hd ↦ ?_⟩,
    fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun d hd ↦ ?_⟩⟩
  · obtain ⟨c, hc, n₀, hn₀⟩ := hd₀ d hd
    refine ⟨c, hc, n₀, fun {V} _ G hn hG hdeg ↦ ?_⟩
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
    let isoG : G ≃g G' := (Iso.comap eV.symm G).symm
    have hG' : G'.Connected := isoG.connected_iff.mp hG
    have hdeg' : ∀ u : Fin (Fintype.card V), d ≤ (G'.neighborSet u).ncard := fun u ↦ by
      simpa [Iso.ncard_neighborSet_eq isoG.symm u] using hdeg (isoG.symm u)
    rw [Iso.natCard_spanningTreeIsoClass_eq isoG]
    exact hn₀ (Fintype.card V) hn G' hG' hdeg'
  · obtain ⟨c, hc, n₀, hn₀⟩ := hd₀ d hd
    refine ⟨c, hc, n₀, fun n hn G hG hdeg ↦ ?_⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let isoG : G ≃g G' := (Iso.comap Equiv.ulift.{u} G).symm
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hG' : G'.Connected := isoG.connected_iff.mp hG
    have hdeg' : ∀ u : ULift.{u} (Fin n), d ≤ (G'.neighborSet u).ncard := fun u ↦ by
      simpa [Iso.ncard_neighborSet_eq isoG.symm u] using hdeg (isoG.symm u)
    rw [Iso.natCard_spanningTreeIsoClass_eq isoG]
    simpa [hcard] using hn₀ G' (hcard.symm ▸ hn) hG' hdeg'

end OpenConjectures

end PaperLib.SimpleGraph
