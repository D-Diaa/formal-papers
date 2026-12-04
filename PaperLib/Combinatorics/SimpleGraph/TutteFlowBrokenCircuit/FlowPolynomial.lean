module

public import PaperLib.Combinatorics.SimpleGraph.TutteFlowBrokenCircuit.WhitneyBrokenCircuit
public import PaperLib.Combinatorics.NowhereZeroFlow.GroupFlow
public import PaperLib.Combinatorics.NowhereZeroFlow.EightFlow
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Matroid.GraphicTutte
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
# Tutte Nowhere-Zero Flow Polynomials for Multigraphs and Simple Graphs

This module develops Tutte's nowhere-zero flow polynomial for finite multigraphs (`Graph α β`) and
finite simple graphs (`SimpleGraph V`), establishing deletion–contraction, group-structure
invariance, the bond-matroid / Tutte specialization `T_{M(G)}(0, y)`, the bridge-vanishing
characterization, monicity and degree `|E| - |V| + c(G)` on bridgeless graphs, Tutte's equivalence
between nowhere-zero `A`-flows (`|A| = k`) and nowhere-zero integer `k`-flows, the `2`-flow ↔
all-even-degree characterization, and concrete witnesses (`C_n`, `K_4`, and the Petersen graph).

All declarations are proved completely under standard Lean axioms without new axioms or
megatheorems.

## Main declarations

### Multigraph flow polynomial (`Graph α β`)
* `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial` and
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_def`: the flow polynomial `F_G(X) ∈ ℤ[X]`
  defined via the bond matroid `(G.bondMatroid).charPoly` (equivalently
  `(-1)^{|E| - |V| + c(G)} T_{M(G)}(0, 1 - X)`).
* `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_eq_one_of_edgeSet_empty`,
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_eq_zero_of_isBridge`,
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_deleteEdges_isLoopAt`, and
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_eq_contractEdges_sub_deleteEdges`:
  base value on edgeless multigraphs, vanishing on bridges, loop factor `(X - 1)`, and
  deletion–contraction `F_G(X) = F_{G / e}(X) - F_{G \ e}(X)` on non-bridge, non-loop edges.
* `SimpleGraph.TutteFlowToolkit.graphFlowCount_eq_eval_graphFlowPolynomial`,
  `SimpleGraph.TutteFlowToolkit.eq_graphFlowPolynomial_of_eval_card`, and
  `SimpleGraph.TutteFlowToolkit.graphFlowCount_depends_only_on_group_card`: Tutte's polynomial
  evaluation, uniqueness, and group-structure invariance theorems for multigraphs.
* `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_eq_tutte_eval_zero`,
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_monic_of_bridgeless`,
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_natDegree_of_bridgeless`, and
  `SimpleGraph.TutteFlowToolkit.graphFlowPolynomial_zero_iff_hasBridge`: Tutte specialization,
  monicity, degree `|E| - |V| + c(G)` on bridgeless multigraphs, and bridge-vanishing equivalence.

### Simple graph flow API & Tutte flow theorems (`SimpleGraph V`)
* `SimpleGraph.TutteFlowToolkit.IsGroupFlow`,
  `SimpleGraph.TutteFlowToolkit.IsNowhereZeroGroupFlow`, and
  `SimpleGraph.TutteFlowToolkit.IsNowhereZeroIntFlow`: Kirchhoff-conserving `A`-flows, nowhere-zero
  `A`-flows, and nowhere-zero integer `k`-flows (`0 < |F(e)| < k`) on `Graph.ofSimpleGraph G`.
* `SimpleGraph.TutteFlowToolkit.flowCountOfOrientation`,
  `SimpleGraph.TutteFlowToolkit.flowCountOfOrientation_eq`,
  `SimpleGraph.TutteFlowToolkit.flowCount`, and `SimpleGraph.TutteFlowToolkit.flowPolynomial`:
  orientation-independent nowhere-zero flow count and simple-graph flow polynomial `F_G(X) ∈ ℤ[X]`.
* `SimpleGraph.TutteFlowToolkit.flowCount_eq_eval_flowPolynomial`,
  `SimpleGraph.TutteFlowToolkit.eq_flowPolynomial_of_eval_card`, and
  `SimpleGraph.TutteFlowToolkit.flowCount_depends_only_on_group_card`: Tutte's polynomial
  evaluation, uniqueness, and group-structure independence theorems.
* `SimpleGraph.TutteFlowToolkit.flowPolynomial_eq_tutte_eval_zero`,
  `SimpleGraph.TutteFlowToolkit.flowPolynomial_monic_of_bridgeless`,
  `SimpleGraph.TutteFlowToolkit.flowPolynomial_natDegree_of_bridgeless`, and
  `SimpleGraph.TutteFlowToolkit.flowPolynomial_zero_iff_hasBridge`: Tutte specialization, monicity,
  degree `|E| - |V| + c(G)`, and bridge-vanishing equivalence for simple graphs.
* `SimpleGraph.TutteFlowToolkit.exists_groupFlow_iff_exists_integerKFlow`: Tutte's equivalence
  between nowhere-zero `A`-flows (`|A| = k`, `2 ≤ k`) and nowhere-zero integer `k`-flows.
* `SimpleGraph.TutteFlowToolkit.exists_twoFlow_iff_forall_even_degree`: characterization of
  nowhere-zero `2`-flows (`ZMod 2`-flows or integer `2`-flows) via all-even vertex degrees.

### Concrete witnesses
* `SimpleGraph.TutteFlowToolkit.flowPolynomial_cycleGraph`: `F_{C_n}(X) = X - 1` (`n ≥ 3`).
* `SimpleGraph.TutteFlowToolkit.flowPolynomial_k4`: `F_{K_4}(X) = (X - 1)(X - 2)(X - 3)`.
* `SimpleGraph.TutteFlowToolkit.petersenGraph_fiveFlow_and_no_fourFlow`: explicit nowhere-zero
  integer `5`-flow and nonexistence of a nowhere-zero `4`-flow on the Petersen graph.
-/

public section

namespace SimpleGraph.TutteFlowToolkit

open scoped Polynomial Matroid Graph
open Finset Set

universe u v w w'

/-! ### Section 1: Multigraph Flow Polynomial & Deletion–Contraction Universality -/

section MultigraphFlowPolynomial

variable {α : Type u} {β : Type v}

private lemma graph_bondMatroid_rank_eq (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.bondMatroid.rank = G.cyclomaticNumber :=
  G.bondMatroid_rank_eq

private lemma graph_bondMatroid_isLoop_iff (G : Graph α β) (e : β) :
    G.bondMatroid.IsLoop e ↔ G.IsBridge e := by
  rw [Graph.bondMatroid_def, Matroid.dual_isLoop_iff_isColoop, G.cycleMatroid_isColoop_iff]

private lemma graph_bondMatroid_isColoop_iff_exists_isLoopAt (G : Graph α β) (e : β) :
    G.bondMatroid.IsColoop e ↔ ∃ x, G.IsLoopAt e x := by
  rw [Graph.bondMatroid_def, Matroid.dual_isColoop_iff_isLoop,
    G.cycleMatroid_isLoop_iff_exists_isLoopAt]

private lemma graph_bondMatroid_charPoly_eq_tutte (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.bondMatroid.charPoly =
      (-1 : Polynomial ℤ) ^ G.cyclomaticNumber *
        MvPolynomial.aeval ![0, 1 - Polynomial.X] G.cycleMatroid.tuttePoly := by
  rw [Matroid.charPoly_eq_aeval_tuttePoly, graph_bondMatroid_rank_eq, Graph.bondMatroid_def,
    Matroid.dual_tuttePoly, MvPolynomial.aeval_rename]
  congr 1
  congr 1
  ext i
  fin_cases i <;> simp

/-- The Tutte flow polynomial `F_G(X) ∈ ℤ[X]` of a finite multigraph `G`, defined as the
characteristic polynomial of the bond matroid `G.bondMatroid = G.cycleMatroid✶` (equivalently
`(-1)^{|E| - |V| + c(G)} T_{M(G)}(0, 1 - X)`). -/
noncomputable def graphFlowPolynomial (G : Graph α β) : Polynomial ℤ :=
  G.bondMatroid.charPoly

/-- Definitional equation for `graphFlowPolynomial`. -/
theorem graphFlowPolynomial_def (G : Graph α β) :
    graphFlowPolynomial G = G.bondMatroid.charPoly := by rfl

/-- Exact Tutte specialization for `graphFlowPolynomial`:
`F_G(X) = (-1)^{|E| - |V| + c(G)} T_{M(G)}(0, 1 - X)`. -/
theorem graphFlowPolynomial_eq_tutte_one_sub (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    graphFlowPolynomial G =
      (-1 : Polynomial ℤ) ^ (E(G).ncard + G.componentCount - V(G).ncard) *
        MvPolynomial.aeval ![0, 1 - Polynomial.X] G.cycleMatroid.tuttePoly := by
  rw [graphFlowPolynomial_def, graph_bondMatroid_charPoly_eq_tutte, G.cyclomaticNumber_def]

/-- Evaluated Tutte specialization `F_G(1 - y) = (-1)^{|E| - |V| + c(G)} T_{M(G)}(0, y)` in
`Polynomial ℤ`. -/
theorem graphFlowPolynomial_eq_tutte_eval_zero (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    (graphFlowPolynomial G).comp (1 - Polynomial.X) =
      (-1 : Polynomial ℤ) ^ (E(G).ncard + G.componentCount - V(G).ncard) *
        MvPolynomial.aeval ![0, Polynomial.X] G.cycleMatroid.tuttePoly := by
  rw [graphFlowPolynomial_eq_tutte_one_sub]
  let φ : Polynomial ℤ →+* Polynomial ℤ :=
    { toFun := fun p ↦ p.comp (1 - Polynomial.X)
      map_one' := Polynomial.one_comp
      map_mul' := fun p q ↦ Polynomial.mul_comp p q (1 - Polynomial.X)
      map_zero' := Polynomial.zero_comp
      map_add' := fun p q ↦ Polynomial.add_comp }
  change φ _ = _
  rw [map_mul, map_pow, map_neg, map_one]
  congr 1
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom, ← RingHom.comp_apply]
  congr 1
  ext i
  · simp [φ]
  · fin_cases i
    · simp [φ]
    · simp [φ, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]

/-- Isomorphism invariance of `graphFlowPolynomial`. -/
theorem graphFlowPolynomial_eq_of_iso {α' : Type*} {β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (Φ : G.Iso H) :
    graphFlowPolynomial G = graphFlowPolynomial H := by
  rw [graphFlowPolynomial_def, graphFlowPolynomial_def]
  exact Φ.bondMatroidIso.charPoly_eq

/-- A multigraph with empty edge set has flow polynomial `1`. -/
theorem graphFlowPolynomial_eq_one_of_edgeSet_empty (G : Graph α β) (hE : E(G) = ∅) :
    graphFlowPolynomial G = 1 := by
  rw [graphFlowPolynomial_def]
  have hground : G.bondMatroid.E = ∅ := by rw [G.bondMatroid_ground, hE]
  have hempty : ∀ x, x ∉ G.bondMatroid.E := Set.eq_empty_iff_forall_notMem.mp hground
  have hiso : G.bondMatroid.Iso (Matroid.emptyOn β) :=
    Matroid.Iso.ofForallIndep
      { toFun := fun e ↦ absurd e.2 (hempty e.1)
        invFun := fun e ↦ e.2.elim
        left_inv := fun e ↦ absurd e.2 (hempty e.1)
        right_inv := fun e ↦ e.2.elim }
      (fun I ↦ by
        have hI : I = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦
          absurd x.2 (hempty x.1)
        subst hI
        simp)
  rw [hiso.charPoly_eq, Matroid.emptyOn_charPoly]

/-- A multigraph containing a bridge has flow polynomial `0`. -/
theorem graphFlowPolynomial_eq_zero_of_isBridge (G : Graph α β) [Finite E(G)]
    {e : β} (hb : G.IsBridge e) : graphFlowPolynomial G = 0 := by
  rw [graphFlowPolynomial_def]
  exact ((graph_bondMatroid_isLoop_iff G e).mpr hb).charPoly_eq_zero

/-- Loop deletion factor for `graphFlowPolynomial`: deleting a loop multiplies by `(X - 1)`. -/
theorem graphFlowPolynomial_deleteEdges_isLoopAt (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {e : β} {v : α} (hl : G.IsLoopAt e v) :
    graphFlowPolynomial G = (Polynomial.X - 1) * graphFlowPolynomial (G.deleteEdges {e}) := by
  have : Finite V(G.deleteEdges {e}) :=
    (G.vertexSet_deleteEdges {e} ▸ Set.toFinite V(G)).to_subtype
  rw [graphFlowPolynomial_def, graphFlowPolynomial_def, G.bondMatroid_deleteEdges]
  exact ((graph_bondMatroid_isColoop_iff_exists_isLoopAt G e).mpr ⟨v, hl⟩).charPoly_eq

/-- Deletion–contraction recurrence for `graphFlowPolynomial` along any non-bridge, non-loop
edge `e`: `F_G(X) = F_{G / e}(X) - F_{G \ e}(X)`. -/
theorem graphFlowPolynomial_eq_contractEdges_sub_deleteEdges (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hbr : ¬ G.IsBridge e) (hloop : ∀ x, ¬ G.IsLoopAt e x) :
    graphFlowPolynomial G =
      graphFlowPolynomial (G.contractEdges {e}) - graphFlowPolynomial (G.deleteEdges {e}) := by
  have : Finite V(G.deleteEdges {e}) :=
    (G.vertexSet_deleteEdges {e} ▸ Set.toFinite V(G)).to_subtype
  have : Finite V(G.contractEdges {e}) :=
    (G.vertexSet_contractEdges {e} ▸ (Set.toFinite V(G)).image _).to_subtype
  rw [graphFlowPolynomial_def, graphFlowPolynomial_def, graphFlowPolynomial_def,
    G.bondMatroid_contractEdges, G.bondMatroid_deleteEdges]
  have heB : e ∈ G.bondMatroid.E := by rwa [G.bondMatroid_ground]
  have hlB : ¬ G.bondMatroid.IsLoop e := by rwa [graph_bondMatroid_isLoop_iff]
  have hcB : ¬ G.bondMatroid.IsColoop e := by
    rw [graph_bondMatroid_isColoop_iff_exists_isLoopAt]
    push Not
    exact hloop
  exact G.bondMatroid.charPoly_eq_sub_of_not_isLoop_of_not_isColoop heB hlB hcB

/-- **Tutte's Flow Polynomial Theorem (multigraph form)**: for every finite multigraph `G` and
every finite additive abelian group `A`, the number of nowhere-zero `A`-flows of `G` equals
`F_G(|A|)` (depending only on `|A|`, not on the group structure of `A`). -/
theorem graphFlowCount_eq_eval_graphFlowPolynomial (G : Graph α β)
    [Finite E(G)] (A : Type w) [AddCommGroup A] [Fintype A] :
    (G.flowCount A : ℤ) = (graphFlowPolynomial G).eval (Fintype.card A : ℤ) := by
  rw [graphFlowPolynomial_def, G.flowCount_eq_bondMatroid_charPoly_eval A]

/-- Uniqueness of `graphFlowPolynomial`: any integer polynomial evaluating to `G.flowCount A` at
`Fintype.card A` for every finite additive abelian group `A` equals `graphFlowPolynomial G`. -/
theorem eq_graphFlowPolynomial_of_eval_card (G : Graph α β) [Finite E(G)]
    (P : Polynomial ℤ)
    (hP : ∀ (A : Type) [AddCommGroup A] [Fintype A],
      (G.flowCount A : ℤ) = P.eval (Fintype.card A : ℤ)) :
    P = graphFlowPolynomial G := by
  refine Polynomial.eq_of_infinite_eval_eq P (graphFlowPolynomial G) ?_
  refine Set.Infinite.mono
    (s := Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))) ?_
    (Set.infinite_range_of_injective fun a b hab ↦
      Nat.succ.inj (Int.ofNat.inj hab))
  rintro _ ⟨n, rfl⟩
  have h1 := hP (ZMod (n + 1))
  have h2 := graphFlowCount_eq_eval_graphFlowPolynomial G (ZMod (n + 1))
  rw [ZMod.card] at h1 h2
  exact h1.symm.trans h2

/-- Group-structure invariance of multigraph flow counts: if `|A| = |B|`, then
`G.flowCount A = G.flowCount B`. -/
theorem graphFlowCount_depends_only_on_group_card (G : Graph α β) [Finite E(G)]
    {A : Type w} [AddCommGroup A] [Fintype A]
    {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    G.flowCount A = G.flowCount B :=
  G.flowCount_eq_of_card_eq hcard

private lemma not_isBridge_deleteEdges_of_isLoopAt {G : Graph α β} {e f : β} {u : α}
    (hl : G.IsLoopAt e u) (hbr : ¬ G.IsBridge f) :
    ¬ (G.deleteEdges {e}).IsBridge f := by
  intro hf
  obtain ⟨x, y, hxy_del, hnot⟩ := Graph.isBridge_iff_exists_not_reachable_deleteEdges.mp hf
  rw [Graph.deleteEdges_isLink, Set.mem_singleton_iff] at hxy_del
  obtain ⟨hxy, hfe⟩ := hxy_del
  have hcomm : (G.deleteEdges {e}).deleteEdges {f} = (G.deleteEdges {f}).deleteEdges {e} := by
    refine Graph.ext rfl fun g v w ↦ ?_
    simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff]
    tauto
  have hloop_del : (G.deleteEdges {f}).IsLoopAt e u := by
    change (G.deleteEdges {f}).IsLink e u u
    rw [Graph.deleteEdges_isLink, Set.mem_singleton_iff]
    exact ⟨hl, Ne.symm hfe⟩
  have hreach_iff :
      ((G.deleteEdges {f}).deleteEdges {e}).Reachable x y ↔ (G.deleteEdges {f}).Reachable x y :=
    Graph.reachable_deleteEdges_iff_of_not_isBridge hloop_del.not_isBridge
  rw [hcomm, hreach_iff] at hnot
  exact hbr (hxy.isBridge_iff_not_reachable_deleteEdges.mpr hnot)

private lemma not_isBridge_contractEdges_singleton {G : Graph α β} {e f : β}
    (hbr : ∀ g, ¬ G.IsBridge g) :
    ¬ (G.contractEdges {e}).IsBridge f := by
  rw [← graph_bondMatroid_isLoop_iff, G.bondMatroid_contractEdges, Matroid.delete_isLoop_iff]
  rintro ⟨hloop, -⟩
  exact hbr f ((graph_bondMatroid_isLoop_iff G f).mp hloop)

private lemma graphFlowPolynomial_monic_and_natDegree_aux :
    ∀ (m : ℕ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard = m → (∀ e, ¬ G.IsBridge e) →
      (graphFlowPolynomial G).Monic ∧
        (graphFlowPolynomial G).natDegree = E(G).ncard + G.componentCount - V(G).ncard := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α β G _ _ hm hbr
    by_cases hE : E(G) = ∅
    · rw [graphFlowPolynomial_eq_one_of_edgeSet_empty G hE]
      have h0 : E(G).ncard = 0 := by rw [hE, Set.ncard_empty]
      have hrc := G.cycleMatroid_rank_add_componentCount
      refine ⟨Polynomial.monic_one, ?_⟩
      rw [Polynomial.natDegree_one, h0, zero_add]
      exact (Nat.sub_eq_zero_of_le (by omega)).symm
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      by_cases huv_eq : u = v
      · subst huv_eq
        have hl : G.IsLoopAt e u := huv
        have : Finite V(G.deleteEdges {e}) :=
          (G.vertexSet_deleteEdges {e} ▸ Set.toFinite V(G)).to_subtype
        have hlt : E(G.deleteEdges {e}).ncard < m := by
          rw [← hm, Graph.edgeSet_deleteEdges]
          exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he) (Set.toFinite E(G))
        have hih := ih _ hlt (G.deleteEdges {e}) rfl
          (fun f ↦ not_isBridge_deleteEdges_of_isLoopAt hl (hbr f))
        rw [graphFlowPolynomial_deleteEdges_isLoopAt G hl]
        have hmon_x1 : (Polynomial.X - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C 1
        refine ⟨hmon_x1.mul hih.1, ?_⟩
        have hdeg_x1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
          simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
        rw [Polynomial.natDegree_mul hmon_x1.ne_zero hih.1.ne_zero, hdeg_x1,
          hih.2, Graph.edgeSet_deleteEdges, Graph.vertexSet_deleteEdges,
          Graph.componentCount_deleteEdges_of_not_isBridge (hbr e),
          Set.ncard_sdiff_singleton_of_mem he]
        have hrank_le : G.cycleMatroid.rank ≤ (E(G) \ {e}).ncard := by
          have heC : e ∈ G.cycleMatroid.E := by rwa [G.cycleMatroid_ground]
          have hloopM : G.cycleMatroid.IsLoop e :=
            G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨u, hl⟩
          have hrk : G.cycleMatroid.rk (G.cycleMatroid.E \ {e}) = G.cycleMatroid.rank := by
            have hins : insert e (G.cycleMatroid.E \ {e}) = G.cycleMatroid.E := by
              ext x
              simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [heC, hx],
                fun hx ↦ by by_cases hxe : x = e <;> tauto⟩
            have hcl : G.cycleMatroid.closure (G.cycleMatroid.E \ {e}) = G.cycleMatroid.E := by
              have hcl_ins :=
                Matroid.closure_insert_eq_of_mem_closure
                  (hloopM.mem_closure (G.cycleMatroid.E \ {e}))
              rw [hins, G.cycleMatroid.closure_ground] at hcl_ins
              exact hcl_ins.symm
            rw [← G.cycleMatroid.rk_closure_eq, hcl, G.cycleMatroid.rk_ground]
          rw [← hrk, ← G.cycleMatroid_ground]
          exact G.cycleMatroid.rk_le_ncard
            (by rw [G.cycleMatroid_ground]; exact (Set.toFinite E(G)).sdiff)
        have hrc := G.cycleMatroid_rank_add_componentCount
        have hnc := Set.ncard_sdiff_singleton_of_mem he
        omega
      · have hloop : ∀ x, ¬ G.IsLoopAt e x := fun x hx ↦
          have hx' : G.IsLink e x x := hx
          huv_eq (((huv.left_eq_or_eq hx').elim id id).trans
            ((huv.right_eq_or_eq hx').elim id id).symm)
        have : Finite V(G.deleteEdges {e}) :=
          (G.vertexSet_deleteEdges {e} ▸ Set.toFinite V(G)).to_subtype
        have : Finite V(G.contractEdges {e}) :=
          (G.vertexSet_contractEdges {e} ▸ (Set.toFinite V(G)).image _).to_subtype
        have hlt_del : E(G.deleteEdges {e}).ncard < m := by
          rw [← hm, Graph.edgeSet_deleteEdges]
          exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he) (Set.toFinite E(G))
        have hlt_con : E(G.contractEdges {e}).ncard < m := by
          rw [← hm, Graph.edgeSet_contractEdges]
          exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he) (Set.toFinite E(G))
        have hih_con := ih _ hlt_con (G.contractEdges {e}) rfl
          (fun f ↦ not_isBridge_contractEdges_singleton hbr)
        have hdeg_con : (graphFlowPolynomial (G.contractEdges {e})).natDegree =
            E(G).ncard + G.componentCount - V(G).ncard := by
          rw [hih_con.2, ← Graph.cyclomaticNumber_def, ← graph_bondMatroid_rank_eq,
            G.bondMatroid_contractEdges]
          have hcB : ¬ G.bondMatroid.IsColoop e := by
            rw [graph_bondMatroid_isColoop_iff_exists_isLoopAt]
            push Not
            exact hloop
          rw [Matroid.deleteElem_rank_eq_of_not_isColoop hcB, graph_bondMatroid_rank_eq,
            G.cyclomaticNumber_def]
        rw [graphFlowPolynomial_eq_contractEdges_sub_deleteEdges G he (hbr e) hloop]
        by_cases hbr_del : ∀ f, ¬ (G.deleteEdges {e}).IsBridge f
        · have hih_del := ih _ hlt_del (G.deleteEdges {e}) rfl hbr_del
          have hpos_cyc : 1 ≤ E(G).ncard + G.componentCount - V(G).ncard := by
            rw [← G.cyclomaticNumber_def, ← graph_bondMatroid_rank_eq]
            have heB : e ∈ G.bondMatroid.E := by rwa [G.bondMatroid_ground]
            have hbr_e : ¬ G.IsBridge e := hbr e
            have hlB : G.bondMatroid.IsNonloop e := ⟨by rwa [graph_bondMatroid_isLoop_iff], heB⟩
            have hind : G.bondMatroid.Indep {e} := Matroid.indep_singleton.mpr hlB
            have hle := hind.encard_le_eRank
            rw [Set.encard_singleton, ← G.bondMatroid.cast_rank_eq] at hle
            exact Nat.cast_le.mp hle
          have hlt_deg : (graphFlowPolynomial (G.deleteEdges {e})).natDegree <
              (graphFlowPolynomial (G.contractEdges {e})).natDegree := by
            rw [hdeg_con, hih_del.2, Graph.edgeSet_deleteEdges, Graph.vertexSet_deleteEdges,
              Graph.componentCount_deleteEdges_of_not_isBridge (hbr e),
              Set.ncard_sdiff_singleton_of_mem he]
            omega
          refine ⟨hih_con.1.sub_of_left (Polynomial.degree_lt_degree hlt_deg), ?_⟩
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hdeg_con]
        · push Not at hbr_del
          obtain ⟨f, hf⟩ := hbr_del
          rw [graphFlowPolynomial_eq_zero_of_isBridge (G.deleteEdges {e}) hf, sub_zero]
          exact ⟨hih_con.1, hdeg_con⟩

/-- On every bridgeless finite multigraph `G`, the flow polynomial `graphFlowPolynomial G` is
monic. -/
theorem graphFlowPolynomial_monic_of_bridgeless (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    (graphFlowPolynomial G).Monic :=
  (graphFlowPolynomial_monic_and_natDegree_aux E(G).ncard G rfl hbr).1

/-- On every bridgeless finite multigraph `G`, the degree of `graphFlowPolynomial G` equals the
cyclomatic number `|E(G)| - |V(G)| + c(G)`. -/
theorem graphFlowPolynomial_natDegree_of_bridgeless (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    (graphFlowPolynomial G).natDegree = E(G).ncard + G.componentCount - V(G).ncard :=
  (graphFlowPolynomial_monic_and_natDegree_aux E(G).ncard G rfl hbr).2

/-- A finite multigraph has flow polynomial `0` if and only if it contains a bridge. -/
theorem graphFlowPolynomial_zero_iff_hasBridge (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    graphFlowPolynomial G = 0 ↔ ∃ e, G.IsBridge e := by
  refine ⟨fun hz ↦ ?_, fun ⟨e, he⟩ ↦ graphFlowPolynomial_eq_zero_of_isBridge G he⟩
  by_contra hno
  push Not at hno
  exact (graphFlowPolynomial_monic_of_bridgeless G hno).ne_zero hz

end MultigraphFlowPolynomial

/-! ### Section 2: Simple Graph Flow API & Tutte Flow Theorems -/

section SimpleGraphFlowPolynomial

variable {V : Type u}

/-- A Kirchhoff-conserving `A`-flow on a simple graph `G` with respect to an orientation `o` of
`Graph.ofSimpleGraph G`. -/
def IsGroupFlow [Finite V] (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    {A : Type w} [AddCommGroup A] (f : G.edgeSet → A) : Prop :=
  o.IsFlow (f ∘ Graph.ofSimpleGraphEdgeSetEquiv G)

/-- Unfolded definition of `IsGroupFlow`. -/
theorem isGroupFlow_def [Finite V] (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    {A : Type w} [AddCommGroup A] (f : G.edgeSet → A) :
    IsGroupFlow G o f ↔ o.IsFlow (f ∘ Graph.ofSimpleGraphEdgeSetEquiv G) := by rfl

/-- A nowhere-zero Kirchhoff-conserving `A`-flow on a simple graph `G` with respect to an
orientation `o` of `Graph.ofSimpleGraph G`. -/
def IsNowhereZeroGroupFlow [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) {A : Type w} [AddCommGroup A]
    (f : G.edgeSet → A) : Prop :=
  o.IsNowhereZeroFlow (f ∘ Graph.ofSimpleGraphEdgeSetEquiv G)

/-- Unfolded definition of `IsNowhereZeroGroupFlow`. -/
theorem isNowhereZeroGroupFlow_def [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) {A : Type w} [AddCommGroup A] (f : G.edgeSet → A) :
    IsNowhereZeroGroupFlow G o f ↔ o.IsNowhereZeroFlow (f ∘ Graph.ofSimpleGraphEdgeSetEquiv G) := by
  rfl

/-- A nowhere-zero integer `k`-flow on a simple graph `G` (`0 < |F(e)| < k` for every edge `e`)
with respect to an orientation `o` of `Graph.ofSimpleGraph G`. -/
def IsNowhereZeroIntFlow [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (k : ℕ) (F : G.edgeSet → ℤ) : Prop :=
  o.IsIntKFlow k (F ∘ Graph.ofSimpleGraphEdgeSetEquiv G)

/-- Unfolded definition of `IsNowhereZeroIntFlow`. -/
theorem isNowhereZeroIntFlow_def [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (k : ℕ) (F : G.edgeSet → ℤ) :
    IsNowhereZeroIntFlow G o k F ↔ o.IsIntKFlow k (F ∘ Graph.ofSimpleGraphEdgeSetEquiv G) := by rfl

/-- Number of nowhere-zero `A`-flows on `G` with respect to a fixed orientation `o`. -/
noncomputable def flowCountOfOrientation [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (A : Type w) [AddCommGroup A] : ℕ :=
  Nat.card {f : G.edgeSet → A // IsNowhereZeroGroupFlow G o f}

/-- Definitional equation for `flowCountOfOrientation`. -/
theorem flowCountOfOrientation_def [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (A : Type w) [AddCommGroup A] :
    flowCountOfOrientation G o A =
      Nat.card {f : G.edgeSet → A // IsNowhereZeroGroupFlow G o f} := by rfl

/-- Number of nowhere-zero `A`-flows on a finite simple graph `G` (independent of orientation). -/
noncomputable def flowCount [Finite V] (G : SimpleGraph V) (A : Type w)
    [AddCommGroup A] [Fintype A] : ℕ :=
  (Graph.ofSimpleGraph G).flowCount A

/-- Definitional equation for `flowCount`. -/
theorem flowCount_def [Finite V] (G : SimpleGraph V) (A : Type w) [AddCommGroup A] [Fintype A] :
    flowCount G A =
      flowCountOfOrientation G (Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)) A := by
  rw [flowCount, flowCountOfOrientation_def, Graph.flowCount_def,
    Graph.Orientation.flowCount_eq_natCard]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f ∘ (Graph.ofSimpleGraphEdgeSetEquiv G).symm, by
        simpa [IsNowhereZeroGroupFlow, Function.comp_def] using hf⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f ∘ Graph.ofSimpleGraphEdgeSetEquiv G, hf⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e ↦ congrArg f
        ((Graph.ofSimpleGraphEdgeSetEquiv G).symm_apply_apply e))
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e ↦ congrArg f
        ((Graph.ofSimpleGraphEdgeSetEquiv G).apply_symm_apply e)) }

/-- Orientation independence of nowhere-zero flow counts on simple graphs. -/
@[simp, grind =]
theorem flowCountOfOrientation_eq [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (A : Type w) [AddCommGroup A] [Fintype A] :
    flowCountOfOrientation G o A = flowCount G A := by
  rw [flowCount, ← o.flowCount_eq A, flowCountOfOrientation_def, o.flowCount_eq_natCard]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f ∘ Graph.ofSimpleGraphEdgeSetEquiv G, hf⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f ∘ (Graph.ofSimpleGraphEdgeSetEquiv G).symm, by
        simpa [IsNowhereZeroGroupFlow, Function.comp_def] using hf⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e ↦ congrArg f
        ((Graph.ofSimpleGraphEdgeSetEquiv G).apply_symm_apply e))
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun e ↦ congrArg f
        ((Graph.ofSimpleGraphEdgeSetEquiv G).symm_apply_apply e)) }

/-- Tutte's flow polynomial `F_G(X) ∈ ℤ[X]` of a simple graph `G`. -/
noncomputable def flowPolynomial (G : SimpleGraph V) : Polynomial ℤ :=
  graphFlowPolynomial (Graph.ofSimpleGraph G)

/-- Definitional equation for `flowPolynomial`. -/
theorem flowPolynomial_def (G : SimpleGraph V) :
    flowPolynomial G = graphFlowPolynomial (Graph.ofSimpleGraph G) := by rfl

/-- Exact Tutte specialization `F_G(X) = (-1)^{|E| - |V| + c(G)} T_{M(G)}(0, 1 - X)`. -/
theorem flowPolynomial_eq_tutte_one_sub [Finite V] (G : SimpleGraph V) :
    flowPolynomial G =
      (-1 : Polynomial ℤ) ^
          (G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V) *
        MvPolynomial.aeval ![0, 1 - Polynomial.X]
          (Graph.ofSimpleGraph G).cycleMatroid.tuttePoly := by
  rw [flowPolynomial_def, graphFlowPolynomial_eq_tutte_one_sub, Graph.edgeSet_ofSimpleGraph,
    Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, ofSimpleGraph_componentCount]

/-- Evaluated Tutte specialization `F_G(1 - y) = (-1)^{|E| - |V| + c(G)} T_{M(G)}(0, y)`. -/
theorem flowPolynomial_eq_tutte_eval_zero [Finite V] (G : SimpleGraph V) :
    (flowPolynomial G).comp (1 - Polynomial.X) =
      (-1 : Polynomial ℤ) ^
          (G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V) *
        MvPolynomial.aeval ![0, Polynomial.X]
          (Graph.ofSimpleGraph G).cycleMatroid.tuttePoly := by
  rw [flowPolynomial_def, graphFlowPolynomial_eq_tutte_eval_zero, Graph.edgeSet_ofSimpleGraph,
    Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, ofSimpleGraph_componentCount]

/-- `Fintype`-indexed form of the Tutte specialization
`F_G(1 - y) = (-1)^{|E| - |V| + c(G)} T_{M(G)}(0, y)`. -/
theorem flowPolynomial_eq_tutte_eval_zero_fintype [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] :
    (flowPolynomial G).comp (1 - Polynomial.X) =
      (-1 : Polynomial ℤ) ^
          (Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent - Fintype.card V) *
        MvPolynomial.aeval ![0, Polynomial.X]
          (Graph.ofSimpleGraph G).cycleMatroid.tuttePoly := by
  rw [flowPolynomial_eq_tutte_eval_zero, Set.ncard_eq_toFinset_card',
    Set.toFinset_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- An edgeless simple graph has flow polynomial `1`. -/
theorem flowPolynomial_eq_one_of_edgeSet_empty (G : SimpleGraph V) (hE : G.edgeSet = ∅) :
    flowPolynomial G = 1 :=
  graphFlowPolynomial_eq_one_of_edgeSet_empty (Graph.ofSimpleGraph G)
    (by rwa [Graph.edgeSet_ofSimpleGraph])

/-- A simple graph with a bridge edge has flow polynomial `0`. -/
theorem flowPolynomial_eq_zero_of_isBridge [Finite V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hb : G.IsBridge e) :
    flowPolynomial G = 0 :=
  graphFlowPolynomial_eq_zero_of_isBridge (Graph.ofSimpleGraph G)
    (Graph.isBridge_ofSimpleGraph_iff.mpr ⟨he, hb⟩)

/-- **Tutte's Flow Polynomial Theorem (simple graph form)**: for every finite simple graph `G` and
every finite additive abelian group `A`, `flowCount G A = F_G(|A|)`. -/
theorem flowCount_eq_eval_flowPolynomial [Finite V] (G : SimpleGraph V)
    (A : Type w) [AddCommGroup A] [Fintype A] :
    (flowCount G A : ℤ) = (flowPolynomial G).eval (Fintype.card A : ℤ) :=
  graphFlowCount_eq_eval_graphFlowPolynomial (Graph.ofSimpleGraph G) A

/-- Uniqueness of `flowPolynomial G`: any integer polynomial evaluating to `flowCount G A` at
`Fintype.card A` for every finite additive abelian group `A` equals `flowPolynomial G`. -/
theorem eq_flowPolynomial_of_eval_card [Finite V] (G : SimpleGraph V) (P : Polynomial ℤ)
    (hP : ∀ (A : Type) [AddCommGroup A] [Fintype A],
      (flowCount G A : ℤ) = P.eval (Fintype.card A : ℤ)) :
    P = flowPolynomial G :=
  eq_graphFlowPolynomial_of_eval_card (Graph.ofSimpleGraph G) P hP

/-- Group-structure invariance of nowhere-zero flow counts on simple graphs: if `|A| = |B|`, then
`flowCount G A = flowCount G B`. -/
theorem flowCount_depends_only_on_group_card [Finite V] (G : SimpleGraph V)
    {A : Type w} [AddCommGroup A] [Fintype A]
    {B : Type w'} [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    flowCount G A = flowCount G B :=
  graphFlowCount_depends_only_on_group_card (Graph.ofSimpleGraph G) hcard

/-- On every bridgeless finite simple graph `G`, `flowPolynomial G` is monic. -/
theorem flowPolynomial_monic_of_bridgeless [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (flowPolynomial G).Monic := by
  refine graphFlowPolynomial_monic_of_bridgeless (Graph.ofSimpleGraph G) fun e he ↦ ?_
  rw [Graph.isBridge_ofSimpleGraph_iff] at he
  exact hbr e he.1 he.2

/-- On every bridgeless finite simple graph `G`, `flowPolynomial G` has degree
`|E(G)| - |V| + c(G)`. -/
theorem flowPolynomial_natDegree_of_bridgeless [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (flowPolynomial G).natDegree =
      G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V := by
  rw [flowPolynomial_def, graphFlowPolynomial_natDegree_of_bridgeless _ (fun e he ↦ ?_),
    Graph.edgeSet_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
    ofSimpleGraph_componentCount]
  rw [Graph.isBridge_ofSimpleGraph_iff] at he
  exact hbr e he.1 he.2

/-- `Fintype`-indexed form of `flowPolynomial_natDegree_of_bridgeless`. -/
theorem flowPolynomial_natDegree_of_bridgeless_fintype [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (flowPolynomial G).natDegree =
      Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent - Fintype.card V := by
  rw [flowPolynomial_natDegree_of_bridgeless G hbr, Set.ncard_eq_toFinset_card',
    Set.toFinset_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- A finite simple graph has flow polynomial `0` if and only if it contains a bridge. -/
theorem flowPolynomial_zero_iff_hasBridge [Finite V] (G : SimpleGraph V) :
    flowPolynomial G = 0 ↔ ∃ e ∈ G.edgeSet, G.IsBridge e := by
  rw [flowPolynomial_def, graphFlowPolynomial_zero_iff_hasBridge]
  simp only [Graph.isBridge_ofSimpleGraph_iff]

/-- **Tutte's Group-Flow / Integer `k`-Flow Equivalence (fixed orientation)**: for any `k ≥ 2` and
any finite additive abelian group `A` of cardinality `k`, `G` admits a nowhere-zero `A`-flow under
orientation `o` if and only if `G` admits a nowhere-zero integer `k`-flow under `o`. -/
theorem exists_groupFlow_iff_exists_integerKFlow_of_orientation [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) {k : ℕ} (hk : 2 ≤ k)
    {A : Type w} [AddCommGroup A] [Fintype A] (hcard : Fintype.card A = k) :
    (∃ f : G.edgeSet → A, IsNowhereZeroGroupFlow G o f) ↔
      (∃ F : G.edgeSet → ℤ, IsNowhereZeroIntFlow G o k F) := by
  simp only [isNowhereZeroGroupFlow_def, isNowhereZeroIntFlow_def]
  have : Finite E(Graph.ofSimpleGraph G) :=
    (Graph.edgeSet_ofSimpleGraph G ▸ Set.toFinite G.edgeSet).to_subtype
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨F, hF⟩ := (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard).mp ⟨_, hf⟩
    refine ⟨F ∘ (Graph.ofSimpleGraphEdgeSetEquiv G).symm, ?_⟩
    simpa [Function.comp_def] using hF
  · rintro ⟨F, hF⟩
    obtain ⟨f, hf⟩ := (o.exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard).mpr ⟨_, hF⟩
    refine ⟨f ∘ (Graph.ofSimpleGraphEdgeSetEquiv G).symm, ?_⟩
    simpa [Function.comp_def] using hf

/-- **Tutte's Group-Flow / Integer `k`-Flow Equivalence**: for any `k ≥ 2` and any finite additive
abelian group `A` of cardinality `k`, `G` admits a nowhere-zero `A`-flow if and only if `G` admits
a nowhere-zero integer `k`-flow. -/
theorem exists_groupFlow_iff_exists_integerKFlow [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) {A : Type w} [AddCommGroup A] [Fintype A] (hcard : Fintype.card A = k) :
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : G.edgeSet → A),
        IsNowhereZeroGroupFlow G o f) ↔
      (∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : G.edgeSet → ℤ),
        IsNowhereZeroIntFlow G o k F) := by
  constructor
  · rintro ⟨o, f, hf⟩
    exact ⟨o, (exists_groupFlow_iff_exists_integerKFlow_of_orientation G o hk hcard).mp ⟨f, hf⟩⟩
  · rintro ⟨o, F, hF⟩
    exact ⟨o, (exists_groupFlow_iff_exists_integerKFlow_of_orientation G o hk hcard).mpr ⟨F, hF⟩⟩

private lemma ofSimpleGraph_loopless (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Loopless where
  not_isLoopAt e x h := by
    obtain ⟨heq, heG⟩ := (Graph.ofSimpleGraph_isLink G e x x).mp h
    rw [heq, SimpleGraph.mem_edgeSet] at heG
    exact G.loopless.irrefl x heG

private lemma ofSimpleGraph_isEven_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Graph.ofSimpleGraph G).IsEven ↔ ∀ v : V, Even (G.degree v) := by
  classical
  let M := Graph.ofSimpleGraph G
  have hdeg (v : V) :
      (Finset.univ.filter fun e : E(M) ↦ M.Inc e.1 v).card = G.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun (e : E(M)) _ ↦ e.1) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
    · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨heq, heG⟩ := (Graph.ofSimpleGraph_isLink G e.1 v w).mp hw
      rw [SimpleGraph.mem_incidenceFinset]
      refine ⟨heG, ?_⟩
      rw [heq]
      exact Sym2.mem_mk_left v w
    · rw [SimpleGraph.mem_incidenceFinset] at hb
      obtain ⟨hbG, hvb⟩ := hb
      have hinc : M.Inc b v := by
        rcases b with ⟨x, y⟩
        · simp only [Sym2.mem_iff] at hvb
          rcases hvb with rfl | rfl
          · exact ⟨y, (Graph.ofSimpleGraph_isLink G s(v, y) v y).mpr ⟨rfl, hbG⟩⟩
          · exact ⟨x, (Graph.ofSimpleGraph_isLink G s(x, v) v x).mpr
              ⟨Sym2.eq_swap, show G.Adj x v from hbG⟩⟩
      exact ⟨⟨b, hbG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
  have hcard (v : V) : M.degree v = (Finset.univ.filter fun e : E(M) ↦ M.Inc e.1 v).card := by
    rw [Graph.degree_ofSimpleGraph, hdeg v]
  rw [Graph.isEven_iff_forall_even_degree]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ ?_⟩
  · rw [← hdeg v, ← hcard v]
    exact h v trivial
  · rw [hcard v, hdeg v]
    exact h v

/-- **Nowhere-Zero `2`-Flow Characterization**: a finite simple graph `G` admits a nowhere-zero
`ZMod 2`-flow if and only if every vertex of `G` has even degree. -/
theorem exists_twoFlow_iff_forall_even_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : G.edgeSet → ZMod 2),
        IsNowhereZeroGroupFlow G o f) ↔
      ∀ v : V, Even (G.degree v) := by
  classical
  let M := Graph.ofSimpleGraph G
  constructor
  · rintro ⟨o, f, hf⟩ v
    rw [isNowhereZeroGroupFlow_def] at hf
    let f' : E(M) → ZMod 2 := f ∘ Graph.ofSimpleGraphEdgeSetEquiv G
    have hf' : o.IsNowhereZeroFlow f' := hf
    have hconst : f' = fun _ ↦ (1 : ZMod 2) := funext fun e ↦ by
      have hne : f' e ≠ 0 := ((o.isNowhereZeroFlow_def f').mp hf').2 e
      have hval : (f' e).val < 2 := ZMod.val_lt (f' e)
      rcases hv : (f' e).val with _ | _ | n'
      · exfalso
        apply hne
        exact ZMod.val_injective 2 (by simp [hv])
      · have h1 : (1 : ZMod 2).val = 1 := rfl
        exact ZMod.val_injective 2 (hv.trans h1.symm)
      · omega
    have hfl : o.IsFlow (fun _ ↦ (1 : ZMod 2)) :=
      hconst ▸ ((o.isNowhereZeroFlow_def f').mp hf').1
    have hb := (o.isFlow_def _).mp hfl ⟨v, trivial⟩
    rw [o.boundary_eq_sum] at hb
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hb
    have hdeg_sum :
        (Finset.univ.filter fun e : E(M) ↦ o.head e = ⟨v, trivial⟩).card +
          (Finset.univ.filter fun e : E(M) ↦ o.tail e = ⟨v, trivial⟩).card = G.degree v := by
      have hloopless : M.Loopless := ofSimpleGraph_loopless G
      have hdisj :
          Disjoint (Finset.univ.filter fun e : E(M) ↦ o.head e = ⟨v, trivial⟩)
            (Finset.univ.filter fun e : E(M) ↦ o.tail e = ⟨v, trivial⟩) := by
        rw [Finset.disjoint_filter]
        intro e _ hh ht
        have hl : M.IsLoopAt e.1 v := by
          have := o.isLink e
          rw [hh, ht] at this
          exact this
        exact hloopless.not_isLoopAt e.1 v hl
      have hunion :
          (Finset.univ.filter fun e : E(M) ↦ o.head e = ⟨v, trivial⟩) ∪
            (Finset.univ.filter fun e : E(M) ↦ o.tail e = ⟨v, trivial⟩) =
          Finset.univ.filter fun e : E(M) ↦ M.Inc e.1 v := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hh | ht)
          · have := o.isLink e; rw [hh] at this; exact this.inc_right
          · have := o.isLink e; rw [ht] at this; exact this.inc_left
        · intro hinc
          have hlink : (Graph.ofSimpleGraph G).IsLink e.1 (o.tail e).1 (o.head e).1 := o.isLink e
          obtain ⟨heq, _⟩ :=
            (Graph.ofSimpleGraph_isLink G e.1 (o.tail e).1 (o.head e).1).mp hlink
          obtain ⟨w, hw⟩ := hinc
          obtain ⟨heq', _⟩ := (Graph.ofSimpleGraph_isLink G e.1 v w).mp hw
          rw [heq] at heq'
          rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inr (Subtype.ext h1)
          · exact Or.inl (Subtype.ext h2)
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_bij (fun (e : E(M)) _ ↦ e.1) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
      · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨heq, heG⟩ := (Graph.ofSimpleGraph_isLink G e.1 v w).mp hw
        rw [SimpleGraph.mem_incidenceFinset]
        refine ⟨heG, ?_⟩
        rw [heq]
        exact Sym2.mem_mk_left v w
      · rw [SimpleGraph.mem_incidenceFinset] at hb
        obtain ⟨hbG, hvb⟩ := hb
        have hinc : M.Inc b v := by
          rcases b with ⟨x, y⟩
          · simp only [Sym2.mem_iff] at hvb
            rcases hvb with rfl | rfl
            · exact ⟨y, (Graph.ofSimpleGraph_isLink G s(v, y) v y).mpr ⟨rfl, hbG⟩⟩
            · exact ⟨x, (Graph.ofSimpleGraph_isLink G s(x, v) v x).mpr
                ⟨Sym2.eq_swap, show G.Adj x v from hbG⟩⟩
        exact ⟨⟨b, hbG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
    have hmod : ((Finset.univ.filter fun e : E(M) ↦ o.head e = ⟨v, trivial⟩).card : ZMod 2) =
        ((Finset.univ.filter fun e : E(M) ↦ o.tail e = ⟨v, trivial⟩).card : ZMod 2) :=
      sub_eq_zero.mp hb
    have hpar :
        (Finset.univ.filter fun e : E(M) ↦ o.head e = ⟨v, trivial⟩).card % 2 =
          (Finset.univ.filter fun e : E(M) ↦ o.tail e = ⟨v, trivial⟩).card % 2 := by
      have := congrArg ZMod.val hmod
      simpa [ZMod.val_natCast] using this
    rw [Nat.even_iff, ← hdeg_sum]
    omega
  · intro heven
    have hMeven : M.IsEven := (ofSimpleGraph_isEven_iff G).mpr heven
    obtain ⟨o, ho⟩ := hMeven.exists_eulerian_orientation
    refine ⟨o, fun _ ↦ (1 : ZMod 2), ?_⟩
    rw [isNowhereZeroGroupFlow_def]
    exact (o.isNowhereZeroFlow_def _).mpr ⟨ho.isFlow_const (1 : ZMod 2), fun _ ↦ one_ne_zero⟩

/-- **Integer `2`-Flow Characterization**: a finite simple graph `G` admits a nowhere-zero integer
`2`-flow if and only if every vertex of `G` has even degree. -/
theorem exists_integerTwoFlow_iff_forall_even_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : G.edgeSet → ℤ),
        IsNowhereZeroIntFlow G o 2 F) ↔
      ∀ v : V, Even (G.degree v) := by
  rw [← exists_groupFlow_iff_exists_integerKFlow G (le_refl 2) (ZMod.card 2),
    exists_twoFlow_iff_forall_even_degree]

end SimpleGraphFlowPolynomial

/-! ### Section 3: Concrete Witnesses (`C_n`, `K_4`, and the Petersen Graph) -/

section FlowWitnesses

private lemma cycleGraph_edge_mem_iff {m : ℕ} (e : Sym2 (Fin (m + 3))) :
    e ∈ (SimpleGraph.cycleGraph (m + 3)).edgeSet ↔
      ∃ i : Fin (m + 3), e = s(i, i + 1) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (huv | hvu)
      · refine ⟨v, ?_⟩
        have hu : u = v + 1 := by
          calc u = (u - v) + v := (sub_add_cancel u v).symm
            _ = 1 + v := by rw [huv]
            _ = v + 1 := add_comm 1 v
        subst hu
        exact Sym2.eq_swap
      · refine ⟨u, ?_⟩
        have hv : v = u + 1 := by
          calc v = (v - u) + u := (sub_add_cancel v u).symm
            _ = 1 + u := by rw [hvu]
            _ = u + 1 := add_comm 1 u
        subst hv
        rfl
    · rintro ⟨i, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)

private lemma cycleGraph_edge_pair_inj {m : ℕ} {i j : Fin (m + 3)}
    (h : s(i, i + 1) = s(j, j + 1)) : i = j := by
  rcases Sym2.eq_iff.mp h with ⟨hij, _⟩ | ⟨hij1, hji1⟩
  · exact hij
  · exfalso
    have hsum : (j + 1) + 1 = j := by
      rw [← hij1]
      exact hji1
    have h2 : (2 : Fin (m + 3)) = 0 := by
      calc (2 : Fin (m + 3)) = 1 + 1 := rfl
        _ = (j + 1 + 1) - j := by abel
        _ = j - j := by rw [hsum]
        _ = 0 := sub_self j
    have hval : (2 : Fin (m + 3)).val = 0 := congrArg Fin.val h2
    have hval2 : (2 : Fin (m + 3)).val = 2 % (m + 3) := Fin.val_ofNat (m + 3) 2
    rw [hval2, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- For `n ≥ 3` and every finite additive abelian group `A`, the cycle graph `C_n` has
`flowCount (cycleGraph n) A = Fintype.card A - 1`. -/
theorem flowCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) (A : Type w) [AddCommGroup A] [Fintype A] :
    flowCount (SimpleGraph.cycleGraph n) A = Fintype.card A - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  classical
  let G := SimpleGraph.cycleGraph (m + 3)
  let M := Graph.ofSimpleGraph G
  have he_mem (i : Fin (m + 3)) : s(i, i + 1) ∈ E(M) :=
    (cycleGraph_edge_mem_iff _).mpr ⟨i, rfl⟩
  let edgeOf (i : Fin (m + 3)) : E(M) := ⟨s(i, i + 1), he_mem i⟩
  have hedgeOf_inj : Function.Injective edgeOf := fun i j h ↦
    cycleGraph_edge_pair_inj (congrArg Subtype.val h)
  have hedgeOf_surj : Function.Surjective edgeOf := fun e ↦ by
    obtain ⟨i, hi⟩ := (cycleGraph_edge_mem_iff e.1).mp e.2
    exact ⟨i, Subtype.ext hi.symm⟩
  let eEquiv : Fin (m + 3) ≃ E(M) := Equiv.ofBijective edgeOf ⟨hedgeOf_inj, hedgeOf_surj⟩
  let idxOf (e : E(M)) : Fin (m + 3) := eEquiv.symm e
  have hidx_edgeOf (i : Fin (m + 3)) : idxOf (edgeOf i) = i := eEquiv.symm_apply_apply i
  have hedgeOf_idx (e : E(M)) : edgeOf (idxOf e) = e := eEquiv.apply_symm_apply e
  let o : M.Orientation :=
    { tail := fun e ↦ ⟨idxOf e, trivial⟩
      head := fun e ↦ ⟨idxOf e + 1, trivial⟩
      isLink := fun e ↦ by
        rw [Graph.ofSimpleGraph_isLink]
        have heq : s(idxOf e, idxOf e + 1) = e.1 := congrArg Subtype.val (hedgeOf_idx e)
        exact ⟨heq.symm, (cycleGraph_edge_mem_iff _).mpr ⟨idxOf e, heq.symm⟩⟩ }
  rw [flowCount, ← o.flowCount_eq A, o.flowCount_def A]
  let i0 : Fin (m + 3) := 0
  have hstep : ∀ (f : E(M) → A), o.IsFlow f → ∀ (k : ℕ) (hk : k < m + 3),
      f (edgeOf ⟨k, hk⟩) = f (edgeOf i0) := by
    intro f hf k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < m + 3 := by omega
      let v : V(M) := ⟨⟨k + 1, hk⟩, trivial⟩
      have hbv := (o.isFlow_def f).mp hf v
      rw [o.boundary_eq_sum] at hbv
      have hhead : (∑ e : E(M) with o.head e = v, f e) = f (edgeOf ⟨k, hk'⟩) := by
        refine Finset.sum_eq_single (edgeOf ⟨k, hk'⟩)
          (fun e he hne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) h)
        · exfalso
          apply hne
          rw [← hedgeOf_idx e]
          congr 1
          have hh := (Finset.mem_filter.mp he).2
          have hval : idxOf e + 1 = ⟨k + 1, hk⟩ := congrArg Subtype.val hh
          have hval' : (⟨k, hk'⟩ : Fin (m + 3)) + 1 = ⟨k + 1, hk⟩ := by
            ext
            simp [Fin.val_add, Nat.mod_eq_of_lt hk]
          exact add_right_cancel (hval.trans hval'.symm)
        · ext
          simp [o, v, hidx_edgeOf, Fin.val_add, Nat.mod_eq_of_lt hk]
      have htail : (∑ e : E(M) with o.tail e = v, f e) = f (edgeOf ⟨k + 1, hk⟩) := by
        refine Finset.sum_eq_single (edgeOf ⟨k + 1, hk⟩)
          (fun e he hne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) h)
        · exfalso
          apply hne
          rw [← hedgeOf_idx e]
          congr 1
          exact congrArg Subtype.val (Finset.mem_filter.mp he).2
        · ext
          simp [o, v, hidx_edgeOf]
      rw [hhead, htail] at hbv
      exact (sub_eq_zero.mp hbv).symm.trans (ih hk')
  have heq : {f : E(M) → A // o.IsNowhereZeroFlow f} ≃ {a : A // a ≠ 0} :=
    { toFun := fun f ↦ ⟨f.1 (edgeOf i0), ((o.isNowhereZeroFlow_def f.1).mp f.2).2 (edgeOf i0)⟩
      invFun := fun a ↦ ⟨fun _ ↦ a.1, (o.isNowhereZeroFlow_def _).mpr
        ⟨(o.isFlow_def _).mpr fun v ↦ by
          rw [o.boundary_eq_sum]
          have hhead : (Finset.univ.filter fun e : E(M) ↦ o.head e = v).card = 1 := by
            rw [Finset.card_eq_one]
            refine ⟨edgeOf (v.1 - 1), ?_⟩
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hh
              rw [← hedgeOf_idx e]
              congr 1
              have hval : idxOf e + 1 = v.1 := congrArg Subtype.val hh
              exact eq_sub_of_add_eq hval
            · rintro rfl
              ext
              simp [o, hidx_edgeOf]
          have htail : (Finset.univ.filter fun e : E(M) ↦ o.tail e = v).card = 1 := by
            rw [Finset.card_eq_one]
            refine ⟨edgeOf v.1, ?_⟩
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro ht
              rw [← hedgeOf_idx e]
              congr 1
              exact congrArg Subtype.val ht
            · rintro rfl
              ext
              simp [o, hidx_edgeOf]
          simp [hhead, htail],
        fun _ ↦ a.2⟩⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun e ↦ by
        change f (edgeOf i0) = f e
        rw [← hedgeOf_idx e]
        exact (hstep f ((o.isNowhereZeroFlow_def f).mp hf).1 (idxOf e).1 (idxOf e).2).symm)
      right_inv := fun ⟨a, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq]
  have hcomp := Fintype.card_subtype_compl (fun a : A ↦ a = 0)
  have : Unique {a : A // a = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
  have hu : Fintype.card {a : A // a = 0} = 1 := Fintype.card_unique
  rw [hu] at hcomp
  convert hcomp

/-- For every `n ≥ 3`, the flow polynomial of the cycle graph `C_n` is `X - 1`. -/
theorem flowPolynomial_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    flowPolynomial (SimpleGraph.cycleGraph n) = Polynomial.X - 1 := by
  symm
  refine eq_flowPolynomial_of_eval_card (SimpleGraph.cycleGraph n) (Polynomial.X - 1) ?_
  intro A _ _
  rw [flowCount_cycleGraph hn A, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos
  push_cast [Nat.cast_sub hpos]
  rfl

/-- Concrete witness on `K_4 = (⊤ : SimpleGraph (Fin 4))`:
`F_{K_4}(X) = (X - 1)(X - 2)(X - 3)`. -/
theorem flowPolynomial_k4 :
    flowPolynomial (⊤ : SimpleGraph (Fin 4)) =
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) := by
  let K₄ : SimpleGraph (Fin 4) := ⊤
  have hbr : ∀ e ∈ K₄.edgeSet, ¬ K₄.IsBridge e := by
    intro e he hbe
    have hbrM : (Graph.ofSimpleGraph K₄).IsBridge e :=
      Graph.isBridge_ofSimpleGraph_iff.mpr ⟨he, hbe⟩
    have h0 := (Graph.ofSimpleGraph K₄).flowCount_eq_zero_of_isBridge hbrM (ZMod 4)
    have h6 : (Graph.ofSimpleGraph K₄).flowCount (ZMod 4) = 6 :=
      Graph.flowCount_k4_klein_eq_zmod_four.2.1
    omega
  have hmon : (flowPolynomial K₄).Monic := flowPolynomial_monic_of_bridgeless K₄ hbr
  have hdeg : (flowPolynomial K₄).natDegree = 3 := by
    rw [flowPolynomial_natDegree_of_bridgeless_fintype K₄ hbr]
    have he : Fintype.card K₄.edgeSet = 6 := by decide
    have hc : Fintype.card K₄.ConnectedComponent = 1 := by decide
    have hv : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  have heval1 : (flowPolynomial K₄).eval 1 = 0 := by
    have h1 := flowCount_eq_eval_flowPolynomial K₄ (ZMod 1)
    have h0 : flowCount K₄ (ZMod 1) = 0 := by
      rw [flowCount_def, flowCountOfOrientation_def, Nat.card_eq_zero]
      left
      refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
      have he : s((0 : Fin 4), 1) ∈ K₄.edgeSet := by decide
      have hne := ((Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph K₄)).isNowhereZeroFlow_def
        _).mp hf |>.2 ((Graph.ofSimpleGraphEdgeSetEquiv K₄).symm ⟨s(0, 1), he⟩)
      exact hne (Subsingleton.elim _ _)
    rw [ZMod.card, h0] at h1
    simpa using h1.symm
  have heval2 : (flowPolynomial K₄).eval 2 = 0 := by
    have h2 := flowCount_eq_eval_flowPolynomial K₄ (ZMod 2)
    rw [flowCount, Graph.flowCount_k4_zmod_two, ZMod.card] at h2
    simpa using h2.symm
  have heval3 : (flowPolynomial K₄).eval 3 = 0 := by
    have h3 := flowCount_eq_eval_flowPolynomial K₄ (ZMod 3)
    have hk43 : (Graph.ofSimpleGraph K₄).flowCount (ZMod 3) = 0 :=
      Graph.flowCount_k4_zmod_three.1
    rw [flowCount, hk43, ZMod.card] at h3
    simpa using h3.symm
  have hdvd1 : (Polynomial.X - 1 : Polynomial ℤ) ∣ flowPolynomial K₄ :=
    Polynomial.dvd_iff_isRoot.mpr heval1
  obtain ⟨Q₁, hQ₁⟩ := hdvd1
  have heval2' : Q₁.eval 2 = 0 := by
    have := congrArg (Polynomial.eval 2) hQ₁
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      heval2] at this
    omega
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr heval2'
  have heval3' : Q₂.eval 3 = 0 := by
    have := congrArg (Polynomial.eval 3) hQ₁
    rw [hQ₂] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, heval3] at this
    omega
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr heval3'
  have hfac : flowPolynomial K₄ =
      ((Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3)) * Q₃ := by
    rw [hQ₁, hQ₂, hQ₃]
    simp only [Polynomial.C_ofNat, mul_assoc]
  have hmon_lhs : ((Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) :
      Polynomial ℤ).Monic :=
    ((Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 2)).mul
      (Polynomial.monic_X_sub_C 3)
  have hdeg_lhs : ((Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) :
      Polynomial ℤ).natDegree = 3 := by
    have h12 : ((Polynomial.X - Polynomial.C (1 : ℤ)) *
        (Polynomial.X - Polynomial.C (2 : ℤ)) : Polynomial ℤ).Monic :=
      (Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 2)
    have h1 : (Polynomial.X - Polynomial.C (1 : ℤ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (1 : ℤ)
    have h2 : (Polynomial.X - Polynomial.C (2 : ℤ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (2 : ℤ)
    have h3 : (Polynomial.X - Polynomial.C (3 : ℤ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (3 : ℤ)
    change ((Polynomial.X - Polynomial.C (1 : ℤ)) * (Polynomial.X - Polynomial.C (2 : ℤ)) *
      (Polynomial.X - Polynomial.C (3 : ℤ))).natDegree = 3
    rw [Polynomial.natDegree_mul h12.ne_zero (Polynomial.monic_X_sub_C 3).ne_zero,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C 1).ne_zero
        (Polynomial.monic_X_sub_C 2).ne_zero, h1, h2, h3]
  have hQ3_ne : Q₃ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfac
    exact hmon.ne_zero hfac
  have hdeg_Q3 : Q₃.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hfac
    rw [hdeg, Polynomial.natDegree_mul hmon_lhs.ne_zero hQ3_ne, hdeg_lhs] at hd
    omega
  have hmon_Q3 : Q₃.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_lhs.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ3_one : Q₃ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon_Q3 hdeg_Q3
  rw [hfac, hQ3_one, mul_one]

private def petersenOuterVal : Fin 5 → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => 1

private def petersenSpokeVal : Fin 5 → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => -3

private def petersenInnerVal : Fin 5 → ℤ
  | 0 => 2
  | 1 => 2
  | 2 => 4
  | 3 => 3
  | 4 => 1

private def petersenEdgeIdxRaw (u v : Fin 5 × Bool) : Fin 3 × Fin 5 :=
  if SimpleGraph.petersenGraph.Adj u v then
    if u.2 = v.2 then
      if u.2 = false then
        (0, if v.1 = u.1 + 1 then u.1 else v.1)
      else
        (1, if v.1 = u.1 + 2 then u.1 else v.1)
    else
      (2, u.1)
  else
    (0, 0)

private theorem petersenEdgeIdxRaw_symm (u v : Fin 5 × Bool) :
    petersenEdgeIdxRaw u v = petersenEdgeIdxRaw v u := by
  rcases u with ⟨i, b₁⟩
  rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private def petersenEdgeIdx : Sym2 (Fin 5 × Bool) → Fin 3 × Fin 5 :=
  Sym2.lift ⟨petersenEdgeIdxRaw, petersenEdgeIdxRaw_symm⟩

private lemma petersenEdgeIdx_outer (i : Fin 5) :
    petersenEdgeIdx s((i, false), (i + 1, false)) = (0, i) := by
  fin_cases i <;> decide

private lemma petersenEdgeIdx_inner (i : Fin 5) :
    petersenEdgeIdx s((i, true), (i + 2, true)) = (1, i) := by
  fin_cases i <;> decide

private lemma petersenEdgeIdx_spoke (i : Fin 5) :
    petersenEdgeIdx s((i, false), (i, true)) = (2, i) := by
  fin_cases i <;> decide

private lemma petersenGraph_edge_cases (e : Sym2 (Fin 5 × Bool))
    (he : e ∈ SimpleGraph.petersenGraph.edgeSet) :
    (∃ i : Fin 5, e = s((i, false), (i + 1, false))) ∨
      (∃ i : Fin 5, e = s((i, true), (i + 2, true))) ∨
      (∃ i : Fin 5, e = s((i, false), (i, true))) := by
  rcases e with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩
  rw [SimpleGraph.mem_edgeSet] at he
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> revert he <;> decide

private def petersenIdxEnds : Fin 3 × Fin 5 → (Fin 5 × Bool) × (Fin 5 × Bool)
  | (0, i) => ((i, false), (i + 1, false))
  | (1, i) => ((i, true), (i + 2, true))
  | (2, i) => ((i, false), (i, true))

private def petersenOrientation : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Orientation where
  tail e := ⟨(petersenIdxEnds (petersenEdgeIdx e.1)).1, trivial⟩
  head e := ⟨(petersenIdxEnds (petersenEdgeIdx e.1)).2, trivial⟩
  isLink e := by
    rw [Graph.ofSimpleGraph_isLink]
    have he : e.1 ∈ SimpleGraph.petersenGraph.edgeSet :=
      (Graph.edgeSet_ofSimpleGraph SimpleGraph.petersenGraph).subset e.2
    rcases petersenGraph_edge_cases e.1 he with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi, petersenEdgeIdx_outer]
      exact ⟨rfl, hi ▸ he⟩
    · rw [hi, petersenEdgeIdx_inner]
      exact ⟨rfl, hi ▸ he⟩
    · rw [hi, petersenEdgeIdx_spoke]
      exact ⟨rfl, hi ▸ he⟩

private def petersenFiveFlow (e : SimpleGraph.petersenGraph.edgeSet) : ℤ :=
  match petersenEdgeIdx e.1 with
  | (0, i) => petersenOuterVal i
  | (1, i) => petersenInnerVal i
  | (2, i) => petersenSpokeVal i

/-- Concrete witness on the Petersen graph (`SimpleGraph.petersenGraph`): it is bridgeless,
admits a nowhere-zero integer `5`-flow, and admits no nowhere-zero integer `4`-flow. -/
theorem petersenGraph_fiveFlow_and_no_fourFlow :
    (∀ e ∈ SimpleGraph.petersenGraph.edgeSet, ¬ SimpleGraph.petersenGraph.IsBridge e) ∧
      (∃ (o : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Orientation)
          (F : SimpleGraph.petersenGraph.edgeSet → ℤ),
        IsNowhereZeroIntFlow SimpleGraph.petersenGraph o 5 F) ∧
      ¬ (∃ (o : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Orientation)
          (F : SimpleGraph.petersenGraph.edgeSet → ℤ),
        IsNowhereZeroIntFlow SimpleGraph.petersenGraph o 4 F) := by
  refine ⟨fun e _ ↦ SimpleGraph.forall_not_isBridge_petersenGraph e, ?_, ?_⟩
  · refine ⟨petersenOrientation, petersenFiveFlow, ?_⟩
    let M := Graph.ofSimpleGraph SimpleGraph.petersenGraph
    let F' : E(M) → ℤ :=
      petersenFiveFlow ∘ Graph.ofSimpleGraphEdgeSetEquiv SimpleGraph.petersenGraph
    rw [isNowhereZeroIntFlow_def, petersenOrientation.isIntKFlow_def,
      petersenOrientation.isNowhereZeroFlow_def, petersenOrientation.isFlow_def]
    refine ⟨⟨fun v ↦ ?_, fun e ↦ ?_⟩, fun e ↦ ?_⟩
    · let edgeOfIdx : Fin 3 × Fin 5 → E(M)
        | (0, i) => ⟨s((i, false), (i + 1, false)), by
            rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; fin_cases i <;> decide⟩
        | (1, i) => ⟨s((i, true), (i + 2, true)), by
            rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; fin_cases i <;> decide⟩
        | (2, i) => ⟨s((i, false), (i, true)), by
            rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]; fin_cases i <;> decide⟩
      have hinvL : ∀ e : E(M), edgeOfIdx (petersenEdgeIdx e.1) = e := fun e ↦ by
        have he : e.1 ∈ SimpleGraph.petersenGraph.edgeSet :=
          (Graph.edgeSet_ofSimpleGraph SimpleGraph.petersenGraph).subset e.2
        rcases petersenGraph_edge_cases e.1 he with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
        · apply Subtype.ext; rw [hi, petersenEdgeIdx_outer]
        · apply Subtype.ext; rw [hi, petersenEdgeIdx_inner]
        · apply Subtype.ext; rw [hi, petersenEdgeIdx_spoke]
      have hinvR : ∀ k : Fin 3 × Fin 5, petersenEdgeIdx (edgeOfIdx k).1 = k := fun k ↦ by
        rcases k with ⟨a, i⟩
        fin_cases a
        · exact petersenEdgeIdx_outer i
        · exact petersenEdgeIdx_inner i
        · exact petersenEdgeIdx_spoke i
      let equivIdx : E(M) ≃ Fin 3 × Fin 5 :=
        ⟨fun e ↦ petersenEdgeIdx e.1, edgeOfIdx, hinvL, hinvR⟩
      let _ := Fintype.ofFinite E(M)
      rw [petersenOrientation.boundary_eq_sum]
      have hhead : (∑ e : E(M) with petersenOrientation.head e = v, F' e) =
          ∑ k : Fin 3 × Fin 5,
            if (petersenIdxEnds k).2 = v.1 then
              match k with
              | (0, i) => petersenOuterVal i
              | (1, i) => petersenInnerVal i
              | (2, i) => petersenSpokeVal i
            else 0 := by
        rw [Finset.sum_filter]
        exact Fintype.sum_equiv equivIdx _ _ fun e ↦ by
          simp only [equivIdx, Equiv.coe_fn_mk, Subtype.ext_iff, petersenOrientation, F',
            Function.comp_apply, petersenFiveFlow, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
      have htail : (∑ e : E(M) with petersenOrientation.tail e = v, F' e) =
          ∑ k : Fin 3 × Fin 5,
            if (petersenIdxEnds k).1 = v.1 then
              match k with
              | (0, i) => petersenOuterVal i
              | (1, i) => petersenInnerVal i
              | (2, i) => petersenSpokeVal i
            else 0 := by
        rw [Finset.sum_filter]
        exact Fintype.sum_equiv equivIdx _ _ fun e ↦ by
          simp only [equivIdx, Equiv.coe_fn_mk, Subtype.ext_iff, petersenOrientation, F',
            Function.comp_apply, petersenFiveFlow, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
      rw [hhead, htail]
      rcases v with ⟨⟨i, b⟩, hv⟩
      dsimp only
      cases b <;> fin_cases i <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five,
          petersenIdxEnds, petersenOuterVal, petersenInnerVal, petersenSpokeVal]
    · have he : e.1 ∈ SimpleGraph.petersenGraph.edgeSet :=
        (Graph.edgeSet_ofSimpleGraph SimpleGraph.petersenGraph).subset e.2
      change petersenFiveFlow (Graph.ofSimpleGraphEdgeSetEquiv SimpleGraph.petersenGraph e) ≠ 0
      rw [petersenFiveFlow, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
      rcases petersenGraph_edge_cases e.1 he with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi, petersenEdgeIdx_outer]; fin_cases i <;> decide
      · rw [hi, petersenEdgeIdx_inner]; fin_cases i <;> decide
      · rw [hi, petersenEdgeIdx_spoke]; fin_cases i <;> decide
    · have he : e.1 ∈ SimpleGraph.petersenGraph.edgeSet :=
        (Graph.edgeSet_ofSimpleGraph SimpleGraph.petersenGraph).subset e.2
      change |petersenFiveFlow (Graph.ofSimpleGraphEdgeSetEquiv SimpleGraph.petersenGraph e)| < 5
      rw [petersenFiveFlow, Graph.coe_ofSimpleGraphEdgeSetEquiv_apply]
      rcases petersenGraph_edge_cases e.1 he with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi, petersenEdgeIdx_outer]; fin_cases i <;> decide
      · rw [hi, petersenEdgeIdx_inner]; fin_cases i <;> decide
      · rw [hi, petersenEdgeIdx_spoke]; fin_cases i <;> decide
  · intro ⟨o, F, hF⟩
    exact SimpleGraph.not_exists_isIntKFlow_four_petersenGraph
      ⟨o, F ∘ Graph.ofSimpleGraphEdgeSetEquiv SimpleGraph.petersenGraph,
        (isNowhereZeroIntFlow_def _ _ _ _).mp hF⟩

end FlowWitnesses

end SimpleGraph.TutteFlowToolkit
