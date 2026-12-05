module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import TauCeti.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import PaperLib.Combinatorics.Matroid.GraphInvariants
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.Matroid.Map

/-!
# Whitney's Broken-Circuit Theorem for Simple Graphs

This module develops the cycle-matroid bridge for finite simple graphs and proves Whitney's
broken-circuit expansion of the chromatic polynomial together with its principal algebraic and
enumerative corollaries, all under standard Lean axioms.

Given a simple graph `G` on a vertex type `V`, the graphic matroid
`(Graph.ofSimpleGraph G).cycleMatroid` has ground set `G.edgeSet` and rank
`Nat.card V - Nat.card G.ConnectedComponent`. Its characteristic polynomial satisfies
`G.chromaticPolynomial = X ^ c(G) * M(G).charPoly`, which also specializes the Tutte polynomial
via `T_{M(G)}(1 - X, 0)`.

For any linear order `ord : LinearOrder G.edgeSet`, a *broken circuit* is a circuit with its
`ord`-least edge deleted, and a *no-broken-circuit (NBC) set* is a subset of `G.edgeSet`
containing no broken circuit. Pulling back the matroid broken-circuit theorem through the
subtype restriction `M(G).restrictSubtype G.edgeSet` yields Whitney's formula, ordering
independence of NBC counts, strict sign alternation of chromatic coefficients up to the matroid
rank, exact vanishing below the component count, the second coefficient `-|E(G)|`, the exact
multiplicity of `0` as a root, and Stanley's evaluation `|χ_G(-1)| = |Acyc(G)|` as the total
number of NBC sets.

## Main declarations

* `SimpleGraph.TutteFlowToolkit.ofSimpleGraph_componentCount` and
  `SimpleGraph.TutteFlowToolkit.cycleMatroid_rank_eq`: component count and cycle-matroid rank
  of `Graph.ofSimpleGraph G`.
* `SimpleGraph.TutteFlowToolkit.chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_eq_tutte_eval_zero`, and
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_eq_tutte_eval_zero_fintype`: chromatic polynomial
  via the cycle-matroid characteristic and Tutte polynomials.
* `SimpleGraph.TutteFlowToolkit.IsCircuit`, `SimpleGraph.TutteFlowToolkit.IsBrokenCircuit`,
  `SimpleGraph.TutteFlowToolkit.IsNBCSet`, and `SimpleGraph.TutteFlowToolkit.nbcCount`:
  circuits, broken circuits, NBC subsets, and NBC counts on `G.edgeSet` for an arbitrary linear
  order `ord : LinearOrder G.edgeSet`.
* `SimpleGraph.TutteFlowToolkit.whitney_chromaticPoly_nbc_formula`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount`, and
  `SimpleGraph.TutteFlowToolkit.nbcCount_eq_of_linearOrder`: Whitney's broken-circuit theorem
  and order-independence of NBC counts.
* `SimpleGraph.TutteFlowToolkit.nbcCount_pos_of_le_rank`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_coeff_alternating_sign`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_coeff_strict_alternating_sign`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_coeff_eq_zero_of_lt_componentCount`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_natDegree`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_monic`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_secondCoeff_eq_neg_ncard_edges`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_secondCoeff_eq_neg_card_edges`,
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_eval_zero_of_nonempty`, and
  `SimpleGraph.TutteFlowToolkit.chromaticPoly_rootMultiplicity_zero`: sign alternation, degree,
  monicity, edge-count coefficient, and zero root multiplicity.
* `SimpleGraph.TutteFlowToolkit.acyclicOrientations_eq_abs_eval_neg_one`,
  `SimpleGraph.TutteFlowToolkit.acyclicOrientations_eq_neg_one_pow_mul_eval_neg_one`, and
  `SimpleGraph.TutteFlowToolkit.acyclicOrientations_eq_sum_nbcCount`: Stanley's evaluation at
  `-1` and the NBC-count expression for acyclic orientations.
* Concrete witnesses on the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))`.
-/

public section

namespace SimpleGraph.TutteFlowToolkit

open scoped Polynomial Matroid

/-! ### Section 1: Cycle Matroid Bridge for `SimpleGraph` -/

section CycleMatroidBridge

variable {V : Type*}

private lemma ofSimpleGraph_simple (G : SimpleGraph V) : (Graph.ofSimpleGraph G).Simple where
  not_isLoopAt e x h := by
    obtain ⟨rfl, he⟩ := h
    exact G.loopless.irrefl x he
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

private lemma ofSimpleGraph_restrict_eq {G : SimpleGraph V} {A : Set (Sym2 V)}
    (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict A = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A) := by
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Sym2.mem_diagSet]
  constructor
  · rintro ⟨heA, rfl, heG⟩
    exact ⟨rfl, heA, G.not_isDiag_of_mem_edgeSet heG⟩
  · rintro ⟨rfl, heA, -⟩
    exact ⟨heA, rfl, hA heA⟩

private lemma ofSimpleGraph_isForest_iff (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).IsForest ↔ H.IsAcyclic := by
  rw [Graph.isForest_def, SimpleGraph.IsAcyclic]
  constructor
  · intro h u p hp
    exact h p.toGraph ((SimpleGraph.Walk.isCycle_toGraph_iff p).mpr hp)
  · intro h u p hp
    exact h p.toSimpleGraph ((Graph.Walk.isCycle_toSimpleGraph_iff p).mpr hp)

/-- The component count of `Graph.ofSimpleGraph G` equals the number of connected components of
`G`. -/
theorem ofSimpleGraph_componentCount (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).componentCount = Nat.card G.ConnectedComponent :=
  Graph.componentCount_ofSimpleGraph G

/-- The rank of the cycle matroid of `Graph.ofSimpleGraph G` equals `|V| - c(G)`. -/
theorem cycleMatroid_rank_eq [Finite V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).cycleMatroid.rank = Nat.card V - Nat.card G.ConnectedComponent := by
  have : Finite (Graph.ofSimpleGraph G).vertexSet := by
    simpa [Graph.vertexSet_ofSimpleGraph] using (inferInstance : Finite (Set.univ : Set V))
  rw [Graph.cycleMatroid_rank_eq, Graph.componentCount_ofSimpleGraph,
    Graph.vertexSet_ofSimpleGraph, Set.ncard_univ]

private lemma cycleMatroid_rk_add_componentCount_fromEdgeSet [Finite V] (G : SimpleGraph V)
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).cycleMatroid.rk A +
      Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent = Nat.card V := by
  have hA' : A ⊆ (Graph.ofSimpleGraph G).edgeSet := by
    rwa [Graph.edgeSet_ofSimpleGraph]
  have hres : ((Graph.ofSimpleGraph G).restrict A).cycleMatroid =
      (Graph.ofSimpleGraph G).cycleMatroid ↾ A := Graph.cycleMatroid_restrict hA'
  rw [ofSimpleGraph_restrict_eq hA] at hres
  have hrk : (Graph.ofSimpleGraph G).cycleMatroid.rk A =
      (Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A)).cycleMatroid.rank := by
    rw [hres, Matroid.rank_def, Matroid.rk_def, Matroid.eRank_restrict]
  have : Finite (Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A)).vertexSet := by
    simpa [Graph.vertexSet_ofSimpleGraph] using (inferInstance : Finite (Set.univ : Set V))
  have hsum := Graph.cycleMatroid_rank_add_componentCount
    (G := Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A))
  rw [Graph.componentCount_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ] at hsum
  omega

private lemma componentCount_add_cycleMatroid_corank [Finite V] (G : SimpleGraph V)
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    Nat.card G.ConnectedComponent + (Graph.ofSimpleGraph G).cycleMatroid.corank A =
      Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent := by
  have h1 := cycleMatroid_rk_add_componentCount_fromEdgeSet G hA
  have : Finite (Graph.ofSimpleGraph G).vertexSet := by
    simpa [Graph.vertexSet_ofSimpleGraph] using (inferInstance : Finite (Set.univ : Set V))
  have h2 := Graph.cycleMatroid_rank_add_componentCount (G := Graph.ofSimpleGraph G)
  rw [Graph.componentCount_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ] at h2
  have h3 := (Graph.ofSimpleGraph G).cycleMatroid.rk_add_corank A
  omega

private def constOnEdgesEquiv (H : SimpleGraph V) (k : ℕ) :
    (H.ConnectedComponent → Fin k) ≃ {f : V → Fin k // ∀ u v, H.Adj u v → f u = f v} where
  toFun g := ⟨fun v ↦ g (H.connectedComponentMk v),
    fun _ _ huv ↦ congrArg g (SimpleGraph.ConnectedComponent.sound huv.reachable)⟩
  invFun f c := SimpleGraph.ConnectedComponent.lift f.1 (fun _ _ p _ ↦ by
    clear ‹_›
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact (f.2 a b hab).trans ih) c
  left_inv g := by
    funext c
    refine SimpleGraph.ConnectedComponent.ind (fun v ↦ rfl) c
  right_inv f := Subtype.ext (funext fun _ ↦ rfl)

private lemma card_constOnEdges [Finite V] (H : SimpleGraph V) (k : ℕ) :
    Nat.card {f : V → Fin k // ∀ u v, H.Adj u v → f u = f v} =
      k ^ Nat.card H.ConnectedComponent := by
  have hcard : Nat.card {f : V → Fin k // ∀ u v, H.Adj u v → f u = f v} =
      Nat.card (H.ConnectedComponent → Fin k) :=
    Nat.card_congr (constOnEdgesEquiv H k).symm
  rw [hcard, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
    have hbin : ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (1 : ℤ) ^ (s.card - t.card) =
        (-1 + 1 : ℤ) ^ s.card := by
      rw [Finset.sum_powerset_apply_card (f := fun k ↦ (-1 : ℤ) ^ k * (1 : ℤ) ^ (s.card - k)),
        add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hzero : (-1 + 1 : ℤ) ^ s.card = 0 := by
      rw [neg_add_cancel, zero_pow hpos.ne']
    simpa only [one_pow, mul_one, hzero] using hbin

private def coloringEquivProper (G : SimpleGraph V) (k : ℕ) :
    G.Coloring (Fin k) ≃ {f : V → Fin k // ∀ u v, G.Adj u v → f u ≠ f v} where
  toFun c := ⟨c, fun _ _ h ↦ c.valid h⟩
  invFun f := SimpleGraph.Coloring.mk f.1 (fun h ↦ f.2 _ _ h)
  left_inv c := by ext v; rfl
  right_inv f := Subtype.ext rfl

/-- The chromatic polynomial of a finite simple graph `G` equals `X ^ c(G)` times the
characteristic polynomial of its cycle matroid `(Graph.ofSimpleGraph G).cycleMatroid`. -/
theorem chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      Polynomial.X ^ Nat.card G.ConnectedComponent *
        (Graph.ofSimpleGraph G).cycleMatroid.charPoly := by
  classical
  have := Fintype.ofFinite V
  symm
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  set M := (Graph.ofSimpleGraph G).cycleMatroid
  have hME : M.E = G.edgeSet := by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph]
  have heval :
      (Polynomial.X ^ Nat.card G.ConnectedComponent * M.charPoly).eval (k : ℤ) =
        ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card *
            (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Matroid.charPoly_def]
    have : Fintype {A : Set (Sym2 V) // A ⊆ M.E} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Polynomial.eval_finsetSum, Finset.mul_sum]
    have hbij :
        ∑ A : {A : Set (Sym2 V) // A ⊆ M.E},
            (k : ℤ) ^ Nat.card G.ConnectedComponent *
              ((-1 : Polynomial ℤ) ^ (A : Set (Sym2 V)).ncard *
                Polynomial.X ^ M.corank (A : Set (Sym2 V))).eval (k : ℤ) =
          ∑ S ∈ G.edgeFinset.powerset,
            (k : ℤ) ^ Nat.card G.ConnectedComponent *
              ((-1 : ℤ) ^ S.card * (k : ℤ) ^ M.corank (S : Set (Sym2 V))) := by
      refine Finset.sum_bij (fun A _ ↦ A.1.toFinset) ?_ ?_ ?_ ?_
      · intro A _
        rw [Finset.mem_powerset]
        intro e he
        rw [Set.mem_toFinset] at he
        rw [SimpleGraph.mem_edgeFinset]
        exact hME ▸ A.2 he
      · intro A₁ _ A₂ _ h
        ext e
        have := Finset.ext_iff.mp h e
        simpa [Set.mem_toFinset] using this
      · intro S hS
        have hSsub : (S : Set (Sym2 V)) ⊆ M.E := by
          rw [hME]
          intro e he
          exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hS he)
        refine ⟨⟨(S : Set (Sym2 V)), hSsub⟩, Finset.mem_univ _, ?_⟩
        ext e
        simp
      · intro A _
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
          Polynomial.eval_one, Polynomial.eval_X]
        have hcard : (A : Set (Sym2 V)).ncard = A.1.toFinset.card := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        have hcoe : ((A.1.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) = A.1 := Set.coe_toFinset _
        rw [hcard, hcoe]
    rw [hbij]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSsub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hS he)
    have hexp := componentCount_add_cycleMatroid_corank G hSsub
    rw [← hexp, pow_add]
    ring
  rw [heval]
  let mono : (V → Fin k) → Finset (Sym2 V) := fun f ↦
    G.edgeFinset.filter fun e ↦ ∃ u v : V, e = s(u, v) ∧ f u = f v
  have hmono_iff : ∀ (S : Finset (Sym2 V)) (f : V → Fin k), S ⊆ G.edgeFinset →
      ((∀ u v, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v → f u = f v) ↔
        S ⊆ mono f) := by
    intro S f hSG
    constructor
    · intro hf e heS
      have heG : e ∈ G.edgeFinset := hSG heS
      refine Finset.mem_filter.mpr ⟨heG, ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
        refine ⟨u, v, rfl, hf u v ?_⟩
        exact ⟨heS, huv.ne⟩
    · intro hsub u v huv
      have heS : s(u, v) ∈ S := huv.1
      obtain ⟨_, a, b, heq, hab⟩ := Finset.mem_filter.mp (hsub heS)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
  have hterm : ∀ S ∈ G.edgeFinset.powerset,
      (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent =
        ∑ f : V → Fin k, if S ⊆ mono f then (1 : ℤ) else 0 := by
    intro S hS
    have hSG : S ⊆ G.edgeFinset := Finset.mem_powerset.mp hS
    rw [← Nat.cast_pow, ← card_constOnEdges (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) k,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : S ⊆ mono f
    · have hf' := (hmono_iff S f hSG).mpr hf
      rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim, ite_eq_left_iff.mpr fun h ↦ (h hf').elim]
      rfl
    · have hf' : ¬ ∀ u v, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v → f u = f v :=
        fun h ↦ hf ((hmono_iff S f hSG).mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hf h).elim, ite_eq_right_iff.mpr fun h ↦ (hf' h).elim]
      rfl
  calc
    ∑ S ∈ G.edgeFinset.powerset,
        (-1 : ℤ) ^ S.card *
          (k : ℤ) ^ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent
      = ∑ S ∈ G.edgeFinset.powerset,
          ∑ f : V → Fin k, (-1 : ℤ) ^ S.card * (if S ⊆ mono f then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hterm S hS, Finset.mul_sum]
    _ = ∑ f : V → Fin k,
          ∑ S ∈ G.edgeFinset.powerset,
            if S ⊆ mono f then (-1 : ℤ) ^ S.card else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ f : V → Fin k, ∑ S ∈ (mono f).powerset, (-1 : ℤ) ^ S.card := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    _ = ∑ f : V → Fin k, if mono f = ∅ then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ sum_powerset_neg_one_pow (mono f)
    _ = (Nat.card (G.Coloring (Fin k)) : ℤ) := by
        have hproper : ∀ f : V → Fin k, mono f = ∅ ↔ ∀ u v, G.Adj u v → f u ≠ f v := by
          intro f
          rw [Finset.eq_empty_iff_forall_notMem]
          constructor
          · intro h u v huv heq
            exact h s(u, v) (Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr huv, u, v, rfl, heq⟩)
          · intro h e he
            obtain ⟨heG, u, v, rfl, heq⟩ := Finset.mem_filter.mp he
            exact h u v (SimpleGraph.mem_edgeFinset.mp heG) heq
        rw [Nat.card_congr (coloringEquivProper G k), Nat.card_eq_fintype_card,
          Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : mono f = ∅
        · have hf' := (hproper f).mp hf
          rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim, ite_eq_left_iff.mpr fun h ↦ (h hf').elim]
          rfl
        · have hf' : ¬ ∀ u v, G.Adj u v → f u ≠ f v := fun h ↦ hf ((hproper f).mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ (hf h).elim, ite_eq_right_iff.mpr fun h ↦ (hf' h).elim]
          rfl

/-- Chromatic-Tutte specialization for a finite simple graph `G`:
`χ_G(X) = (-1)^{|V| - c(G)} X^{c(G)} T_{M(G)}(1 - X, 0)`. -/
theorem chromaticPoly_eq_tutte_eval_zero [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      (-1 : Polynomial ℤ) ^ (Nat.card V - Nat.card G.ConnectedComponent) *
        Polynomial.X ^ Nat.card G.ConnectedComponent *
        MvPolynomial.aeval ![1 - Polynomial.X, 0]
          (Graph.ofSimpleGraph G).cycleMatroid.tuttePoly := by
  have : Finite (Graph.ofSimpleGraph G).edgeSet := by
    change Finite G.edgeSet
    infer_instance
  rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, Matroid.charPoly_eq_aeval_tuttePoly,
    cycleMatroid_rank_eq]
  ring

/-- `Fintype` variant of the chromatic-Tutte specialization for a finite simple graph `G`. -/
theorem chromaticPoly_eq_tutte_eval_zero_fintype [Fintype V] (G : SimpleGraph V) :
    G.chromaticPolynomial =
      (-1 : Polynomial ℤ) ^ (Fintype.card V - Nat.card G.ConnectedComponent) *
        Polynomial.X ^ Nat.card G.ConnectedComponent *
        MvPolynomial.aeval ![1 - Polynomial.X, 0]
          (Graph.ofSimpleGraph G).cycleMatroid.tuttePoly := by
  simpa [Nat.card_eq_fintype_card] using chromaticPoly_eq_tutte_eval_zero G

end CycleMatroidBridge

/-! ### Section 2: Circuits, Broken Circuits, and NBC Sets -/

section BrokenCircuits

variable {V : Type*}

private noncomputable abbrev edgeMatroid (G : SimpleGraph V) : Matroid G.edgeSet :=
  (Graph.ofSimpleGraph G).cycleMatroid.restrictSubtype G.edgeSet

private lemma edgeMatroid_ground_mem {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ (Graph.ofSimpleGraph G).cycleMatroid.E) : e ∈ G.edgeSet := by
  rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph] at he
  exact he

private lemma edgeMatroid_ground_mem_of_edge {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : e ∈ (Graph.ofSimpleGraph G).cycleMatroid.E := by
  rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph]
  exact he

private noncomputable def edgeMatroidIso (G : SimpleGraph V) :
    (edgeMatroid G).Iso (Graph.ofSimpleGraph G).cycleMatroid :=
  Matroid.Iso.ofForallIndep
    { toFun := fun e ↦ ⟨e.1.1, edgeMatroid_ground_mem_of_edge e.1.2⟩
      invFun := fun e ↦ ⟨⟨e.1, edgeMatroid_ground_mem e.2⟩, by simp [edgeMatroid]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun I ↦ by
      rw [Matroid.restrictSubtype_indep_iff]
      refine iff_of_eq (congrArg (Graph.ofSimpleGraph G).cycleMatroid.Indep ?_)
      ext x
      simp)

private lemma edgeMatroid_iso_image (G : SimpleGraph V) (S : Set G.edgeSet) :
    (edgeMatroidIso G).image S = Subtype.val '' S := by
  ext x
  rw [Matroid.Iso.image_def]
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, ⟨z, hzS, hzy⟩, rfl⟩
    refine ⟨z.1, hzS, ?_⟩
    have hval : (y : Sym2 V) = (z.1 : Sym2 V) := by
      have := congrArg Subtype.val hzy
      simpa [edgeMatroidIso] using this.symm
    exact hval.symm
  · rintro ⟨e, heS, rfl⟩
    refine ⟨⟨e.1, edgeMatroid_ground_mem_of_edge e.2⟩,
      ⟨⟨e, by simp [edgeMatroid]⟩, heS, ?_⟩, rfl⟩
    ext
    rfl

private lemma edgeMatroid_loopless (G : SimpleGraph V) : (edgeMatroid G).Loopless := by
  have : (Graph.ofSimpleGraph G).Simple := ofSimpleGraph_simple G
  have hL : (Graph.ofSimpleGraph G).cycleMatroid.Loopless := inferInstance
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e _ he
  have h1 : (edgeMatroid G).IsCircuit {e} := he.isCircuit
  have h2 : (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit ((edgeMatroidIso G).image {e}) :=
    ((edgeMatroidIso G).isCircuit_image_iff (by simp [edgeMatroid])).mpr h1
  rw [edgeMatroid_iso_image, Set.image_singleton] at h2
  exact Matroid.loopless_iff_forall_not_isLoop.mp hL e.1
    (edgeMatroid_ground_mem_of_edge e.2) (Matroid.singleton_isCircuit.mp h2)

private lemma edgeMatroid_finite [Finite V] (G : SimpleGraph V) : (edgeMatroid G).Finite := by
  refine ⟨?_⟩
  rw [edgeMatroid, Matroid.restrictSubtype_ground]
  exact Set.toFinite Set.univ

/-- A subset `C` of `G.edgeSet` is a circuit of `G` if its image in `Sym2 V` is a circuit of the
cycle matroid `(Graph.ofSimpleGraph G).cycleMatroid`. -/
def IsCircuit (G : SimpleGraph V) (C : Set G.edgeSet) : Prop :=
  (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit (Subtype.val '' C)

/-- Definitional equation for `IsCircuit`. -/
theorem isCircuit_def (G : SimpleGraph V) (C : Set G.edgeSet) :
    IsCircuit G C = (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit (Subtype.val '' C) := by rfl

/-- Characterization of `IsCircuit` in terms of the cycle matroid. -/
@[simp, grind =]
theorem isCircuit_iff (G : SimpleGraph V) (C : Set G.edgeSet) :
    IsCircuit G C ↔ (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit (Subtype.val '' C) := by rfl

private lemma edgeMatroid_isCircuit_iff (G : SimpleGraph V) (C : Set G.edgeSet) :
    (edgeMatroid G).IsCircuit C ↔ IsCircuit G C := by
  rw [isCircuit_iff, ← edgeMatroid_iso_image G C,
    (edgeMatroidIso G).isCircuit_image_iff (by simp [edgeMatroid])]

/-- A subset `C ⊆ G.edgeSet` is a circuit of `G` if and only if its edges are the edge set of a
cycle walk in `G`. -/
theorem isCircuit_iff_exists_isCycle (G : SimpleGraph V) (C : Set G.edgeSet) :
    IsCircuit G C ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ {e : Sym2 V | e ∈ p.edges} = Subtype.val '' C := by
  rw [isCircuit_iff, Graph.cycleMatroid_isCircuit_iff]
  constructor
  · rintro ⟨u, -, p, hp, hpe⟩
    refine ⟨u, p.toSimpleGraph, (Graph.Walk.isCycle_toSimpleGraph_iff p).mpr hp, ?_⟩
    simpa [Graph.Walk.edges_toSimpleGraph] using hpe
  · rintro ⟨u, p, hp, hpe⟩
    refine ⟨u, trivial, p.toGraph, (SimpleGraph.Walk.isCycle_toGraph_iff p).mpr hp, ?_⟩
    simpa [SimpleGraph.Walk.edges_toGraph] using hpe

/-- Every circuit of a simple graph is finite. -/
theorem IsCircuit.finite {G : SimpleGraph V} {C : Set G.edgeSet} (hC : IsCircuit G C) :
    C.Finite := by
  have hfin : (Subtype.val '' C).Finite := (isCircuit_iff G C).mp hC |>.finite
  exact hfin.of_finite_image Subtype.val_injective.injOn

private lemma edgeMatroid_finitary (G : SimpleGraph V) : (edgeMatroid G).Finitary :=
  Matroid.finitary_iff_forall_isCircuit_finite.mpr fun _ hC ↦
    ((edgeMatroid_isCircuit_iff G _).mp hC).finite

/-- Every circuit of a simple graph has at least `3` edges. -/
theorem IsCircuit.three_le_ncard {G : SimpleGraph V} {C : Set G.edgeSet} (hC : IsCircuit G C) :
    3 ≤ C.ncard := by
  have : (Graph.ofSimpleGraph G).Simple := ofSimpleGraph_simple G
  have hsimple : (Graph.ofSimpleGraph G).cycleMatroid.Simple := inferInstance
  have hgirth : (3 : ℕ∞) ≤ (Graph.ofSimpleGraph G).cycleMatroid.girth :=
    PaperLib.Matroid.simple_iff_three_le_girth.mp hsimple
  have hC' : (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit (Subtype.val '' C) :=
    (isCircuit_iff G C).mp hC
  have hle : (Graph.ofSimpleGraph G).cycleMatroid.girth ≤ (Subtype.val '' C).encard :=
    Matroid.girth_le_of_isCircuit hC'
  have h3 : (3 : ℕ∞) ≤ (Subtype.val '' C).encard := hgirth.trans hle
  have hfin : (Subtype.val '' C).Finite := hC'.finite
  rw [← hfin.cast_ncard_eq, Set.ncard_image_of_injective C Subtype.val_injective] at h3
  exact Nat.cast_le.mp h3

/-- A subset `B` of `G.edgeSet` is a broken circuit of `(G, ord)` if `B = C \ {e}` for some
circuit `C` of `G` with `ord`-least edge `e`. -/
def IsBrokenCircuit (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (B : Set G.edgeSet) : Prop :=
  ∃ C e, IsCircuit G C ∧ @IsLeast _ ord.toLE C e ∧ B = C \ {e}

/-- Definitional equation for `IsBrokenCircuit`. -/
theorem isBrokenCircuit_def (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    (B : Set G.edgeSet) :
    IsBrokenCircuit G ord B =
      (∃ C e, IsCircuit G C ∧ @IsLeast _ ord.toLE C e ∧ B = C \ {e}) := by rfl

/-- Characterization of `IsBrokenCircuit`. -/
@[simp, grind =]
theorem isBrokenCircuit_iff (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    (B : Set G.edgeSet) :
    IsBrokenCircuit G ord B ↔
      ∃ C e, IsCircuit G C ∧ @IsLeast _ ord.toLE C e ∧ B = C \ {e} := by rfl

private lemma edgeMatroid_isBrokenCircuit_iff (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    (B : Set G.edgeSet) :
    @Matroid.IsBrokenCircuit G.edgeSet ord (edgeMatroid G) B ↔ IsBrokenCircuit G ord B := by
  let _ : LinearOrder G.edgeSet := ord
  rw [Matroid.isBrokenCircuit_def, isBrokenCircuit_iff]
  simp_rw [edgeMatroid_isCircuit_iff]

/-- Every broken circuit of a simple graph has at least `2` edges. -/
theorem IsBrokenCircuit.two_le_ncard {G : SimpleGraph V} {ord : LinearOrder G.edgeSet}
    {B : Set G.edgeSet} (hB : IsBrokenCircuit G ord B) : 2 ≤ B.ncard := by
  obtain ⟨C, e, hC, he, rfl⟩ := (isBrokenCircuit_iff G ord B).mp hB
  have h3 := hC.three_le_ncard
  have hdiff := Set.ncard_sdiff_singleton_of_mem he.1
  omega

/-- A subset `I` of `G.edgeSet` is no-broken-circuit (NBC) for `(G, ord)` if it contains no
broken circuit of `(G, ord)`. -/
def IsNBCSet (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (I : Set G.edgeSet) : Prop :=
  ∀ ⦃B : Set G.edgeSet⦄, IsBrokenCircuit G ord B → ¬ B ⊆ I

/-- Definitional equation for `IsNBCSet`. -/
theorem isNBCSet_def (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (I : Set G.edgeSet) :
    IsNBCSet G ord I = (∀ ⦃B : Set G.edgeSet⦄, IsBrokenCircuit G ord B → ¬ B ⊆ I) := by rfl

/-- Characterization of `IsNBCSet`. -/
@[grind =]
theorem isNBCSet_iff (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (I : Set G.edgeSet) :
    IsNBCSet G ord I ↔ ∀ ⦃B : Set G.edgeSet⦄, IsBrokenCircuit G ord B → ¬ B ⊆ I := by rfl

private lemma edgeMatroid_isNBC_iff (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    (I : Set G.edgeSet) :
    @Matroid.IsNBC G.edgeSet ord (edgeMatroid G) I ↔ IsNBCSet G ord I := by
  let _ : LinearOrder G.edgeSet := ord
  rw [Matroid.isNBC_def, isNBCSet_iff, edgeMatroid, Matroid.restrictSubtype_ground,
    and_iff_right (Set.subset_univ I)]
  constructor
  · intro h B hB
    exact h ((edgeMatroid_isBrokenCircuit_iff G ord B).mpr hB)
  · intro h B hB
    exact h ((edgeMatroid_isBrokenCircuit_iff G ord B).mp hB)

/-- The empty edge set is always NBC. -/
@[simp]
theorem isNBCSet_empty (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) :
    IsNBCSet G ord ∅ := by
  intro B hB hsub
  have h2 := hB.two_le_ncard
  rw [Set.subset_empty_iff.mp hsub, Set.ncard_empty] at h2
  omega

/-- Every singleton edge set is NBC in a simple graph. -/
@[simp]
theorem isNBCSet_singleton (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (e : G.edgeSet) :
    IsNBCSet G ord {e} := by
  intro B hB hsub
  have h2 := hB.two_le_ncard
  have hle : B.ncard ≤ ({e} : Set G.edgeSet).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton e)
  rw [Set.ncard_singleton] at hle
  omega

/-- Downward hereditary closure of NBC sets. -/
theorem IsNBCSet.subset {G : SimpleGraph V} {ord : LinearOrder G.edgeSet} {I J : Set G.edgeSet}
    (hJ : IsNBCSet G ord J) (hIJ : I ⊆ J) : IsNBCSet G ord I :=
  fun _ hB hBI ↦ hJ hB (hBI.trans hIJ)

/-- Every NBC edge subset forms an acyclic subgraph (a forest) of `G`. -/
theorem IsNBCSet.isAcyclic {G : SimpleGraph V} {ord : LinearOrder G.edgeSet} {I : Set G.edgeSet}
    (hI : IsNBCSet G ord I) : (SimpleGraph.fromEdgeSet (Subtype.val '' I)).IsAcyclic := by
  let _ : LinearOrder G.edgeSet := ord
  have : (edgeMatroid G).Finitary := edgeMatroid_finitary G
  have hnbc : (edgeMatroid G).IsNBC I := (edgeMatroid_isNBC_iff G ord I).mpr hI
  have hind : (edgeMatroid G).Indep I := hnbc.indep
  have hind' : (Graph.ofSimpleGraph G).cycleMatroid.Indep (Subtype.val '' I) := by
    rwa [edgeMatroid, Matroid.restrictSubtype_indep_iff] at hind
  have hfor : ((Graph.ofSimpleGraph G).restrict (Subtype.val '' I)).IsForest :=
    (Graph.cycleMatroid_indep_iff.mp hind').2
  have hsub : (Subtype.val '' I : Set (Sym2 V)) ⊆ G.edgeSet := by
    rintro _ ⟨e, -, rfl⟩
    exact e.2
  rw [ofSimpleGraph_restrict_eq hsub, ofSimpleGraph_isForest_iff] at hfor
  exact hfor

/-- The number of `k`-element NBC subsets of `(G, ord)`. -/
noncomputable def nbcCount (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (k : ℕ) : ℕ :=
  {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = k}.ncard

/-- Definitional equation for `nbcCount`. -/
theorem nbcCount_def (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) (k : ℕ) :
    nbcCount G ord k = {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = k}.ncard := by rfl

/-- There is a unique `0`-element NBC set in a finite simple graph, namely `∅`. -/
theorem nbcCount_zero [Finite V] (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) :
    nbcCount G ord 0 = 1 := by
  rw [nbcCount_def]
  have hset : {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = 0} = {∅} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hcard⟩
      exact (Set.ncard_eq_zero (Set.toFinite I)).mp hcard
    · rintro rfl
      exact ⟨isNBCSet_empty G ord, Set.ncard_empty _⟩
  rw [hset, Set.ncard_singleton]

/-- The number of `1`-element NBC sets of a simple graph equals the number of edges. -/
theorem nbcCount_one (G : SimpleGraph V) (ord : LinearOrder G.edgeSet) :
    nbcCount G ord 1 = G.edgeSet.ncard := by
  rw [nbcCount_def]
  have hbij : Set.BijOn (fun e : G.edgeSet ↦ ({e} : Set G.edgeSet)) Set.univ
      {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = 1} := by
    refine ⟨?_, ?_, ?_⟩
    · intro e _
      exact ⟨isNBCSet_singleton G ord e, Set.ncard_singleton e⟩
    · intro e₁ _ e₂ _ h
      exact Set.singleton_eq_singleton_iff.mp h
    · intro I ⟨_, hcard⟩
      obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hcard
      exact ⟨e, Set.mem_univ e, rfl⟩
  rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_coe_set_eq]

/-- Every NBC set has cardinality at most the cycle-matroid rank `|V| - c(G)`, so `nbcCount`
vanishes strictly above the rank. -/
theorem nbcCount_eq_zero_of_rank_lt [Finite V] (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    {k : ℕ} (hk : Nat.card V - Nat.card G.ConnectedComponent < k) :
    nbcCount G ord k = 0 := by
  let _ : LinearOrder G.edgeSet := ord
  have : (edgeMatroid G).Finite := edgeMatroid_finite G
  rw [nbcCount_def]
  have hemp : {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = k} = ∅ := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hI hcard
    have hind : (edgeMatroid G).Indep I := ((edgeMatroid_isNBC_iff G ord I).mpr hI).indep
    have hle : I.ncard ≤ (edgeMatroid G).rank := by
      rw [← hind.rk_eq_ncard]
      exact (edgeMatroid G).rk_le_rank I
    rw [(edgeMatroidIso G).rank_eq, cycleMatroid_rank_eq] at hle
    omega
  rw [hemp, Set.ncard_empty]

end BrokenCircuits

/-! ### Section 3: Whitney's Broken-Circuit Theorem & Ordering Independence -/

section WhitneyTheorem

variable {V : Type*}

/-- **Whitney's Broken-Circuit Theorem** for a finite simple graph `G` with an arbitrary linear
order `ord` on its edge set:
`χ_G(X) = ∑_{k=0}^{|V|} (-1)^k · nbc_k(G, ord) · X^{|V| - k}`. -/
theorem whitney_chromaticPoly_nbc_formula [Fintype V] (G : SimpleGraph V)
    (ord : LinearOrder G.edgeSet) :
    G.chromaticPolynomial =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        (-1 : Polynomial ℤ) ^ k * (nbcCount G ord k : Polynomial ℤ) *
          Polynomial.X ^ (Fintype.card V - k) := by
  classical
  let _ : LinearOrder G.edgeSet := ord
  have : (edgeMatroid G).Finite := edgeMatroid_finite G
  rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, ← (edgeMatroidIso G).charPoly_eq,
    Matroid.charPoly_eq_finsum_isNBC]
  have : Fintype {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  have hrank : (edgeMatroid G).rank = Fintype.card V - Nat.card G.ConnectedComponent := by
    rw [(edgeMatroidIso G).rank_eq, cycleMatroid_rank_eq, Nat.card_eq_fintype_card]
  have hcc_le : Nat.card G.ConnectedComponent ≤ Fintype.card V := by
    have : Finite (Graph.ofSimpleGraph G).vertexSet := by
      simpa [Graph.vertexSet_ofSimpleGraph] using (inferInstance : Finite (Set.univ : Set V))
    have h := Graph.componentCount_le_ncard_vertexSet (G := Graph.ofSimpleGraph G)
    rw [Graph.componentCount_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
      Nat.card_eq_fintype_card (α := V)] at h
    exact h
  have hrew :
      ∑ I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I},
          Polynomial.X ^ Nat.card G.ConnectedComponent *
            ((-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
              Polynomial.X ^ ((edgeMatroid G).rank - (I : Set G.edgeSet).ncard)) =
        ∑ I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I},
          (-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
            Polynomial.X ^ (Fintype.card V - (I : Set G.edgeSet).ncard) := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hle : (I : Set G.edgeSet).ncard ≤ (edgeMatroid G).rank := by
      rw [← I.2.indep.rk_eq_ncard]
      exact (edgeMatroid G).rk_le_rank I.1
    have hexp : Nat.card G.ConnectedComponent +
        ((edgeMatroid G).rank - (I : Set G.edgeSet).ncard) =
        Fintype.card V - (I : Set G.edgeSet).ncard := by
      omega
    calc
      Polynomial.X ^ Nat.card G.ConnectedComponent *
          ((-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
            Polynomial.X ^ ((edgeMatroid G).rank - (I : Set G.edgeSet).ncard))
        = (-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
            (Polynomial.X ^ Nat.card G.ConnectedComponent *
              Polynomial.X ^ ((edgeMatroid G).rank - (I : Set G.edgeSet).ncard)) := by ring
      _ = (-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
            Polynomial.X ^ (Fintype.card V - (I : Set G.edgeSet).ncard) := by
          rw [← pow_add, hexp]
  rw [hrew]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset {I : Set G.edgeSet // (edgeMatroid G).IsNBC I}))
    (t := Finset.range (Fintype.card V + 1))
    (g := fun I ↦ (I : Set G.edgeSet).ncard)
    (fun I _ ↦ by
      rw [Finset.mem_range]
      have hle : (I : Set G.edgeSet).ncard ≤ (edgeMatroid G).rank := by
        rw [← I.2.indep.rk_eq_ncard]
        exact (edgeMatroid G).rk_le_rank I.1
      omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ I ∈ Finset.univ.filter (fun I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} ↦
          (I : Set G.edgeSet).ncard = k),
        (-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
          Polynomial.X ^ (Fintype.card V - (I : Set G.edgeSet).ncard) =
        ((Finset.univ.filter (fun I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} ↦
            (I : Set G.edgeSet).ncard = k)).card : Polynomial ℤ) *
          ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (Fintype.card V - k)) := by
    have h1 :
        ∑ I ∈ Finset.univ.filter (fun I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} ↦
            (I : Set G.edgeSet).ncard = k),
          (-1 : Polynomial ℤ) ^ (I : Set G.edgeSet).ncard *
            Polynomial.X ^ (Fintype.card V - (I : Set G.edgeSet).ncard) =
          ∑ _I ∈ Finset.univ.filter (fun I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} ↦
              (I : Set G.edgeSet).ncard = k),
            ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (Fintype.card V - k)) :=
      Finset.sum_congr rfl fun I hI ↦ by
        rw [(Finset.mem_filter.mp hI).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard :
      (Finset.univ.filter (fun I : {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} ↦
          (I : Set G.edgeSet).ncard = k)).card = nbcCount G ord k := by
    rw [nbcCount_def]
    let fs : Finset {I : Set G.edgeSet // (edgeMatroid G).IsNBC I} :=
      Finset.univ.filter fun I ↦ (I : Set G.edgeSet).ncard = k
    have hbij : Set.BijOn Subtype.val (fs : Set {I : Set G.edgeSet // (edgeMatroid G).IsNBC I})
        {I : Set G.edgeSet | IsNBCSet G ord I ∧ I.ncard = k} := by
      refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
      · intro I hI
        simp only [fs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        exact ⟨(edgeMatroid_isNBC_iff G ord I.1).mp I.2, hI⟩
      · intro I ⟨hI, hIk⟩
        refine ⟨⟨I, (edgeMatroid_isNBC_iff G ord I).mpr hI⟩, ?_, rfl⟩
        simp [fs, hIk]
    change fs.card = _
    rw [← Set.ncard_coe_finset, hbij.ncard_eq]
  rw [hcard]
  ring

/-- The coefficient of `X^{|V| - k}` in `χ_G(X)` is `(-1)^k · nbc_k(G, ord)` for every
`k ≤ |V|`. -/
theorem chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount [Fintype V] (G : SimpleGraph V)
    (ord : LinearOrder G.edgeSet) {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.chromaticPolynomial.coeff (Fintype.card V - k) =
      (-1 : ℤ) ^ k * (nbcCount G ord k : ℤ) := by
  rw [whitney_chromaticPoly_nbc_formula G ord, Polynomial.finsetSum_coeff]
  have hmem : k ∈ Finset.range (Fintype.card V + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · have hmul : ((-1 : Polynomial ℤ) ^ k * (nbcCount G ord k : Polynomial ℤ)) =
        Polynomial.C ((-1 : ℤ) ^ k * (nbcCount G ord k : ℤ)) := by
      simp
    rw [hmul, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · intro j hj hjk
    have hjle : j ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : ((-1 : Polynomial ℤ) ^ j * (nbcCount G ord j : Polynomial ℤ)) =
        Polynomial.C ((-1 : ℤ) ^ j * (nbcCount G ord j : ℤ)) := by
      simp
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    have hne : Fintype.card V - k ≠ Fintype.card V - j := by omega
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  · intro hnot
    exact (hnot hmem).elim

/-- The number `nbcCount G ord k` of `k`-element NBC sets of a finite simple graph `G` is
independent of the chosen linear order on `G.edgeSet`. -/
theorem nbcCount_eq_of_linearOrder [Finite V] (G : SimpleGraph V)
    (ord₁ ord₂ : LinearOrder G.edgeSet) (k : ℕ) :
    nbcCount G ord₁ k = nbcCount G ord₂ k := by
  have := Fintype.ofFinite V
  by_cases hk : k ≤ Fintype.card V
  · have h1 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount G ord₁ hk
    have h2 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount G ord₂ hk
    have heq : (-1 : ℤ) ^ k * (nbcCount G ord₁ k : ℤ) =
        (-1 : ℤ) ^ k * (nbcCount G ord₂ k : ℤ) := h1.symm.trans h2
    have hmul := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ k * x) heq
    have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← mul_pow]
      simp
    simp only [← mul_assoc, hsq, one_mul, Nat.cast_inj] at hmul
    exact hmul
  · have hlt : Nat.card V - Nat.card G.ConnectedComponent < k := by
      rw [Nat.card_eq_fintype_card]
      omega
    rw [nbcCount_eq_zero_of_rank_lt G ord₁ hlt, nbcCount_eq_zero_of_rank_lt G ord₂ hlt]

end WhitneyTheorem

/-! ### Section 4: Sign Alternation, Degree, Monicity, Zero Multiplicity & Stanley Evaluation -/

section Corollaries

variable {V : Type*}

private lemma exists_isGreatest_of_finite {α : Type*} [LinearOrder α] {s : Set α}
    (hs : s.Finite) (hne : s.Nonempty) : ∃ x, IsGreatest s x :=
  ⟨hs.toFinset.max' (hs.toFinset_nonempty.mpr hne), by
    simpa [hs.coe_toFinset] using Finset.isGreatest_max' hs.toFinset (hs.toFinset_nonempty.mpr hne)⟩

private lemma exists_isNBC_ncard_eq_rank {α : Type*} [LinearOrder α]
    (M : Matroid α) [M.Finite] [M.Loopless] :
    ∃ I : Set α, M.IsNBC I ∧ I.ncard = M.rank := by
  suffices h : ∀ n (N : Matroid α) [N.Finite] [N.Loopless], N.E.ncard = n →
      ∃ I : Set α, N.IsNBC I ∧ I.ncard = N.rank from h M.E.ncard M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ hL hcard
    by_cases hE : N.E = ∅
    · refine ⟨∅, Matroid.isNBC_empty_iff_loopless.mpr hL, ?_⟩
      rw [Set.ncard_empty, ← N.rk_ground, hE, N.rk_empty]
    · have hne : N.E.Nonempty := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨e, he⟩ := exists_isGreatest_of_finite N.ground_finite hne
      have hcard_lt : (N ＼ {e}).E.ncard < n := by
        rw [← hcard, Matroid.delete_ground]
        exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he.1) N.ground_finite
      have hLdel : (N ＼ {e}).Loopless := by
        rw [Matroid.loopless_iff_forall_not_isLoop]
        intro x _ hx
        have hx' : N.IsLoop x := (Matroid.delete_isLoop_iff.mp hx).1
        exact Matroid.loopless_iff_forall_not_isLoop.mp hL x hx'.mem_ground hx'
      by_cases hco : N.IsColoop e
      · have hcon_eq : N ／ {e} = N ＼ {e} :=
          N.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hco)
        have hcard_con : (N ／ {e}).E.ncard < n := by rwa [hcon_eq]
        have hLcon : (N ／ {e}).Loopless := by rwa [hcon_eq]
        obtain ⟨J, hJ, hJcard⟩ := ih (N ／ {e}).E.ncard hcard_con (N ／ {e}) rfl
        have hJsub : J ⊆ N.E \ {e} := by
          simpa [Matroid.contract_ground] using hJ.subset_ground
        have heJ : e ∉ J := fun h ↦ (hJsub h).2 rfl
        refine ⟨insert e J,
          (N.isNBC_insert_iff_contractElem_isNBC_of_isGreatest he hJsub).mpr hJ, ?_⟩
        rw [Set.ncard_insert_of_notMem heJ (N.set_finite J (hJsub.trans Set.sdiff_subset)), hJcard]
        exact hco.isNonloop.contractElem_rank_add_one_eq
      · obtain ⟨I, hI, hIcard⟩ := ih (N ＼ {e}).E.ncard hcard_lt (N ＼ {e}) rfl
        have hIsub : I ⊆ N.E \ {e} := by
          simpa [Matroid.delete_ground] using hI.subset_ground
        refine ⟨I, (N.isNBC_deleteElem_iff_of_isGreatest he hIsub).mpr hI, ?_⟩
        rw [hIcard, N.deleteElem_rank_eq_of_not_isColoop hco]

/-- For every `k ≤ |V| - c(G)`, there is at least one `k`-element NBC set in `(G, ord)`. -/
theorem nbcCount_pos_of_le_rank [Finite V] (G : SimpleGraph V) (ord : LinearOrder G.edgeSet)
    {k : ℕ} (hk : k ≤ Nat.card V - Nat.card G.ConnectedComponent) :
    1 ≤ nbcCount G ord k := by
  let _ : LinearOrder G.edgeSet := ord
  have : (edgeMatroid G).Finite := edgeMatroid_finite G
  have : (edgeMatroid G).Loopless := edgeMatroid_loopless G
  obtain ⟨I, hI, hIcard⟩ := exists_isNBC_ncard_eq_rank (edgeMatroid G)
  rw [(edgeMatroidIso G).rank_eq, cycleMatroid_rank_eq] at hIcard
  have hkI : k ≤ I.ncard := hIcard.symm ▸ hk
  obtain ⟨J, hJI, hJcard⟩ := Set.exists_subset_card_eq (s := I) hkI
  have hJ : IsNBCSet G ord J := ((edgeMatroid_isNBC_iff G ord I).mp hI).subset hJI
  rw [nbcCount_def]
  have hmem : J ∈ {S : Set G.edgeSet | IsNBCSet G ord S ∧ S.ncard = k} := ⟨hJ, hJcard⟩
  have hpos : 0 < {S : Set G.edgeSet | IsNBCSet G ord S ∧ S.ncard = k}.ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨J, hmem⟩
  omega

private lemma exists_edgeOrder [Finite V] (G : SimpleGraph V) :
    Nonempty (LinearOrder G.edgeSet) := by
  have := Fintype.ofFinite G.edgeSet
  exact ⟨LinearOrder.lift' (Fintype.equivFin G.edgeSet) (Fintype.equivFin G.edgeSet).injective⟩

/-- The coefficients of the chromatic polynomial alternate in sign:
`0 ≤ (-1)^k · [X^{|V| - k}] χ_G(X)` for all `k ≤ |V|`. -/
theorem chromaticPoly_coeff_alternating_sign [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    0 ≤ (-1 : ℤ) ^ k * G.chromaticPolynomial.coeff (Fintype.card V - k) := by
  obtain ⟨ord⟩ := exists_edgeOrder G
  rw [chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount G ord hk]
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [← mul_assoc, hsq, one_mul]
  exact Nat.cast_nonneg _

/-- The coefficients of the chromatic polynomial alternate strictly in sign up to the
cycle-matroid rank: `0 < (-1)^k · [X^{|V| - k}] χ_G(X)` for all `k ≤ |V| - c(G)`. -/
theorem chromaticPoly_coeff_strict_alternating_sign [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ Fintype.card V - Nat.card G.ConnectedComponent) :
    0 < (-1 : ℤ) ^ k * G.chromaticPolynomial.coeff (Fintype.card V - k) := by
  obtain ⟨ord⟩ := exists_edgeOrder G
  have hkn : k ≤ Fintype.card V := hk.trans (Nat.sub_le _ _)
  rw [chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount G ord hkn]
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [← mul_assoc, hsq, one_mul]
  have hpos : 1 ≤ nbcCount G ord k :=
    nbcCount_pos_of_le_rank G ord (by rwa [Nat.card_eq_fintype_card])
  exact_mod_cast (by omega : 0 < nbcCount G ord k)

/-- All coefficients of `χ_G(X)` of degree strictly below `c(G)` vanish. -/
theorem chromaticPoly_coeff_eq_zero_of_lt_componentCount [Finite V] (G : SimpleGraph V)
    {j : ℕ} (hj : j < Nat.card G.ConnectedComponent) :
    G.chromaticPolynomial.coeff j = 0 := by
  rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hj h).elim

/-- The chromatic polynomial of `G` has degree `|V|`. -/
theorem chromaticPoly_natDegree [Fintype V] (G : SimpleGraph V) :
    G.chromaticPolynomial.natDegree = Fintype.card V :=
  G.natDegree_chromaticPolynomial

/-- The chromatic polynomial of a finite simple graph `G` is monic. -/
theorem chromaticPoly_monic [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial.Monic :=
  G.monic_chromaticPolynomial

/-- The coefficient of `X^{|V| - 1}` in `χ_G(X)` equals `-|E(G)|` (using `Set.ncard`). -/
theorem chromaticPoly_secondCoeff_eq_neg_ncard_edges [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.chromaticPolynomial.coeff (Fintype.card V - 1) = -(G.edgeSet.ncard : ℤ) := by
  obtain ⟨ord⟩ := exists_edgeOrder G
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount G ord h1, nbcCount_one]
  ring

/-- The coefficient of `X^{|V| - 1}` in `χ_G(X)` equals `-|E(G)|` (using `G.edgeFinset.card`). -/
theorem chromaticPoly_secondCoeff_eq_neg_card_edges [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.chromaticPolynomial.coeff (Fintype.card V - 1) = -(G.edgeFinset.card : ℤ) := by
  rw [chromaticPoly_secondCoeff_eq_neg_ncard_edges, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- The chromatic polynomial of any nonempty finite simple graph vanishes at `0`. -/
theorem chromaticPoly_eval_zero_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.chromaticPolynomial.eval 0 = 0 := by
  rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hne : Nonempty G.ConnectedComponent :=
    ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  rw [zero_pow hpos.ne', zero_mul]

/-- The multiplicity of `0` as a root of `χ_G(X)` equals the number of connected components
`c(G)`. -/
theorem chromaticPoly_rootMultiplicity_zero [Finite V] (G : SimpleGraph V) :
    G.chromaticPolynomial.rootMultiplicity 0 = Nat.card G.ConnectedComponent := by
  set c := Nat.card G.ConnectedComponent
  set M := (Graph.ofSimpleGraph G).cycleMatroid
  have hfac : G.chromaticPolynomial = M.charPoly * (Polynomial.X - Polynomial.C 0) ^ c := by
    rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, map_zero, sub_zero, mul_comm]
  have hcoeff : G.chromaticPolynomial.coeff c = M.charPoly.coeff 0 := by
    rw [chromaticPoly_eq_X_pow_mul_cycleMatroid_charPoly, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self]
  have := Fintype.ofFinite V
  have hcc_le : c ≤ Fintype.card V := by
    have : Finite (Graph.ofSimpleGraph G).vertexSet := by
      simpa [Graph.vertexSet_ofSimpleGraph] using (inferInstance : Finite (Set.univ : Set V))
    have h := Graph.componentCount_le_ncard_vertexSet (G := Graph.ofSimpleGraph G)
    rw [Graph.componentCount_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
      Nat.card_eq_fintype_card (α := V)] at h
    exact h
  have heval_ne : M.charPoly.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hcoeff]
    have hstr := chromaticPoly_coeff_strict_alternating_sign G
      (k := Fintype.card V - c) le_rfl
    have hsub : Fintype.card V - (Fintype.card V - c) = c := Nat.sub_sub_self hcc_le
    rw [hsub] at hstr
    intro h0
    rw [h0, mul_zero] at hstr
    exact lt_irrefl 0 hstr
  have hMne : M.charPoly ≠ 0 := fun h0 ↦ heval_ne (by simp [h0])
  have hroot0 : M.charPoly.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ (heval_ne h).elim
  rw [hfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow hMne, hroot0, zero_add]

/-- **Stanley's Acyclic Orientation Theorem (signed form)**:
`|Acyc(G)| = (-1)^{|V|} χ_G(-1)`. -/
theorem acyclicOrientations_eq_neg_one_pow_mul_eval_neg_one [Fintype V] (G : SimpleGraph V) :
    (G.acyclicOrientationCount : ℤ) =
      (-1 : ℤ) ^ Fintype.card V * G.chromaticPolynomial.eval (-1) :=
  G.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one

/-- **Stanley's Acyclic Orientation Theorem (absolute value form)**:
`|Acyc(G)| = |χ_G(-1)|`. -/
theorem acyclicOrientations_eq_abs_eval_neg_one [Finite V] (G : SimpleGraph V) :
    (G.acyclicOrientationCount : ℤ) = |G.chromaticPolynomial.eval (-1)| := by
  have := Fintype.ofFinite V
  have h := acyclicOrientations_eq_neg_one_pow_mul_eval_neg_one G
  have habs : |(G.acyclicOrientationCount : ℤ)| = (G.acyclicOrientationCount : ℤ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [← habs, h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The number of acyclic orientations of a finite simple graph `G` equals the total number of
NBC subsets of `(G, ord)`. -/
theorem acyclicOrientations_eq_sum_nbcCount [Fintype V] (G : SimpleGraph V)
    (ord : LinearOrder G.edgeSet) :
    G.acyclicOrientationCount =
      ∑ k ∈ Finset.range (Fintype.card V + 1), nbcCount G ord k := by
  have h := acyclicOrientations_eq_neg_one_pow_mul_eval_neg_one G
  rw [whitney_chromaticPoly_nbc_formula G ord, Polynomial.eval_finsetSum, Finset.mul_sum] at h
  have hsum :
      ∑ k ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℤ) ^ Fintype.card V *
            Polynomial.eval (-1 : ℤ)
              ((-1 : Polynomial ℤ) ^ k * (nbcCount G ord k : Polynomial ℤ) *
                Polynomial.X ^ (Fintype.card V - k)) =
        ∑ k ∈ Finset.range (Fintype.card V + 1), (nbcCount G ord k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_natCast, Polynomial.eval_X]
    have hpow :
        (-1 : ℤ) ^ Fintype.card V * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (Fintype.card V - k)) = 1 := by
      rw [← pow_add, ← pow_add]
      have heven : Fintype.card V + (k + (Fintype.card V - k)) = 2 * Fintype.card V := by omega
      rw [heven, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ Fintype.card V *
          ((-1 : ℤ) ^ k * (nbcCount G ord k : ℤ) * (-1 : ℤ) ^ (Fintype.card V - k))
        = (-1 : ℤ) ^ Fintype.card V *
            ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (Fintype.card V - k)) * (nbcCount G ord k : ℤ) := by ring
      _ = (nbcCount G ord k : ℤ) := by rw [hpow, one_mul]
  rw [hsum, ← Nat.cast_sum] at h
  exact Nat.cast_injective h

end Corollaries

/-! ### Section 5: Non-Vacuity & Concrete Witnesses on the Triangle `K_3` -/

section TriangleWitness

private def k3Edge01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s((0 : Fin 3), 1), by decide⟩

private def k3Edge02 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s((0 : Fin 3), 2), by decide⟩

private def k3Edge12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s((1 : Fin 3), 2), by decide⟩

private def k3EdgeRank (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : Fin 3 :=
  if e = k3Edge01 then 0 else if e = k3Edge02 then 1 else 2

private lemma k3Edge_eq_or (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    e = k3Edge01 ∨ e = k3Edge02 ∨ e = k3Edge12 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    · exact (he rfl).elim
    · exact Or.inl (Subtype.ext (by simp [k3Edge01]))
    · exact Or.inr (Or.inl (Subtype.ext (by simp [k3Edge02])))
    · exact Or.inl (Subtype.ext (by simp [k3Edge01]))
    · exact (he rfl).elim
    · exact Or.inr (Or.inr (Subtype.ext (by simp [k3Edge12])))
    · exact Or.inr (Or.inl (Subtype.ext (by simp [k3Edge02])))
    · exact Or.inr (Or.inr (Subtype.ext (by simp [k3Edge12])))
    · exact (he rfl).elim

private lemma k3EdgeRank_injective : Function.Injective k3EdgeRank := by
  intro e₁ e₂ h
  rcases k3Edge_eq_or e₁ with rfl | rfl | rfl <;>
    rcases k3Edge_eq_or e₂ with rfl | rfl | rfl <;>
    simp [k3EdgeRank, k3Edge01, k3Edge02, k3Edge12] at h ⊢

/-- Explicit linear order on the edge set of `K_3 = (⊤ : SimpleGraph (Fin 3))` ordering
`s(0, 1) < s(0, 2) < s(1, 2)`. -/
@[instance_reducible]
def k3EdgeOrder : LinearOrder (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  LinearOrder.lift' k3EdgeRank k3EdgeRank_injective

/-- The full edge set of `K_3` is a circuit of `K_3`. -/
theorem isCircuit_univ_top_fin_three :
    IsCircuit (⊤ : SimpleGraph (Fin 3)) Set.univ := by
  rw [isCircuit_iff_exists_isCycle]
  let p : (⊤ : SimpleGraph (Fin 3)).Walk (0 : Fin 3) 0 :=
    SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
          SimpleGraph.Walk.nil))
  refine ⟨0, p, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [p]
    · decide
    · decide
  · ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [p]

private lemma isCircuit_eq_univ_top_fin_three {C : Set (⊤ : SimpleGraph (Fin 3)).edgeSet}
    (hC : IsCircuit (⊤ : SimpleGraph (Fin 3)) C) : C = Set.univ := by
  have h3 := hC.three_le_ncard
  have huniv : (Set.univ : Set (⊤ : SimpleGraph (Fin 3)).edgeSet).ncard = 3 := by
    have hbij : Set.BijOn k3EdgeRank Set.univ Set.univ := by
      refine ⟨fun _ _ ↦ Set.mem_univ _, k3EdgeRank_injective.injOn, fun i _ ↦ ?_⟩
      fin_cases i
      · exact ⟨k3Edge01, Set.mem_univ _, by decide⟩
      · exact ⟨k3Edge02, Set.mem_univ _, by decide⟩
      · exact ⟨k3Edge12, Set.mem_univ _, by decide⟩
    rw [hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ C) (huniv.symm ▸ h3) (Set.toFinite _)

/-- `{s(0, 2), s(1, 2)}` is a broken circuit of `(K_3, k3EdgeOrder)`. -/
theorem isBrokenCircuit_top_fin_three :
    IsBrokenCircuit (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder
      {⟨s((0 : Fin 3), 2), by decide⟩, ⟨s((1 : Fin 3), 2), by decide⟩} := by
  rw [isBrokenCircuit_iff]
  refine ⟨Set.univ, k3Edge01, isCircuit_univ_top_fin_three, ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · intro e _
    change k3EdgeRank k3Edge01 ≤ k3EdgeRank e
    rcases k3Edge_eq_or e with rfl | rfl | rfl <;> decide
  · ext e
    rcases k3Edge_eq_or e with rfl | rfl | rfl <;>
      simp [k3Edge01, k3Edge02, k3Edge12]

/-- `{s(0, 1), s(0, 2)}` is an NBC set of `(K_3, k3EdgeOrder)`. -/
theorem isNBCSet_pair_top_fin_three :
    IsNBCSet (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder
      {⟨s((0 : Fin 3), 1), by decide⟩, ⟨s((0 : Fin 3), 2), by decide⟩} := by
  intro B hB hsub
  obtain ⟨C, e, hC, he, rfl⟩ := (isBrokenCircuit_iff _ _ _).mp hB
  obtain rfl : C = Set.univ := isCircuit_eq_univ_top_fin_three hC
  have he01 : e = k3Edge01 := by
    have hle : k3EdgeRank e ≤ k3EdgeRank k3Edge01 := he.2 (Set.mem_univ k3Edge01)
    rcases k3Edge_eq_or e with rfl | rfl | rfl
    · rfl
    · exfalso; revert hle; decide
    · exfalso; revert hle; decide
  subst he01
  have h12 : k3Edge12 ∈ (Set.univ \ {k3Edge01} : Set (⊤ : SimpleGraph (Fin 3)).edgeSet) := by
    refine ⟨Set.mem_univ _, ?_⟩
    simp [k3Edge01, k3Edge12]
  have hmem := hsub h12
  simp [k3Edge12] at hmem

/-- The broken circuit `{s(0, 2), s(1, 2)}` is not an NBC set of `(K_3, k3EdgeOrder)`. -/
theorem not_isNBCSet_brokenCircuit_top_fin_three :
    ¬ IsNBCSet (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder
      {⟨s((0 : Fin 3), 2), by decide⟩, ⟨s((1 : Fin 3), 2), by decide⟩} :=
  fun h ↦ h isBrokenCircuit_top_fin_three subset_rfl

/-- Exact NBC counts for the triangle `K_3` under `k3EdgeOrder`: `(1, 3, 2, 0)`. -/
theorem nbcCount_top_fin_three :
    nbcCount (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder 0 = 1 ∧
      nbcCount (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder 1 = 3 ∧
      nbcCount (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder 2 = 2 ∧
      nbcCount (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder 3 = 0 := by
  have hpoly : (⊤ : SimpleGraph (Fin 3)).chromaticPolynomial =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
    rw [SimpleGraph.chromaticPolynomial_top_fin_three]
    ring
  have h0 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount
    (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder (k := 0) (by decide)
  have h1 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount
    (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder (k := 1) (by decide)
  have h2 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount
    (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder (k := 2) (by decide)
  have h3 := chromaticPoly_coeff_eq_neg_one_pow_mul_nbcCount
    (⊤ : SimpleGraph (Fin 3)) k3EdgeOrder (k := 3) (by decide)
  rw [hpoly] at h0 h1 h2 h3
  simp only [Fintype.card_fin, Nat.sub_zero, pow_zero, one_mul, pow_one] at h0 h1 h2 h3
  have hc3 : (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℤ).coeff 3 =
      1 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc2 : (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℤ).coeff 2 =
      -3 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc1 : (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℤ).coeff 1 =
      2 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc0 : (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℤ).coeff 0 =
      0 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hc3] at h0
  rw [show (3 - 1 : ℕ) = 2 by rfl, hc2] at h1
  rw [show (3 - 2 : ℕ) = 1 by rfl, hc1] at h2
  rw [show (3 - 3 : ℕ) = 0 by rfl, hc0] at h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Explicit chromatic polynomial and acyclic orientation count of `K_3`. -/
theorem chromaticPoly_and_acyclicOrientations_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).chromaticPolynomial =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ∧
      (⊤ : SimpleGraph (Fin 3)).acyclicOrientationCount = 6 := by
  refine ⟨?_, SimpleGraph.acyclicOrientationCount_top_fin_three⟩
  rw [SimpleGraph.chromaticPolynomial_top_fin_three]
  ring

end TriangleWitness

end SimpleGraph.TutteFlowToolkit
