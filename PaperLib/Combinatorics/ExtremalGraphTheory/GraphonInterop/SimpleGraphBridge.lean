module

public import PaperLib.Combinatorics.DenseGraphLimits.Operations
public import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Density
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Simple Graphs, Adjacency Matrices, Step-Graphons, and Measure-Preserving Graphon Bridges

This module builds the canonical cross-stack interoperability bridge between finite simple graphs
(`SimpleGraph`), real `{0, 1}` adjacency matrices (`SimpleGraph.adjMatrix ℝ`), discrete matrix
graphons (`TauCeti.DenseGraphLimits.Graphon.ofMatrix`), measurable partition step-graphons
(`TauCeti.DenseGraphLimits.stepGraphon`), and unit-interval graphon embeddings
(`TauCeti.DenseGraphLimits.finiteGraphGraphon`), proved completely under standard Lean axioms:

1. **Discrete Matrix & Unit-Interval Graphon Embeddings**
   (`adjMatrixIcc`, `simpleGraphOfMatrix`, `simpleGraphToGraphon`):
   embeds any `SimpleGraph V` on a countable discrete probability carrier `(V, ν)` via its
   `{0, 1}` adjacency matrix into `Graphon V ν`, embeds any `SimpleGraph (Fin n)` into
   `Graphon I volume`, proves strict injectivity `Function.Injective simpleGraphToGraphon` for all
   `n : ℕ`, and establishes zero cut distance between the discrete-carrier and unit-interval
   representations via `measurePreserving_cellFin`.
2. **Symmetric `[0, 1]` Block Matrix ↔ Step-Graphon Equivalence** (`stepGraphon_adjMatrix_equiv`):
   constructs the canonical equivalence between symmetric `[0, 1]`-valued `P.parts × P.parts`
   matrices and `P`-constant graphons on any probability space `(Ω, μ)` and measurable finite
   partition `P`, and specializes it to `simpleGraphToGraphon` over the `n`-cell equipartition.
3. **Edge-Density, Bipartite Rectangle, and Degree-Profile Identities**
   (`edgeDensity_eq_graphonIntegral`, `rectIntegral_simpleGraphOfMatrix_eq_edgeDensity`,
   `degree_simpleGraphToGraphon_cellFin`, `isRegularOf_simpleGraphToGraphon_iff`):
   bridges double integrals, `K₂` homomorphism densities, rectangle integrals, and `Graphon.degree`
   to `G.edgeFinset.card`, `G.edgeDensity A B`, `G.degree`, and `G.IsRegularOfDegree`.
4. **Complement (`1 - W`), Erdős–Rényi Constant Graphons, and Relabelling Pullbacks**
   (`cutNorm_simpleGraphToGraphon_compl_sub`, `homDensity_const_erdosRenyi`,
   `simpleGraphOfMatrix_comap_perm`, `cutDist_simpleGraphToGraphon_eq_zero_of_iso`):
   proves off-diagonal agreement of `Gᶜ` with `W.compl = 1 - W`, the exact `1 / n` diagonal `L¹`
   and cut-norm discrepancy on `Fin n`, Erdős–Rényi `Graphon.const μ p` identities, and
   measure-preserving pullback invariance under vertex permutations and graph isomorphisms.
5. **Non-Vacuity Witnesses**: explicit evaluations on `K₃` (`⊤ : SimpleGraph (Fin 3)`) and `P₃`
   (`pathGraph 3`).

## Main declarations

- `SimpleGraph.GraphonInterop.adjMatrixIcc`, `SimpleGraph.GraphonInterop.simpleGraphOfMatrix`,
  `SimpleGraph.GraphonInterop.simpleGraphToGraphon`,
  `SimpleGraph.GraphonInterop.simpleGraphToGraphon_injective`.
- `SimpleGraph.GraphonInterop.stepGraphonAdjMatrixEquiv`,
  `SimpleGraph.GraphonInterop.stepGraphon_adjMatrix_equiv`.
- `SimpleGraph.GraphonInterop.edgeDensity_eq_graphonIntegral`,
  `SimpleGraph.GraphonInterop.rectIntegral_simpleGraphOfMatrix_eq_edgeDensity`,
  `SimpleGraph.GraphonInterop.degree_simpleGraphToGraphon_cellFin`,
  `SimpleGraph.GraphonInterop.isRegularOf_simpleGraphToGraphon_iff`.
- `SimpleGraph.GraphonInterop.cutNorm_simpleGraphToGraphon_compl_sub`,
  `SimpleGraph.GraphonInterop.homDensity_const_erdosRenyi`,
  `SimpleGraph.GraphonInterop.simpleGraphOfMatrix_comap_perm`,
  `SimpleGraph.GraphonInterop.cutDist_simpleGraphToGraphon_eq_zero_of_iso`.
- `SimpleGraph.GraphonInterop.witness_completeGraph_fin_three_bridge`,
  `SimpleGraph.GraphonInterop.witness_pathGraph_three_bridge`.

## References

- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §§7.1–7.3,
  §8.2, §9.2.
- S. Janson, *Graphons, cut norm and distance, couplings and rearrangements*, NYJM Monographs 4
  (2013), §§4–7.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped BigOperators ENNReal unitInterval

namespace SimpleGraph.GraphonInterop

/-! ### 1. Adjacency-Matrix Kernels and Functorial Finite-Graph-to-Graphon Embeddings -/

section Embeddings

/-- The `[0, 1]`-valued adjacency entry `(u, v) ↦ 1_{u ~ v}` of a simple graph `G`. -/
def adjMatrixIcc {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Set.Icc (0 : ℝ) 1 :=
  if G.Adj u v then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

/-- Definitional formula for `adjMatrixIcc`. -/
theorem adjMatrixIcc_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjMatrixIcc G u v =
      if G.Adj u v then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩ := by
  rfl

/-- Coercing `adjMatrixIcc G u v` to `ℝ` yields the `{0, 1}` adjacency indicator. -/
@[simp, grind =]
theorem coe_adjMatrixIcc {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (adjMatrixIcc G u v : ℝ) = if G.Adj u v then 1 else 0 := by
  rw [adjMatrixIcc_def]
  split_ifs <;> rfl

/-- Coercing `adjMatrixIcc G u v` to `ℝ` agrees with `G.adjMatrix ℝ u v`. -/
theorem adjMatrixIcc_eq_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (adjMatrixIcc G u v : ℝ) = G.adjMatrix ℝ u v := by
  rw [coe_adjMatrixIcc, SimpleGraph.adjMatrix_apply]

/-- Symmetry of the `[0, 1]`-valued adjacency kernel `adjMatrixIcc G`. -/
theorem adjMatrixIcc_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjMatrixIcc G u v = adjMatrixIcc G v u := by
  apply Subtype.ext
  simp [G.adj_comm]

/-- Canonical discrete-carrier graphon `Graphon V ν` attached to `G : SimpleGraph V` on any
countable discrete probability space `(V, ν)` via `Graphon.ofMatrix`. -/
def simpleGraphOfMatrix {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (ν : Measure V) [IsProbabilityMeasure ν] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Graphon V ν :=
  Graphon.ofMatrix ν (adjMatrixIcc G) (adjMatrixIcc_symm G)

/-- Definitional unfolding of `simpleGraphOfMatrix` via `Graphon.ofMatrix`. -/
theorem simpleGraphOfMatrix_def {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    simpleGraphOfMatrix ν G = Graphon.ofMatrix ν (adjMatrixIcc G) (adjMatrixIcc_symm G) := by
  rfl

/-- Evaluating `simpleGraphOfMatrix ν G` at `(u, v)` yields `if G.Adj u v then 1 else 0`. -/
@[simp, grind =]
theorem simpleGraphOfMatrix_apply {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    simpleGraphOfMatrix ν G u v = if G.Adj u v then 1 else 0 := by
  simp [simpleGraphOfMatrix_def]

/-- Pointwise agreement between `simpleGraphOfMatrix ν G` and the real adjacency matrix
`G.adjMatrix ℝ`. -/
theorem simpleGraphOfMatrix_eq_adjMatrix {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    simpleGraphOfMatrix ν G u v = G.adjMatrix ℝ u v := by
  rw [simpleGraphOfMatrix_apply, SimpleGraph.adjMatrix_apply]

/-- The edgeless graph `⊥` maps under `simpleGraphOfMatrix` to the constant-zero graphon. -/
@[simp]
theorem simpleGraphOfMatrix_bot {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] :
    simpleGraphOfMatrix ν (⊥ : SimpleGraph V) = Graphon.const ν 0 := by
  ext u v
  simp

/-- On `(Fin n, uniformOn Set.univ)` (`[NeZero n]`), `simpleGraphOfMatrix` coincides identically
with `TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin`. -/
theorem simpleGraphOfMatrix_fin_eq_finiteGraphGraphonOnFin {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    simpleGraphOfMatrix (uniformOn Set.univ) G = finiteGraphGraphonOnFin G := by
  ext i j
  rw [simpleGraphOfMatrix_apply, finiteGraphGraphonOnFin_apply]
  congr 1

/-- Canonical unit-interval graphon `W_G : Graphon I volume` of a finite simple graph
`G : SimpleGraph (Fin n)`, total for all `n : ℕ`. -/
def simpleGraphToGraphon {n : ℕ} (G : SimpleGraph (Fin n)) : Graphon I (volume : Measure I) :=
  finiteGraphGraphon G

/-- Definitional unfolding of `simpleGraphToGraphon` as `finiteGraphGraphon`. -/
theorem simpleGraphToGraphon_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    simpleGraphToGraphon G = finiteGraphGraphon G := by
  rfl

/-- Cell-index evaluation of `simpleGraphToGraphon` for arbitrary `n : ℕ`. -/
theorem simpleGraphToGraphon_apply {n : ℕ} (G : SimpleGraph (Fin n)) (x y : I) :
    simpleGraphToGraphon G x y =
      (by classical
          exact if (G.map Fin.valEmbedding).Adj (cellIdx n x) (cellIdx n y) then 1 else 0) :=
  finiteGraphGraphon_apply G x y

/-- Evaluation of `simpleGraphToGraphon` for `0 < n` in terms of `G.Adj` on `Fin n`. -/
@[simp]
theorem simpleGraphToGraphon_apply_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (x y : I) :
    simpleGraphToGraphon G x y =
      if G.Adj ⟨cellIdx n x, cellIdx_lt hn x⟩ ⟨cellIdx n y, cellIdx_lt hn y⟩ then 1 else 0 :=
  finiteGraphGraphon_apply_fin G hn x y

/-- Evaluation of `simpleGraphToGraphon` for `[NeZero n]` via `G.adjMatrix ℝ` and `cellFin n`. -/
theorem simpleGraphToGraphon_apply_adjMatrix {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x y : I) :
    simpleGraphToGraphon G x y = G.adjMatrix ℝ (cellFin n x) (cellFin n y) := by
  have hcell : ∀ z : I, (⟨cellIdx n z, cellIdx_lt (NeZero.pos n) z⟩ : Fin n) = cellFin n z :=
    fun z ↦ Fin.ext (coe_cellFin z).symm
  rw [simpleGraphToGraphon_apply_fin G (NeZero.pos n), hcell, hcell, SimpleGraph.adjMatrix_apply]

/-- For every `n : ℕ`, the edgeless graph `⊥ : SimpleGraph (Fin n)` embeds as the constant-zero
graphon `Graphon.const volume 0`. -/
@[simp]
theorem simpleGraphToGraphon_bot (n : ℕ) :
    simpleGraphToGraphon (⊥ : SimpleGraph (Fin n)) = Graphon.const volume 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finiteGraphGraphon_eq_const_zero ⊥
  · ext x y
    rw [simpleGraphToGraphon_apply_fin ⊥ hn]
    simp

/-- Factorization of `simpleGraphToGraphon` as the pullback of `simpleGraphOfMatrix` along the
measure-preserving `n`-cell projection `cellFin n : I → Fin n`. -/
theorem simpleGraphToGraphon_eq_comap_ofMatrix {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    simpleGraphToGraphon G =
      (simpleGraphOfMatrix (uniformOn Set.univ) G).comap (cellFin n) measurable_cellFin volume := by
  rw [simpleGraphToGraphon_def, finiteGraphGraphon_eq_comap,
    simpleGraphOfMatrix_fin_eq_finiteGraphGraphonOnFin]

/-- Strict injectivity of `simpleGraphToGraphon` for every `n : ℕ` (including `n = 0`). -/
theorem simpleGraphToGraphon_injective {n : ℕ} :
    Function.Injective (@simpleGraphToGraphon n) := by
  intro G₁ G₂ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j
    exact Fin.elim0 i
  · classical
    have : NeZero n := ⟨hn.ne'⟩
    ext i j
    obtain ⟨x, rfl⟩ := cellFin_surjective (m := n) i
    obtain ⟨y, rfl⟩ := cellFin_surjective (m := n) j
    have hxy := congrArg (fun W : Graphon I volume ↦ W x y) h
    rw [simpleGraphToGraphon_apply_adjMatrix, simpleGraphToGraphon_apply_adjMatrix,
      SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply] at hxy
    by_cases h₁ : G₁.Adj (cellFin n x) (cellFin n y) <;>
      by_cases h₂ : G₂.Adj (cellFin n x) (cellFin n y) <;>
      simp_all

/-- Two simple graphs on `Fin n` have equal unit-interval graphons if and only if they are equal. -/
@[simp]
theorem simpleGraphToGraphon_eq_iff {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} :
    simpleGraphToGraphon G₁ = simpleGraphToGraphon G₂ ↔ G₁ = G₂ :=
  simpleGraphToGraphon_injective.eq_iff

/-- The unit-interval graphon `simpleGraphToGraphon G` and the discrete matrix graphon
`simpleGraphOfMatrix (uniformOn Set.univ) G` lie at coupling cut distance zero. -/
@[simp]
theorem cutDist_simpleGraphToGraphon_simpleGraphOfMatrix_eq_zero {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutDist (simpleGraphToGraphon G) (simpleGraphOfMatrix (uniformOn Set.univ) G) = 0 := by
  rw [simpleGraphToGraphon_eq_comap_ofMatrix, cutDist_comm,
    cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_self]

/-- Graphon homomorphism density of `F` in `simpleGraphToGraphon G` equals the finite homomorphism
density `homDensityFin F G` whenever `0 < n`. -/
@[simp]
theorem homDensity_simpleGraphToGraphon {U : Type*} [Fintype U] (F : SimpleGraph U)
    [DecidableRel F.Adj] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    homDensity F (simpleGraphToGraphon G) = homDensityFin F G :=
  homDensity_finiteGraphGraphon F hn G

end Embeddings

/-! ### 2. Symmetric `[0, 1]` Block Matrix ↔ Step-Graphon Equivalence -/

section StepGraphonEquiv

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Canonical equivalence between symmetric `[0, 1]`-valued `P.parts × P.parts` block matrices and
graphons on `(Ω, μ)` that are constant on every rectangle of the measurable finite partition `P`. -/
def stepGraphonAdjMatrixEquiv (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p) :
    {M : Matrix P.parts P.parts ℝ // M.IsSymm ∧ ∀ p q, M p q ∈ Set.Icc (0 : ℝ) 1} ≃
      {W : Graphon Ω μ // ∀ p q : P.parts, ∀ x ∈ (p : Set Ω), ∀ x' ∈ (p : Set Ω),
        ∀ y ∈ (q : Set Ω), ∀ y' ∈ (q : Set Ω), W x y = W x' y'} where
  toFun M :=
    ⟨stepGraphon (μ := μ) P hP (fun p q ↦ ⟨M.1 p q, M.2.2 p q⟩)
      (fun p q ↦ Subtype.ext (M.2.1.apply q p)),
      fun p q x hx x' hx' y hy y' hy' ↦ by
        rw [stepGraphon_apply P hP _ _ hx hy, stepGraphon_apply P hP _ _ hx' hy']⟩
  invFun W :=
    ⟨Matrix.of fun p q ↦ W.1 (P.indexedPartition.some p) (P.indexedPartition.some q),
      ⟨Matrix.IsSymm.ext fun p q ↦ W.1.symm _ _,
        fun p q ↦ W.1.mem_Icc _ _⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext p q
    exact stepGraphon_apply P hP _ _ (P.indexedPartition.some_mem p) (P.indexedPartition.some_mem q)
  right_inv W := by
    apply Subtype.ext
    ext x y
    have hx := P.indexedPartition.mem_index x
    have hy := P.indexedPartition.mem_index y
    rw [stepGraphon_apply P hP _ _ hx hy]
    exact W.2 _ _ _ (P.indexedPartition.some_mem _) x hx _ (P.indexedPartition.some_mem _) y hy

/-- Evaluating `stepGraphonAdjMatrixEquiv P hP M` on `x ∈ p` and `y ∈ q` recovers the block entry
`M.1 p q`. -/
theorem stepGraphonAdjMatrixEquiv_apply (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (M : {M : Matrix P.parts P.parts ℝ // M.IsSymm ∧ ∀ p q, M p q ∈ Set.Icc (0 : ℝ) 1})
    {p q : P.parts} {x y : Ω} (hx : x ∈ (p : Set Ω)) (hy : y ∈ (q : Set Ω)) :
    (stepGraphonAdjMatrixEquiv (μ := μ) P hP M).1 x y = M.1 p q :=
  stepGraphon_apply P hP _ _ hx hy

/-- Evaluating the inverse `(stepGraphonAdjMatrixEquiv P hP).symm W` at `(p, q)` recovers the
constant value `W.1 x y` for any `x ∈ p` and `y ∈ q`. -/
theorem stepGraphonAdjMatrixEquiv_symm_apply (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (W : {W : Graphon Ω μ // ∀ p q : P.parts, ∀ x ∈ (p : Set Ω), ∀ x' ∈ (p : Set Ω),
      ∀ y ∈ (q : Set Ω), ∀ y' ∈ (q : Set Ω), W x y = W x' y'})
    {p q : P.parts} {x y : Ω} (hx : x ∈ (p : Set Ω)) (hy : y ∈ (q : Set Ω)) :
    ((stepGraphonAdjMatrixEquiv (μ := μ) P hP).symm W).1 p q = W.1 x y :=
  W.2 p q _ (P.indexedPartition.some_mem p) x hx _ (P.indexedPartition.some_mem q) y hy

/-- Existential bijection summary for `stepGraphonAdjMatrixEquiv`: symmetric `[0, 1]` block matrices
on `P.parts` correspond bijectively to `P`-step graphons on `(Ω, μ)`. -/
theorem stepGraphon_adjMatrix_equiv (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p) :
    Function.Bijective (stepGraphonAdjMatrixEquiv (μ := μ) P hP) :=
  (stepGraphonAdjMatrixEquiv (μ := μ) P hP).bijective

/-- For `[NeZero n]`, `simpleGraphToGraphon G` is constant on every rectangle of the `n`-cell
equipartition `Finpartition.ofFibers (cellFin n)`. -/
theorem simpleGraphToGraphon_isStep_cellFin {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    ∀ p q : (Finpartition.ofFibers (cellFin n)).parts,
      ∀ x ∈ (p : Set I), ∀ x' ∈ (p : Set I), ∀ y ∈ (q : Set I), ∀ y' ∈ (q : Set I),
        simpleGraphToGraphon G x y = simpleGraphToGraphon G x' y' := by
  rw [simpleGraphToGraphon_def, ← exists_stepGraphon_eq_iff (Finpartition.ofFibers (cellFin n))
    (fun _ hp ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_cellFin hp)]
  exact exists_stepGraphon_eq_finiteGraphGraphon G

end StepGraphonEquiv

/-! ### 3. Edge-Density, Rectangle-Integral, and Degree-Profile Bridges -/

section DensityAndDegree

/-- **Edge-density integral identity**: for `[NeZero n]` and `G : SimpleGraph (Fin n)`, the double
integral of `simpleGraphToGraphon G` over `I × I` equals `2 * |E(G)| / n²`. -/
theorem edgeDensity_eq_graphonIntegral {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (∫ p : I × I, simpleGraphToGraphon G p.1 p.2 ∂(volume.prod volume)) =
      2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 := by
  rw [← homDensity_top_fin_two, homDensity_simpleGraphToGraphon _ (NeZero.pos n),
    homDensityFin_top_fin_two, Fintype.card_fin]

/-- The `K₂` homomorphism density of `simpleGraphToGraphon G` (`[NeZero n]`) equals
`2 * |E(G)| / n²`. -/
theorem homDensity_top_fin_two_simpleGraphToGraphon {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    homDensity (⊤ : SimpleGraph (Fin 2)) (simpleGraphToGraphon G) =
      2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 := by
  rw [homDensity_top_fin_two, edgeDensity_eq_graphonIntegral]

/-- **Bipartite rectangle-integral bridge**: on a finite discrete carrier `(V, uniformOn Set.univ)`,
the rectangle integral of `simpleGraphOfMatrix` over `A × B` equals
`(|A| * |B| / |V|²) * G.edgeDensity A B`. -/
theorem rectIntegral_simpleGraphOfMatrix_eq_edgeDensity {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (simpleGraphOfMatrix (uniformOn Set.univ) G).toSymmKernel.rectIntegral
        (uniformOn Set.univ) A B =
      ((#A : ℝ) * (#B : ℝ) / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity A B : ℝ) := by
  rw [SymmKernel.rectIntegral_uniformOn_univ]
  have hsum : (∑ x ∈ A, ∑ y ∈ B, simpleGraphOfMatrix (uniformOn Set.univ) G x y) =
      (#(G.interedges A B) : ℝ) := by
    simp only [simpleGraphOfMatrix_apply]
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : #((A ×ˢ B).filter fun p : V × V ↦ G.Adj p.1 p.2) = #(G.interedges A B) := rfl
    exact congrArg Nat.cast hcard
  change (∑ x ∈ A, ∑ y ∈ B, simpleGraphOfMatrix (uniformOn Set.univ) G x y) /
      (Fintype.card V : ℝ) ^ 2 = _
  rw [hsum, ← G.card_mul_card_mul_edgeDensity_real A B]
  ring

/-- Total integral of `simpleGraphOfMatrix` on `(V, uniformOn Set.univ)` equals
`2 * |E(G)| / |V|²`. -/
theorem edgeDensity_simpleGraphOfMatrix_uniform {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∫ p : V × V, simpleGraphOfMatrix (uniformOn Set.univ) G p.1 p.2
        ∂((uniformOn Set.univ).prod (uniformOn Set.univ))) =
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  have hrect :
      (∫ p : V × V, simpleGraphOfMatrix (uniformOn Set.univ) G p.1 p.2
          ∂((uniformOn Set.univ).prod (uniformOn Set.univ))) =
        (simpleGraphOfMatrix (uniformOn Set.univ) G).toSymmKernel.rectIntegral
          (uniformOn Set.univ) (Finset.univ : Finset V) (Finset.univ : Finset V) := by
    rw [Finset.coe_univ, SymmKernel.rectIntegral_univ_univ]
    rfl
  rw [hrect, SymmKernel.rectIntegral_uniformOn_univ]
  have hsum :
      (∑ u : V, ∑ v : V, (simpleGraphOfMatrix (uniformOn Set.univ) G).toSymmKernel u v) =
        2 * (G.edgeFinset.card : ℝ) := by
    have hrow : ∀ u : V,
        (∑ v : V, (simpleGraphOfMatrix (uniformOn Set.univ) G).toSymmKernel u v) =
          (G.degree u : ℝ) := fun u ↦ by
      change (∑ v : V, simpleGraphOfMatrix (uniformOn Set.univ) G u v) = _
      simp only [simpleGraphOfMatrix_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hcard : #(Finset.univ.filter fun v : V ↦ G.Adj u v) = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      exact congrArg Nat.cast hcard
    simp_rw [hrow, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum]

/-- **Degree-profile bridge on `(V, uniformOn Set.univ)`**: the graphon degree at vertex `u` equals
`G.degree u / |V|`. -/
@[simp]
theorem degree_simpleGraphOfMatrix_uniform {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    (simpleGraphOfMatrix (uniformOn Set.univ) G).degree u =
      (G.degree u : ℝ) / (Fintype.card V : ℝ) := by
  rw [Graphon.degree_def, integral_fintype Integrable.of_finite]
  have hsingle : ∀ v : V, (uniformOn (Set.univ : Set V)).real {v} = (Fintype.card V : ℝ)⁻¹ :=
    fun v ↦ by simp [measureReal_def, uniformOn_univ, ENNReal.toReal_inv]
  simp_rw [hsingle, simpleGraphOfMatrix_apply, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdeg : #(Finset.univ.filter fun v : V ↦ G.Adj u v) = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, inv_mul_eq_div]

/-- **Degree-profile bridge on `(I, volume)`**: for `[NeZero n]`, the graphon degree of
`simpleGraphToGraphon G` at `x : I` equals `G.degree (cellFin n x) / n`. -/
@[simp]
theorem degree_simpleGraphToGraphon_cellFin {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : I) :
    (simpleGraphToGraphon G).degree x = (G.degree (cellFin n x) : ℝ) / (n : ℝ) := by
  rw [simpleGraphToGraphon_eq_comap_ofMatrix, Graphon.degree_def]
  simp only [Graphon.comap_apply]
  have hmp := measurePreserving_cellFin (m := n)
  set g : Fin n → ℝ := fun j ↦ simpleGraphOfMatrix (uniformOn Set.univ) G (cellFin n x) j
  have hg : AEStronglyMeasurable g (Measure.map (cellFin n) volume) := by
    rw [hmp.map_eq]
    exact (measurable_of_countable g).aestronglyMeasurable
  have hint :
      (∫ y : I, g (cellFin n y) ∂volume) = ∫ j : Fin n, g j ∂(uniformOn Set.univ) := by
    rw [← integral_map hmp.measurable.aemeasurable hg, hmp.map_eq]
  refine hint.trans ?_
  rw [← Graphon.degree_def, degree_simpleGraphOfMatrix_uniform, Fintype.card_fin]

/-- Cell-indexed form of the degree profile: if `cellIdx n x = i` (`i : Fin n`), then
`(simpleGraphToGraphon G).degree x = G.degree i / n`. -/
theorem degree_simpleGraphToGraphon_of_cellIdx_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {i : Fin n} {x : I} (hx : cellIdx n x = i) :
    (simpleGraphToGraphon G).degree x = (G.degree i : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨(Nat.zero_le (i : ℕ) |>.trans_lt i.isLt).ne'⟩
  have hfin : cellFin n x = i := Fin.ext ((coe_cellFin x).trans hx)
  rw [degree_simpleGraphToGraphon_cellFin, hfin]

/-- Integrating the degree profile of `simpleGraphToGraphon G` over `(I, volume)` recovers the edge
density `2 * |E(G)| / n²`. -/
theorem integral_degree_simpleGraphToGraphon {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (∫ x : I, (simpleGraphToGraphon G).degree x ∂volume) =
      2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 := by
  rw [(simpleGraphToGraphon G).integral_degree, homDensity_top_fin_two_simpleGraphToGraphon]

/-- **Regularity equivalence**: for `[NeZero n]`, `simpleGraphToGraphon G` is `(d / n)`-regular as a
graphon on `(I, volume)` if and only if `G` is `d`-regular as a finite simple graph. -/
theorem isRegularOf_simpleGraphToGraphon_iff {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) :
    (simpleGraphToGraphon G).IsRegularOf ((d : ℝ) / n) ↔ G.IsRegularOfDegree d := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Graphon.isRegularOf_iff]
  constructor
  · intro h i
    have hpos : (volume : Measure I) (cellFin n ⁻¹' {i}) ≠ 0 := by
      rw [preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt]
      exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
    have hne : ((cellFin n ⁻¹' {i}) ∩
        {x : I | (simpleGraphToGraphon G).degree x = (d : ℝ) / n}).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := (volume : Measure I)) fun hzero ↦ hpos ?_
      have hnull : volume ((cellFin n ⁻¹' {i}) \
          {x : I | (simpleGraphToGraphon G).degree x = (d : ℝ) / n}) = 0 :=
        measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.mp h)
      have hunion : cellFin n ⁻¹' {i} =
          ((cellFin n ⁻¹' {i}) ∩ {x : I | (simpleGraphToGraphon G).degree x = (d : ℝ) / n}) ∪
            ((cellFin n ⁻¹' {i}) \ {x : I | (simpleGraphToGraphon G).degree x = (d : ℝ) / n}) :=
        (Set.inter_union_sdiff _ _).symm
      rw [hunion, measure_union_null_iff]
      exact ⟨hzero, hnull⟩
    obtain ⟨x, hx_cell, hx_deg⟩ := hne
    have hxi : cellFin n x = i := hx_cell
    rw [Set.mem_ofPred_eq, degree_simpleGraphToGraphon_cellFin, hxi,
      div_left_inj₀ hn_ne] at hx_deg
    exact Nat.cast_injective hx_deg
  · intro hreg
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [degree_simpleGraphToGraphon_cellFin, hreg (cellFin n x)]

end DensityAndDegree

/-! ### 4. Complement (`1 - W`) Diagonal Correction and Erdős–Rényi Constant Graphon Bridges -/

section ComplementAndConst

private def diagSymmKernel (n : ℕ) :
    SymmKernel (Fin n) (uniformOn Set.univ) where
  toFun i j := if i = j then 1 else 0
  symm' i j := by simp [eq_comm]
  meas' := measurable_of_countable _
  bdd' := ⟨1, fun i j ↦ by split_ifs <;> norm_num⟩

private theorem rectIntegral_diagSymmKernel {n : ℕ} (S T : Finset (Fin n)) :
    (diagSymmKernel n).rectIntegral (uniformOn Set.univ) S T =
      (#(S ∩ T) : ℝ) / (n : ℝ) ^ 2 := by
  rw [SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
  congr 1
  change (∑ x ∈ S, ∑ y ∈ T, if x = y then (1 : ℝ) else 0) = _
  have hinner : ∀ x ∈ S, (∑ y ∈ T, if x = y then (1 : ℝ) else 0) = if x ∈ T then 1 else 0 := by
    intro x _
    simp [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : #(S.filter fun x ↦ x ∈ T) = #(S ∩ T) := rfl
  exact congrArg Nat.cast hcard

private theorem cutNorm_diagSymmKernel {n : ℕ} [NeZero n] :
    cutNorm (uniformOn Set.univ) (diagSymmKernel n) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine le_antisymm (cutNorm_le _ fun S _ T _ ↦ ?_) ?_
  · rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset, rectIntegral_diagSymmKernel,
      abs_of_nonneg (by positivity)]
    have hcard : (#(S.toFinite.toFinset ∩ T.toFinite.toFinset) : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    calc (#(S.toFinite.toFinset ∩ T.toFinite.toFinset) : ℝ) / (n : ℝ) ^ 2
        ≤ (n : ℝ) / (n : ℝ) ^ 2 := by gcongr
      _ = 1 / (n : ℝ) := by field_simp
  · have h := abs_rectIntegral_le_cutNorm (uniformOn Set.univ) (diagSymmKernel n)
      ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n))
    rw [rectIntegral_diagSymmKernel, Finset.univ_inter, Finset.card_univ, Fintype.card_fin,
      abs_of_nonneg (by positivity)] at h
    have hdiv : (n : ℝ) / (n : ℝ) ^ 2 = 1 / (n : ℝ) := by field_simp
    rwa [hdiv] at h

/-- Off the diagonal (`u ≠ v`), the graphon of the loopless complement `Gᶜ` coincides with the
pointwise complement `(simpleGraphOfMatrix ν G).compl = 1 - simpleGraphOfMatrix ν G`. -/
theorem simpleGraphOfMatrix_compl_of_ne {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] [DecidableEq V] (ν : Measure V) [IsProbabilityMeasure ν]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    simpleGraphOfMatrix ν Gᶜ u v = (simpleGraphOfMatrix ν G).compl u v := by
  simp only [simpleGraphOfMatrix_apply, Graphon.compl_apply, SimpleGraph.compl_adj]
  by_cases h : G.Adj u v <;> simp [h, huv]

/-- Exact global formula relating `simpleGraphOfMatrix ν Gᶜ` and `(simpleGraphOfMatrix ν G).compl`
including the diagonal indicator subtraction `-1_{u = v}`. -/
theorem simpleGraphOfMatrix_compl_apply {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] [DecidableEq V] (ν : Measure V) [IsProbabilityMeasure ν]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    simpleGraphOfMatrix ν Gᶜ u v =
      (simpleGraphOfMatrix ν G).compl u v - if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [ite_eq_right huv, sub_zero]
    exact simpleGraphOfMatrix_compl_of_ne ν G huv

/-- Off the diagonal cells (`cellIdx n x ≠ cellIdx n y`, `0 < n`), `simpleGraphToGraphon Gᶜ` agrees
pointwise with `(simpleGraphToGraphon G).compl = 1 - simpleGraphToGraphon G`. -/
theorem simpleGraphToGraphon_compl_of_cellIdx_ne {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 0 < n) {x y : I} (hxy : cellIdx n x ≠ cellIdx n y) :
    simpleGraphToGraphon Gᶜ x y = (simpleGraphToGraphon G).compl x y := by
  classical
  have hne : (⟨cellIdx n x, cellIdx_lt hn x⟩ : Fin n) ≠ ⟨cellIdx n y, cellIdx_lt hn y⟩ :=
    fun h ↦ hxy (congrArg Fin.val h)
  rw [Graphon.compl_apply, simpleGraphToGraphon_apply_fin Gᶜ hn,
    simpleGraphToGraphon_apply_fin G hn]
  simp only [SimpleGraph.compl_adj]
  by_cases hadj : G.Adj ⟨cellIdx n x, cellIdx_lt hn x⟩ ⟨cellIdx n y, cellIdx_lt hn y⟩ <;>
    simp [hadj, hne]

private theorem toSymmKernel_compl_diff_eq_neg_diag {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) :
    (simpleGraphToGraphon Gᶜ).toSymmKernel - (simpleGraphToGraphon G).compl.toSymmKernel =
      (-(diagSymmKernel n)).comap (cellFin n) measurable_cellFin volume := by
  classical
  ext x y
  rw [simpleGraphToGraphon_eq_comap_ofMatrix Gᶜ, simpleGraphToGraphon_eq_comap_ofMatrix G,
    Graphon.compl_comap]
  simp only [SymmKernel.coe_sub, SymmKernel.comap_apply, SymmKernel.coe_neg, Pi.sub_apply,
    Pi.neg_apply, Graphon.coe_toSymmKernel, Graphon.comap_apply]
  rw [simpleGraphOfMatrix_compl_apply]
  change _ = -(if cellFin n x = cellFin n y then (1 : ℝ) else 0)
  ring

/-- **Exact `L¹` diagonal discrepancy of graph complementation**: for `[NeZero n]`,
`simpleGraphToGraphon Gᶜ` and `(simpleGraphToGraphon G).compl` differ in `L¹(I × I)` by `1 / n`. -/
theorem integral_abs_simpleGraphToGraphon_compl_sub {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) :
    (∫ p : I × I, |simpleGraphToGraphon Gᶜ p.1 p.2 - (simpleGraphToGraphon G).compl p.1 p.2|
        ∂(volume.prod volume)) = 1 / (n : ℝ) := by
  have hker := toSymmKernel_compl_diff_eq_neg_diag G
  have hpt : ∀ p : I × I,
      |simpleGraphToGraphon Gᶜ p.1 p.2 - (simpleGraphToGraphon G).compl p.1 p.2| =
        ((diagSymmKernel n).comap (cellFin n) measurable_cellFin volume) p.1 p.2 := by
    intro p
    have hp := congrArg (fun K : SymmKernel I volume ↦ K p.1 p.2) hker
    simp only [SymmKernel.coe_sub, SymmKernel.comap_apply, SymmKernel.coe_neg, Pi.sub_apply,
      Pi.neg_apply, Graphon.coe_toSymmKernel] at hp ⊢
    rw [hp, abs_neg, abs_of_nonneg]
    change 0 ≤ if cellFin n p.1 = cellFin n p.2 then (1 : ℝ) else 0
    split_ifs <;> norm_num
  rw [integral_congr_ae (ae_of_all _ hpt), ← SymmKernel.rectIntegral_univ_univ]
  have hpre : cellFin n ⁻¹' (Set.univ : Set (Fin n)) = Set.univ := Set.preimage_univ
  rw [← hpre,
    SymmKernel.rectIntegral_comap_preimage _ measurePreserving_cellFin (diagSymmKernel n)
      MeasurableSet.univ MeasurableSet.univ]
  have hrect :=
    rectIntegral_diagSymmKernel (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
  rw [Finset.coe_univ, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hrect
  rw [hrect]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- **Exact cut-norm diagonal discrepancy of graph complementation**: for `[NeZero n]`,
`‖W_{Gᶜ} - (1 - W_G)‖_□ = 1 / n`. -/
theorem cutNorm_simpleGraphToGraphon_compl_sub {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) :
    cutNorm volume
        ((simpleGraphToGraphon Gᶜ).toSymmKernel - (simpleGraphToGraphon G).compl.toSymmKernel) =
      1 / (n : ℝ) := by
  rw [toSymmKernel_compl_diff_eq_neg_diag, cutNorm_comap measurePreserving_cellFin, cutNorm_neg,
    cutNorm_diagSymmKernel]

/-- The coupling cut distance between `simpleGraphToGraphon Gᶜ` and `(simpleGraphToGraphon G).compl`
is at most `1 / n`. -/
theorem cutDist_simpleGraphToGraphon_compl_le {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) :
    cutDist (simpleGraphToGraphon Gᶜ) (simpleGraphToGraphon G).compl ≤ 1 / (n : ℝ) :=
  (cutDist_le_cutNorm_sub _ _).trans_eq (cutNorm_simpleGraphToGraphon_compl_sub G)

/-- For `[NeZero n]`, the complete graph `⊤ : SimpleGraph (Fin n)` differs from the constant-one
graphon `Graphon.const volume 1` in cut norm by exactly `1 / n` (the loopless diagonal mass). -/
theorem cutNorm_simpleGraphToGraphon_top_sub_const_one {n : ℕ} [NeZero n] :
    cutNorm volume ((simpleGraphToGraphon (⊤ : SimpleGraph (Fin n))).toSymmKernel -
        (Graphon.const volume 1).toSymmKernel) = 1 / (n : ℝ) := by
  have htop : (⊤ : SimpleGraph (Fin n)) = (⊥ : SimpleGraph (Fin n))ᶜ := by simp
  have hconst : (Graphon.const (volume : Measure I) 1) =
      (simpleGraphToGraphon (⊥ : SimpleGraph (Fin n))).compl := by
    ext x y
    simp
  rw [htop, hconst]
  exact cutNorm_simpleGraphToGraphon_compl_sub (⊥ : SimpleGraph (Fin n))

/-- **Erdős–Rényi constant-graphon summary bridge**: for any probability space `(Ω, μ)` and edge
probability `p : I`, `Graphon.const μ p` has constant degree `p`, homomorphism density
`t(F, const p) = p ^ |E(F)|` for every finite pattern `F`, and complement
`Graphon.const μ (unitInterval.symm p)`. -/
theorem homDensity_const_erdosRenyi {Ω U : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj] (p : I) :
    homDensity F (Graphon.const μ p) = (p : ℝ) ^ F.edgeFinset.card ∧
      (∀ x : Ω, (Graphon.const μ p).degree x = (p : ℝ)) ∧
      (Graphon.const μ p).compl = Graphon.const μ (unitInterval.symm p) :=
  ⟨homDensity_const (μ := μ) F p, Graphon.degree_const μ p, Graphon.compl_const μ p⟩

end ComplementAndConst

/-! ### 5. Vertex-Relabelling Measure-Preserving Pullbacks and Graph Isomorphism Invariance -/

section RelabellingPullback

/-- Any permutation `π : Equiv.Perm V` on a finite discrete space `V` preserves the uniform
probability measure `uniformOn Set.univ`. -/
theorem measurePreserving_perm_uniformOn {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (π : Equiv.Perm V) :
    MeasurePreserving π (uniformOn Set.univ) (uniformOn Set.univ) := by
  cases nonempty_fintype V
  refine ⟨measurable_of_countable π, Measure.ext_of_singleton fun v ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable π) (measurableSet_singleton v)]
  have hpre : π ⁻¹' ({v} : Set V) = {π.symm v} := by
    ext u
    simp [Equiv.eq_symm_apply]
  simp [hpre, uniformOn_univ]

/-- Relabelling a simple graph via `G.comap π` (`π : Equiv.Perm V`) pulls back
`simpleGraphOfMatrix` along the measurable map `π`. -/
@[simp]
theorem simpleGraphOfMatrix_comap_perm {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (ν : Measure V) [IsProbabilityMeasure ν] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Equiv.Perm V) :
    let : DecidableRel (G.comap π).Adj := fun u v ↦ ‹DecidableRel G.Adj› (π u) (π v)
    simpleGraphOfMatrix ν (G.comap π) =
      (simpleGraphOfMatrix ν G).comap π (measurable_of_countable π) ν := by
  intro _
  ext u v
  simp

/-- Relabelling a finite graph `G : SimpleGraph (Fin n)` by any vertex permutation
`π : Equiv.Perm (Fin n)` leaves `simpleGraphToGraphon` at cut distance zero. -/
theorem simpleGraphToGraphon_comap_perm_cutDist_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) :
    cutDist (simpleGraphToGraphon (G.comap π)) (simpleGraphToGraphon G) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [simpleGraphToGraphon_def, finiteGraphGraphon_eq_const_zero,
      simpleGraphToGraphon_def, finiteGraphGraphon_eq_const_zero, cutDist_self]
  · have : NeZero n := ⟨hn.ne'⟩
    set ν : Measure (Fin n) := uniformOn Set.univ
    have h1 : cutDist (simpleGraphToGraphon (G.comap π)) (simpleGraphOfMatrix ν (G.comap π)) = 0 :=
      cutDist_simpleGraphToGraphon_simpleGraphOfMatrix_eq_zero (G.comap π)
    have h2 : cutDist (simpleGraphOfMatrix ν (G.comap π)) (simpleGraphOfMatrix ν G) = 0 := by
      rw [simpleGraphOfMatrix_comap_perm ν G π, cutDist_comm,
        cutDist_comap_right (simpleGraphOfMatrix ν G) (simpleGraphOfMatrix ν G)
          (measurePreserving_perm_uniformOn π),
        cutDist_self]
    have h3 : cutDist (simpleGraphOfMatrix ν G) (simpleGraphToGraphon G) = 0 := by
      rw [cutDist_comm, cutDist_simpleGraphToGraphon_simpleGraphOfMatrix_eq_zero]
    refine le_antisymm ?_ (cutDist_nonneg _ _)
    calc cutDist (simpleGraphToGraphon (G.comap π)) (simpleGraphToGraphon G)
        ≤ cutDist (simpleGraphToGraphon (G.comap π)) (simpleGraphOfMatrix ν (G.comap π)) +
            cutDist (simpleGraphOfMatrix ν (G.comap π)) (simpleGraphToGraphon G) :=
          cutDist_triangle _ (simpleGraphOfMatrix ν (G.comap π)) _
      _ ≤ 0 + (cutDist (simpleGraphOfMatrix ν (G.comap π)) (simpleGraphOfMatrix ν G) +
            cutDist (simpleGraphOfMatrix ν G) (simpleGraphToGraphon G)) := by
          linarith [h1,
            cutDist_triangle (simpleGraphOfMatrix ν (G.comap π)) (simpleGraphOfMatrix ν G)
              (simpleGraphToGraphon G)]
      _ = 0 := by rw [h2, h3]; ring

/-- Isomorphic simple graphs `e : G₁ ≃g G₂` on `Fin n` embed to graphons at zero cut distance. -/
theorem cutDist_simpleGraphToGraphon_eq_zero_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (e : G₁ ≃g G₂) :
    cutDist (simpleGraphToGraphon G₁) (simpleGraphToGraphon G₂) = 0 := by
  have heq : G₁ = G₂.comap e.toEquiv := by
    ext i j
    exact e.map_rel_iff.symm
  rw [heq]
  exact simpleGraphToGraphon_comap_perm_cutDist_eq_zero G₂ e.toEquiv

/-- Isomorphic host graphs `e : G₁ ≃g G₂` on `Fin n` induce identical graphon homomorphism
densities `t(F, W_{G₁}) = t(F, W_{G₂})` for every finite pattern graph `F`. -/
theorem homDensity_simpleGraphToGraphon_eq_of_iso {U : Type*} [Fintype U] (F : SimpleGraph U)
    [DecidableRel F.Adj] {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂) :
    homDensity F (simpleGraphToGraphon G₁) = homDensity F (simpleGraphToGraphon G₂) := by
  have h := abs_homDensity_sub_le_cutDist F (simpleGraphToGraphon G₁) (simpleGraphToGraphon G₂)
  rw [cutDist_simpleGraphToGraphon_eq_zero_of_iso e, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

end RelabellingPullback

/-! ### 6. Concrete Non-Vacuity Witnesses (`K₃` and `P₃`) -/

section Witnesses

/-- Non-degenerate regular witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: verifies edge density
`2 / 3`, `(2 / 3)`-regularity of `simpleGraphToGraphon ⊤`, triangle homomorphism density `2 / 9`,
and exact `1 / 3` diagonal cut-norm distance to `Graphon.const volume 1`. -/
theorem witness_completeGraph_fin_three_bridge :
    let G : SimpleGraph (Fin 3) := ⊤
    (∫ p : I × I, simpleGraphToGraphon G p.1 p.2 ∂(volume.prod volume)) = 2 / 3 ∧
      (simpleGraphToGraphon G).IsRegularOf (2 / 3) ∧
      homDensity (⊤ : SimpleGraph (Fin 3)) (simpleGraphToGraphon G) = 2 / 9 ∧
      cutNorm volume ((simpleGraphToGraphon G).toSymmKernel -
        (Graphon.const volume 1).toSymmKernel) = 1 / 3 := by
  intro G
  have hedge_card : G.edgeFinset.card = 3 := by decide
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hclique : #(G.cliqueFinset 3) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeDensity_eq_graphonIntegral, hedge_card]
    norm_num
  · simpa using (isRegularOf_simpleGraphToGraphon_iff G 2).mpr hreg
  · rw [homDensity_simpleGraphToGraphon _ (by decide), homDensityFin_top_fin_three, hclique,
      Fintype.card_fin]
    norm_num
  · simpa [G] using cutNorm_simpleGraphToGraphon_top_sub_const_one (n := 3)

/-- Non-degenerate irregular witness on the `3`-vertex path `P₃ = pathGraph 3`: verifies edge
density `4 / 9`, non-regularity (since center vertex `1` has degree `2` while endpoints `0, 2` have
degree `1`), and permutation invariance of `cutDist` under path reversal `Fin.revPerm`. -/
theorem witness_pathGraph_three_bridge :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    (∫ p : I × I, simpleGraphToGraphon G p.1 p.2 ∂(volume.prod volume)) = 4 / 9 ∧
      ¬ (simpleGraphToGraphon G).IsRegularOf (2 / 3) ∧
      cutDist (simpleGraphToGraphon (G.comap Fin.revPerm)) (simpleGraphToGraphon G) = 0 := by
  intro G
  have hedge_card : G.edgeFinset.card = 2 := by decide
  refine ⟨?_, ?_, simpleGraphToGraphon_comap_perm_cutDist_eq_zero G Fin.revPerm⟩
  · rw [edgeDensity_eq_graphonIntegral, hedge_card]
    norm_num
  · have h23 : ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) / (3 : ℕ) := by norm_num
    rw [h23, isRegularOf_simpleGraphToGraphon_iff G 2]
    intro hreg
    have h0 := hreg 0
    have hd0 : G.degree 0 = 1 := by decide
    omega

end Witnesses

end SimpleGraph.GraphonInterop

end
