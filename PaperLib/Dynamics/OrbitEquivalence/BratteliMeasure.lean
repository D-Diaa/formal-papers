module

public import PaperLib.Dynamics.OrbitEquivalence.GeneralizedBratteli
public import PaperLib.Probability.MarkovChain.CountablePerron.Basic

import all PaperLib.Dynamics.OrbitEquivalence.GeneralizedBratteli
import PaperLib.Probability.MarkovChain.CountablePerron.Eigenvectors
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

/-!
# Tail-Invariant Measures on Stationary Generalized Bratteli Diagrams

This module defines stationary generalized Bratteli diagrams, tail-invariant Borel measures on
generalized Bratteli path spaces, and the Kolmogorov projective-limit construction of the
canonical `σ`-finite tail-invariant measure associated with a positive left Perron eigenvector
of the stationary incidence matrix, together with total-mass, finiteness, atomlessness, and
countable-Perron existence theorems.

## Main declarations

- `Dynamics.StationaryGeneralizedBratteli`: stationary generalized Bratteli diagram with common
  countably infinite vertex type `V` and countable edge type `E` across all levels.
- `Dynamics.StationaryGeneralizedBratteli.toDiagram`: underlying `GeneralizedBratteliDiagram`.
- `Dynamics.StationaryGeneralizedBratteli.incidenceMat`: real incidence matrix
  `w v ↦ (B.toDiagram.incidenceMatrix 0 w v : ℝ)`.
- `Dynamics.IsTailInvariantMeasure`: cylinder tail-invariance of a Borel measure on `PathSpace B`.
- `Dynamics.StationaryGeneralizedBratteli.tailInvariantMeasure`: canonical `σ`-finite
  tail-invariant measure constructed from a positive left `lam`-eigenvector `l` via
  `MeasureTheory.projectiveLimitExtension` on each initial-vertex fiber `vertexCylinder w` and
  `Measure.sum`.
- `Dynamics.StationaryGeneralizedBratteli.tailInvariantMeasure_prefixCylinder`,
  `Dynamics.StationaryGeneralizedBratteli.tailInvariantMeasure_vertexCylinder`,
  `Dynamics.StationaryGeneralizedBratteli.isTailInvariantMeasure_tailInvariantMeasure`,
  `Dynamics.StationaryGeneralizedBratteli.instSigmaFiniteTailInvariantMeasure`,
  `Dynamics.StationaryGeneralizedBratteli.tailInvariantMeasure_univ`,
  `Dynamics.StationaryGeneralizedBratteli.isFiniteMeasure_tailInvariantMeasure_iff`.
- `Dynamics.StationaryGeneralizedBratteli.noAtoms_tailInvariantMeasure_of_bdd`,
  `Dynamics.StationaryGeneralizedBratteli.noAtoms_tailInvariantMeasure_of_summable`: atomlessness
  (`NullSingletonClass`) when `1 < lam` and `l` is bounded above or summable.
- `Dynamics.StationaryGeneralizedBratteli.exists_tailInvariantMeasure_of_isRecurrentMat`:
  existence of a positive left Perron eigenvector and associated `σ`-finite tail-invariant measure
  when `B.incidenceMat` has finite powers, is irreducible, has Perron value `lam`, and is
  `lam`-recurrent.
-/

universe u v

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Stationary Generalized Bratteli Diagrams and Tail-Invariant Measures -/

/-- A stationary generalized Bratteli diagram consists of a single countably infinite vertex type
`V` and a countable edge type `E` repeated identically across all levels `i : ℕ`, with source and
range maps `source, range : E → V` such that every vertex has at least one outgoing edge and a
finite nonempty set of incoming edges. -/
structure StationaryGeneralizedBratteli where
  /-- Common vertex type at every level. -/
  V : Type u
  /-- Common edge type between consecutive levels. -/
  E : Type v
  /-- Source vertex map `s : E → V`. -/
  source : E → V
  /-- Range (target) vertex map `r : E → V`. -/
  range : E → V
  /-- The vertex set `V` is countable. -/
  countable_V : Countable V
  /-- The vertex set `V` is infinite (hence countably infinite). -/
  infinite_V : Infinite V
  /-- The edge set `E` is countable. -/
  countable_E : Countable E
  /-- Every vertex `w : V` has at least one outgoing edge in `E`. -/
  nonempty_outgoing : ∀ w : V, ∃ e : E, source e = w
  /-- Every vertex `w : V` has at least one incoming edge in `E`. -/
  nonempty_incoming : ∀ w : V, ∃ e : E, range e = w
  /-- Every vertex `w : V` has finitely many incoming edges in `E`. -/
  finite_incoming : ∀ w : V, {e : E | range e = w}.Finite

/-- A Borel measure `μ` on `PathSpace B` is tail-invariant on cylinders if any two finite prefix
paths of equal positive length `n + 1` ending at the same vertex in `B.Vertex (n + 1)` have equal
cylinder measure. -/
def IsTailInvariantMeasure (B : GeneralizedBratteliDiagram.{u, v})
    (μ : Measure (PathSpace B)) : Prop :=
  ∀ (n : ℕ) (p q : B.PrefixPath (n + 1)),
    p.endVertex = q.endVertex → μ (B.prefixCylinder p) = μ (B.prefixCylinder q)

/-- Definitional unfolding of `IsTailInvariantMeasure`. -/
theorem isTailInvariantMeasure_def (B : GeneralizedBratteliDiagram.{u, v})
    (μ : Measure (PathSpace B)) :
    IsTailInvariantMeasure B μ =
      (∀ (n : ℕ) (p q : B.PrefixPath (n + 1)),
        p.endVertex = q.endVertex → μ (B.prefixCylinder p) = μ (B.prefixCylinder q)) := by
  rfl

/-- Characterization of `IsTailInvariantMeasure`. -/
theorem isTailInvariantMeasure_iff {B : GeneralizedBratteliDiagram.{u, v}}
    {μ : Measure (PathSpace B)} :
    IsTailInvariantMeasure B μ ↔
      ∀ (n : ℕ) (p q : B.PrefixPath (n + 1)),
        p.endVertex = q.endVertex → μ (B.prefixCylinder p) = μ (B.prefixCylinder q) := by
  rfl

namespace StationaryGeneralizedBratteli

section Basic

variable (B : StationaryGeneralizedBratteli.{u, v})

/-- Countable instance on `B.V`. -/
instance instCountableV : Countable B.V := B.countable_V

/-- Infinite instance on `B.V`. -/
instance instInfiniteV : Infinite B.V := B.infinite_V

/-- Countable instance on `B.E`. -/
instance instCountableE : Countable B.E := B.countable_E

/-- Underlying `GeneralizedBratteliDiagram` of a stationary generalized Bratteli diagram `B`,
with constant vertex type `B.V` and constant edge type `B.E` at all levels `i : ℕ`. -/
@[reducible, expose]
def toDiagram : GeneralizedBratteliDiagram.{u, v} where
  Vertex _ := B.V
  Edge _ := B.E
  source _ := B.source
  range _ := B.range
  countable_vertex _ := B.countable_V
  infinite_vertex _ := B.infinite_V
  countable_edge _ := B.countable_E
  nonempty_outgoing _ := B.nonempty_outgoing
  nonempty_incoming _ := B.nonempty_incoming
  finite_incoming _ := B.finite_incoming

/-- Real-valued stationary incidence matrix `F(w, v) = |{e : B.E | B.source e = v ∧ B.range e = w}|`
of `B`. -/
@[expose]
noncomputable def incidenceMat (w v : B.V) : ℝ :=
  (B.toDiagram.incidenceMatrix 0 w v : ℝ)

/-- Definitional unfolding of `StationaryGeneralizedBratteli.incidenceMat`. -/
theorem incidenceMat_def (w v : B.V) :
    B.incidenceMat w v = (B.toDiagram.incidenceMatrix 0 w v : ℝ) := by
  rfl

/-- All entries of `B.incidenceMat` are nonnegative. -/
theorem incidenceMat_nonneg (w v : B.V) : 0 ≤ B.incidenceMat w v :=
  Nat.cast_nonneg _

end Basic

/-! ### 2. Fiberwise Projective-Limit Construction of `tailInvariantMeasure` -/

section TailInvariantMeasure

private structure DiscreteEdge (B : StationaryGeneralizedBratteli.{u, v}) : Type v where
  val : B.E

private theorem DiscreteEdge.val_injective (B : StationaryGeneralizedBratteli.{u, v}) :
    Injective (DiscreteEdge.val (B := B))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

private instance instCountableDiscreteEdge (B : StationaryGeneralizedBratteli.{u, v}) :
    Countable (DiscreteEdge B) :=
  (DiscreteEdge.val_injective B).countable

private instance instMeasurableSpaceDiscreteEdge (B : StationaryGeneralizedBratteli.{u, v}) :
    MeasurableSpace (DiscreteEdge B) := ⊤

private instance instDiscreteMeasurableSpaceDiscreteEdge
    (B : StationaryGeneralizedBratteli.{u, v}) :
    DiscreteMeasurableSpace (DiscreteEdge B) :=
  ⟨fun _ ↦ trivial⟩

private abbrev EdgeFamily (B : StationaryGeneralizedBratteli.{u, v}) (_ : ℕ) : Type v :=
  DiscreteEdge B

private lemma measurableSet_pi_finset {B : StationaryGeneralizedBratteli.{u, v}}
    {J : Finset ℕ} (S : Set (∀ j : J, EdgeFamily B j.1)) :
    MeasurableSet S :=
  (Set.to_countable S).measurableSet

private def pathToCoord (B : StationaryGeneralizedBratteli.{u, v})
    (y : PathSpace B.toDiagram) : ∀ i : ℕ, EdgeFamily B i :=
  fun i ↦ ⟨y i⟩

private lemma measurable_pathToCoord (B : StationaryGeneralizedBratteli.{u, v}) :
    Measurable (pathToCoord B) := by
  let _ : MeasurableSpace B.E := ⊤
  let _ : DiscreteMeasurableSpace B.E := ⟨fun _ ↦ trivial⟩
  refine Measurable.of_eval fun i ↦ ?_
  have heval : @Measurable (PathSpace B.toDiagram) B.E _ ⊤ (fun y ↦ y i) :=
    PathSpace.measurable_edge_eval (B := B.toDiagram) i
  exact (measurable_of_countable DiscreteEdge.mk).comp heval

private lemma mem_range_pathToCoord_iff {B : StationaryGeneralizedBratteli.{u, v}}
    {x : ∀ i : ℕ, EdgeFamily B i} :
    x ∈ Set.range (pathToCoord B) ↔ ∀ i : ℕ, B.range (x i).val = B.source (x (i + 1)).val := by
  refine ⟨?_, fun hx ↦ ⟨⟨fun i ↦ (x i).val, hx⟩, by ext i; rfl⟩⟩
  rintro ⟨y, rfl⟩ i
  exact y.range_eq_source i

private lemma measurableSet_adjStep (B : StationaryGeneralizedBratteli.{u, v}) (i : ℕ) :
    MeasurableSet
      {x : ∀ j : ℕ, EdgeFamily B j | B.range (x i).val = B.source (x (i + 1)).val} := by
  have hpair : Measurable (fun x : ∀ j : ℕ, EdgeFamily B j ↦ (x i, x (i + 1))) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))
  have hset : MeasurableSet
      {p : DiscreteEdge B × DiscreteEdge B | B.range p.1.val = B.source p.2.val} :=
    (Set.to_countable _).measurableSet
  exact hset.preimage hpair

private lemma range_pathToCoord_eq_iInter (B : StationaryGeneralizedBratteli.{u, v}) :
    Set.range (pathToCoord B) =
      ⋂ i : ℕ, {x : ∀ j : ℕ, EdgeFamily B j | B.range (x i).val = B.source (x (i + 1)).val} := by
  ext x
  simp only [mem_iInter, Set.mem_ofPred_eq]
  exact mem_range_pathToCoord_iff

private lemma measurableSet_range_pathToCoord (B : StationaryGeneralizedBratteli.{u, v}) :
    MeasurableSet (Set.range (pathToCoord B)) := by
  rw [range_pathToCoord_eq_iInter]
  exact MeasurableSet.iInter (measurableSet_adjStep B)

private lemma measurableEmbedding_pathToCoord (B : StationaryGeneralizedBratteli.{u, v}) :
    MeasurableEmbedding (pathToCoord B) := by
  let g : Set.range (pathToCoord B) → PathSpace B.toDiagram := fun z ↦
    ⟨fun i ↦ (z.1 i).val, mem_range_pathToCoord_iff.mp z.2⟩
  have hg : Measurable g := by
    let _ : MeasurableSpace B.E := ⊤
    let _ : DiscreteMeasurableSpace B.E := ⟨fun _ ↦ trivial⟩
    refine PathSpace.measurable_iff_forall_discrete.mpr fun i ↦ ?_
    exact (measurable_of_countable DiscreteEdge.val).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact MeasurableEmbedding.of_measurable_inverse_on_range
    (measurable_pathToCoord B) (measurableSet_range_pathToCoord B) hg fun y ↦ by ext i; rfl

private lemma summable_eig (B : StationaryGeneralizedBratteli.{u, v}) {lam : ℝ} {l : B.V → ℝ}
    (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) (v : B.V) :
    Summable (fun w : B.V ↦ l w * B.incidenceMat w v) := by
  by_contra hns
  have hzero : (∑' w : B.V, l w * B.incidenceMat w v) = 0 := by simp [tsum_def, hns]
  linarith [hl_eig v, mul_pos hlam (hl_pos v)]

private noncomputable def equivOutgoingSigma (B : StationaryGeneralizedBratteli.{u, v})
    (v : B.V) :
    (Σ w : B.V, {e : B.E // e ∈ B.toDiagram.edgeFinset 0 v w}) ≃
      {e : B.E // B.source e = v} where
  toFun p := ⟨p.2.1, (GeneralizedBratteliDiagram.mem_edgeFinset.mp p.2.2).1⟩
  invFun e :=
    ⟨B.range e.1, ⟨e.1, GeneralizedBratteliDiagram.mem_edgeFinset.mpr ⟨e.2, rfl⟩⟩⟩
  left_inv p := by
    rcases p with ⟨w, ⟨e, he⟩⟩
    have hr : B.range e = w := (GeneralizedBratteliDiagram.mem_edgeFinset.mp he).2
    subst hr
    rfl
  right_inv _ := rfl

private lemma tsum_outgoing_ofReal (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (v : B.V) {c : ℝ} (hc : 0 < c) :
    (∑' e : {e : B.E // B.source e = v}, ENNReal.ofReal (l (B.range e.1) / (lam * c))) =
      ENNReal.ofReal (l v / c) := by
  have hmc : 0 < lam * c := mul_pos hlam hc
  rw [← (equivOutgoingSigma B v).tsum_eq, tsum_sigma']
  have hinner : ∀ w : B.V,
      (∑' x : {e : B.E // e ∈ B.toDiagram.edgeFinset 0 v w},
          ENNReal.ofReal (l (B.range (equivOutgoingSigma B v ⟨w, x⟩).1) / (lam * c))) =
        ENNReal.ofReal ((l w * B.incidenceMat w v) / (lam * c)) := fun w ↦ by
    have hconst : ∀ x : {e : B.E // e ∈ B.toDiagram.edgeFinset 0 v w},
        ENNReal.ofReal (l (B.range (equivOutgoingSigma B v ⟨w, x⟩).1) / (lam * c)) =
          ENNReal.ofReal (l w / (lam * c)) := fun x ↦ by
      have hr : B.range x.1 = w := (GeneralizedBratteliDiagram.mem_edgeFinset.mp x.2).2
      change ENNReal.ofReal (l (B.range x.1) / (lam * c)) = _
      rw [hr]
    simp_rw [hconst]
    rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hcard : ((B.toDiagram.edgeFinset 0 v w).card : ℝ≥0∞) =
        ENNReal.ofReal (B.incidenceMat w v) := by
      rw [incidenceMat_def, GeneralizedBratteliDiagram.incidenceMatrix_eq_card,
        ENNReal.ofReal_natCast]
    rw [hcard, ← ENNReal.ofReal_mul (B.incidenceMat_nonneg w v)]
    congr 1
    ring
  simp_rw [hinner]
  have hsum : Summable (fun w : B.V ↦ (l w * B.incidenceMat w v) / (lam * c)) :=
    (summable_eig B hlam hl_pos hl_eig v).div_const (lam * c)
  have hnn : ∀ w : B.V, 0 ≤ (l w * B.incidenceMat w v) / (lam * c) := fun w ↦
    div_nonneg (mul_nonneg (hl_pos w).le (B.incidenceMat_nonneg w v)) hmc.le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_div_const, hl_eig v,
    mul_div_mul_left _ _ hlam.ne']

private abbrev pStart {B : StationaryGeneralizedBratteli.{u, v}} {n : ℕ}
    (p : B.toDiagram.PrefixPath (n + 1)) : B.V :=
  B.source (p.edge ⟨0, Nat.succ_pos n⟩)

private abbrev pEnd {B : StationaryGeneralizedBratteli.{u, v}} {n : ℕ}
    (p : B.toDiagram.PrefixPath (n + 1)) : B.V :=
  B.range (p.edge ⟨n, Nat.lt_succ_self n⟩)

private def pSingle {B : StationaryGeneralizedBratteli.{u, v}} (e : B.E) :
    B.toDiagram.PrefixPath 1 where
  edge _ := e
  range_eq_source' _ hj := (by omega : False).elim

private abbrev pInit {B : StationaryGeneralizedBratteli.{u, v}} {k : ℕ}
    (q : B.toDiagram.PrefixPath (k + 2)) : B.toDiagram.PrefixPath (k + 1) where
  edge j := q.edge j.castSucc
  range_eq_source' _ hj := q.range_eq_source (Nat.lt_succ_of_lt hj)

private def pSnoc {B : StationaryGeneralizedBratteli.{u, v}} {k : ℕ}
    (p : B.toDiagram.PrefixPath (k + 1)) (e : B.E) (he : pEnd p = B.source e) :
    B.toDiagram.PrefixPath (k + 2) where
  edge j := if hj : j.1 < k + 1 then p.edge ⟨j.1, hj⟩ else e
  range_eq_source' j hj := by
    by_cases hjk : j = k
    · subst hjk
      have h0 : j < j + 1 := Nat.lt_succ_self j
      have h1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl (j + 1)
      simp only [h0, h1, ↓reduceDIte]
      exact he
    · have hj1 : j + 1 < k + 1 := by omega
      have hj0 : j < k + 1 := Nat.lt_of_succ_lt hj1
      simp only [hj0, hj1, ↓reduceDIte]
      exact p.range_eq_source hj1

private def emptyRangeCoord (B : StationaryGeneralizedBratteli.{u, v}) :
    ∀ j : Finset.range 0, EdgeFamily B j.1 :=
  fun j ↦ (Nat.not_lt_zero j.1 (Finset.mem_range.mp j.2)).elim

private lemma eq_emptyRangeCoord {B : StationaryGeneralizedBratteli.{u, v}}
    (u : ∀ j : Finset.range 0, EdgeFamily B j.1) : u = emptyRangeCoord B :=
  funext fun j ↦ (Nat.not_lt_zero j.1 (Finset.mem_range.mp j.2)).elim

private def prefixToRange {B : StationaryGeneralizedBratteli.{u, v}} {n : ℕ}
    (p : B.toDiagram.PrefixPath n) : ∀ j : Finset.range n, EdgeFamily B j.1 :=
  fun j ↦ ⟨p.edge ⟨j.1, Finset.mem_range.mp j.2⟩⟩

private lemma prefixToRange_injective {B : StationaryGeneralizedBratteli.{u, v}} {n : ℕ} :
    Injective (prefixToRange (B := B) (n := n)) := fun p q h ↦ by
  ext j
  exact congrArg DiscreteEdge.val (congrFun h ⟨j.1, Finset.mem_range.mpr j.2⟩)

private noncomputable def prefixMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (w₀ : B.V) :
    ∀ n : ℕ, Measure (∀ j : Finset.range n, EdgeFamily B j.1)
  | 0 => ENNReal.ofReal (l w₀) • Measure.dirac (emptyRangeCoord B)
  | k + 1 =>
    Measure.sum fun p : {p : B.toDiagram.PrefixPath (k + 1) // pStart p = w₀} ↦
      ENNReal.ofReal (l (pEnd p.1) / lam ^ (k + 1)) • Measure.dirac (prefixToRange p.1)

private def equivPrefixOneStart (B : StationaryGeneralizedBratteli.{u, v}) (w₀ : B.V) :
    {e : B.E // B.source e = w₀} ≃
      {p : B.toDiagram.PrefixPath 1 // pStart p = w₀} where
  toFun e := ⟨pSingle e.1, e.2⟩
  invFun p := ⟨p.1.edge ⟨0, Nat.zero_lt_one⟩, p.2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨p, hp⟩
    ext j
    fin_cases j
    rfl

private def equivPrefixSuccStart (B : StationaryGeneralizedBratteli.{u, v}) (w₀ : B.V) (k : ℕ) :
    (Σ p : {p : B.toDiagram.PrefixPath (k + 1) // pStart p = w₀},
        {e : B.E // B.source e = pEnd p.1}) ≃
      {q : B.toDiagram.PrefixPath (k + 2) // pStart q = w₀} where
  toFun pe :=
    ⟨pSnoc pe.1.1 pe.2.1 pe.2.2.symm, by
      have h0 : (0 : ℕ) < k + 1 := Nat.succ_pos k
      dsimp only [pStart, pSnoc]
      simp only [h0, ↓reduceDIte]
      exact pe.1.2⟩
  invFun q :=
    ⟨⟨pInit q.1, q.2⟩,
      ⟨q.1.edge ⟨k + 1, Nat.lt_succ_self (k + 1)⟩,
        (q.1.range_eq_source (j := k) (Nat.lt_succ_self (k + 1))).symm⟩⟩
  left_inv pe := by
    rcases pe with ⟨⟨p, hp⟩, ⟨e, he⟩⟩
    have hinit : pInit (pSnoc p e he.symm) = p := by
      ext j
      dsimp only [pInit, pSnoc]
      simp [j.isLt]
    refine Sigma.ext (Subtype.ext hinit) (heq_of_cast_eq ?_ ?_)
    · exact congrArg (fun r : B.toDiagram.PrefixPath (k + 1) ↦ {e' : B.E // B.source e' = pEnd r})
        hinit
    · ext
      have hval : (pSnoc p e he.symm).edge ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = e := by
        dsimp only [pSnoc]
        simp
      have hcast : ∀ (q₁ q₂ : B.toDiagram.PrefixPath (k + 1)) (hq : q₁ = q₂)
          (x : {e' : B.E // B.source e' = pEnd q₁}),
          (cast (congrArg (fun r : B.toDiagram.PrefixPath (k + 1) ↦
            {e' : B.E // B.source e' = pEnd r}) hq) x).1 = x.1 := by
        rintro q₁ _ rfl x; rfl
      exact (hcast _ _ hinit _).trans hval
  right_inv q := by
    rcases q with ⟨q, hq⟩
    ext j
    dsimp only [pSnoc, pInit]
    by_cases hj : j.1 < k + 1
    · simp [hj]
    · have hjk : j.1 = k + 1 := by omega
      simp only [hj, ↓reduceDIte]
      exact congrArg q.edge (Fin.ext hjk.symm)

private lemma pSnoc_pEnd_eq {B : StationaryGeneralizedBratteli.{u, v}} {k : ℕ}
    (p : B.toDiagram.PrefixPath (k + 1)) (e : B.E) (he : pEnd p = B.source e) :
    pEnd (pSnoc p e he) = B.range e := by
  dsimp only [pEnd, pSnoc]
  simp

private lemma range_subset_of_le {n m : ℕ} (h : n ≤ m) :
    Finset.range n ⊆ Finset.range m :=
  Finset.range_mono h

private lemma restrict_prefixToRange_pSnoc {B : StationaryGeneralizedBratteli.{u, v}} {k : ℕ}
    (p : B.toDiagram.PrefixPath (k + 1)) (e : B.E) (he : pEnd p = B.source e) :
    Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le (Nat.le_succ (k + 1)))
        (prefixToRange (pSnoc p e he)) =
      prefixToRange p := by
  ext j
  have hj : j.1 < k + 1 := Finset.mem_range.mp j.2
  dsimp only [Finset.restrict₂, prefixToRange, pSnoc]
  simp [hj]

private lemma map_stepRestrict_prefixMeasure (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (n : ℕ) :
    (prefixMeasure B lam l w₀ (n + 1)).map
        (Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le (Nat.le_succ n))) =
      prefixMeasure B lam l w₀ n := by
  classical
  let π := Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le (Nat.le_succ n))
  have hπ : Measurable π := Finset.measurable_restrict₂ _
  ext S hS
  rw [Measure.map_apply hπ hS]
  cases n with
  | zero =>
    by_cases hmem : emptyRangeCoord B ∈ S
    · have hSuniv : S = Set.univ := eq_univ_of_forall fun u ↦ (eq_emptyRangeCoord u) ▸ hmem
      subst hSuniv
      simp only [preimage_univ, prefixMeasure, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
        Measure.sum_apply _ MeasurableSet.univ]
      rw [← (equivPrefixOneStart B w₀).tsum_eq]
      have hout := tsum_outgoing_ofReal B hlam hl_pos hl_eig w₀ zero_lt_one
      simpa [equivPrefixOneStart, pEnd, pSingle] using hout
    · have hSempty : S = ∅ := eq_empty_of_forall_notMem fun u hu ↦
        hmem ((eq_emptyRangeCoord u) ▸ hu)
      subst hSempty
      rw [preimage_empty, measure_empty, measure_empty]
  | succ k =>
    simp only [prefixMeasure, Measure.sum_apply _ (hS.preimage hπ), Measure.sum_apply _ hS,
      smul_apply, smul_eq_mul]
    rw [← (equivPrefixSuccStart B w₀ k).tsum_eq, tsum_sigma']
    refine tsum_congr fun p ↦ ?_
    have hterm : ∀ e : {e : B.E // B.source e = pEnd p.1},
        ENNReal.ofReal (l (pEnd (equivPrefixSuccStart B w₀ k ⟨p, e⟩).1) / lam ^ (k + 2)) *
            Measure.dirac (prefixToRange (equivPrefixSuccStart B w₀ k ⟨p, e⟩).1) (π ⁻¹' S) =
          ENNReal.ofReal (l (B.range e.1) / (lam * lam ^ (k + 1))) *
            Measure.dirac (prefixToRange p.1) S := fun e ↦ by
      have hend : pEnd (equivPrefixSuccStart B w₀ k ⟨p, e⟩).1 = B.range e.1 :=
        pSnoc_pEnd_eq p.1 e.1 e.2.symm
      have hdir : Measure.dirac (prefixToRange (equivPrefixSuccStart B w₀ k ⟨p, e⟩).1) (π ⁻¹' S) =
          Measure.dirac (prefixToRange p.1) S := by
        rw [Measure.dirac_apply' _ (hS.preimage hπ), Measure.dirac_apply' _ hS]
        have hpr : π (prefixToRange (equivPrefixSuccStart B w₀ k ⟨p, e⟩).1) =
            prefixToRange p.1 := restrict_prefixToRange_pSnoc p.1 e.1 e.2.symm
        simp [Set.indicator_apply, Set.mem_preimage, hpr]
      rw [hend, hdir, pow_succ']
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right,
      tsum_outgoing_ofReal B hlam hl_pos hl_eig (pEnd p.1) (pow_pos hlam (k + 1))]

private lemma map_range_prefixMeasure (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) {n m : ℕ} (hnm : n ≤ m) :
    (prefixMeasure B lam l w₀ m).map
        (Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le hnm)) =
      prefixMeasure B lam l w₀ n := by
  induction hnm with
  | refl =>
    have hid : Finset.restrict₂ (π := EdgeFamily B)
        (range_subset_of_le (le_refl n)) = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  | @step m hnm ih =>
    have hcomp : Finset.restrict₂ (π := EdgeFamily B)
          (range_subset_of_le (Nat.le_succ_of_le hnm)) =
        Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le hnm) ∘
          Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le (Nat.le_succ m)) := rfl
    rw [hcomp,
      ← Measure.map_map (Finset.measurable_restrict₂ (X := EdgeFamily B) _)
        (Finset.measurable_restrict₂ (X := EdgeFamily B) _),
      map_stepRestrict_prefixMeasure B hlam hl_pos hl_eig w₀ m, ih]

private lemma prefixMeasure_univ (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (n : ℕ) :
    prefixMeasure B lam l w₀ n Set.univ = ENNReal.ofReal (l w₀) := by
  have hmap := map_range_prefixMeasure B hlam hl_pos hl_eig w₀ (Nat.zero_le n)
  have huniv : ((prefixMeasure B lam l w₀ n).map
      (Finset.restrict₂ (π := EdgeFamily B) (range_subset_of_le (Nat.zero_le n)))) Set.univ =
      prefixMeasure B lam l w₀ n Set.univ := by
    rw [Measure.map_apply (Finset.measurable_restrict₂ (X := EdgeFamily B) _) MeasurableSet.univ,
      preimage_univ]
  rw [← huniv, hmap, prefixMeasure, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]

private lemma subset_range_sup_succ (J : Finset ℕ) :
    J ⊆ Finset.range (J.sup Nat.succ) := fun _ hj ↦
  Finset.mem_range.mpr (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hj))

private noncomputable def projectiveMarginal (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (w₀ : B.V) (J : Finset ℕ) :
    Measure (∀ j : J, EdgeFamily B j.1) :=
  (prefixMeasure B lam l w₀ (J.sup Nat.succ)).map
    (Finset.restrict₂ (π := EdgeFamily B) (subset_range_sup_succ J))

private lemma projectiveMarginal_range (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (n : ℕ) :
    projectiveMarginal B lam l w₀ (Finset.range n) = prefixMeasure B lam l w₀ n := by
  have hnm : n ≤ (Finset.range n).sup Nat.succ := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact Finset.le_sup (f := Nat.succ) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact map_range_prefixMeasure B hlam hl_pos hl_eig w₀ hnm

private lemma isFiniteMeasure_projectiveMarginal (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (J : Finset ℕ) :
    IsFiniteMeasure (projectiveMarginal B lam l w₀ J) := by
  have _ : IsFiniteMeasure (prefixMeasure B lam l w₀ (J.sup Nat.succ)) :=
    ⟨by rw [prefixMeasure_univ B hlam hl_pos hl_eig w₀]; exact ENNReal.ofReal_lt_top⟩
  dsimp only [projectiveMarginal]
  infer_instance

private lemma isProjectiveMeasureFamily_projectiveMarginal
    (B : StationaryGeneralizedBratteli.{u, v}) {lam : ℝ} {l : B.V → ℝ}
    (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) (w₀ : B.V) :
    IsProjectiveMeasureFamily (α := EdgeFamily B) (projectiveMarginal B lam l w₀) := by
  intro I J hJI
  have hnm : J.sup Nat.succ ≤ I.sup Nat.succ := Finset.sup_mono hJI
  dsimp only [projectiveMarginal]
  rw [← map_range_prefixMeasure B hlam hl_pos hl_eig w₀ hnm,
    Measure.map_map (Finset.measurable_restrict₂ (X := EdgeFamily B) _)
      (Finset.measurable_restrict₂ (X := EdgeFamily B) _),
    Measure.map_map (Finset.measurable_restrict₂ (X := EdgeFamily B) _)
      (Finset.measurable_restrict₂ (X := EdgeFamily B) _)]
  rfl

private noncomputable def fiberCoordMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) : Measure (∀ i : ℕ, EdgeFamily B i) :=
  let _ : ∀ J : Finset ℕ, IsFiniteMeasure (projectiveMarginal B lam l w₀ J) :=
    fun J ↦ isFiniteMeasure_projectiveMarginal B hlam hl_pos hl_eig w₀ J
  MeasureTheory.projectiveLimitExtension (projectiveMarginal B lam l w₀)
    (isProjectiveMeasureFamily_projectiveMarginal B hlam hl_pos hl_eig w₀)

private lemma fiberCoordMeasure_cylinder_range (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (n : ℕ) (S : Set (∀ j : Finset.range n, EdgeFamily B j.1)) :
    fiberCoordMeasure B lam l hlam hl_pos hl_eig w₀ (cylinder (Finset.range n) S) =
      prefixMeasure B lam l w₀ n S := by
  let _ : ∀ J : Finset ℕ, IsFiniteMeasure (projectiveMarginal B lam l w₀ J) :=
    fun J ↦ isFiniteMeasure_projectiveMarginal B hlam hl_pos hl_eig w₀ J
  rw [fiberCoordMeasure,
    MeasureTheory.projectiveLimit_cylinder _ _ (Finset.range n) (measurableSet_pi_finset S),
    projectiveMarginal_range B hlam hl_pos hl_eig w₀ n]

private lemma fiberCoordMeasure_compl_range_eq_zero (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) (w₀ : B.V) :
    fiberCoordMeasure B lam l hlam hl_pos hl_eig w₀ (Set.range (pathToCoord B))ᶜ = 0 := by
  rw [range_pathToCoord_eq_iInter, compl_iInter]
  refine measure_iUnion_null_iff.mpr fun i ↦ ?_
  let bad : Set (∀ j : Finset.range (i + 2), EdgeFamily B j.1) :=
    {u | B.range (u ⟨i, Finset.mem_range.mpr (by omega)⟩).val ≠
      B.source (u ⟨i + 1, Finset.mem_range.mpr (by omega)⟩).val}
  have hbad :
      {x : ∀ j : ℕ, EdgeFamily B j | B.range (x i).val = B.source (x (i + 1)).val}ᶜ =
        cylinder (Finset.range (i + 2)) bad := by
    ext x
    simp [bad, cylinder, Finset.restrict_def]
  rw [hbad, fiberCoordMeasure_cylinder_range B hlam hl_pos hl_eig w₀ (i + 2) bad]
  simp only [prefixMeasure, Measure.sum_apply _ (measurableSet_pi_finset bad),
    smul_apply, smul_eq_mul]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_pi_finset bad)]
  have hnot : prefixToRange p.1 ∉ bad := by
    dsimp only [bad, prefixToRange]
    simp only [Set.mem_ofPred_eq, not_not]
    exact p.1.range_eq_source (j := i) (Nat.lt_succ_self (i + 1))
  simp [hnot]

private noncomputable def fiberMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) : Measure (PathSpace B.toDiagram) :=
  ((fiberCoordMeasure B lam l hlam hl_pos hl_eig w₀).comap (pathToCoord B)).restrict
    (B.toDiagram.vertexCylinder w₀)

/-- Canonical `σ`-finite tail-invariant Borel measure on `PathSpace B.toDiagram` associated with
a positive eigenvalue `lam > 0` and strictly positive left eigenvector `l : B.V → ℝ` satisfying
`∑' w, l w * B.incidenceMat w v = lam * l v`, constructed via
`MeasureTheory.projectiveLimitExtension` on each initial-vertex fiber `vertexCylinder w` and
`Measure.sum`. -/
noncomputable def tailInvariantMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) :
    Measure (PathSpace B.toDiagram) :=
  Measure.sum fun w : B.V ↦ fiberMeasure B lam l hlam hl_pos hl_eig w

private lemma comap_pathToCoord_preimage_cylinder (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) (n : ℕ) (S : Set (∀ j : Finset.range n, EdgeFamily B j.1)) :
    (fiberCoordMeasure B lam l hlam hl_pos hl_eig w₀).comap (pathToCoord B)
        (pathToCoord B ⁻¹' cylinder (Finset.range n) S) =
      prefixMeasure B lam l w₀ n S := by
  rw [(measurableEmbedding_pathToCoord B).comap_preimage,
    measure_inter_conull (fiberCoordMeasure_compl_range_eq_zero B hlam hl_pos hl_eig w₀),
    fiberCoordMeasure_cylinder_range B hlam hl_pos hl_eig w₀ n S]

private lemma prefixCylinder_subset_vertexCylinder {B : StationaryGeneralizedBratteli.{u, v}}
    {n : ℕ} (p : B.toDiagram.PrefixPath (n + 1)) :
    B.toDiagram.prefixCylinder p ⊆ B.toDiagram.vertexCylinder (pStart p) := fun _ hy ↦ by
  rw [GeneralizedBratteliDiagram.mem_vertexCylinder_iff]
  have hy0 := GeneralizedBratteliDiagram.mem_prefixCylinder_iff.mp hy ⟨0, Nat.succ_pos n⟩
  exact congrArg B.source hy0

private lemma fiberMeasure_prefixCylinder_pEnd (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (w₀ : B.V) {n : ℕ} (p : B.toDiagram.PrefixPath (n + 1))
    [Decidable (w₀ = pStart p)] :
    fiberMeasure B lam l hlam hl_pos hl_eig w₀ (B.toDiagram.prefixCylinder p) =
      if w₀ = pStart p then ENNReal.ofReal (l (pEnd p) / lam ^ (n + 1)) else 0 := by
  rw [fiberMeasure, Measure.restrict_apply (B.toDiagram.measurableSet_prefixCylinder p)]
  split_ifs with hw
  · subst hw
    rw [inter_eq_left.mpr (prefixCylinder_subset_vertexCylinder p)]
    have hpre : B.toDiagram.prefixCylinder p =
        pathToCoord B ⁻¹' cylinder (Finset.range (n + 1)) {prefixToRange p} := by
      ext y
      simp only [GeneralizedBratteliDiagram.mem_prefixCylinder_iff, Set.mem_preimage,
        mem_cylinder, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ funext fun j ↦ congrArg DiscreteEdge.mk (hy ⟨j.1, Finset.mem_range.mp j.2⟩),
        fun hy j ↦ congrArg DiscreteEdge.val (congrFun hy ⟨j.1, Finset.mem_range.mpr j.2⟩)⟩
    rw [hpre, comap_pathToCoord_preimage_cylinder B hlam hl_pos hl_eig (pStart p) (n + 1)]
    simp only [prefixMeasure, Measure.sum_apply _ (measurableSet_pi_finset _),
      smul_apply, smul_eq_mul]
    rw [tsum_eq_single ⟨p, rfl⟩]
    · simp
    · intro q hq
      have hne : prefixToRange q.1 ≠ prefixToRange p := fun heq ↦
        hq (Subtype.ext (prefixToRange_injective heq))
      rw [Measure.dirac_apply' _ (measurableSet_pi_finset _)]
      simp [hne]
  · have hdisj : Disjoint (B.toDiagram.prefixCylinder p) (B.toDiagram.vertexCylinder w₀) :=
      Disjoint.mono_left (prefixCylinder_subset_vertexCylinder p)
        (B.toDiagram.pairwise_disjoint_vertexCylinder (Ne.symm hw))
    rw [hdisj.inter_eq, measure_empty]

private lemma tailInvariantMeasure_prefixCylinder_pEnd (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (n : ℕ) (p : B.toDiagram.PrefixPath (n + 1)) :
    tailInvariantMeasure B lam l hlam hl_pos hl_eig (B.toDiagram.prefixCylinder p) =
      ENNReal.ofReal (l (pEnd p) / lam ^ (n + 1)) := by
  classical
  rw [tailInvariantMeasure, Measure.sum_apply _ (B.toDiagram.measurableSet_prefixCylinder p)]
  simp_rw [fiberMeasure_prefixCylinder_pEnd B hlam hl_pos hl_eig _ p]
  rw [tsum_ite_eq]

/-- Cylinder measure formula for `tailInvariantMeasure`: for every `n : ℕ` and
`p : B.toDiagram.PrefixPath (n + 1)`, the measure of `B.toDiagram.prefixCylinder p` equals
`ENNReal.ofReal (l p.endVertex / lam ^ (n + 1))`. -/
theorem tailInvariantMeasure_prefixCylinder (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (n : ℕ) (p : B.toDiagram.PrefixPath (n + 1)) :
    tailInvariantMeasure B lam l hlam hl_pos hl_eig (B.toDiagram.prefixCylinder p) =
      ENNReal.ofReal (l p.endVertex / lam ^ (n + 1)) := by
  rw [tailInvariantMeasure_prefixCylinder_pEnd]
  rfl

private lemma fiberMeasure_vertexCylinder_self (B : StationaryGeneralizedBratteli.{u, v})
    {lam : ℝ} {l : B.V → ℝ} (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) (w₀ : B.V) :
    fiberMeasure B lam l hlam hl_pos hl_eig w₀ (B.toDiagram.vertexCylinder w₀) =
      ENNReal.ofReal (l w₀) := by
  rw [fiberMeasure, Measure.restrict_apply (B.toDiagram.measurableSet_vertexCylinder w₀),
    inter_self]
  let S₀ : Set (∀ j : Finset.range 1, EdgeFamily B j.1) :=
    {u | B.source (u ⟨0, Finset.mem_range.mpr Nat.zero_lt_one⟩).val = w₀}
  have hpre : B.toDiagram.vertexCylinder w₀ = pathToCoord B ⁻¹' cylinder (Finset.range 1) S₀ := by
    ext y
    rw [GeneralizedBratteliDiagram.mem_vertexCylinder_iff]
    simp [S₀, pathToCoord, cylinder, Finset.restrict_def]
  rw [hpre, comap_pathToCoord_preimage_cylinder B hlam hl_pos hl_eig w₀ 1 S₀]
  have hsub : ∀ p : {p : B.toDiagram.PrefixPath 1 // pStart p = w₀},
      prefixToRange p.1 ∈ S₀ := fun p ↦ p.2
  have heq : prefixMeasure B lam l w₀ 1 S₀ = prefixMeasure B lam l w₀ 1 Set.univ := by
    simp only [prefixMeasure, Measure.sum_apply _ (measurableSet_pi_finset S₀),
      Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul]
    refine tsum_congr fun p ↦ ?_
    rw [Measure.dirac_apply' _ (measurableSet_pi_finset S₀),
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (hsub p), Set.indicator_univ]
  rw [heq, prefixMeasure_univ B hlam hl_pos hl_eig w₀ 1]

/-- Initial-vertex cylinder measure formula: the `tailInvariantMeasure` of
`B.toDiagram.vertexCylinder w` equals `ENNReal.ofReal (l w)`. -/
theorem tailInvariantMeasure_vertexCylinder (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) (w : B.V) :
    tailInvariantMeasure B lam l hlam hl_pos hl_eig (B.toDiagram.vertexCylinder w) =
      ENNReal.ofReal (l w) := by
  classical
  rw [tailInvariantMeasure, Measure.sum_apply _ (B.toDiagram.measurableSet_vertexCylinder w),
    tsum_eq_single w]
  · exact fiberMeasure_vertexCylinder_self B hlam hl_pos hl_eig w
  · intro w₀ hw₀
    rw [fiberMeasure, Measure.restrict_apply (B.toDiagram.measurableSet_vertexCylinder w),
      (B.toDiagram.pairwise_disjoint_vertexCylinder (Ne.symm hw₀)).inter_eq, measure_empty]

/-- `tailInvariantMeasure B lam l hlam hl_pos hl_eig` is tail-invariant on cylinders. -/
theorem isTailInvariantMeasure_tailInvariantMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) :
    IsTailInvariantMeasure B.toDiagram (tailInvariantMeasure B lam l hlam hl_pos hl_eig) := by
  intro n p q hpq
  rw [tailInvariantMeasure_prefixCylinder, tailInvariantMeasure_prefixCylinder, hpq]

/-- `tailInvariantMeasure B lam l hlam hl_pos hl_eig` is `σ`-finite, exhausted by the countable
partition `{vertexCylinder w | w : B.V}`. -/
instance instSigmaFiniteTailInvariantMeasure (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) :
    SigmaFinite (tailInvariantMeasure B lam l hlam hl_pos hl_eig) := by
  have _ : Nonempty B.V := B.infinite_V.nonempty
  obtain ⟨f, hf⟩ := exists_surjective_nat B.V
  refine ⟨⟨{
    set := fun n ↦ B.toDiagram.vertexCylinder (f n)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [tailInvariantMeasure_vertexCylinder]
      exact ENNReal.ofReal_lt_top
    spanning := by
      rw [← B.toDiagram.iUnion_vertexCylinder]
      exact hf.iUnion_comp B.toDiagram.vertexCylinder
  }⟩⟩

/-- Total mass of `tailInvariantMeasure` on `PathSpace B.toDiagram` equals
`∑' v : B.V, ENNReal.ofReal (l v)`. -/
theorem tailInvariantMeasure_univ (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) :
    tailInvariantMeasure B lam l hlam hl_pos hl_eig Set.univ =
      ∑' v : B.V, ENNReal.ofReal (l v) := by
  rw [← B.toDiagram.iUnion_vertexCylinder,
    measure_iUnion B.toDiagram.pairwise_disjoint_vertexCylinder
      B.toDiagram.measurableSet_vertexCylinder]
  exact tsum_congr fun v ↦ tailInvariantMeasure_vertexCylinder B lam l hlam hl_pos hl_eig v

/-- `tailInvariantMeasure B lam l hlam hl_pos hl_eig` is a finite measure if and only if `l` is
summable. -/
theorem isFiniteMeasure_tailInvariantMeasure_iff (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) :
    IsFiniteMeasure (tailInvariantMeasure B lam l hlam hl_pos hl_eig) ↔ Summable l := by
  rw [isFiniteMeasure_iff, tailInvariantMeasure_univ]
  refine ⟨fun hlt ↦ ?_, fun hsum ↦ ?_⟩
  · have hs := ENNReal.summable_toReal hlt.ne
    have hfun : (fun v : B.V ↦ (ENNReal.ofReal (l v)).toReal) = l :=
      funext fun v ↦ ENNReal.toReal_ofReal (hl_pos v).le
    rwa [hfun] at hs
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun v ↦ (hl_pos v).le) hsum]
    exact ENNReal.ofReal_lt_top

/-! ### 3. Atomlessness and Countable-Perron Existence -/

/-- When `1 < lam` and the eigenvector `l` is uniformly bounded above, `tailInvariantMeasure` has
no atoms (`NullSingletonClass`). -/
theorem noAtoms_tailInvariantMeasure_of_bdd (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (hlam_gt : 1 < lam) (hbdd : ∃ C : ℝ, ∀ v : B.V, l v ≤ C) :
    NullSingletonClass (tailInvariantMeasure B lam l hlam hl_pos hl_eig) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨fun y ↦ nonpos_iff_eq_zero.mp ?_⟩
  have hle : ∀ n : ℕ, tailInvariantMeasure B lam l hlam hl_pos hl_eig {y} ≤
      ENNReal.ofReal (C * (lam⁻¹) ^ (n + 1)) := fun n ↦ by
    let p : B.toDiagram.PrefixPath (n + 1) :=
      ⟨fun j ↦ y j, fun j _ ↦ y.range_eq_source j⟩
    have hsub : ({y} : Set (PathSpace B.toDiagram)) ⊆ B.toDiagram.prefixCylinder p := by
      intro z hz
      rw [mem_singleton_iff.mp hz, GeneralizedBratteliDiagram.mem_prefixCylinder_iff]
      exact fun _ ↦ rfl
    calc tailInvariantMeasure B lam l hlam hl_pos hl_eig {y}
        ≤ tailInvariantMeasure B lam l hlam hl_pos hl_eig (B.toDiagram.prefixCylinder p) :=
          measure_mono hsub
      _ = ENNReal.ofReal (l (pEnd p) / lam ^ (n + 1)) :=
          tailInvariantMeasure_prefixCylinder_pEnd B lam l hlam hl_pos hl_eig n p
      _ ≤ ENNReal.ofReal (C * (lam⁻¹) ^ (n + 1)) := by
          rw [div_eq_mul_inv, ← inv_pow]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hC (pEnd p)) (pow_nonneg (inv_nonneg.mpr hlam.le) _))
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt
  have hpow_lim : Tendsto (fun n : ℕ ↦ C * (lam⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hlam.le) hinv_lt).comp
        (tendsto_add_atTop_nat 1)).const_mul C
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (lam⁻¹) ^ (n + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hpow_lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle

/-- When `1 < lam` and `l` is summable, `tailInvariantMeasure` is finite and has no atoms
(`NullSingletonClass`). -/
theorem noAtoms_tailInvariantMeasure_of_summable (B : StationaryGeneralizedBratteli.{u, v})
    (lam : ℝ) (l : B.V → ℝ) (hlam : 0 < lam) (hl_pos : ∀ v, 0 < l v)
    (hl_eig : ∀ v, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v)
    (hlam_gt : 1 < lam) (hsum : Summable l) :
    NullSingletonClass (tailInvariantMeasure B lam l hlam hl_pos hl_eig) :=
  noAtoms_tailInvariantMeasure_of_bdd B lam l hlam hl_pos hl_eig hlam_gt
    ⟨∑' w : B.V, l w, fun v ↦ hsum.le_tsum v fun w _ ↦ (hl_pos w).le⟩

/-- If `B.incidenceMat` has finite matrix powers, is irreducible, admits Perron value `lam`, and
is `lam`-recurrent, then there exist a strictly positive left `lam`-eigenvector `l : B.V → ℝ` and
an associated `σ`-finite tail-invariant measure `μ` on `PathSpace B.toDiagram` assigning mass
`ENNReal.ofReal (l p.endVertex / lam ^ (n + 1))` to every cylinder `prefixCylinder p`. -/
theorem exists_tailInvariantMeasure_of_isRecurrentMat
    (B : StationaryGeneralizedBratteli.{u, v}) {lam : ℝ}
    (hfin : ProbabilityTheory.Kernel.HasFiniteMatPowers B.incidenceMat)
    (hirr : ProbabilityTheory.Kernel.IsIrreducibleMat B.incidenceMat)
    (hlam : ProbabilityTheory.Kernel.HasPerronValue B.incidenceMat lam)
    (hrec : ProbabilityTheory.Kernel.IsRecurrentMat B.incidenceMat lam) :
    ∃ (l : B.V → ℝ) (μ : Measure (PathSpace B.toDiagram)),
      (∀ v : B.V, 0 < l v) ∧
      (∀ v : B.V, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v) ∧
      SigmaFinite μ ∧
      IsTailInvariantMeasure B.toDiagram μ ∧
      ∀ (n : ℕ) (p : B.toDiagram.PrefixPath (n + 1)),
        μ (B.toDiagram.prefixCylinder p) = ENNReal.ofReal (l p.endVertex / lam ^ (n + 1)) := by
  have _ : Nonempty B.V := B.infinite_V.nonempty
  obtain ⟨l, _, hl_pos, _, hl_left, _⟩ :=
    ProbabilityTheory.Kernel.exists_left_right_perron_eigenvectors_of_isRecurrentMat
      hfin hirr hlam hrec
  have hl_eig : ∀ v : B.V, ∑' w : B.V, l w * B.incidenceMat w v = lam * l v :=
    fun v ↦ (hl_left v).2
  let μ := tailInvariantMeasure B lam l hlam.pos hl_pos hl_eig
  exact ⟨l, μ, hl_pos, hl_eig, inferInstance,
    isTailInvariantMeasure_tailInvariantMeasure B lam l hlam.pos hl_pos hl_eig,
    tailInvariantMeasure_prefixCylinder B lam l hlam.pos hl_pos hl_eig⟩

end TailInvariantMeasure

end StationaryGeneralizedBratteli

end Dynamics
