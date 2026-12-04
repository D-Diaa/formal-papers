/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direct Products of Digraphs, Coined Quantum Walks, and Szegedy's Walk

This module develops foundational graph-product and discrete-time quantum-walk structures on
directed graphs (`Digraph V`) inside `namespace PaperLib.Digraph`, with all results proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Direct product of digraphs (`PaperLib.Digraph.prod`)**:
   the categorical/tensor product `prod D₁ D₂ : Digraph (V₁ × V₂)` with adjacency
   `D₁.Adj u₁ v₁ ∧ D₂.Adj u₂ v₂`, symmetry preservation (`PaperLib.Digraph.IsSymmetric.prod`),
   complete digraph product law `prod (⊤ : Digraph V₁) (⊤ : Digraph V₂) = ⊤`, and finite
   outdegree and arc-count multiplicativity (`PaperLib.Digraph.outDegree_prod`,
   `PaperLib.Digraph.arcCount_prod`).
2. **Arc Hilbert space and vertex occupation probabilities**:
   directed arcs `PaperLib.Digraph.Arc D` with endpoints `Arc.origin` and `Arc.terminus`, arc
   reversal `PaperLib.Digraph.IsSymmetric.revArc`, terminal arc sets
   `PaperLib.Digraph.terminalArcs`, and vertex measurement probabilities
   `PaperLib.Digraph.vertexProb` on `EuclideanSpace ℂ (Arc D)` summing to `‖Ψ‖ ^ 2`.
3. **Coined quantum walks and marked-vertex spatial search**:
   the coin-shift time-evolution operator `PaperLib.Digraph.coinShiftOp`, preservation of inner
   products and norms under local coin unitarity (`PaperLib.Digraph.inner_coinShiftOp_eq`,
   `PaperLib.Digraph.norm_coinShiftOp_eq`), the phase-flip spatial search oracle
   `PaperLib.Digraph.phaseOracle`, and the marked-vertex detection probability
   `PaperLib.Digraph.markedSearchProb`.
4. **Szegedy's quantum walk**:
   Markov transition kernels `PaperLib.Digraph.IsMarkovTransition`, detailed-balance reversible
   distributions `PaperLib.Digraph.IsReversibleDist`, probability flow
   `PaperLib.Digraph.szegedyFlow`, normalized flow-weighted initial state
   `PaperLib.Digraph.szegedyInitState` (`PaperLib.Digraph.norm_szegedyInitState`),
   Householder-reflection Szegedy coins `PaperLib.Digraph.szegedyCoin`
   (`PaperLib.Digraph.szegedyCoin_orthonormal`), and the unitary Szegedy walk operator
   `PaperLib.Digraph.szegedyWalkOp` (`PaperLib.Digraph.norm_szegedyWalkOp_eq`).

## Main definitions

- `PaperLib.Digraph.prod`: direct (tensor) product of two directed graphs.
- `PaperLib.Digraph.Arc`, `PaperLib.Digraph.Arc.equivSubtype`: structure of directed arcs
  `(origin, terminus)` of a digraph `D` and its equivalence with `{a : V × V // D.Adj a.1 a.2}`.
- `PaperLib.Digraph.IsSymmetric.revArc`: arc reversal involution on a symmetric digraph.
- `PaperLib.Digraph.terminalArcs`: set of arcs terminating at a given vertex.
- `PaperLib.Digraph.vertexProb`: vertex occupation probability on `EuclideanSpace ℂ (Arc D)`.
- `PaperLib.Digraph.coinShiftOp`: coined discrete-time quantum walk evolution operator.
- `PaperLib.Digraph.phaseOracle`, `PaperLib.Digraph.markedSearchProb`: phase-flip spatial search
  oracle and marked-vertex detection probability.
- `PaperLib.Digraph.IsMarkovTransition`, `PaperLib.Digraph.IsReversibleDist`: Markov transition
  kernels supported on `D` and detailed-balance reversible distributions.
- `PaperLib.Digraph.szegedyFlow`, `PaperLib.Digraph.szegedyInitState`,
  `PaperLib.Digraph.szegedyCoin`, `PaperLib.Digraph.szegedyWalkOp`: Szegedy probability flow,
  initial state, Householder coin coefficients, and walk operator.

## Main results

- `PaperLib.Digraph.IsSymmetric.prod`, `PaperLib.Digraph.prod_top_top`,
  `PaperLib.Digraph.outDegree_prod`, `PaperLib.Digraph.arcCount_prod`: symmetry, completeness,
  outdegree, and arc-count identities for direct products of digraphs.
- `PaperLib.Digraph.sum_vertexProb_eq_norm_sq`, `PaperLib.Digraph.sum_vertexProb_eq_one`:
  Parseval conservation of vertex occupation probabilities.
- `PaperLib.Digraph.inner_coinShiftOp_eq`, `PaperLib.Digraph.norm_coinShiftOp_eq`:
  unitarity (inner-product and norm preservation) of coined walk operators from local coin column
  orthonormality.
- `PaperLib.Digraph.inner_phaseOracle_eq`, `PaperLib.Digraph.norm_phaseOracle_eq`:
  unitarity of the phase-flip spatial search oracle.
- `PaperLib.Digraph.szegedyFlow_nonneg`, `PaperLib.Digraph.sum_szegedyFlow_eq_one`,
  `PaperLib.Digraph.norm_szegedyInitState`: normalization of Szegedy's flow and initial state.
- `PaperLib.Digraph.szegedyCoin_orthonormal`, `PaperLib.Digraph.inner_szegedyWalkOp_eq`,
  `PaperLib.Digraph.norm_szegedyWalkOp_eq`: Householder column orthonormality of Szegedy's coin
  and unitarity of Szegedy's walk operator.

## References

- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press,
  Boca Raton, FL, 2011, doi:10.1201/b10959.
- M. H. McAndrew, *On the Product of Directed Graphs*, Proc. Amer. Math. Soc. **14** (1963),
  600–606, doi:10.1090/s0002-9939-1963-0151951-4.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
- N. Shenvi, J. Kempe, and K. B. Whaley, *Quantum random-walk search algorithm*, Phys. Rev. A
  **67** (2003), 052307, doi:10.1103/physreva.67.052307.
- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, in *Proc. 45th IEEE Symp.
  Found. Comput. Sci. (FOCS)*, 2004, 32–41, doi:10.1109/FOCS.2004.53.
- F. Magniez, A. Nayak, J. Roland, and M. Santha, *Search via Quantum Walk*, SIAM J. Comput.
  **40** (2011), 142–164, doi:10.1137/090745854.

## Tags

digraph, direct product, quantum walk, coined walk, Szegedy walk, Householder reflection
-/

public section

open Finset Function
open scoped BigOperators ComplexConjugate

namespace PaperLib.Digraph

/-! ### 1. Direct Product of Digraphs -/

section Product
variable {V₁ V₂ : Type*}

/-- The direct (categorical/tensor) product `prod D₁ D₂` of two digraphs `D₁` and `D₂`, with
an arc `(u₁, u₂) → (v₁, v₂)` whenever `D₁.Adj u₁ v₁` and `D₂.Adj u₂ v₂`. -/
@[expose] def prod (D₁ : _root_.Digraph V₁) (D₂ : _root_.Digraph V₂) :
    _root_.Digraph (V₁ × V₂) where
  Adj a b := D₁.Adj a.1 b.1 ∧ D₂.Adj a.2 b.2

/-- Definitional unfolding of `PaperLib.Digraph.prod`. -/
lemma prod_def (D₁ : _root_.Digraph V₁) (D₂ : _root_.Digraph V₂) :
    prod D₁ D₂ = ⟨fun a b ↦ D₁.Adj a.1 b.1 ∧ D₂.Adj a.2 b.2⟩ := rfl

/-- Adjacency characterization in `prod D₁ D₂`. -/
@[simp, grind =] theorem prod_adj (D₁ : _root_.Digraph V₁) (D₂ : _root_.Digraph V₂)
    (a b : V₁ × V₂) :
    (prod D₁ D₂).Adj a b ↔ D₁.Adj a.1 b.1 ∧ D₂.Adj a.2 b.2 := .rfl

/-- The direct product of two symmetric digraphs is symmetric. -/
theorem IsSymmetric.prod {D₁ : _root_.Digraph V₁} {D₂ : _root_.Digraph V₂}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) : (prod D₁ D₂).IsSymmetric :=
  fun _ _ h ↦ ⟨h₁ h.1, h₂ h.2⟩

/-- The direct product of two complete digraphs with self-loops is the complete digraph with
self-loops on the product vertex set. -/
@[simp] theorem prod_top_top : prod (⊤ : _root_.Digraph V₁) (⊤ : _root_.Digraph V₂) = ⊤ := by
  ext; simp

/-- Outdegree of a vertex `(u₁, u₂)` in `prod D₁ D₂` is the product of outdegrees. -/
theorem outDegree_prod [Fintype V₁] [Fintype V₂] (D₁ : _root_.Digraph V₁)
    (D₂ : _root_.Digraph V₂) (u : V₁ × V₂) :
    (prod D₁ D₂).outDegree u = D₁.outDegree u.1 * D₂.outDegree u.2 := by
  classical
  rw [_root_.Digraph.outDegree_eq_card_filter, _root_.Digraph.outDegree_eq_card_filter,
    _root_.Digraph.outDegree_eq_card_filter, ← Finset.card_product]
  congr 1; ext w; simp

/-- Total arc count of `prod D₁ D₂` is the product of the individual arc counts. -/
theorem arcCount_prod [Fintype V₁] [Fintype V₂] (D₁ : _root_.Digraph V₁)
    (D₂ : _root_.Digraph V₂) :
    (prod D₁ D₂).arcCount = D₁.arcCount * D₂.arcCount := by
  rw [← _root_.Digraph.sum_outDegree_eq_arcCount, ← _root_.Digraph.sum_outDegree_eq_arcCount,
    ← _root_.Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_prod]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Product

/-! ### 2. Arc Space and Vertex Occupation Probabilities -/

section ArcHilbertSpace
variable {V : Type*}

/-- A directed arc `(origin, terminus)` of a digraph `D`, witnessing `D.Adj origin terminus`. -/
@[ext]
structure Arc (D : _root_.Digraph V) where
  /-- The origin (tail) vertex of the directed arc. -/
  origin : V
  /-- The terminus (head) vertex of the directed arc. -/
  terminus : V
  /-- Adjacency witness in `D`. -/
  adj : D.Adj origin terminus

/-- Canonical equivalence between `Arc D` and the pair subtype `{a : V × V // D.Adj a.1 a.2}`. -/
@[expose] def Arc.equivSubtype (D : _root_.Digraph V) :
    Arc D ≃ {a : V × V // D.Adj a.1 a.2} where
  toFun a := ⟨(a.origin, a.terminus), a.adj⟩
  invFun a := ⟨a.1.1, a.1.2, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance Arc.instDecidableEq [DecidableEq V] {D : _root_.Digraph V} : DecidableEq (Arc D) :=
  fun a b ↦ decidable_of_iff (a.origin = b.origin ∧ a.terminus = b.terminus)
    ⟨fun ⟨h₁, h₂⟩ ↦ Arc.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance Arc.instFintype [Fintype V] {D : _root_.Digraph V} [DecidableRel D.Adj] :
    Fintype (Arc D) :=
  Fintype.ofEquiv {a : V × V // D.Adj a.1 a.2} (Arc.equivSubtype D).symm

/-- Origin of an explicitly constructed arc `⟨u, v, h⟩`. -/
@[simp] lemma Arc.origin_mk {D : _root_.Digraph V} (u v : V) (h : D.Adj u v) :
    (⟨u, v, h⟩ : Arc D).origin = u := rfl

/-- Terminus of an explicitly constructed arc `⟨u, v, h⟩`. -/
@[simp] lemma Arc.terminus_mk {D : _root_.Digraph V} (u v : V) (h : D.Adj u v) :
    (⟨u, v, h⟩ : Arc D).terminus = v := rfl

/-- In a symmetric digraph `D`, every arc `a = (u, v)` admits an inverse arc `a⁻¹ = (v, u)`. -/
@[expose] def IsSymmetric.revArc {D : _root_.Digraph V} (hD : D.IsSymmetric) (a : Arc D) :
    Arc D where
  origin := a.terminus
  terminus := a.origin
  adj := hD a.adj

/-- The origin of the reversed arc `a⁻¹` equals the terminus of `a`. -/
@[simp] theorem IsSymmetric.origin_revArc {D : _root_.Digraph V} (hD : D.IsSymmetric)
    (a : Arc D) : (IsSymmetric.revArc hD a).origin = a.terminus := rfl

/-- The terminus of the reversed arc `a⁻¹` equals the origin of `a`. -/
@[simp] theorem IsSymmetric.terminus_revArc {D : _root_.Digraph V} (hD : D.IsSymmetric)
    (a : Arc D) : (IsSymmetric.revArc hD a).terminus = a.origin := rfl

/-- Reversing an arc twice recovers the original arc. -/
@[simp] theorem IsSymmetric.revArc_revArc {D : _root_.Digraph V} (hD : D.IsSymmetric)
    (a : Arc D) : IsSymmetric.revArc hD (IsSymmetric.revArc hD a) = a := rfl

/-- Arc reversal on a symmetric digraph is involutive. -/
theorem IsSymmetric.revArc_involutive {D : _root_.Digraph V} (hD : D.IsSymmetric) :
    Involutive (IsSymmetric.revArc hD) := IsSymmetric.revArc_revArc hD

/-- Arc reversal on a symmetric digraph is injective. -/
theorem IsSymmetric.revArc_injective {D : _root_.Digraph V} (hD : D.IsSymmetric) :
    Injective (IsSymmetric.revArc hD) := (IsSymmetric.revArc_involutive hD).injective

/-- Two arcs have equal reversals if and only if they are equal. -/
@[simp] theorem IsSymmetric.revArc_inj {D : _root_.Digraph V} (hD : D.IsSymmetric)
    {a b : Arc D} : IsSymmetric.revArc hD a = IsSymmetric.revArc hD b ↔ a = b :=
  (IsSymmetric.revArc_injective hD).eq_iff

/-- The set `𝒯(v) = {a ∈ A | terminus(a) = v}` of arcs terminating at vertex `v`. -/
@[expose] def terminalArcs (D : _root_.Digraph V) (v : V) : Set (Arc D) :=
  {a : Arc D | a.terminus = v}

/-- Definitional unfolding of `PaperLib.Digraph.terminalArcs`. -/
lemma terminalArcs_def (D : _root_.Digraph V) (v : V) :
    terminalArcs D v = {a : Arc D | a.terminus = v} := rfl

/-- Membership characterization for `PaperLib.Digraph.terminalArcs`. -/
@[simp, grind =] theorem mem_terminalArcs_iff {D : _root_.Digraph V} {v : V} {a : Arc D} :
    a ∈ terminalArcs D v ↔ a.terminus = v := .rfl

/-- Vertex occupation probability `μ(v) = ∑_{a ∈ 𝒯(v)} |⟨a | Ψ⟩|²` of finding a quantum walker
at vertex `v` under state `Ψ ∈ EuclideanSpace ℂ (Arc D)`. -/
@[expose] noncomputable def vertexProb {D : _root_.Digraph V} [Fintype (Arc D)]
    (Ψ : EuclideanSpace ℂ (Arc D)) (v : V) : ℝ := by
  classical exact ∑ a : Arc D, if a.terminus = v then ‖Ψ.ofLp a‖ ^ 2 else 0

/-- Definitional unfolding of `PaperLib.Digraph.vertexProb`. -/
lemma vertexProb_def {D : _root_.Digraph V} [Fintype (Arc D)]
    (Ψ : EuclideanSpace ℂ (Arc D)) (v : V) :
    vertexProb Ψ v = by
      classical exact ∑ a : Arc D, if a.terminus = v then ‖Ψ.ofLp a‖ ^ 2 else 0 := rfl

/-- Vertex occupation probabilities are nonnegative. -/
theorem vertexProb_nonneg {D : _root_.Digraph V} [Fintype (Arc D)]
    (Ψ : EuclideanSpace ℂ (Arc D)) (v : V) : 0 ≤ vertexProb Ψ v := by
  classical
  rw [vertexProb_def]
  exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity

/-- Summing `vertexProb Ψ v` over all vertices `v : V` recovers the squared norm `‖Ψ‖ ^ 2`. -/
theorem sum_vertexProb_eq_norm_sq [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    (Ψ : EuclideanSpace ℂ (Arc D)) :
    ∑ v : V, vertexProb Ψ v = ‖Ψ‖ ^ 2 := by
  classical
  simp_rw [vertexProb_def]
  rw [Finset.sum_comm]
  have hfiber : ∀ a : Arc D,
      (∑ v : V, if a.terminus = v then ‖Ψ.ofLp a‖ ^ 2 else 0) = ‖Ψ.ofLp a‖ ^ 2 := fun a ↦ by
    simp
  simp_rw [hfiber, EuclideanSpace.norm_sq_eq]

/-- For any unit state `‖Ψ‖ = 1`, the vertex occupation probabilities sum to `1`. -/
theorem sum_vertexProb_eq_one [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    {Ψ : EuclideanSpace ℂ (Arc D)} (hΨ : ‖Ψ‖ = 1) :
    ∑ v : V, vertexProb Ψ v = 1 := by
  rw [sum_vertexProb_eq_norm_sq, hΨ, one_pow]

end ArcHilbertSpace

/-! ### 3. Coined Quantum Walk Operator and Spatial Search -/

section CoinedWalk
variable {V : Type*} [DecidableEq V]

/-- The coined quantum walk time-evolution operator
`U = ∑_{a ∈ A} ∑_{b ∈ 𝒯(terminus(a))} γ_{ab} |b⁻¹⟩⟨a|` on `EuclideanSpace ℂ (Arc D)`. -/
@[expose] noncomputable def coinShiftOp {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [Fintype (Arc D)] (γ : Arc D → Arc D → ℂ) :
    EuclideanSpace ℂ (Arc D) →ₗ[ℂ] EuclideanSpace ℂ (Arc D) where
  toFun Ψ := WithLp.toLp 2 fun c : Arc D ↦
    ∑ a : Arc D,
      if a.terminus = (IsSymmetric.revArc hD c).terminus then
        γ a (IsSymmetric.revArc hD c) * Ψ.ofLp a
      else 0
  map_add' Ψ₁ Ψ₂ := by
    refine PiLp.ext fun c ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  map_smul' r Ψ := by
    refine PiLp.ext fun c ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

/-- Coordinate evaluation of `PaperLib.Digraph.coinShiftOp`. -/
@[simp] theorem coinShiftOp_apply {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [Fintype (Arc D)] (γ : Arc D → Arc D → ℂ) (Ψ : EuclideanSpace ℂ (Arc D)) (c : Arc D) :
    (coinShiftOp hD γ Ψ).ofLp c =
      ∑ a : Arc D,
        if a.terminus = (IsSymmetric.revArc hD c).terminus then
          γ a (IsSymmetric.revArc hD c) * Ψ.ofLp a
        else 0 :=
  rfl

private lemma inner_coinShiftOp_term {D : _root_.Digraph V} [Fintype (Arc D)]
    [DecidableEq (Arc D)] {γ : Arc D → Arc D → ℂ}
    (horth : ∀ v : V, ∀ a₁ a₂ : Arc D, a₁.terminus = v → a₂.terminus = v →
      (∑ b : Arc D, if b.terminus = v then star (γ a₁ b) * γ a₂ b else 0) =
        if a₁ = a₂ then 1 else 0)
    (Ψ₁ Ψ₂ : EuclideanSpace ℂ (Arc D)) (a₂ a₁ : Arc D) :
    (∑ b : Arc D,
      (if a₂.terminus = b.terminus then γ a₂ b * Ψ₂.ofLp a₂ else 0) *
      (starRingEnd ℂ) (if a₁.terminus = b.terminus then γ a₁ b * Ψ₁.ofLp a₁ else 0)) =
    if a₁ = a₂ then Ψ₂.ofLp a₂ * (starRingEnd ℂ) (Ψ₁.ofLp a₂) else 0 := by
  by_cases hterm : a₁.terminus = a₂.terminus
  · have hterm_sum : (∑ b : Arc D,
        (if a₂.terminus = b.terminus then γ a₂ b * Ψ₂.ofLp a₂ else 0) *
        (starRingEnd ℂ) (if a₁.terminus = b.terminus then γ a₁ b * Ψ₁.ofLp a₁ else 0)) =
        (∑ b : Arc D, if b.terminus = a₁.terminus then star (γ a₁ b) * γ a₂ b else 0) *
          (Ψ₂.ofLp a₂ * (starRingEnd ℂ) (Ψ₁.ofLp a₁)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b.terminus = a₁.terminus
      · simp only [hb, hterm, ↓reduceIte, map_mul, starRingEnd_apply]
        ring
      · have hb1 : ¬ a₁.terminus = b.terminus := fun h ↦ hb h.symm
        simp only [hb, hb1, ↓reduceIte, map_zero, mul_zero, zero_mul]
    rw [hterm_sum, horth a₁.terminus a₁ a₂ rfl hterm.symm]
    split_ifs with heq
    · subst heq; ring
    · ring
  · refine (Finset.sum_eq_zero fun b _ ↦ ?_).trans ?_
    · by_cases hb1 : a₁.terminus = b.terminus
      · have hb2 : ¬ a₂.terminus = b.terminus := fun h ↦ hterm (hb1.trans h.symm)
        simp [hb1, hb2]
      · simp [hb1]
    · have hne : a₁ ≠ a₂ := fun h ↦ hterm (congrArg Arc.terminus h)
      simp [hne]

/-- If for each vertex `v : V` the local coin matrix `[γ_{ab}]_{a, b ∈ 𝒯(v)}` has orthonormal
columns, then `coinShiftOp hD γ` preserves inner products on `EuclideanSpace ℂ (Arc D)`. -/
theorem inner_coinShiftOp_eq {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [Fintype (Arc D)] [DecidableEq (Arc D)] {γ : Arc D → Arc D → ℂ}
    (horth : ∀ v : V, ∀ a₁ a₂ : Arc D, a₁.terminus = v → a₂.terminus = v →
      (∑ b : Arc D, if b.terminus = v then star (γ a₁ b) * γ a₂ b else 0) =
        if a₁ = a₂ then 1 else 0)
    (Ψ₁ Ψ₂ : EuclideanSpace ℂ (Arc D)) :
    inner ℂ (coinShiftOp hD γ Ψ₁) (coinShiftOp hD γ Ψ₂) = inner ℂ Ψ₁ Ψ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, coinShiftOp_apply]
  have hbij : ∀ f : Arc D → ℂ,
      ∑ c : Arc D, f (IsSymmetric.revArc hD c) = ∑ b : Arc D, f b := fun f ↦
    Fintype.sum_bijective (IsSymmetric.revArc hD)
      (IsSymmetric.revArc_involutive hD).bijective _ _ fun _ ↦ rfl
  rw [hbij fun b ↦
    (∑ a₂ : Arc D, if a₂.terminus = b.terminus then γ a₂ b * Ψ₂.ofLp a₂ else 0) *
    (starRingEnd ℂ) (∑ a₁ : Arc D, if a₁.terminus = b.terminus then γ a₁ b * Ψ₁.ofLp a₁ else 0)]
  simp_rw [map_sum (starRingEnd ℂ), Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₂
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  simp_rw [inner_coinShiftOp_term horth Ψ₁ Ψ₂ a₂]
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro a₁ _ ha₁; simp [ha₁]
  · intro h; exact (h (mem_univ a₂)).elim

/-- Under local coin unitarity, `coinShiftOp hD γ` is norm-preserving (`‖U Ψ‖ = ‖Ψ‖`). -/
theorem norm_coinShiftOp_eq {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [Fintype (Arc D)] [DecidableEq (Arc D)] {γ : Arc D → Arc D → ℂ}
    (horth : ∀ v : V, ∀ a₁ a₂ : Arc D, a₁.terminus = v → a₂.terminus = v →
      (∑ b : Arc D, if b.terminus = v then star (γ a₁ b) * γ a₂ b else 0) =
        if a₁ = a₂ then 1 else 0)
    (Ψ : EuclideanSpace ℂ (Arc D)) :
    ‖coinShiftOp hD γ Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖coinShiftOp hD γ Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_coinShiftOp_eq hD horth Ψ Ψ]
  nlinarith [norm_nonneg (coinShiftOp hD γ Ψ), norm_nonneg Ψ]

end CoinedWalk

section PhaseOracle
variable {V : Type*}

/-- The phase-flip quantum oracle `R_f = ∑_{a ∈ A} (-1)^{1_W(terminus(a))} |a⟩⟨a|` marking
arcs terminating in `W ⊆ V`. -/
@[expose] noncomputable def phaseOracle (D : _root_.Digraph V) (W : Set V)
    [DecidablePred (· ∈ W)] :
    EuclideanSpace ℂ (Arc D) →ₗ[ℂ] EuclideanSpace ℂ (Arc D) where
  toFun Ψ := WithLp.toLp 2 fun a : Arc D ↦ (if a.terminus ∈ W then (-1 : ℂ) else 1) * Ψ.ofLp a
  map_add' Ψ₁ Ψ₂ := PiLp.ext fun a ↦ by simp [mul_add]
  map_smul' r Ψ := PiLp.ext fun a ↦ by simp

/-- Coordinate evaluation of `PaperLib.Digraph.phaseOracle`. -/
@[simp] theorem phaseOracle_apply (D : _root_.Digraph V) (W : Set V)
    [DecidablePred (· ∈ W)] (Ψ : EuclideanSpace ℂ (Arc D)) (a : Arc D) :
    (phaseOracle D W Ψ).ofLp a = (if a.terminus ∈ W then (-1 : ℂ) else 1) * Ψ.ofLp a := rfl

/-- `PaperLib.Digraph.phaseOracle` preserves inner products on `EuclideanSpace ℂ (Arc D)`. -/
theorem inner_phaseOracle_eq (D : _root_.Digraph V) [Fintype (Arc D)] (W : Set V)
    [DecidablePred (· ∈ W)] (Ψ₁ Ψ₂ : EuclideanSpace ℂ (Arc D)) :
    inner ℂ (phaseOracle D W Ψ₁) (phaseOracle D W Ψ₂) = inner ℂ Ψ₁ Ψ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, phaseOracle_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.terminus ∈ W <;> simp [ha]

/-- `PaperLib.Digraph.phaseOracle` is norm-preserving (`‖R_f Ψ‖ = ‖Ψ‖`). -/
theorem norm_phaseOracle_eq (D : _root_.Digraph V) [Fintype (Arc D)] (W : Set V)
    [DecidablePred (· ∈ W)] (Ψ : EuclideanSpace ℂ (Arc D)) :
    ‖phaseOracle D W Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖phaseOracle D W Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_phaseOracle_eq D W Ψ Ψ]
  nlinarith [norm_nonneg (phaseOracle D W Ψ), norm_nonneg Ψ]

/-- The marked-vertex spatial search success probability `P_t^{(*)} = ∑_{w ∈ W} μ_{U^t Ψ₀}(w)`
after `t` steps of discrete-time quantum walk evolution. -/
@[expose] noncomputable def markedSearchProb [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    (U : EuclideanSpace ℂ (Arc D) →ₗ[ℂ] EuclideanSpace ℂ (Arc D))
    (Ψ₀ : EuclideanSpace ℂ (Arc D)) (W : Set V) [DecidablePred (· ∈ W)] (t : ℕ) : ℝ :=
  ∑ w : V, if w ∈ W then vertexProb ((U ^ t) Ψ₀) w else 0

end PhaseOracle

/-! ### 4. Szegedy's Quantum Walk -/

section SzegedyWalk
variable {V : Type*}

private lemma sum_arc_eq_sum_prod [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    [DecidableRel D.Adj] (f : V → V → ℝ) :
    (∑ a : Arc D, f a.origin a.terminus) =
      ∑ u : V, ∑ v : V, if D.Adj u v then f u v else 0 := by
  trans ∑ p : V × V, if D.Adj p.1 p.2 then f p.1 p.2 else 0
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (a : Arc D) _ ↦ (a.origin, a.terminus))
      (fun a _ ↦ mem_filter.mpr ⟨mem_univ (a.origin, a.terminus), a.adj⟩)
      (fun _ _ _ _ h ↦ Arc.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun q hq ↦ ⟨⟨q.1, q.2, (mem_filter.mp hq).2⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · exact Fintype.sum_prod_type fun p : V × V ↦ if D.Adj p.1 p.2 then f p.1 p.2 else 0

/-- Predicate that `p : V → V → ℝ` is a Markov transition kernel supported on arcs of `D`:
vanishing off `D.Adj`, nonnegative everywhere, and summing to `1` out of every vertex. -/
@[expose] def IsMarkovTransition [Fintype V] (D : _root_.Digraph V) (p : V → V → ℝ) : Prop :=
  (∀ u v : V, ¬ D.Adj u v → p u v = 0) ∧
  (∀ u v : V, 0 ≤ p u v) ∧
  (∀ u : V, ∑ v : V, p u v = 1)

/-- Predicate that `π : V → ℝ` is a reversible probability distribution for `p`, satisfying
`π ≥ 0`, `∑ u, π u = 1`, and the detailed balance condition `p u v * π u = p v u * π v`. -/
@[expose] def IsReversibleDist [Fintype V] (p : V → V → ℝ) (π : V → ℝ) : Prop :=
  (∀ u : V, 0 ≤ π u) ∧
  (∑ u : V, π u = 1) ∧
  (∀ u v : V, p u v * π u = p v u * π v)

/-- The edge probability flow `m(a) = p(origin(a), terminus(a)) * π(origin(a))` along arc `a`. -/
@[expose] def szegedyFlow {D : _root_.Digraph V} (p : V → V → ℝ) (π : V → ℝ) (a : Arc D) : ℝ :=
  p a.origin a.terminus * π a.origin

/-- Probability flow is nonnegative for a Markov transition kernel and reversible distribution. -/
theorem szegedyFlow_nonneg [Fintype V] {D : _root_.Digraph V} {p : V → V → ℝ} {π : V → ℝ}
    (hp : IsMarkovTransition D p) (hπ : IsReversibleDist p π) (a : Arc D) :
    0 ≤ szegedyFlow p π a :=
  mul_nonneg (hp.2.1 a.origin a.terminus) (hπ.1 a.origin)

/-- The probability flows over all directed arcs of `D` sum to `1`. -/
theorem sum_szegedyFlow_eq_one [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    {p : V → V → ℝ} {π : V → ℝ}
    (hp : IsMarkovTransition D p) (hπ : IsReversibleDist p π) :
    ∑ a : Arc D, szegedyFlow p π a = 1 := by
  classical
  have hsum : (∑ a : Arc D, szegedyFlow p π a) = ∑ u : V, ∑ v : V, p u v * π u := by
    simp only [szegedyFlow]
    rw [sum_arc_eq_sum_prod (fun u v ↦ p u v * π u)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : D.Adj u v
    · simp [hadj]
    · simp [hadj, hp.1 u v hadj]
  rw [hsum]
  simp_rw [← Finset.sum_mul, hp.2.2, one_mul]
  exact hπ.2.1

/-- Szegedy's flow-weighted initial state `|Φ⟩ = ∑_{a ∈ A} √m(a) |a⟩`. -/
@[expose] noncomputable def szegedyInitState (D : _root_.Digraph V)
    (p : V → V → ℝ) (π : V → ℝ) : EuclideanSpace ℂ (Arc D) :=
  WithLp.toLp 2 fun a : Arc D ↦ (Real.sqrt (szegedyFlow p π a) : ℂ)

/-- Coordinate evaluation of `PaperLib.Digraph.szegedyInitState`. -/
@[simp] theorem szegedyInitState_apply (D : _root_.Digraph V)
    (p : V → V → ℝ) (π : V → ℝ) (a : Arc D) :
    (szegedyInitState D p π).ofLp a = (Real.sqrt (szegedyFlow p π a) : ℂ) := rfl

/-- Szegedy's initial state `|Φ⟩` is a unit vector (`‖|Φ⟩‖ = 1`). -/
theorem norm_szegedyInitState [Fintype V] {D : _root_.Digraph V} [Fintype (Arc D)]
    {p : V → V → ℝ} {π : V → ℝ}
    (hp : IsMarkovTransition D p) (hπ : IsReversibleDist p π) :
    ‖szegedyInitState D p π‖ = 1 := by
  have hsq : ‖szegedyInitState D p π‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [szegedyInitState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnonneg : ∀ a : Arc D, Real.sqrt (szegedyFlow p π a) ^ 2 = szegedyFlow p π a :=
      fun a ↦ Real.sq_sqrt (szegedyFlow_nonneg hp hπ a)
    simp_rw [hnonneg]
    exact sum_szegedyFlow_eq_one hp hπ
  nlinarith [norm_nonneg (szegedyInitState D p π)]

/-- Szegedy's Householder coin coefficients
`γ_{ab} = 2 √(p(a⁻¹) p(b⁻¹)) - δ_{ab}` for arcs `a, b` sharing a terminus. -/
@[expose] noncomputable def szegedyCoin {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [DecidableEq (Arc D)] (p : V → V → ℝ) (a b : Arc D) : ℂ :=
  ((2 * Real.sqrt (p (IsSymmetric.revArc hD a).origin (IsSymmetric.revArc hD a).terminus *
      p (IsSymmetric.revArc hD b).origin (IsSymmetric.revArc hD b).terminus) -
    if a = b then (1 : ℝ) else 0 : ℝ) : ℂ)

/-- Evaluation formula for `PaperLib.Digraph.szegedyCoin`. -/
@[simp] theorem szegedyCoin_apply {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [DecidableEq (Arc D)] (p : V → V → ℝ) (a b : Arc D) :
    szegedyCoin hD p a b =
      ((2 * Real.sqrt (p (IsSymmetric.revArc hD a).origin (IsSymmetric.revArc hD a).terminus *
          p (IsSymmetric.revArc hD b).origin (IsSymmetric.revArc hD b).terminus) -
        if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) := rfl

private lemma sum_householder_real_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → Prop} [DecidablePred P] {ψ : α → ℝ}
    (hψ_norm : (∑ b : α, if P b then ψ b ^ 2 else 0) = 1)
    {a₁ a₂ : α} (ha₁ : P a₁) (ha₂ : P a₂) :
    (∑ b : α, if P b then
      (2 * ψ a₁ * ψ b - if a₁ = b then (1 : ℝ) else 0) *
        (2 * ψ a₂ * ψ b - if a₂ = b then (1 : ℝ) else 0) else 0) =
      if a₁ = a₂ then 1 else 0 := by
  have hexp : ∀ b : α,
      (if P b then
        (2 * ψ a₁ * ψ b - if a₁ = b then (1 : ℝ) else 0) *
          (2 * ψ a₂ * ψ b - if a₂ = b then (1 : ℝ) else 0) else 0) =
      (if P b then 4 * ψ a₁ * ψ a₂ * ψ b ^ 2 else 0) -
      (if P b then (if a₂ = b then 2 * ψ a₁ * ψ b else 0) else 0) -
      (if P b then (if a₁ = b then 2 * ψ a₂ * ψ b else 0) else 0) +
      (if P b then (if a₁ = b ∧ a₂ = b then (1 : ℝ) else 0) else 0) := fun b ↦ by
    by_cases hb : P b <;> by_cases h1 : a₁ = b <;> by_cases h2 : a₂ = b <;>
      simp [hb, h1, h2] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : (∑ b : α, if P b then 4 * ψ a₁ * ψ a₂ * ψ b ^ 2 else 0) = 4 * ψ a₁ * ψ a₂ := by
    have hmul : ∀ b : α, (if P b then 4 * ψ a₁ * ψ a₂ * ψ b ^ 2 else 0) =
        (4 * ψ a₁ * ψ a₂) * (if P b then ψ b ^ 2 else 0) := fun b ↦ by split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, hψ_norm, mul_one]
  have s2 : (∑ b : α, if P b then (if a₂ = b then 2 * ψ a₁ * ψ b else 0) else 0) =
      2 * ψ a₁ * ψ a₂ := by
    rw [Finset.sum_eq_single a₂]
    · simp [ha₂]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (mem_univ a₂)).elim
  have s3 : (∑ b : α, if P b then (if a₁ = b then 2 * ψ a₂ * ψ b else 0) else 0) =
      2 * ψ a₂ * ψ a₁ := by
    rw [Finset.sum_eq_single a₁]
    · simp [ha₁]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (mem_univ a₁)).elim
  have s4 : (∑ b : α, if P b then (if a₁ = b ∧ a₂ = b then (1 : ℝ) else 0) else 0) =
      if a₁ = a₂ then 1 else 0 := by
    by_cases heq : a₁ = a₂
    · subst heq
      rw [Finset.sum_eq_single a₁]
      · simp [ha₁]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (mem_univ a₁)).elim
    · simp only [heq, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ ↦ by
        by_cases hb1 : a₁ = b
        · subst hb1; simp [Ne.symm heq]
        · simp [hb1]
  rw [s1, s2, s3, s4]
  by_cases heq : a₁ = a₂ <;> simp [heq] <;> ring

/-- At every vertex `v : V`, Szegedy's coin matrix `[γ_{ab}]_{a, b ∈ 𝒯(v)}` has orthonormal
columns (real symmetric Householder reflection about the unit vector `(√p(v, u))`). -/
theorem szegedyCoin_orthonormal [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsSymmetric) [Fintype (Arc D)] [DecidableEq (Arc D)]
    {p : V → V → ℝ} (hp : IsMarkovTransition D p)
    (v : V) (a₁ a₂ : Arc D) (ha₁ : a₁.terminus = v) (ha₂ : a₂.terminus = v) :
    (∑ b : Arc D, if b.terminus = v then
      star (szegedyCoin hD p a₁ b) * szegedyCoin hD p a₂ b else 0) =
      if a₁ = a₂ then 1 else 0 := by
  classical
  let ψ : Arc D → ℝ := fun a ↦ Real.sqrt (p v a.origin)
  have hψ_sq : ∀ a : Arc D, ψ a ^ 2 = p v a.origin := fun a ↦ Real.sq_sqrt (hp.2.1 v a.origin)
  have hψ_norm : (∑ b : Arc D, if b.terminus = v then ψ b ^ 2 else 0) = 1 := by
    simp_rw [hψ_sq]
    rw [sum_arc_eq_sum_prod (fun u w ↦ if w = v then p v u else 0), Finset.sum_comm]
    have hslice : ∀ w : V,
        (∑ u : V, if D.Adj u w then (if w = v then p v u else 0) else 0) =
          if w = v then ∑ u : V, p v u else 0 := fun w ↦ by
      by_cases hw : w = v
      · subst hw
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hadj : D.Adj u w
        · simp [hadj]
        · simp [hadj, hp.1 w u fun hwu ↦ hadj (hD hwu)]
      · simp [hw]
    simp_rw [hslice]
    simp [hp.2.2 v]
  have hentry : ∀ a b : Arc D, a.terminus = v → b.terminus = v →
      szegedyCoin hD p a b = ((2 * ψ a * ψ b - if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro a b ha hb
    simp only [szegedyCoin, IsSymmetric.origin_revArc, IsSymmetric.terminus_revArc, ha, hb, ψ]
    rw [Real.sqrt_mul (hp.2.1 v a.origin)]
    ring_nf
  have hcast : (∑ b : Arc D, if b.terminus = v then
      star (szegedyCoin hD p a₁ b) * szegedyCoin hD p a₂ b else 0) =
      ((∑ b : Arc D, if b.terminus = v then
        (2 * ψ a₁ * ψ b - if a₁ = b then (1 : ℝ) else 0) *
          (2 * ψ a₂ * ψ b - if a₂ = b then (1 : ℝ) else 0) else 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b.terminus = v
    · simp only [hb, ↓reduceIte, hentry a₁ b ha₁ hb, hentry a₂ b ha₂ hb, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
    · simp [hb]
  rw [hcast, sum_householder_real_eq hψ_norm ha₁ ha₂]
  split_ifs <;> simp

/-- Szegedy's quantum walk time-evolution operator `U₀ = coinShiftOp hD (szegedyCoin hD p)`. -/
@[expose] noncomputable def szegedyWalkOp [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsSymmetric) [Fintype (Arc D)] [DecidableEq (Arc D)] (p : V → V → ℝ) :
    EuclideanSpace ℂ (Arc D) →ₗ[ℂ] EuclideanSpace ℂ (Arc D) :=
  coinShiftOp hD (szegedyCoin hD p)

/-- Definitional unfolding of `PaperLib.Digraph.szegedyWalkOp`. -/
lemma szegedyWalkOp_def [DecidableEq V] {D : _root_.Digraph V} (hD : D.IsSymmetric)
    [Fintype (Arc D)] [DecidableEq (Arc D)] (p : V → V → ℝ) :
    szegedyWalkOp hD p = coinShiftOp hD (szegedyCoin hD p) := rfl

/-- Szegedy's walk operator preserves inner products on `EuclideanSpace ℂ (Arc D)`. -/
theorem inner_szegedyWalkOp_eq [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsSymmetric) [Fintype (Arc D)] [DecidableEq (Arc D)]
    {p : V → V → ℝ} (hp : IsMarkovTransition D p)
    (Ψ₁ Ψ₂ : EuclideanSpace ℂ (Arc D)) :
    inner ℂ (szegedyWalkOp hD p Ψ₁) (szegedyWalkOp hD p Ψ₂) = inner ℂ Ψ₁ Ψ₂ :=
  inner_coinShiftOp_eq hD (szegedyCoin_orthonormal hD hp) Ψ₁ Ψ₂

/-- Szegedy's walk operator is norm-preserving (`‖U₀ Ψ‖ = ‖Ψ‖`). -/
theorem norm_szegedyWalkOp_eq [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsSymmetric) [Fintype (Arc D)] [DecidableEq (Arc D)]
    {p : V → V → ℝ} (hp : IsMarkovTransition D p)
    (Ψ : EuclideanSpace ℂ (Arc D)) :
    ‖szegedyWalkOp hD p Ψ‖ = ‖Ψ‖ :=
  norm_coinShiftOp_eq hD (szegedyCoin_orthonormal hD hp) Ψ

private theorem szegedyWalk_finTwo_witness :
    let D : _root_.Digraph (Fin 2) := ⊤
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsMarkovTransition D p ∧ IsReversibleDist p π ∧
      ‖szegedyInitState D p π‖ = 1 ∧
      ‖szegedyWalkOp (_root_.Digraph.isSymmetric_top : D.IsSymmetric) p
        (szegedyInitState D p π)‖ = 1 := by
  intro D p π
  have hp : IsMarkovTransition D p :=
    ⟨fun _ _ h ↦ (h trivial).elim, fun _ _ ↦ by norm_num, fun _ ↦ by simp [p]⟩
  have hπ : IsReversibleDist p π :=
    ⟨fun _ ↦ by norm_num, by simp [π], fun _ _ ↦ rfl⟩
  have hinit : ‖szegedyInitState D p π‖ = 1 := norm_szegedyInitState hp hπ
  have hwalk :
      ‖szegedyWalkOp (_root_.Digraph.isSymmetric_top : D.IsSymmetric) p
        (szegedyInitState D p π)‖ = 1 := by
    rw [norm_szegedyWalkOp_eq _root_.Digraph.isSymmetric_top hp, hinit]
  exact ⟨hp, hπ, hinit, hwalk⟩

end SzegedyWalk

end PaperLib.Digraph
