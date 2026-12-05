/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.FormalLanguage.MyhillNerodeBrzozowski.SyntacticMonoidBrzozowski
public import PaperLib.Dynamics.OrbitEquivalence.BowenFranks
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import PaperLib.Computability.Automata.KleeneClosure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.DFA
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Edge Shifts, Perron–Frobenius Entropy, Strong Shift Equivalence, and Sofic Languages

Directed multigraph edge shifts (`EdgeSubshiftFiniteType`) and SFT recoding, exact walk counting and
Perron–Frobenius entropy (`sft_topologicalEntropy_eq_logSpectralRadius`), Williams strong shift
equivalence (`StrongShiftEquiv`), conjugacy, zeta polynomial, periodic-point trace, and
Bowen–Franks invariance, and regular forbidden/minimal forbidden languages and canonical syntactic
monoids (`soficShift_tfae`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.SoficSturmianGarside.EdgeSubshiftFiniteType`: directed multigraph presenting
  two-sided and one-sided topological Markov edge shifts.
* `PaperLib.Dynamics.SoficSturmianGarside.matrixSpectralRadius`: real Perron–Frobenius spectral
  radius of a finite real matrix.
* `PaperLib.Dynamics.SoficSturmianGarside.ElementaryStrongShiftEquiv`,
  `PaperLib.Dynamics.SoficSturmianGarside.StrongShiftEquiv`: Williams strong shift equivalence on
  nonnegative integer matrices.
* `PaperLib.Dynamics.SoficSturmianGarside.dynamicalZetaPoly`,
  `PaperLib.Dynamics.SoficSturmianGarside.edgeShiftPeriodicPoints`: dynamical zeta denominator
  polynomial and `n`-periodic points of an edge shift.
* `PaperLib.Dynamics.SoficSturmianGarside.forbiddenLanguage`,
  `PaperLib.Dynamics.SoficSturmianGarside.minimalForbiddenLanguage`: forbidden and minimal
  forbidden languages of one-sided configuration sets.

## Main results

* `PaperLib.Dynamics.SoficSturmianGarside.exists_edgeSubshiftFiniteType_conjugacy`: every finite
  two-sided SFT is conjugate to an edge shift.
* `PaperLib.Dynamics.SoficSturmianGarside.sft_topologicalEntropy_eq_logSpectralRadius`: topological
  entropy of an essential edge shift equals the logarithm of its adjacency spectral radius.
* `PaperLib.Dynamics.SoficSturmianGarside.strongShiftEquiv_nonempty_subshiftEquiv`,
  `PaperLib.Dynamics.SoficSturmianGarside.strongShiftEquiv_dynamicalZetaPoly`,
  `PaperLib.Dynamics.SoficSturmianGarside.strongShiftEquiv_preserves_bowenFranksGroup`: Williams
  conjugacy and invariance of the zeta polynomial, traces, and Bowen–Franks group.
* `PaperLib.Dynamics.SoficSturmianGarside.soficShift_tfae`: equivalence of soficity, regularity of
  prefix/forbidden/minimal forbidden languages, finiteness of the syntactic monoid, and labeled edge
  presentations.

## References

* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press (1995), doi:10.1017/9781108899727.
* R. F. Williams, *Classification of Subshifts of Finite Type*, Ann. of Math. (2) **98** (1973),
  120–153, doi:10.2307/1970908.
* R. Bowen and J. Franks, *Homology for Zero-Dimensional Nonwandering Sets*, Ann. of Math. (2)
  **106** (1977), 73–92, doi:10.2307/1971159.
* B. Weiss, *Subshifts of finite type and sofic systems*, Monatsh. Math. **77** (1973), 462–474,
  doi:10.1007/bf01295322.
* M. Nasu, *Topological conjugacy for sofic systems*, Ergodic Theory Dynam. Systems **6** (1986),
  265–280, doi:10.1017/s0143385700003448.
-/

universe u
open Filter Topology Set UniformSpace ExpGrowth
open scoped ENNReal NNReal Polynomial Uniformity SetRel Matrix
namespace PaperLib.Dynamics.SoficSturmianGarside
open _root_.SymbolicDynamics.FullShift
public section
private lemma continuous_of_twoCoord {E F : Type*} [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace F] [DiscreteTopology F] {X : Subshift E ℤ} {Y : Subshift F ℤ}
    (Φ : X → Y) (k₁ k₂ : ℤ)
    (hloc : ∀ (n : ℤ) (x z : X), z.1 (n + k₁) = x.1 (n + k₁) → z.1 (n + k₂) = x.1 (n + k₂) →
      (Φ z).1 n = (Φ x).1 n) : Continuous Φ :=
  Continuous.subtype_mk (continuous_pi fun n ↦ by
    rw [continuous_discrete_rng]; intro b; rw [isOpen_iff_forall_mem_open]; intro x hx
    exact ⟨(fun z : X ↦ z.1 (n + k₁)) ⁻¹' {x.1 (n + k₁)} ∩
        (fun z : X ↦ z.1 (n + k₂)) ⁻¹' {x.1 (n + k₂)},
      fun z ⟨h0, h1⟩ ↦ (hloc n x z h0 h1).trans hx,
      ((isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtype_val)).inter
        ((isOpen_discrete _).preimage ((continuous_apply _).comp continuous_subtype_val)),
      ⟨rfl, rfl⟩⟩) _

private lemma ncard_sigma_eq_sum {ι α : Type*} [Fintype ι] [Finite α] (P : ι → Set α) :
    ({s : Σ _ : ι, α | s.2 ∈ P s.1}).ncard = ∑ i : ι, (P i).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; let T : Set (Σ _ : ι, α) := {s | s.2 ∈ P s.1}
  have hT : T.toFinset = Finset.univ.sigma fun i ↦ (P i).toFinset := by ext ⟨i, a⟩; simp [T]
  change T.ncard = _; rw [← Set.coe_toFinset T, Set.ncard_coe_finset, hT, Finset.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Set.ncard_coe_finset (P i).toFinset, Set.coe_toFinset]

private lemma map_natCast_pow {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) (n : ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)) ^ n = (A ^ n).map (Nat.cast : ℕ → ℝ) := by
  induction n with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ n ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_pow {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (n : ℕ) :
    (A.map Complex.ofReal) ^ n = (A ^ n).map Complex.ofReal := by
  induction n with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ n ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma map_natCast_mul {U V W : Type*} [Fintype V] (R : Matrix U V ℕ) (S : Matrix V W ℕ) :
    (R * S).map (Nat.cast : ℕ → ℤ) = R.map (Nat.cast : ℕ → ℤ) * S.map (Nat.cast : ℕ → ℤ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_poly_mul {U V W : Type*} [Fintype V] (R : Matrix U V ℕ) (S : Matrix V W ℕ) :
    (R * S).map (fun n : ℕ ↦ Polynomial.C (n : ℤ)) =
      R.map (fun n : ℕ ↦ Polynomial.C (n : ℤ)) * S.map (fun n : ℕ ↦ Polynomial.C (n : ℤ)) := by
  ext i j; simp [Matrix.mul_apply]

/-! ### Section 1: Directed Multigraph Edge Shifts and Higher-Block SFT Recoding -/
/-- A directed multigraph `(V, E, src, tgt)` presenting a topological Markov edge shift. -/
structure EdgeSubshiftFiniteType (V : Type*) (E : Type*) where
  /-- Source vertex of each directed edge. -/
  src : E → V
  /-- Target vertex of each directed edge. -/
  tgt : E → V
namespace EdgeSubshiftFiniteType
variable {V E : Type*}
/-- Extensionality for `EdgeSubshiftFiniteType`. -/
@[ext] theorem ext {G₁ G₂ : EdgeSubshiftFiniteType V E}
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hsrc; cases htgt; rfl
section
variable [Fintype E] [DecidableEq V]
/-- The `ℕ`-valued adjacency matrix of `G`. -/
def adjMatrix (G : EdgeSubshiftFiniteType V E) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ (Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card

/-- Definitional unfolding of `adjMatrix`. -/
theorem adjMatrix_def (G : EdgeSubshiftFiniteType V E) : G.adjMatrix =
    Matrix.of fun i j ↦ (Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card := by rfl

/-- Entry evaluation of `adjMatrix`. -/
@[simp, grind =] theorem adjMatrix_apply (G : EdgeSubshiftFiniteType V E) (i j : V) :
    G.adjMatrix i j = (Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card := by rfl
end
section
variable [TopologicalSpace E] [DiscreteTopology E]
/-- The two-sided edge subshift over `ℤ` associated to `G`. -/
noncomputable def twoSidedShift (G : EdgeSubshiftFiniteType V E) : Subshift E ℤ :=
  twoSidedEdgeShift G.src G.tgt

/-- Definitional unfolding of `twoSidedShift`. -/
theorem twoSidedShift_def (G : EdgeSubshiftFiniteType V E) :
    G.twoSidedShift = twoSidedEdgeShift G.src G.tgt := by rfl

/-- Membership characterization for `twoSidedShift`. -/
@[grind =] theorem mem_twoSidedShift_iff (G : EdgeSubshiftFiniteType V E) {x : ℤ → E} :
    x ∈ G.twoSidedShift ↔ ∀ n : ℤ, G.tgt (x n) = G.src (x (n + 1)) := by
  rw [twoSidedShift_def]; exact mem_twoSidedEdgeShift_iff

/-- The one-sided edge subshift over `ℕ` associated to `G`. -/
noncomputable def oneSidedShift (G : EdgeSubshiftFiniteType V E) : Subshift E ℕ :=
  oneSidedEdgeShift G.src G.tgt

/-- Definitional unfolding of `oneSidedShift`. -/
theorem oneSidedShift_def (G : EdgeSubshiftFiniteType V E) :
    G.oneSidedShift = oneSidedEdgeShift G.src G.tgt := by rfl

/-- Membership characterization for `oneSidedShift`. -/
@[grind =] theorem mem_oneSidedShift_iff (G : EdgeSubshiftFiniteType V E) {x : ℕ → E} :
    x ∈ G.oneSidedShift ↔ ∀ n : ℕ, G.tgt (x n) = G.src (x (n + 1)) := by
  rw [oneSidedShift_def]; exact mem_oneSidedEdgeShift_iff
end
/-- Canonical directed edge type associated to `A : Matrix V V ℕ`. -/
structure MatrixEdge {V : Type*} (A : Matrix V V ℕ) where
  /-- Source vertex of the edge. -/
  src : V
  /-- Target vertex of the edge. -/
  tgt : V
  /-- Parallel-edge multiplicity index in `Fin (A src tgt)`. -/
  idx : Fin (A src tgt)

/-- Extensionality for `MatrixEdge A`. -/
theorem MatrixEdge.ext {A : Matrix V V ℕ} {e₁ e₂ : MatrixEdge A}
    (hsrc : e₁.src = e₂.src) (htgt : e₁.tgt = e₂.tgt) (hidx : e₁.idx.1 = e₂.idx.1) :
    e₁ = e₂ := by cases e₁; cases e₂; cases hsrc; cases htgt; congr; exact Fin.ext hidx

instance instUniformSpaceMatrixEdge (A : Matrix V V ℕ) : UniformSpace (MatrixEdge A) := ⊥

instance instDiscreteUniformityMatrixEdge (A : Matrix V V ℕ) :
    DiscreteUniformity (MatrixEdge A) := ⟨rfl⟩

instance instDiscreteTopologyMatrixEdge (A : Matrix V V ℕ) :
    DiscreteTopology (MatrixEdge A) := DiscreteUniformity.instDiscreteTopology _

/-- Equivalence between `MatrixEdge A` and `Σ p : V × V, Fin (A p.1 p.2)`. -/
def matrixEdgeEquivSigma (A : Matrix V V ℕ) : MatrixEdge A ≃ Σ p : V × V, Fin (A p.1 p.2) :=
  ⟨fun e ↦ ⟨(e.src, e.tgt), e.idx⟩, fun s ↦ ⟨s.1.1, s.1.2, s.2⟩,
    fun e ↦ by cases e; rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

noncomputable instance instFintypeMatrixEdge [Fintype V] (A : Matrix V V ℕ) :
    Fintype (MatrixEdge A) := Fintype.ofEquiv _ (matrixEdgeEquivSigma A).symm

instance instDecidableEqMatrixEdge [DecidableEq V] (A : Matrix V V ℕ) :
    DecidableEq (MatrixEdge A) := fun e₁ e₂ ↦
  if hs : e₁.src = e₂.src then if ht : e₁.tgt = e₂.tgt then
    if hi : e₁.idx.1 = e₂.idx.1 then isTrue (MatrixEdge.ext hs ht hi)
    else isFalse fun h ↦ hi (by cases h; rfl)
  else isFalse fun h ↦ ht (by cases h; rfl) else isFalse fun h ↦ hs (by cases h; rfl)

/-- Canonical directed multigraph presenting `A : Matrix V V ℕ`. -/
def ofMatrix (A : Matrix V V ℕ) : EdgeSubshiftFiniteType V (MatrixEdge A) :=
  ⟨MatrixEdge.src, MatrixEdge.tgt⟩

/-- Definitional unfolding of `ofMatrix`. -/
theorem ofMatrix_def (A : Matrix V V ℕ) : ofMatrix A = ⟨MatrixEdge.src, MatrixEdge.tgt⟩ := by rfl

/-- Source vertex of an edge in `ofMatrix A`. -/
@[simp, grind =] theorem ofMatrix_src (A : Matrix V V ℕ) (e : MatrixEdge A) :
    (ofMatrix A).src e = e.src := by rfl

/-- Target vertex of an edge in `ofMatrix A`. -/
@[simp, grind =] theorem ofMatrix_tgt (A : Matrix V V ℕ) (e : MatrixEdge A) :
    (ofMatrix A).tgt e = e.tgt := by rfl

/-- The adjacency matrix of `ofMatrix A` recovers `A`. -/
@[simp, grind =] theorem adjMatrix_ofMatrix [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) :
    (ofMatrix A).adjMatrix = A := by
  ext i j; rw [adjMatrix_apply]
  let eEquiv : {e : MatrixEdge A // e.src = i ∧ e.tgt = j} ≃ Fin (A i j) :=
    ⟨fun ⟨e, hs, ht⟩ ↦ ⟨e.idx.1, by simpa [hs, ht] using e.idx.2⟩, fun k ↦ ⟨⟨i, j, k⟩, rfl, rfl⟩,
      fun ⟨_, hs, ht⟩ ↦ Subtype.ext (MatrixEdge.ext hs.symm ht.symm rfl), fun _ ↦ Fin.ext rfl⟩
  simpa [ofMatrix_src, ofMatrix_tgt, Fintype.card_subtype] using Fintype.card_congr eEquiv

/-- A directed multigraph `G` is **essential** if every vertex has an outgoing and incoming edge. -/
def IsEssential (G : EdgeSubshiftFiniteType V E) : Prop :=
  (∀ v : V, ∃ e : E, G.src e = v) ∧ (∀ v : V, ∃ e : E, G.tgt e = v)

/-- Definitional unfolding of `IsEssential`. -/
theorem isEssential_def (G : EdgeSubshiftFiniteType V E) :
    G.IsEssential = ((∀ v : V, ∃ e : E, G.src e = v) ∧ (∀ v : V, ∃ e : E, G.tgt e = v)) := by rfl

/-- Characterization of `IsEssential`. -/
@[grind =] theorem isEssential_iff (G : EdgeSubshiftFiniteType V E) :
    G.IsEssential ↔ (∀ v : V, ∃ e : E, G.src e = v) ∧ (∀ v : V, ∃ e : E, G.tgt e = v) := by
  rw [isEssential_def]

/-- Essentiality of `ofMatrix A` iff every row and column has a positive entry. -/
theorem isEssential_ofMatrix_iff (A : Matrix V V ℕ) :
    (ofMatrix A).IsEssential ↔
      (∀ i : V, ∃ j : V, 0 < A i j) ∧ (∀ j : V, ∃ i : V, 0 < A i j) := by
  rw [isEssential_iff]
  refine ⟨fun ⟨ho, hi⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · obtain ⟨e, he⟩ := ho i; rw [ofMatrix_src] at he
    exact ⟨e.tgt, by simpa [he] using Fin.pos e.idx⟩
  · obtain ⟨e, he⟩ := hi j; rw [ofMatrix_tgt] at he
    exact ⟨e.src, by simpa [he] using Fin.pos e.idx⟩
  · obtain ⟨j, hj⟩ := hr i; exact ⟨⟨i, j, ⟨0, hj⟩⟩, rfl⟩
  · obtain ⟨i, hi⟩ := hc j; exact ⟨⟨i, j, ⟨0, hi⟩⟩, rfl⟩

/-- Every finite directed multigraph yields a two-sided SFT. -/
theorem isOfFiniteType [Inhabited E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    (G : EdgeSubshiftFiniteType V E) : G.twoSidedShift.IsOfFiniteType := by
  rw [twoSidedShift_def, twoSidedEdgeShift_def]; exact twoSidedMarkovShift_isOfFiniteType _

/-- Every finite directed multigraph yields a one-sided SFT. -/
theorem oneSidedShift_isOfFiniteType [Inhabited E] [TopologicalSpace E] [DiscreteTopology E]
    [Finite E] (G : EdgeSubshiftFiniteType V E) : G.oneSidedShift.IsOfFiniteType := by
  rw [oneSidedShift_def, oneSidedEdgeShift_def]; exact oneSidedMarkovShift_isOfFiniteType _

/-- Irreducibility of `G.adjMatrix.map Nat.cast` over nonempty `V` implies `G.IsEssential`. -/
theorem isEssential_of_isIrreducible [DecidableEq V] [Fintype E]
    (G : EdgeSubshiftFiniteType V E)
    (hIrr : (G.adjMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) : G.IsEssential := by
  let A : Matrix V V ℝ := G.adjMatrix.map (Nat.cast : ℕ → ℝ)
  have hpos : ∀ i j : V, 0 < A i j → ∃ e : E, G.src e = i ∧ G.tgt e = j := fun i j hij ↦ by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (G.adjMatrix_apply i j ▸ Nat.cast_pos.mp hij)
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  let _ : Quiver V := A.toQuiver
  have hfirst : ∀ {x y : V} (p : Quiver.Path x y), 0 < p.length → ∃ z : V, 0 < A x z := by
    intro x y p hp; induction p with | nil => simp at hp | @cons b c q e ih =>
      rcases eq_or_ne q.length 0 with h0 | hne
      · have hxb := Quiver.Path.eq_of_length_zero q h0; subst hxb; exact ⟨c, e.down⟩
      · exact ih (Nat.pos_of_ne_zero hne)
  rw [isEssential_iff]; refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hIrr.connected v v; obtain ⟨w, hw⟩ := hfirst p hp
    exact (hpos v w hw).imp fun _ h ↦ h.1
  · obtain ⟨p, hp⟩ := hIrr.connected v v
    cases p with | nil => simp at hp | @cons b _ _ e => exact (hpos b v e.down).imp fun _ h ↦ h.2
end EdgeSubshiftFiniteType
/-- Conjugacy `SubshiftEquiv` from `twoSidedMarkovShift M` (`{0, 1}`-matrix `M`) to
`(EdgeSubshiftFiniteType.ofMatrix M).twoSidedShift`. -/
noncomputable def twoSidedMarkovShiftEquivOfMatrix {V : Type*} [TopologicalSpace V]
    [DiscreteTopology V] {M : Matrix V V ℕ} (hM : M.IsZeroOne) :
    SubshiftEquiv (twoSidedMarkovShift M) (EdgeSubshiftFiniteType.ofMatrix M).twoSidedShift := by
  let G := EdgeSubshiftFiniteType.ofMatrix M
  have h01 : ∀ e : EdgeSubshiftFiniteType.MatrixEdge M, M e.src e.tgt = 1 ∧ e.idx.1 = 0 := fun e ↦
    have hp : 0 < M e.src e.tgt := Fin.pos e.idx
    have h1 : M e.src e.tgt = 1 := by rcases hM e.src e.tgt with h | h <;> omega
    ⟨h1, by have := e.idx.2; omega⟩
  let fwd : twoSidedMarkovShift M → G.twoSidedShift := fun x ↦
    ⟨fun n ↦ ⟨x.1 n, x.1 (n + 1), ⟨0, by have := mem_twoSidedMarkovShift_iff.mp x.2 n; omega⟩⟩,
      G.mem_twoSidedShift_iff.mpr fun _ ↦ rfl⟩
  let bwd : G.twoSidedShift → twoSidedMarkovShift M := fun y ↦
    ⟨fun n ↦ (y.1 n).src, mem_twoSidedMarkovShift_iff.mpr fun n ↦ by
      have hty : (y.1 n).tgt = (y.1 (n + 1)).src := G.mem_twoSidedShift_iff.mp y.2 n
      rw [← hty]; exact (h01 (y.1 n)).1⟩
  refine SubshiftEquiv.ofEquiv ⟨fwd, bwd, fun _ ↦ by ext _; rfl, fun y ↦ by
      ext n; exact EdgeSubshiftFiniteType.MatrixEdge.ext rfl
        (G.mem_twoSidedShift_iff.mp y.2 n).symm (h01 (y.1 n)).2.symm⟩
    (continuous_of_twoCoord fwd 0 1 fun n x z h0 h1 ↦ by
      simp only [add_zero] at h0; exact EdgeSubshiftFiniteType.MatrixEdge.ext h0 h1 rfl)
    (Continuous.subtype_mk (continuous_pi fun n ↦
      continuous_of_discreteTopology.comp ((continuous_apply n).comp continuous_subtype_val)) _)
    fun k x ↦ by
      ext n; change (fwd ((twoSidedMarkovShift M).restrictShift k x)).1 n =
        (G.twoSidedShift.restrictShift k (fwd x)).1 n
      rw [Subshift.coe_restrictShift, shift_apply]
      exact EdgeSubshiftFiniteType.MatrixEdge.ext
        (by simp [fwd, Subshift.coe_restrictShift, shift_apply])
        (by simp only [fwd, Subshift.coe_restrictShift, shift_apply]
            exact congrArg x.1 (add_assoc k n 1).symm) rfl

/-- **Higher-block recoding to edge shifts**: every two-sided SFT `X : Subshift A ℤ` over a
finite discrete alphabet is conjugate (`SubshiftEquiv`) to `G.twoSidedShift`. -/
theorem exists_edgeSubshiftFiniteType_conjugacy {A : Type u} [Inhabited A] [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {X : Subshift A ℤ} (hX : X.IsOfFiniteType) :
    ∃ (V E : Type u) (_ : Finite V) (_ : TopologicalSpace E) (_ : DiscreteTopology E)
      (_ : Finite E) (G : EdgeSubshiftFiniteType V E),
      Nonempty (SubshiftEquiv X G.twoSidedShift) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨N, _, M, hM01, e, he_shift⟩ := hX.exists_twoSidedMarkovShift_conjugacy
  exact ⟨Fin N → A, EdgeSubshiftFiniteType.MatrixEdge M, inferInstance, inferInstance,
    inferInstance, inferInstance, EdgeSubshiftFiniteType.ofMatrix M,
    ⟨(SubshiftEquiv.ofEquiv e.toEquiv e.continuous e.symm.continuous he_shift).trans
      (twoSidedMarkovShiftEquivOfMatrix hM01)⟩⟩

/-! ### Section 2: Walk Counting, Perron–Frobenius Spectral Radius, and Topological Entropy -/
section
variable {A : Type*}
/-- Length-`n` prefix word set of a two-sided configuration set `Z ⊆ A^ℤ`. -/
def twoSidedWordSet (Z : Set (ℤ → A)) (n : ℕ) : Set (Fin n → A) :=
  {w | ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k}

/-- Definitional unfolding of `twoSidedWordSet`. -/
theorem twoSidedWordSet_def (Z : Set (ℤ → A)) (n : ℕ) :
    twoSidedWordSet Z n = {w | ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k} := by rfl

/-- Membership characterization for `twoSidedWordSet`. -/
@[grind =] theorem mem_twoSidedWordSet_iff {Z : Set (ℤ → A)} {n : ℕ} {w : Fin n → A} :
    w ∈ twoSidedWordSet Z n ↔ ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k := by
  rw [twoSidedWordSet_def]; rfl

/-- Length-`n` prefix word set of a one-sided configuration set `Y ⊆ A^ℕ`. -/
def oneSidedWordSet (Y : Set (ℕ → A)) (n : ℕ) : Set (Fin n → A) :=
  {w | ∃ x ∈ Y, ∀ k : Fin n, x k = w k}

/-- Definitional unfolding of `oneSidedWordSet`. -/
theorem oneSidedWordSet_def (Y : Set (ℕ → A)) (n : ℕ) :
    oneSidedWordSet Y n = {w | ∃ x ∈ Y, ∀ k : Fin n, x k = w k} := by rfl

/-- Membership characterization for `oneSidedWordSet`. -/
@[grind =] theorem mem_oneSidedWordSet_iff {Y : Set (ℕ → A)} {n : ℕ} {w : Fin n → A} :
    w ∈ oneSidedWordSet Y n ↔ ∃ x ∈ Y, ∀ k : Fin n, x k = w k := by
  rw [oneSidedWordSet_def]; rfl
end
/-- Real spectral radius (Perron root) `(spectralRadius ℂ (A.map Complex.ofReal)).toReal`. -/
noncomputable def matrixSpectralRadius {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

/-- Definitional unfolding of `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixSpectralRadius A = (spectralRadius ℂ (A.map Complex.ofReal)).toReal := by rfl

/-- `ENNReal.ofReal (matrixSpectralRadius A) = spectralRadius ℂ (A.map Complex.ofReal)`. -/
theorem ofReal_matrixSpectralRadius {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    ENNReal.ofReal (matrixSpectralRadius A) = spectralRadius ℂ (A.map Complex.ofReal) := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  rw [matrixSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_toReal (by simp)]

private lemma coverMincard_eq_ncard_image_of_equiv {X W : Type*} [Finite W]
    {T : X → X} {F : Set X} {U : SetRel X X} {n : ℕ} (f : X → W)
    (hrel : ∀ x y : X, (x, y) ∈ Dynamics.dynEntourage T U n ↔ f x = f y) :
    Dynamics.coverMincard T F U n = ((f '' F).ncard : ℕ∞) := by
  classical
  cases nonempty_fintype W; apply le_antisymm
  · rcases F.eq_empty_or_nonempty with rfl | _; · simp
    choose g _ hfg using fun w : f '' F ↦ w.2
    have hs : Dynamics.IsDynCoverOf T F U n (Finset.univ.image g) := fun y hyF ↦
      let w : f '' F := ⟨f y, mem_image_of_mem f hyF⟩
      ⟨g w, Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ w)),
        (hrel y (g w)).mpr (hfg w).symm⟩
    exact hs.coverMincard_le_card.trans ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq
      (WithTop.coe_inj.mpr (Finset.card_univ.trans ((Set.toFinset_card _).symm.trans
        (Set.ncard_eq_toFinset_card' _).symm))))
  · refine le_iInf₂ fun s hs ↦ WithTop.coe_le_coe.mpr ?_
    refine (Set.ncard_le_ncard (t := f '' (s : Set X)) ?_).trans
      ((Set.ncard_image_le s.finite_toSet).trans_eq (Set.ncard_coe_finset s))
    rintro _ ⟨y, hyF, rfl⟩; obtain ⟨x, hxs, hyx⟩ := hs hyF; exact ⟨x, hxs, ((hrel y x).mp hyx).symm⟩

private lemma uniformity_pi_discrete {ι A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    𝓤 (ι → A) = ⨅ j : ι, 𝓟 {p : (ι → A) × (ι → A) | p.1 j = p.2 j} := by
  rw [Pi.uniformity]; exact iInf_congr fun _ ↦ by
    rw [DiscreteUniformity.eq_principal_setRelId A, comap_principal]; rfl

private lemma hasBasis_pi_int_discrete {A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (ℤ → A)).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ {p : (ℤ → A) × (ℤ → A) | ∀ j : ℤ, _root_.abs j ≤ (m : ℤ) → p.1 j = p.2 j}) := by
  rw [uniformity_pi_discrete]
  exact (hasBasis_iInf_principal_finite _).to_hasBasis
    (fun S hS ↦ ⟨hS.toFinset.sup Int.natAbs, trivial, fun p hp ↦ mem_iInter₂.mpr fun j hj ↦ hp j
      (Int.natCast_natAbs j ▸ Nat.cast_le.mpr (Finset.le_sup (hS.mem_toFinset.mpr hj)))⟩)
    (fun m _ ↦ ⟨(Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ), Finset.finite_toSet _, fun p hp j hj ↦
      mem_iInter₂.mp hp j (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hj)))⟩)

private lemma hasBasis_pi_nat_discrete {A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (ℕ → A)).HasBasis (fun m : ℕ ↦ 1 ≤ m)
      (fun m ↦ {p : (ℕ → A) × (ℕ → A) | ∀ j < m, p.1 j = p.2 j}) := by
  rw [uniformity_pi_discrete]
  exact (hasBasis_iInf_principal_finite _).to_hasBasis
    (fun S hS ↦ ⟨hS.toFinset.sup id + 1, Nat.le_add_left 1 _, fun p hp ↦ mem_iInter₂.mpr fun j hj ↦
      hp j (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hS.mem_toFinset.mpr hj)))⟩)
    (fun m _ ↦ ⟨(Finset.range m : Set ℕ), Finset.finite_toSet _, fun p hp j hj ↦
      mem_iInter₂.mp hp j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))⟩)

private lemma coverMincard_twoSidedShift_subshift {A : Type*} [Finite A] [UniformSpace A]
    (S : Subshift A ℤ) (m n : ℕ) (hn : 1 ≤ n) :
    (Dynamics.coverMincard ⇑(Dynamics.twoSidedShift A) (S : Set (ℤ → A))
        {p : (ℤ → A) × (ℤ → A) | ∀ j : ℤ, _root_.abs j ≤ (m : ℤ) → p.1 j = p.2 j} n).toENNReal =
      ((twoSidedWordSet (S : Set (ℤ → A)) (n + 2 * m)).ncard : ℝ≥0∞) := by
  let f : (ℤ → A) → (Fin (n + 2 * m) → A) := fun x k ↦ x ((k.1 : ℤ) - (m : ℤ))
  have himg : f '' (S : Set (ℤ → A)) = twoSidedWordSet (S : Set (ℤ → A)) (n + 2 * m) := by
    ext w; simp only [mem_image, mem_twoSidedWordSet_iff, funext_iff, f]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨shift (-(m : ℤ)) x, (S.restrictShift (-(m : ℤ)) ⟨x, hx⟩).2,
        fun k ↦ by simpa [shift_apply, add_comm, sub_eq_add_neg] using hxw k⟩,
      fun ⟨y, hy, hyw⟩ ↦ ⟨shift (m : ℤ) y, (S.restrictShift (m : ℤ) ⟨y, hy⟩).2,
        fun k ↦ by simpa [shift_apply, add_comm, sub_add_cancel] using hyw k⟩⟩
  rw [← ENat.toENNReal_coe, ← himg]; congr 1
  refine coverMincard_eq_ncard_image_of_equiv f fun x y ↦ ?_
  rw [Dynamics.mem_dynEntourage, funext_iff]
  change (∀ k < n, ∀ j : ℤ, _root_.abs j ≤ (m : ℤ) →
      (⇑(Dynamics.twoSidedShift A))^[k] x j = (⇑(Dynamics.twoSidedShift A))^[k] y j) ↔
    ∀ r : Fin (n + 2 * m), x ((r.1 : ℤ) - (m : ℤ)) = y ((r.1 : ℤ) - (m : ℤ))
  simp only [Dynamics.twoSidedShift_iterate_apply]; refine ⟨fun h ⟨r, hr⟩ ↦ ?_,
    fun h k hk j hj ↦ ?_⟩
  · by_cases hle : (r : ℤ) ≤ 2 * (m : ℤ)
    · simpa using h 0 (by omega) ((r : ℤ) - (m : ℤ)) (abs_le.mpr ⟨by omega, by omega⟩)
    · simpa only [show (m : ℤ) + ((r - 2 * m : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) by omega] using
        h (r - 2 * m) (by omega) (m : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg m)])
  · have := abs_le.mp hj; let r : ℕ := (j + (k : ℤ) + (m : ℤ)).toNat
    simpa only [show (r : ℤ) - (m : ℤ) = j + (k : ℤ) by omega] using h ⟨r, by omega⟩

private lemma coverMincard_oneSidedShift_subshift {A : Type*} [Finite A] [UniformSpace A]
    (S : Subshift A ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Dynamics.coverMincard Dynamics.oneSidedShift (S : Set (ℕ → A))
        {p : (ℕ → A) × (ℕ → A) | ∀ j < m, p.1 j = p.2 j} n).toENNReal =
      ((oneSidedWordSet (S : Set (ℕ → A)) (n + (m - 1))).ncard : ℝ≥0∞) := by
  let f : (ℕ → A) → (Fin (n + (m - 1)) → A) := fun x k ↦ x k.1
  have himg : f '' (S : Set (ℕ → A)) = oneSidedWordSet (S : Set (ℕ → A)) (n + (m - 1)) := by
    ext w; simp [mem_image, mem_oneSidedWordSet_iff, funext_iff, f]
  rw [← ENat.toENNReal_coe, ← himg]; congr 1
  refine coverMincard_eq_ncard_image_of_equiv f fun x y ↦ ?_
  rw [Dynamics.mem_dynEntourage, funext_iff]
  change (∀ k < n, ∀ j < m, Dynamics.oneSidedShift^[k] x j = Dynamics.oneSidedShift^[k] y j) ↔
    ∀ r : Fin (n + (m - 1)), x r.1 = y r.1
  simp only [Dynamics.oneSidedShift_iterate_apply]
  refine ⟨fun h ⟨r, hr⟩ ↦ ?_, fun h k hk j hj ↦ by simpa [Nat.add_comm] using h ⟨k + j, by omega⟩⟩
  by_cases hlt : r < n
  · simpa using h r hlt 0 (by omega)
  · simpa only [show (r - (n - 1)) + (n - 1) = r by omega] using
      h (n - 1) (by omega) (r - (n - 1)) (by omega)

private lemma mem_twoSidedWordSet_edgeShift_iff {V E : Type*} [TopologicalSpace E]
    [DiscreteTopology E] (G : EdgeSubshiftFiniteType V E) (hG : G.IsEssential)
    {n : ℕ} (hn : 0 < n) {w : Fin n → E} :
    w ∈ twoSidedWordSet (G.twoSidedShift : Set (ℤ → E)) n ↔
      ∀ (k : ℕ) (hk : k + 1 < n), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩) := by
  rw [mem_twoSidedWordSet_iff]; refine ⟨fun ⟨x, hx, hxw⟩ k hk ↦ ?_, fun hw ↦ ?_⟩
  · have h1 : x ((k : ℤ) + 1) = w ⟨k + 1, hk⟩ := by simpa [Nat.cast_add] using hxw ⟨k + 1, hk⟩
    simpa [hxw ⟨k, by omega⟩, h1] using (G.mem_twoSidedShift_iff.mp hx) (k : ℤ)
  · choose outE hout using hG.1; choose inE hin using hG.2
    let sR : E → E := fun e ↦ outE (G.tgt e); let sL : E → E := fun e ↦ inE (G.src e)
    let x : ℤ → E := fun z ↦
      if hz0 : 0 ≤ z then
        if hzn : z.toNat < n then w ⟨z.toNat, hzn⟩ else sR^[z.toNat - (n - 1)] (w ⟨n - 1, by omega⟩)
      else sL^[(-z).toNat] (w ⟨0, hn⟩)
    refine ⟨x, G.mem_twoSidedShift_iff.mpr fun z ↦ ?_, fun k ↦ by
      dsimp only [x]
      rw [dite_eq_left (Int.natCast_nonneg k.1), Int.toNat_natCast, dite_eq_left k.2]⟩
    dsimp only [x]; by_cases hz0 : 0 ≤ z
    · rw [dite_eq_left hz0, dite_eq_left (show 0 ≤ z + 1 by omega)]
      by_cases hzn1 : (z + 1).toNat < n
      · rw [dite_eq_left (by omega), dite_eq_left hzn1]
        simpa [show (z + 1).toNat = z.toNat + 1 by omega] using hw z.toNat (by omega)
      · by_cases hzn : z.toNat < n
        · rw [dite_eq_left hzn, dite_eq_right hzn1, show (z + 1).toNat - (n - 1) = 1 by omega,
            Function.iterate_one]; simp only [sR, show z.toNat =
              n - 1 by omega]; exact (hout _).symm
        · rw [dite_eq_right hzn, dite_eq_right hzn1,
            show (z + 1).toNat - (n - 1) = (z.toNat - (n - 1)) + 1 by omega,
            Function.iterate_succ_apply']; exact (hout _).symm
    · rw [dite_eq_right hz0]; by_cases hz1 : 0 ≤ z + 1
      · rw [dite_eq_left hz1, dite_eq_left (by omega)]
        have hz_eq : z = -1 := by omega
        subst hz_eq
        simp only [Int.reduceNeg, neg_neg, Int.toNat_one, Function.iterate_one, neg_add_cancel,
          Int.toNat_zero]; exact hin _
      · rw [dite_eq_right hz1, show (-z).toNat = (-(z + 1)).toNat + 1 by omega,
          Function.iterate_succ_apply']; exact hin _

private lemma mem_oneSidedWordSet_edgeShift_iff {V E : Type*} [TopologicalSpace E]
    [DiscreteTopology E] (G : EdgeSubshiftFiniteType V E) (hG : G.IsEssential)
    {n : ℕ} (hn : 0 < n) {w : Fin n → E} :
    w ∈ oneSidedWordSet (G.oneSidedShift : Set (ℕ → E)) n ↔
      ∀ (k : ℕ) (hk : k + 1 < n), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩) := by
  rw [mem_oneSidedWordSet_iff]; refine ⟨fun ⟨x, hx, hxw⟩ k hk ↦ ?_, fun hw ↦ ?_⟩
  · simpa [hxw ⟨k, by omega⟩, hxw ⟨k + 1, hk⟩] using (G.mem_oneSidedShift_iff.mp hx) k
  · obtain ⟨x, hx, hxw⟩ := (mem_twoSidedWordSet_edgeShift_iff G hG hn).mpr hw
    exact ⟨fun k ↦ x (k : ℤ), G.mem_oneSidedShift_iff.mpr fun k ↦ by
      simpa [Nat.cast_add] using G.mem_twoSidedShift_iff.mp hx (k : ℤ), hxw⟩

private lemma ncard_walks_eq_adjMatrix_pow {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeSubshiftFiniteType V E) (m : ℕ) (i j : V) :
    ({w : Fin (m + 1) → E | G.src (w 0) = i ∧ G.tgt (w (Fin.last m)) = j ∧
        ∀ (k : ℕ) (hk : k + 1 < m + 1), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩)}).ncard =
      (G.adjMatrix ^ (m + 1)) i j := by
  classical
  induction m generalizing i with
  | zero =>
    rw [pow_one, G.adjMatrix_apply, ← Set.ncard_coe_finset]
    exact Set.ncard_congr (fun w _ ↦ w 0)
      (fun _ ⟨hs, ht, _⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩)
      (fun _ _ _ _ h ↦ funext fun k ↦ by fin_cases k; exact h)
      (fun e he ↦ by rcases (Finset.mem_filter.mp he).2 with ⟨hs, ht⟩; exact
        ⟨fun _ ↦ e, ⟨hs, ht, fun k hk ↦ by omega⟩, rfl⟩)
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    let S₁ (l : V) : Set E := {e | G.src e = i ∧ G.tgt e = l}
    let S₂ (l : V) : Set (Fin (m + 1) → E) := {u | G.src (u 0) = l ∧ G.tgt (u (Fin.last m)) = j ∧
      ∀ (k : ℕ) (hk : k + 1 < m + 1), G.tgt (u ⟨k, by omega⟩) = G.src (u ⟨k + 1, hk⟩)}
    let P (l : V) : Set (E × (Fin (m + 1) → E)) := S₁ l ×ˢ S₂ l
    have hbij : ({w : Fin (m + 2) → E | G.src (w 0) = i ∧ G.tgt (w (Fin.last (m + 1))) = j ∧
        ∀ (k : ℕ) (hk : k + 1 < m + 2), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩)}).ncard =
        ({s : Σ _ : V, E × (Fin (m + 1) → E) | s.2 ∈ P s.1}).ncard := by
      refine Set.ncard_congr (fun w _ ↦ ⟨G.tgt (w 0), (w 0, Fin.tail w)⟩)
        (fun w ⟨hs, ht, hw⟩ ↦ ⟨⟨hs, rfl⟩, by simpa [Fin.tail] using (hw 0 (by omega)).symm,
          by simpa [Fin.tail, Fin.last] using ht,
          fun k hk ↦ by simpa [Fin.tail] using hw (k + 1) (by omega)⟩)
        (fun w₁ w₂ _ _ h ↦ by
          have hp : (w₁ 0, Fin.tail w₁) = (w₂ 0, Fin.tail w₂) := by
            simpa using eq_of_heq (Sigma.mk.inj h).2
          ext k; exact Fin.cases (congrArg Prod.fst hp)
            (fun r ↦ congrFun (congrArg Prod.snd hp) r) k) ?_
      rintro ⟨l, e, u⟩ ⟨⟨hes, het⟩, hus, hut, huw⟩
      refine ⟨Fin.cons (α := fun _ ↦ E) e u, ⟨by simpa using hes, ?_, fun k hk ↦ ?_⟩,
        Sigma.ext (by simpa using het) (heq_of_eq (Prod.ext rfl (by ext r; rfl)))⟩
      · change G.tgt (Fin.cons (α := fun _ ↦ E) e u (Fin.last m).succ) = j; simpa using hut
      · cases k with | zero => simpa using het.trans hus.symm | succ k =>
          change G.tgt (Fin.cons (α := fun _ ↦ E) e u (⟨k, by omega⟩ : Fin (m + 1)).succ) =
            G.src (Fin.cons (α := fun _ ↦ E) e u (⟨k + 1, by omega⟩ : Fin (m + 1)).succ)
          rw [Fin.cons_succ, Fin.cons_succ]; exact huw k (by omega)
    rw [hbij, ncard_sigma_eq_sum P]
    refine Finset.sum_congr rfl fun l _ ↦ by
      rw [Set.ncard_prod, ih l,
        show S₁ l = ((Finset.univ.filter fun e ↦ G.src e = i ∧ G.tgt e = l) : Set E) by
          ext e; simp [S₁], Set.ncard_coe_finset, G.adjMatrix_apply]

/-- **Exact two-sided walk-count formula**: for essential `G` and `n > 0`,
`(twoSidedWordSet G.twoSidedShift n).ncard = ∑ i j, (G.adjMatrix ^ n) i j`. -/
theorem ncard_twoSidedWordSet_edgeShift {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [TopologicalSpace E] [DiscreteTopology E] (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) {n : ℕ} (hn : 0 < n) :
    (twoSidedWordSet (G.twoSidedShift : Set (ℤ → E)) n).ncard =
      ∑ i : V, ∑ j : V, (G.adjMatrix ^ n) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let W (p : V × V) : Set (Fin (m + 1) → E) := {w | G.src (w 0) = p.1 ∧ G.tgt (w (Fin.last m)) = p.2
    ∧ ∀ (k : ℕ) (hk : k + 1 < m + 1), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩)}
  rw [Set.ncard_congr (t := {s : Σ _ : V × V, Fin (m + 1) → E | s.2 ∈ W s.1})
      (fun w _ ↦ ⟨(G.src (w 0), G.tgt (w (Fin.last m))), w⟩)
      (fun _ hw ↦ ⟨rfl, rfl, (mem_twoSidedWordSet_edgeShift_iff G hG (Nat.succ_pos m)).mp hw⟩)
      (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
      (fun ⟨⟨_, _⟩, w⟩ ⟨hs, ht, hwalk⟩ ↦ ⟨w,
        (mem_twoSidedWordSet_edgeShift_iff G hG (Nat.succ_pos m)).mpr hwalk,
        Sigma.ext (Prod.ext hs ht) (HEq.refl w)⟩), ncard_sigma_eq_sum W, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    ncard_walks_eq_adjMatrix_pow G m i j

/-- **Exact one-sided walk-count formula**: for essential `G` and `n > 0`,
`(oneSidedWordSet G.oneSidedShift n).ncard = ∑ i j, (G.adjMatrix ^ n) i j`. -/
theorem ncard_oneSidedWordSet_edgeShift {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [TopologicalSpace E] [DiscreteTopology E] (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) {n : ℕ} (hn : 0 < n) :
    (oneSidedWordSet (G.oneSidedShift : Set (ℕ → E)) n).ncard =
      ∑ i : V, ∑ j : V, (G.adjMatrix ^ n) i j := by
  have heq : oneSidedWordSet (G.oneSidedShift : Set (ℕ → E)) n =
      twoSidedWordSet (G.twoSidedShift : Set (ℤ → E)) n := by
    ext w; rw [mem_oneSidedWordSet_edgeShift_iff G hG hn, mem_twoSidedWordSet_edgeShift_iff G hG hn]
  rw [heq]; exact ncard_twoSidedWordSet_edgeShift G hG hn

private lemma pow_nonneg_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : V) : 0 ≤ (A ^ n) i j := by
  induction n generalizing i with
  | zero => by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (ih k)

/-- **Gelfand spectral-radius growth limit** for total entry sums of powers of a nonnegative
real matrix `A` on a nonempty finite index set `V`. -/
theorem tendsto_entrySum_rpow_inv_spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Tendsto (fun n : ℕ ↦ (∑ i : V, ∑ j : V, (A ^ n) i j) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (matrixSpectralRadius A)) := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  have hgel : Tendsto (fun n : ℕ ↦ ‖(A.map Complex.ofReal) ^ n‖ ^ (n : ℝ)⁻¹)
      atTop (𝓝 (matrixSpectralRadius A)) := by
    rw [matrixSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
    exact tendsto_gelfandRadius (A.map Complex.ofReal)
  have hrow : ∀ (n : ℕ) (i : V), ((∑ j : V, ‖((A ^ n).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) =
      ∑ j : V, (A ^ n) i j := fun n i ↦ by
    rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg_of_nonneg hA n i j)]
  have hnn : ∀ n i, 0 ≤ ∑ j : V, (A ^ n) i j := fun n i ↦
    Finset.sum_nonneg fun j _ ↦ pow_nonneg_of_nonneg hA n i j
  have hnorm_le : ∀ n : ℕ, ‖(A.map Complex.ofReal) ^ n‖ ≤ ∑ i : V, ∑ j : V, (A ^ n) i j :=
    fun n ↦ by
      rw [map_ofReal_pow, Matrix.linfty_opNorm_def]
      let Snn : ℝ≥0 := ⟨∑ i : V, ∑ j : V, (A ^ n) i j, Finset.sum_nonneg fun i _ ↦ hnn n i⟩
      change ((Finset.univ.sup fun i : V ↦
        ∑ j : V, ‖((A ^ n).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) ≤ (Snn : ℝ)
      rw [NNReal.coe_le_coe]; exact Finset.sup_le fun i _ ↦ by
        rw [← NNReal.coe_le_coe, hrow n i]; exact Finset.single_le_sum (fun r _ ↦ hnn n r) (by simp)
  have hsum_le : ∀ n : ℕ, ∑ i : V, ∑ j : V, (A ^ n) i j ≤
      (Fintype.card V : ℝ) * ‖(A.map Complex.ofReal) ^ n‖ := fun n ↦ by
    rw [map_ofReal_pow, Matrix.linfty_opNorm_def]
    exact (Finset.sum_le_sum (g := fun _ : V ↦ ((Finset.univ.sup fun r : V ↦
      ∑ j : V, ‖((A ^ n).map Complex.ofReal) r j‖₊ : ℝ≥0) : ℝ)) fun i _ ↦ by
        rw [← hrow n i, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun r : V ↦ ∑ j : V, ‖((A ^ n).map Complex.ofReal) r j‖₊)
          (Finset.mem_univ i)).trans_eq (by simp)
  have hc : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Tendsto (fun n : ℕ ↦ (Fintype.card V : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hgel (by simpa [one_mul] using hcard.mul hgel)
    ((eventually_ge_atTop 1).mono fun n _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hnorm_le n) (by positivity))
    ((eventually_ge_atTop 1).mono fun n _ ↦
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hnn n i) (hsum_le n) (by positivity)).trans_eq
        (Real.mul_rpow hc.le (norm_nonneg _)))
section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
omit [Fintype V] in
private lemma adjMatrix_pos_of_out (G : EdgeSubshiftFiniteType V E) (hG : G.IsEssential) (i : V) :
    ∃ j : V, 1 ≤ (G.adjMatrix.map (Nat.cast : ℕ → ℝ)) i j := by
  obtain ⟨e, he⟩ := hG.1 i
  have hpos : 0 < G.adjMatrix i (G.tgt e) := by
    rw [G.adjMatrix_apply, Finset.card_pos]
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, rfl⟩⟩
  exact ⟨G.tgt e, by simpa using (Nat.one_le_cast (α := ℝ)).mpr hpos⟩

/-- For an essential finite graph `G` on a nonempty vertex set, `1 ≤ matrixSpectralRadius`. -/
theorem one_le_matrixSpectralRadius_adjMatrix [Nonempty V] (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) : 1 ≤ matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ)) := by
  let M : Matrix V V ℝ := G.adjMatrix.map (Nat.cast : ℕ → ℝ)
  have hle : ENNReal.ofReal 1 ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
    refine Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec (fun _ _ ↦ Nat.cast_nonneg _)
      (fun _ ↦ zero_le_one) (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V))) fun i ↦ ?_
    obtain ⟨j, hj⟩ := adjMatrix_pos_of_out G hG i
    simpa [Matrix.mulVec, dotProduct] using hj.trans
      (Finset.single_le_sum (fun l _ ↦ Nat.cast_nonneg (G.adjMatrix i l)) (Finset.mem_univ j))
  rw [← ofReal_matrixSpectralRadius M] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private lemma expGrowthSup_adjMatrix_entrySum_shift [Nonempty V] (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) {c : ℕ → ℕ}
    (hc : ∀ n, 0 < n → c n = ∑ i : V, ∑ j : V, (G.adjMatrix ^ n) i j) (k : ℕ) :
    expGrowthSup (fun n ↦ (c (n + k) : ℝ≥0∞)) =
      ((Real.log (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ))) : ℝ) : EReal) := by
  let M : Matrix V V ℝ := G.adjMatrix.map (Nat.cast : ℕ → ℝ)
  have hMnn : ∀ i j, 0 ≤ M i j := fun _ _ ↦ Nat.cast_nonneg _
  have hρ : 0 < matrixSpectralRadius M :=
    lt_of_lt_of_le zero_lt_one (one_le_matrixSpectralRadius_adjMatrix G hG)
  have htend_log := (Real.continuousAt_log hρ.ne').tendsto.comp
    (tendsto_entrySum_rpow_inv_spectralRadius hMnn)
  have hcast : ∀ n : ℕ, 0 < n → (c n : ℝ) = ∑ i : V, ∑ j : V, (M ^ n) i j := fun n hn ↦ by
    rw [hc n hn, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [M, map_natCast_pow]
  have hc_pos : ∀ n : ℕ, 0 < n → 0 < (c n : ℝ) := fun n hn ↦ by
    have hrow1 : ∀ r : ℕ, ∀ i : V, (1 : ℝ) ≤ ∑ j : V, (M ^ r) i j := fun r ↦ by
      induction r with | zero => intro i; simp [Matrix.one_apply] | succ r ih =>
        intro i; obtain ⟨w, hw⟩ := adjMatrix_pos_of_out G hG i
        calc (1 : ℝ) ≤ M i w * ∑ j : V, (M ^ r) w j :=
              (by simpa using ih w : (1 : ℝ) ≤ 1 * _).trans (mul_le_mul_of_nonneg_right hw
                (Finset.sum_nonneg fun j _ ↦ pow_nonneg_of_nonneg hMnn r _ j))
          _ ≤ ∑ l : V, M i l * ∑ j : V, (M ^ r) l j := Finset.single_le_sum (fun l _ ↦
              mul_nonneg (hMnn i l) (Finset.sum_nonneg fun j _ ↦ pow_nonneg_of_nonneg hMnn r l j))
              (Finset.mem_univ w)
          _ = ∑ j : V, (M ^ (r + 1)) i j := by
              simp_rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
    rw [hcast n hn]
    have h1 := hrow1 n (Classical.arbitrary V)
    have h2 := Finset.single_le_sum (f := fun i : V ↦ ∑ j : V, (M ^ n) i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg_of_nonneg hMnn n i j)
      (Finset.mem_univ (Classical.arbitrary V))
    linarith
  have hratio : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)) :
        Tendsto (fun n : ℕ ↦ 1 + (k : ℝ) / (n : ℝ)) atTop (𝓝 1)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]; push_cast; ring)
  have htend_shift : Tendsto (fun n : ℕ ↦
      Real.log ((∑ i : V, ∑ j : V, (M ^ (n + k)) i j) ^ ((n + k : ℕ) : ℝ)⁻¹) *
        (((n + k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (Real.log (matrixSpectralRadius M))) := by
    simpa [mul_one, Function.comp_def] using (htend_log.comp (tendsto_add_atTop_nat k)).mul hratio
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.log (c (n + k) : ℝ≥0∞) / (n : EReal) =
      ((Real.log ((∑ i : V, ∑ j : V, (M ^ (n + k)) i j) ^ ((n + k : ℕ) : ℝ)⁻¹) *
        (((n + k : ℕ) : ℝ) / (n : ℝ)) : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hnk : 0 < n + k := by omega
      have hnk0 : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk.ne'
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (hc_pos (n + k) hnk),
        ← EReal.coe_natCast, ← EReal.coe_div, hcast (n + k) hnk,
        Real.log_rpow (by rw [← hcast (n + k) hnk]; exact hc_pos (n + k) hnk)]
      congr 1; field_simp [hnk0]
  rw [expGrowthSup]
  exact ((EReal.tendsto_coe.mpr htend_shift).congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq

private lemma coverEntropy_eq_of_basis_const {X ι : Type*} [UniformSpace X] {T : X → X}
    {F : Set X} {p : ι → Prop} {s : ι → SetRel X X} (hb : (𝓤 X).HasBasis p s) {i₀ : ι}
    (hi₀ : p i₀) {L : EReal} (hconst : ∀ i, p i → Dynamics.coverEntropyEntourage T F (s i) = L) :
    Dynamics.coverEntropy T F = L := by
  rw [Dynamics.coverEntropy_eq_iSup_basis hb]
  exact le_antisymm (iSup₂_le fun i hi ↦ (hconst i hi).le)
    ((hconst i₀ hi₀).symm.trans_le (le_iSup₂ (f := fun i (_ : p i) ↦
      Dynamics.coverEntropyEntourage T F (s i)) i₀ hi₀))
variable [UniformSpace E] [DiscreteUniformity E]
/-- **Topological entropy of an essential edge shift equals log spectral radius** (two-sided). -/
theorem sft_topologicalEntropy_eq_logSpectralRadius (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift E) (G.twoSidedShift : Set (ℤ → E)) =
      ENNReal.log (ENNReal.ofReal (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ)))) := by
  by_cases hV : Nonempty V
  · rw [ENNReal.log_ofReal_of_pos (lt_of_lt_of_le zero_lt_one
      (one_le_matrixSpectralRadius_adjMatrix G hG))]
    exact coverEntropy_eq_of_basis_const hasBasis_pi_int_discrete (i₀ := 0) trivial fun m _ ↦
      (expGrowthSup_congr ((eventually_ge_atTop 1).mono fun n hn ↦
        coverMincard_twoSidedShift_subshift G.twoSidedShift m n hn)).trans
        (expGrowthSup_adjMatrix_entrySum_shift G hG
          (fun n hn ↦ ncard_twoSidedWordSet_edgeShift G hG hn) (2 * m))
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty E := ⟨fun e ↦ IsEmpty.false (G.src e)⟩
    have hempty : (G.twoSidedShift : Set (ℤ → E)) = ∅ := by
      ext x; exact iff_of_false (fun _ ↦ IsEmpty.false (x 0)) id
    rw [hempty, Dynamics.coverEntropy_empty, matrixSpectralRadius_def]; simp [spectralRadius]

/-- Real-logarithm coercion form of `sft_topologicalEntropy_eq_logSpectralRadius`. -/
theorem sft_topologicalEntropy_eq_realLog_spectralRadius [Nonempty V]
    (G : EdgeSubshiftFiniteType V E) (hG : G.IsEssential) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift E) (G.twoSidedShift : Set (ℤ → E)) =
      ((Real.log (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ))) : ℝ) : EReal) := by
  rw [sft_topologicalEntropy_eq_logSpectralRadius G hG, ENNReal.log_ofReal_of_pos
    (lt_of_lt_of_le zero_lt_one (one_le_matrixSpectralRadius_adjMatrix G hG))]

/-- **One-sided edge-shift entropy equals log spectral radius** for essential finite `G`. -/
theorem oneSided_sft_topologicalEntropy_eq_logSpectralRadius (G : EdgeSubshiftFiniteType V E)
    (hG : G.IsEssential) :
    Dynamics.coverEntropy Dynamics.oneSidedShift (G.oneSidedShift : Set (ℕ → E)) =
      ENNReal.log (ENNReal.ofReal (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ)))) := by
  by_cases hV : Nonempty V
  · rw [ENNReal.log_ofReal_of_pos (lt_of_lt_of_le zero_lt_one
      (one_le_matrixSpectralRadius_adjMatrix G hG))]
    exact coverEntropy_eq_of_basis_const hasBasis_pi_nat_discrete (i₀ := 1) le_rfl fun m hm ↦
      (expGrowthSup_congr ((eventually_ge_atTop 1).mono fun n hn ↦
        coverMincard_oneSidedShift_subshift G.oneSidedShift hm hn)).trans
        (expGrowthSup_adjMatrix_entrySum_shift G hG
          (fun n hn ↦ ncard_oneSidedWordSet_edgeShift G hG hn) (m - 1))
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty E := ⟨fun e ↦ IsEmpty.false (G.src e)⟩
    have hempty : (G.oneSidedShift : Set (ℕ → E)) = ∅ := by
      ext x; exact iff_of_false (fun _ ↦ IsEmpty.false (x 0)) id
    rw [hempty, Dynamics.coverEntropy_empty, matrixSpectralRadius_def]; simp [spectralRadius]

/-- **Irreducible edge-shift entropy**: both two-sided and one-sided entropies equal
`ENNReal.log (ENNReal.ofReal (matrixSpectralRadius (G.adjMatrix.map Nat.cast)))`. -/
theorem sft_topologicalEntropy_eq_logSpectralRadius_of_isIrreducible
    (G : EdgeSubshiftFiniteType V E)
    (hIrr : (G.adjMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift E) (G.twoSidedShift : Set (ℤ → E)) =
        ENNReal.log (ENNReal.ofReal (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ)))) ∧
      Dynamics.coverEntropy Dynamics.oneSidedShift (G.oneSidedShift : Set (ℕ → E)) =
        ENNReal.log (ENNReal.ofReal (matrixSpectralRadius (G.adjMatrix.map (Nat.cast : ℕ → ℝ)))) :=
  let hEss := G.isEssential_of_isIrreducible hIrr
  ⟨sft_topologicalEntropy_eq_logSpectralRadius G hEss,
    oneSided_sft_topologicalEntropy_eq_logSpectralRadius G hEss⟩
end

/-! ### Section 3: Williams Strong Shift Equivalence, Zeta Polynomial, Traces, and Bowen–Franks -/
section
variable {U V : Type*} [Fintype U] [Fintype V]
/-- **Williams elementary strong shift equivalence**: `A = R * S` and `B = S * R` over `ℕ`. -/
def ElementaryStrongShiftEquiv (A : Matrix U U ℕ) (B : Matrix V V ℕ) : Prop :=
  ∃ (R : Matrix U V ℕ) (S : Matrix V U ℕ), A = R * S ∧ B = S * R

/-- Definitional unfolding of `ElementaryStrongShiftEquiv`. -/
theorem elementaryStrongShiftEquiv_def (A : Matrix U U ℕ) (B : Matrix V V ℕ) :
    ElementaryStrongShiftEquiv A B =
      ∃ (R : Matrix U V ℕ) (S : Matrix V U ℕ), A = R * S ∧ B = S * R := by rfl

/-- Characterization of `ElementaryStrongShiftEquiv`. -/
@[grind =] theorem elementaryStrongShiftEquiv_iff {A : Matrix U U ℕ} {B : Matrix V V ℕ} :
    ElementaryStrongShiftEquiv A B ↔
      ∃ (R : Matrix U V ℕ) (S : Matrix V U ℕ), A = R * S ∧ B = S * R := by
  rw [elementaryStrongShiftEquiv_def]

/-- Symmetry of elementary strong shift equivalence. -/
theorem ElementaryStrongShiftEquiv.symm {A : Matrix U U ℕ} {B : Matrix V V ℕ}
    (h : ElementaryStrongShiftEquiv A B) : ElementaryStrongShiftEquiv B A := by
  rcases h with ⟨R, S, hA, hB⟩; exact ⟨S, R, hB, hA⟩
end
/-- **Williams strong shift equivalence**: reflexive–transitive closure of elementary strong shift
equivalence across finite index types in universe `u`. -/
inductive StrongShiftEquiv :
    ∀ {U V : Type u} [Fintype U] [Fintype V], Matrix U U ℕ → Matrix V V ℕ → Prop
  | refl {U : Type u} [Fintype U] (A : Matrix U U ℕ) : StrongShiftEquiv A A
  | step {U V W : Type u} [Fintype U] [Fintype V] [Fintype W]
      {A : Matrix U U ℕ} {B : Matrix V V ℕ} {C : Matrix W W ℕ} :
      ElementaryStrongShiftEquiv A B → StrongShiftEquiv B C → StrongShiftEquiv A C

/-- An elementary strong shift equivalence yields a strong shift equivalence. -/
theorem StrongShiftEquiv.of_elementary {U V : Type u} [Fintype U] [Fintype V]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} (h : ElementaryStrongShiftEquiv A B) :
    StrongShiftEquiv A B := StrongShiftEquiv.step h (StrongShiftEquiv.refl B)

/-- Transitivity of strong shift equivalence. -/
theorem StrongShiftEquiv.trans {U V W : Type u} [Fintype U] [Fintype V] [Fintype W]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} {C : Matrix W W ℕ}
    (h₁ : StrongShiftEquiv A B) (h₂ : StrongShiftEquiv B C) : StrongShiftEquiv A C := by
  induction h₁ with | refl => exact h₂ | step hAB _ ih => exact StrongShiftEquiv.step hAB (ih h₂)

/-- Symmetry of strong shift equivalence. -/
theorem StrongShiftEquiv.symm {U V : Type u} [Fintype U] [Fintype V]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} (h : StrongShiftEquiv A B) : StrongShiftEquiv B A := by
  induction h with
  | refl A => exact StrongShiftEquiv.refl A
  | step hAB _ ih => exact ih.trans (StrongShiftEquiv.of_elementary hAB.symm)

private lemma strongShiftEquiv_rec_dec {P : ∀ {U V : Type u} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V], Matrix U U ℕ → Matrix V V ℕ → Prop}
    (hrefl : ∀ {U : Type u} [Fintype U] [DecidableEq U] (A : Matrix U U ℕ), P A A)
    (hstep : ∀ {U V W : Type u} [Fintype U] [Fintype V] [Fintype W]
      [DecidableEq U] [DecidableEq V] [DecidableEq W]
      {A : Matrix U U ℕ} {B : Matrix V V ℕ} {C : Matrix W W ℕ},
      ElementaryStrongShiftEquiv A B → P B C → P A C)
    {U V : Type u} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} (h : StrongShiftEquiv A B) : P A B := by
  suffices ∀ {U' V' : Type u} [Fintype U'] [Fintype V'] {A' : Matrix U' U' ℕ}
      {B' : Matrix V' V' ℕ}, StrongShiftEquiv A' B' →
      ∀ [DecidableEq U'] [DecidableEq V'], P A' B' from this h
  intro U' V' _ _ A' B' h'; induction h' with
  | refl A' => intro d₁ d₂; cases Subsingleton.elim d₁ d₂; exact hrefl A'
  | @step U₁ V₁ W₁ _ _ _ _ _ _ hAB _ ih =>
    intro _ _; let _ : DecidableEq V₁ := Classical.decEq V₁; exact hstep hAB ih
section
variable {U V : Type*} {A : Matrix U U ℕ} {B : Matrix V V ℕ} {R : Matrix U V ℕ} {S : Matrix V U ℕ}
  (eA : ∀ u₁ u₂, Fin (A u₁ u₂) ≃ Σ v : V, Fin (R u₁ v) × Fin (S v u₂))
  (eB : ∀ v₁ v₂, Fin (B v₁ v₂) ≃ Σ u : U, Fin (S v₁ u) × Fin (R u v₂))
private def sseEdgeStep (a₁ a₂ : EdgeSubshiftFiniteType.MatrixEdge A) (h12 : a₁.tgt = a₂.src) :
    EdgeSubshiftFiniteType.MatrixEdge B :=
  let s₁ := eA a₁.src a₁.tgt a₁.idx; let s₂ := eA a₂.src a₂.tgt a₂.idx
  ⟨s₁.1, s₂.1, (eB s₁.1 s₂.1).symm ⟨a₂.src, h12 ▸ s₁.2.2, s₂.2.1⟩⟩

private lemma sseEdgeStep_congr {a₁ a₁' a₂ a₂' : EdgeSubshiftFiniteType.MatrixEdge A}
    (h₁ : a₁ = a₁') (h₂ : a₂ = a₂') (h12 : a₁.tgt = a₂.src) (h12' : a₁'.tgt = a₂'.src) :
    sseEdgeStep eA eB a₁ a₂ h12 = sseEdgeStep eA eB a₁' a₂' h12' := by subst h₁; subst h₂; rfl

private lemma sseEdgeStep_cancel (a₀ a₁ a₂ : EdgeSubshiftFiniteType.MatrixEdge A)
    (h01 : a₀.tgt = a₁.src) (h12 : a₁.tgt = a₂.src) :
    sseEdgeStep eB eA (sseEdgeStep eA eB a₀ a₁ h01) (sseEdgeStep eA eB a₁ a₂ h12) rfl = a₁ := by
  rcases a₀ with ⟨u₀, u₀', i₀⟩; rcases a₁ with ⟨u₁, u₁', i₁⟩; rcases a₂ with ⟨u₂, u₂', i₂⟩
  dsimp only at h01 h12; subst h01; subst h12; dsimp only [sseEdgeStep]
  rw [(eB _ _).apply_symm_apply, (eB _ _).apply_symm_apply]
  exact EdgeSubshiftFiniteType.MatrixEdge.ext rfl rfl (by simp)
end
/-- **Williams elementary conjugacy**: `A = R * S`, `B = S * R` induces a `SubshiftEquiv`
between `(ofMatrix A).twoSidedShift` and `(ofMatrix B).twoSidedShift`. -/
theorem elementaryStrongShiftEquiv_nonempty_subshiftEquiv {U V : Type*} [Fintype U] [Fintype V]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} (h : ElementaryStrongShiftEquiv A B) :
    Nonempty (SubshiftEquiv (EdgeSubshiftFiniteType.ofMatrix A).twoSidedShift
      (EdgeSubshiftFiniteType.ofMatrix B).twoSidedShift) := by
  classical
  rcases h with ⟨R, S, hA, hB⟩
  let eA : ∀ u₁ u₂, Fin (A u₁ u₂) ≃ Σ v : V, Fin (R u₁ v) × Fin (S v u₂) := fun u₁ u₂ ↦
    Fintype.equivOfCardEq <| by
      rw [hA, Matrix.mul_apply, Fintype.card_fin, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fintype.card_prod]
  let eB : ∀ v₁ v₂, Fin (B v₁ v₂) ≃ Σ u : U, Fin (S v₁ u) × Fin (R u v₂) := fun v₁ v₂ ↦
    Fintype.equivOfCardEq <| by
      rw [hB, Matrix.mul_apply, Fintype.card_fin, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fintype.card_prod]
  let GA := EdgeSubshiftFiniteType.ofMatrix A; let GB := EdgeSubshiftFiniteType.ofMatrix B
  let fwd : GA.twoSidedShift → GB.twoSidedShift := fun x ↦
    ⟨fun n ↦ sseEdgeStep eA eB (x.1 n) (x.1 (n + 1)) (GA.mem_twoSidedShift_iff.mp x.2 n),
      GB.mem_twoSidedShift_iff.mpr fun _ ↦ rfl⟩
  let bwd : GB.twoSidedShift → GA.twoSidedShift := fun y ↦
    ⟨fun n ↦ sseEdgeStep eB eA (y.1 (n - 1)) (y.1 n)
        (by simpa [GB, sub_add_cancel] using GB.mem_twoSidedShift_iff.mp y.2 (n - 1)),
      GA.mem_twoSidedShift_iff.mpr fun n ↦ by
        simp only [GA, EdgeSubshiftFiniteType.ofMatrix_tgt, EdgeSubshiftFiniteType.ofMatrix_src,
          sseEdgeStep]; rw [add_sub_cancel_right]⟩
  refine ⟨SubshiftEquiv.ofEquiv ⟨fwd, bwd, fun x ↦ by
      ext n
      have h1 : (fwd x).1 (n - 1) = sseEdgeStep eA eB (x.1 (n - 1)) (x.1 n)
          (by simpa [GA, sub_add_cancel] using GA.mem_twoSidedShift_iff.mp x.2 (n - 1)) :=
        sseEdgeStep_congr eA eB rfl (congrArg x.1 (sub_add_cancel n 1)) _ _
      exact (sseEdgeStep_congr eB eA h1 rfl _ _).trans
        (sseEdgeStep_cancel eA eB (x.1 (n - 1)) (x.1 n) (x.1 (n + 1)) _ _), fun y ↦ by
      ext n
      have h2 : (bwd y).1 (n + 1) =
          sseEdgeStep eB eA (y.1 n) (y.1 (n + 1)) (GB.mem_twoSidedShift_iff.mp y.2 n) :=
        sseEdgeStep_congr eB eA (congrArg y.1 (add_sub_cancel_right n 1)) rfl _ _
      exact (sseEdgeStep_congr eA eB rfl h2 _ _).trans
        (sseEdgeStep_cancel eB eA (y.1 (n - 1)) (y.1 n) (y.1 (n + 1)) _ _)⟩
    (continuous_of_twoCoord fwd 0 1 fun n x z h0 h1 ↦ by
      simp only [add_zero] at h0; exact sseEdgeStep_congr eA eB h0 h1 _ _)
    (continuous_of_twoCoord bwd (-1) 0 fun n y z h0 h1 ↦ by
      simp only [add_zero, ← sub_eq_add_neg] at h0 h1; exact sseEdgeStep_congr eB eA h0 h1 _ _)
    fun k x ↦ by
      ext n; change (fwd (GA.twoSidedShift.restrictShift k x)).1 n =
        (GB.twoSidedShift.restrictShift k (fwd x)).1 n
      rw [Subshift.coe_restrictShift, shift_apply]
      exact sseEdgeStep_congr eA eB (by simp [Subshift.coe_restrictShift, shift_apply])
        (by simp only [Subshift.coe_restrictShift, shift_apply]
            exact congrArg x.1 (add_assoc k n 1).symm) _ _⟩

/-- **Williams conjugacy theorem**: strong shift equivalence induces a `SubshiftEquiv` conjugacy
between the corresponding two-sided edge shifts. -/
theorem strongShiftEquiv_nonempty_subshiftEquiv {U V : Type u} [Fintype U] [Fintype V]
    {A : Matrix U U ℕ} {B : Matrix V V ℕ} (h : StrongShiftEquiv A B) :
    Nonempty (SubshiftEquiv (EdgeSubshiftFiniteType.ofMatrix A).twoSidedShift
      (EdgeSubshiftFiniteType.ofMatrix B).twoSidedShift) := by
  induction h with | refl => exact ⟨SubshiftEquiv.refl _⟩ | step hAB _ ih =>
    obtain ⟨e₁⟩ := elementaryStrongShiftEquiv_nonempty_subshiftEquiv hAB
    obtain ⟨e₂⟩ := ih; exact ⟨e₁.trans e₂⟩
section
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The dynamical zeta denominator polynomial $\det(I - X A) \in \mathbb{Z}[X]$. -/
noncomputable def dynamicalZetaPoly (A : Matrix V V ℕ) : ℤ[X] :=
  (1 - (Polynomial.X : ℤ[X]) • A.map (fun n : ℕ ↦ Polynomial.C (n : ℤ))).det

/-- Definitional unfolding of `dynamicalZetaPoly`. -/
theorem dynamicalZetaPoly_def (A : Matrix V V ℕ) : dynamicalZetaPoly A =
    (1 - (Polynomial.X : ℤ[X]) • A.map (fun n : ℕ ↦ Polynomial.C (n : ℤ))).det := by rfl

/-- Evaluating `dynamicalZetaPoly A` at `1` recovers `Matrix.parrySullivanDet (A.map Nat.cast)`. -/
@[simp, grind =] theorem eval_one_dynamicalZetaPoly (A : Matrix V V ℕ) :
    (dynamicalZetaPoly A).eval 1 = Matrix.parrySullivanDet (A.map (Nat.cast : ℕ → ℤ)) := by
  rw [dynamicalZetaPoly_def, Matrix.parrySullivanDet_def]
  change (Polynomial.evalRingHom (1 : ℤ))
    (1 - (Polynomial.X : ℤ[X]) • A.map (fun n : ℕ ↦ Polynomial.C (n : ℤ))).det = _
  rw [RingHom.map_det]; congr 1; ext i j; by_cases h : i = j <;> simp [h]
end
/-- Elementary strong shift equivalence preserves `dynamicalZetaPoly`. -/
theorem elementaryStrongShiftEquiv_dynamicalZetaPoly {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {A : Matrix U U ℕ} {B : Matrix V V ℕ}
    (h : ElementaryStrongShiftEquiv A B) : dynamicalZetaPoly A = dynamicalZetaPoly B := by
  rcases h with ⟨R, S, rfl, rfl⟩
  rw [dynamicalZetaPoly_def, dynamicalZetaPoly_def, map_poly_mul, map_poly_mul,
    ← Matrix.smul_mul, ← Matrix.mul_smul]; exact Matrix.det_one_sub_mul_comm _ _

/-- Strong shift equivalence preserves `dynamicalZetaPoly`. -/
theorem strongShiftEquiv_dynamicalZetaPoly {U V : Type u} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {A : Matrix U U ℕ} {B : Matrix V V ℕ}
    (h : StrongShiftEquiv A B) : dynamicalZetaPoly A = dynamicalZetaPoly B :=
  strongShiftEquiv_rec_dec (P := fun A B ↦ dynamicalZetaPoly A = dynamicalZetaPoly B)
    (fun _ ↦ rfl) (fun hAB ih ↦ (elementaryStrongShiftEquiv_dynamicalZetaPoly hAB).trans ih) h

/-- Strong shift equivalence preserves all positive-power traces `(A ^ n).trace`. -/
theorem strongShiftEquiv_trace_pow {U V : Type u} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {A : Matrix U U ℕ} {B : Matrix V V ℕ}
    (h : StrongShiftEquiv A B) {n : ℕ} (hn : 0 < n) : (A ^ n).trace = (B ^ n).trace :=
  strongShiftEquiv_rec_dec (P := fun A B ↦ (A ^ n).trace = (B ^ n).trace) (fun _ ↦ rfl)
    (fun hAB ih ↦ by
      rcases hAB with ⟨R, S, rfl, rfl⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hpow : ∀ k : ℕ, (R * S) ^ (k + 1) = R * (S * R) ^ k * S := fun k ↦ by
        induction k with | zero => simp | succ k ihk =>
          rw [pow_succ, ihk]; simp [pow_succ, Matrix.mul_assoc]
      have htr : ((R * S) ^ (m + 1)).trace = ((S * R) ^ (m + 1)).trace := by
        rw [hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
      exact htr.trans ih) h
section
variable {V E : Type*} [TopologicalSpace E] [DiscreteTopology E]
/-- The set of `n`-periodic points of `G.twoSidedShift`. -/
def edgeShiftPeriodicPoints (G : EdgeSubshiftFiniteType V E) (n : ℕ) : Set G.twoSidedShift :=
  {x : G.twoSidedShift | (G.twoSidedShift.restrictShift (1 : ℤ))^[n] x = x}

/-- Definitional unfolding of `edgeShiftPeriodicPoints`. -/
theorem edgeShiftPeriodicPoints_def (G : EdgeSubshiftFiniteType V E) (n : ℕ) :
    edgeShiftPeriodicPoints G n =
      {x : G.twoSidedShift | (G.twoSidedShift.restrictShift (1 : ℤ))^[n] x = x} := by rfl

omit [DiscreteTopology E] in
private lemma restrictShift_one_iterate (S : Subshift E ℤ) (n : ℕ) (x : S) :
    ((S.restrictShift (1 : ℤ))^[n] x).1 = shift (n : ℤ) x.1 := by
  induction n with | zero => ext z; simp [shift_apply] | succ n ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, ih]
    ext z; simp only [shift_apply, Nat.cast_add, Nat.cast_one]
    exact congrArg x.1 (add_assoc (n : ℤ) 1 z).symm

/-- Coordinate characterization of `n`-periodic points of `G.twoSidedShift`. -/
@[grind =] theorem mem_edgeShiftPeriodicPoints_iff (G : EdgeSubshiftFiniteType V E) (n : ℕ)
    {x : G.twoSidedShift} : x ∈ edgeShiftPeriodicPoints G n ↔
      ∀ z : ℤ, x.1 (z + (n : ℤ)) = x.1 z := by
  rw [edgeShiftPeriodicPoints_def, mem_ofPred, Subtype.ext_iff,
    restrictShift_one_iterate G.twoSidedShift n x, funext_iff]; simp only [shift_apply, add_comm]
end
private lemma periodic_eq_emod {E : Type*} {n : ℕ} {f : ℤ → E}
    (hf : ∀ z : ℤ, f (z + (n : ℤ)) = f z) (z : ℤ) : f z = f (z % (n : ℤ)) := by
  have hmul : ∀ (q r : ℤ), f (r + (n : ℤ) * q) = f r := fun q r ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show r + (n : ℤ) * ((k : ℤ) + 1) = (r + (n : ℤ) * (k : ℤ)) + (n : ℤ) by ring, hf, ih]
    | pred k ih =>
      rw [← ih, show r + (n : ℤ) * (-(k : ℤ)) =
        (r + (n : ℤ) * (-(k : ℤ) - 1)) + (n : ℤ) by ring, hf]
  conv_lhs => rw [show z = z % (n : ℤ) + (n : ℤ) * (z / (n : ℤ)) by
    linarith [Int.emod_add_mul_ediv z (n : ℤ)]]
  exact hmul _ _

/-- **Periodic-point trace formula**: for every finite directed multigraph `G` and `n > 0`,
`(edgeShiftPeriodicPoints G n).ncard = (G.adjMatrix ^ n).trace`. -/
theorem ncard_edgeShiftPeriodicPoints_eq_trace {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [TopologicalSpace E] [DiscreteTopology E]
    (G : EdgeSubshiftFiniteType V E) {n : ℕ} (hn : 0 < n) :
    (edgeShiftPeriodicPoints G n).ncard = (G.adjMatrix ^ n).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let CW : Set (Fin (m + 1) → E) := {w | G.tgt (w (Fin.last m)) = G.src (w 0) ∧
    ∀ (k : ℕ) (hk : k + 1 < m + 1), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩)}
  have hcard_cw : CW.ncard = (G.adjMatrix ^ (m + 1)).trace := by
    let W (i : V) : Set (Fin (m + 1) → E) := {w | G.src (w 0) = i ∧ G.tgt (w (Fin.last m)) = i ∧
      ∀ (k : ℕ) (hk : k + 1 < m + 1), G.tgt (w ⟨k, by omega⟩) = G.src (w ⟨k + 1, hk⟩)}
    have hbij : CW.ncard = ({s : Σ _ : V, Fin (m + 1) → E | s.2 ∈ W s.1}).ncard :=
      Set.ncard_congr (fun w _ ↦ ⟨G.src (w 0), w⟩) (fun _ ⟨hc, hw⟩ ↦ ⟨rfl, hc, hw⟩)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
        (fun ⟨_, w⟩ ⟨hs, ht, hw⟩ ↦ ⟨w, ⟨ht.trans hs.symm, hw⟩, Sigma.ext hs (HEq.refl w)⟩)
    rw [hbij, ncard_sigma_eq_sum W, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ ncard_walks_eq_adjMatrix_pow G m i i
  rw [← hcard_cw]
  let idxMod (z : ℤ) : Fin (m + 1) := ⟨(z % ((m + 1 : ℕ) : ℤ)).toNat, by
    have hp : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
    have := Int.emod_nonneg z hp.ne'; have := Int.emod_lt_of_pos z hp; omega⟩
  have hcast : ∀ z : ℤ, ((idxMod z).1 : ℤ) = z % ((m + 1 : ℕ) : ℤ) := fun z ↦
    Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
  let toWalk : edgeShiftPeriodicPoints G (m + 1) → CW := fun x ↦ ⟨fun k ↦ x.1.1 (k.1 : ℤ), by
      have h0 : x.1.1 ((m : ℤ) + 1) = x.1.1 0 := by
        simpa [zero_add] using (mem_edgeShiftPeriodicPoints_iff G (m + 1)).mp x.2 0
      simpa [Fin.last, h0] using (G.mem_twoSidedShift_iff.mp x.1.2) (m : ℤ),
    fun k _ ↦ (G.mem_twoSidedShift_iff.mp x.1.2) (k : ℤ)⟩
  let fromWalk : CW → edgeShiftPeriodicPoints G (m + 1) := fun w ↦
    ⟨⟨fun z ↦ w.1 (idxMod z), G.mem_twoSidedShift_iff.mpr fun z ↦ by
      rcases w.2 with ⟨hclose, hwalk⟩; have hlt := (idxMod z).2; have hrz := hcast z
      have hmod : (z + 1) % ((m + 1 : ℕ) : ℤ) =
          (((idxMod z).1 + 1 : ℕ) : ℤ) % ((m + 1 : ℕ) : ℤ) := by
        rw [show (((idxMod z).1 + 1 : ℕ) : ℤ) = ((idxMod z).1 : ℤ) + 1 by push_cast; rfl, hrz]
        conv_rhs => rw [Int.add_emod, Int.emod_emod]
        exact Int.add_emod z 1 _
      by_cases hrm : (idxMod z).1 + 1 < m + 1
      · have hnext : idxMod (z + 1) = ⟨(idxMod z).1 + 1, hrm⟩ := Fin.ext <| by
          dsimp only [idxMod]; rw [hmod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hrm),
            Int.toNat_natCast]
        rw [hnext]; exact hwalk (idxMod z).1 hrm
      · have hnext : idxMod (z + 1) = 0 := Fin.ext <| by
          dsimp only [idxMod]
          rw [hmod, show (idxMod z).1 + 1 = m + 1 by omega, Int.emod_self]; rfl
        rw [show idxMod z = Fin.last m from Fin.ext (by change (idxMod z).1 = m; omega), hnext]
        exact hclose⟩,
    (mem_edgeShiftPeriodicPoints_iff G (m + 1)).mpr fun z ↦ congrArg w.1 <| Fin.ext <| by
      dsimp only [idxMod]; rw [Int.add_emod_right]⟩
  have hbi : Function.Bijective toWalk := ⟨fun x₁ x₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext; ext z
    rw [periodic_eq_emod ((mem_edgeShiftPeriodicPoints_iff G (m + 1)).mp x₁.2) z,
      periodic_eq_emod ((mem_edgeShiftPeriodicPoints_iff G (m + 1)).mp x₂.2) z, ← hcast z]
    exact congrFun (congrArg Subtype.val h) (idxMod z),
    fun w ↦ ⟨fromWalk w, Subtype.ext <| funext fun k ↦ congrArg w.1 <| Fin.ext <| by
      dsimp only [idxMod]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg k.1) (by exact_mod_cast k.2), Int.toNat_natCast]⟩⟩
  exact Set.ncard_congr (fun x hx ↦ (toWalk ⟨x, hx⟩).1) (fun x hx ↦ (toWalk ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (hbi.1 (Subtype.ext h)))
    (fun w hw ↦ by obtain ⟨x, hx⟩ := hbi.2 ⟨w, hw⟩; exact ⟨x.1, x.2, congrArg Subtype.val hx⟩)

/-- **Bowen–Franks and Parry–Sullivan invariance under strong shift equivalence**. -/
theorem strongShiftEquiv_preserves_bowenFranksGroup {U V : Type u} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {A : Matrix U U ℕ} {B : Matrix V V ℕ}
    (h : StrongShiftEquiv A B) :
    Nonempty (Matrix.BowenFranks (A.map (Nat.cast : ℕ → ℤ)) ≃+
        Matrix.BowenFranks (B.map (Nat.cast : ℕ → ℤ))) ∧
      Matrix.parrySullivanDet (A.map (Nat.cast : ℕ → ℤ)) =
        Matrix.parrySullivanDet (B.map (Nat.cast : ℕ → ℤ)) :=
  strongShiftEquiv_rec_dec (P := fun A B ↦
      Nonempty (Matrix.BowenFranks (A.map (Nat.cast : ℕ → ℤ)) ≃+
          Matrix.BowenFranks (B.map (Nat.cast : ℕ → ℤ))) ∧
        Matrix.parrySullivanDet (A.map (Nat.cast : ℕ → ℤ)) =
          Matrix.parrySullivanDet (B.map (Nat.cast : ℕ → ℤ)))
    (fun _ ↦ ⟨⟨AddEquiv.refl _⟩, rfl⟩)
    (fun hAB ih ↦ by
      rcases hAB with ⟨R, S, rfl, rfl⟩; obtain ⟨⟨e₂⟩, hdet₂⟩ := ih
      rw [map_natCast_mul] at e₂ hdet₂ ⊢
      exact ⟨⟨(Matrix.bowenFranksMulCommEquiv (R.map Nat.cast) (S.map Nat.cast)).trans e₂⟩,
        (Matrix.parrySullivanDet_mul_comm (R.map Nat.cast) (S.map Nat.cast)).trans hdet₂⟩) h

/-! ### Section 4: Syntactic Monoids, Myhill–Nerode, and Regular Forbidden Languages -/
section
variable {A : Type*}
/-- The **forbidden language** of `Y ⊆ A^ℕ`: the complement `(prefixLanguage Y)ᶜ`. -/
def forbiddenLanguage (Y : Set (ℕ → A)) : Language A := (prefixLanguage Y)ᶜ

/-- Definitional unfolding of `forbiddenLanguage`. -/
theorem forbiddenLanguage_def (Y : Set (ℕ → A)) :
    forbiddenLanguage Y = (prefixLanguage Y)ᶜ := by rfl

/-- Membership characterization for `forbiddenLanguage`. -/
@[simp, grind =] theorem mem_forbiddenLanguage_iff {Y : Set (ℕ → A)} {w : List A} :
    w ∈ forbiddenLanguage Y ↔ w ∉ prefixLanguage Y := by rw [forbiddenLanguage_def]; rfl

/-- The **minimal forbidden language** of `Y ⊆ A^ℕ`. -/
def minimalForbiddenLanguage (Y : Set (ℕ → A)) : Language A :=
  {w : List A | w ∉ prefixLanguage Y ∧ ∀ u : List A, u <:+: w → u ≠ w → u ∈ prefixLanguage Y}

/-- Definitional unfolding of `minimalForbiddenLanguage`. -/
theorem minimalForbiddenLanguage_def (Y : Set (ℕ → A)) : minimalForbiddenLanguage Y =
    {w : List A | w ∉ prefixLanguage Y ∧ ∀ u : List A, u <:+: w → u ≠ w → u ∈ prefixLanguage Y} :=
  by rfl

/-- Membership characterization for `minimalForbiddenLanguage`. -/
@[grind =] theorem mem_minimalForbiddenLanguage_iff {Y : Set (ℕ → A)} {w : List A} :
    w ∈ minimalForbiddenLanguage Y ↔
      w ∉ prefixLanguage Y ∧ ∀ u : List A, u <:+: w → u ≠ w → u ∈ prefixLanguage Y := by
  rw [minimalForbiddenLanguage_def]; rfl

private lemma prefixLanguage_factorial [TopologicalSpace A] (Y : Subshift A ℕ) {u v : List A}
    (huv : u <:+: v) (hv : v ∈ prefixLanguage (Y : Set (ℕ → A))) :
    u ∈ prefixLanguage (Y : Set (ℕ → A)) := by
  rcases huv with ⟨p, s, rfl⟩; rw [mem_prefixLanguage_iff] at hv ⊢; obtain ⟨y, hy, hyw⟩ := hv
  refine ⟨shift p.length y, (Y.restrictShift p.length ⟨y, hy⟩).2,
    prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩⟩
  have hlen : p.length + i < (p ++ u ++ s).length := by simp; omega
  have hget := congrArg (fun l : List A ↦ l[p.length + i]?) hyw
  have hlhs : (prefixWord y (p ++ u ++ s).length)[p.length + i]? = some (y (p.length + i)) := by
    rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hlen), getElem_prefixWord]
  have hrhs : (p ++ u ++ s)[p.length + i]? = some u[i] := by
    rw [List.getElem?_eq_getElem hlen]; congr 1
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  rw [hlhs, hrhs] at hget; simpa [shift_apply, Nat.add_comm] using Option.some.inj hget

private lemma isRegular_univ_language (A : Type*) : Language.IsRegular (Set.univ : Language A) :=
  Language.isRegular_iff.mpr ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, by
    ext _; exact iff_of_true trivial trivial⟩

private lemma isRegular_length_one_language (A : Type*) :
    Language.IsRegular ({w : List A | w.length = 1} : Language A) := by
  let M : DFA A (Fin 3) := ⟨fun s _ ↦ if s = 0 then 1 else 2, 0, {1}⟩
  refine Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, M, ?_⟩
  ext w; rw [DFA.mem_accepts]; change M.eval w ∈ M.accept ↔ w.length = 1
  cases w with | nil => simp [M] | cons a t =>
    cases t with | nil => simp [M] | cons b r =>
      have h2 : ∀ l : List A, M.evalFrom 2 l = 2 := fun l ↦ by
        induction l with | nil => rfl | cons _ _ ih => simpa [M, DFA.evalFrom_cons] using ih
      have hev : M.eval (a :: b :: r) = 2 := by simpa [M, DFA.eval, DFA.evalFrom_cons] using h2 r
      simp [M, hev]

private lemma prefixLanguage_isRegular_iff_finite_followerSetFamily (Y : Set (ℕ → A)) :
    Language.IsRegular (prefixLanguage Y) ↔ (followerSetFamily Y).Finite := by
  let L : Language A := prefixLanguage Y; change L.IsRegular ↔ (followerSetFamily Y).Finite
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  have hquot : ∀ u : List A, L.leftQuotient u = followerSet Y u := fun u ↦ by
    ext v; change v ∈ L.leftQuotient u ↔ v ∈ followerSet Y u
    rw [Language.mem_leftQuotient, mem_followerSet_iff]; rfl
  refine ⟨fun hfin ↦ hfin.subset fun _ ⟨u, _, hu⟩ ↦ ⟨u, (hquot u).trans hu⟩, fun hfin ↦
    (hfin.insert ∅).subset fun _ ⟨u, hu⟩ ↦ ?_⟩
  rw [← hu, hquot u]; by_cases h : u ∈ prefixLanguage Y
  · exact Set.mem_insert_of_mem _ (followerSet_mem_followerSetFamily h)
  · left; ext v; simp only [mem_followerSet_iff, Set.mem_empty_iff_false, iff_false]
    exact fun huv ↦ h (mem_prefixLanguage_of_isPrefix (List.prefix_append u v) huv)
end
private lemma minimalForbiddenLanguage_isRegular_iff {A : Type*} [TopologicalSpace A]
    (Y : Subshift A ℕ) : (minimalForbiddenLanguage (Y : Set (ℕ → A))).IsRegular ↔
      Language.IsRegular (prefixLanguage (Y : Set (ℕ → A))) := by
  let L : Language A := prefixLanguage (Y : Set (ℕ → A))
  let M : Language A := minimalForbiddenLanguage (Y : Set (ℕ → A))
  change M.IsRegular ↔ L.IsRegular
  by_cases hY : (Y : Set (ℕ → A)).Nonempty
  · have hnil : [] ∈ L := nil_mem_prefixLanguage_iff.mpr hY
    let S₁ : Language A := {w : List A | w.length = 1}; let U : Language A := Set.univ
    have hM_eq : M = ((L * S₁) ⊓ (S₁ * L)) ⊓ Lᶜ := by
      ext w; constructor
      · rintro ⟨hwL, hmin⟩; have hne : w ≠ [] := fun h0 ↦ hwL (h0 ▸ hnil)
        refine ⟨⟨Language.mem_mul.mpr ⟨w.dropLast, hmin w.dropLast ⟨[], [w.getLast hne], by
            simpa using List.dropLast_append_getLast hne⟩ fun h ↦ by
            have := congrArg List.length h; simp [List.length_dropLast] at this
            exact hne (List.length_eq_zero_iff.mp (by omega)),
          [w.getLast hne], rfl, List.dropLast_append_getLast hne⟩, ?_⟩, hwL⟩
        cases w with | nil => exact absurd rfl hne | cons a t =>
          exact Language.mem_mul.mpr ⟨[a], rfl, t, hmin t ⟨[a], [], by simp⟩
            fun h ↦ by have := congrArg List.length h; simp at this, rfl⟩
      · rintro ⟨⟨hR, hL⟩, hwL⟩; refine ⟨hwL, fun u ⟨p, s, hp⟩ hne ↦ ?_⟩; subst hp
        by_cases hp0 : p = []
        · subst hp0; have hs : s ≠ [] := fun h ↦ hne (by simp [h])
          rcases Language.mem_mul.mp hR with ⟨q, hqL, b, hb1, hqb⟩
          obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hb1
          have hsp : q ++ [c] = (u ++ s.dropLast) ++ [s.getLast hs] := by
            simpa [List.append_assoc] using (show q ++ [c] = u ++ s by simpa using hqb).trans
              (congrArg (u ++ ·) (List.dropLast_append_getLast hs).symm)
          exact prefixLanguage_factorial Y ⟨[], s.dropLast, by
            simp [List.append_inj_left' hsp rfl]⟩ hqL
        · rcases Language.mem_mul.mp hL with ⟨a, ha1, t, htL, hat⟩
          obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ha1
          cases p with | nil => exact absurd rfl hp0 | cons p₀ p' =>
            exact prefixLanguage_factorial Y ⟨p', s, (List.cons.inj
              (show c :: t = p₀ :: (p' ++ u ++ s) by simpa [List.append_assoc] using hat)).2.symm⟩
              htL
    have hcompl_eq : Lᶜ = U * M * U := by
      ext w; constructor
      · intro hwL
        have hex : ∀ k : ℕ, ∀ v : List A, v.length = k → v ∉ L →
            ∃ u : List A, u <:+: v ∧ u ∈ M := fun k ↦ by
          induction k using Nat.strong_induction_on with | ind k ih =>
            intro v hlen hvL; by_cases hmin : ∀ u : List A, u <:+: v → u ≠ v → u ∈ L
            · exact ⟨v, List.infix_rfl, hvL, hmin⟩
            · push Not at hmin; obtain ⟨u, ⟨p, s, rfl⟩, hu_ne, huL⟩ := hmin
              have hlt : u.length < k := by
                have hps : p.length + s.length ≠ 0 := fun h0 ↦ hu_ne (by
                  simp [List.length_eq_zero_iff.mp (by omega : p.length = 0),
                    List.length_eq_zero_iff.mp (by omega : s.length = 0)])
                simp [List.length_append] at hlen; omega
              obtain ⟨u₀, h1, h2⟩ := ih u.length hlt u rfl huL
              exact ⟨u₀, h1.trans ⟨p, s, rfl⟩, h2⟩
        obtain ⟨u, ⟨p, s, rfl⟩, huM⟩ := hex w.length w rfl hwL
        exact Language.mem_mul.mpr ⟨p ++ u,
          Language.mem_mul.mpr ⟨p, Set.mem_univ _, u, huM, rfl⟩, s, Set.mem_univ _, rfl⟩
      · intro hw hmem; rcases Language.mem_mul.mp hw with ⟨pu, hpu, s, _, rfl⟩
        rcases Language.mem_mul.mp hpu with ⟨p, _, u, huM, rfl⟩
        exact huM.1 (prefixLanguage_factorial Y ⟨p, s, rfl⟩ hmem)
    exact ⟨fun hM ↦ Language.IsRegular_compl.mp (hcompl_eq ▸
        ((isRegular_univ_language A).mul hM).mul (isRegular_univ_language A)),
      fun hL ↦ hM_eq ▸ ((hL.mul (isRegular_length_one_language A)).inf
        ((isRegular_length_one_language A).mul hL)).inf hL.compl⟩
  · have hYe : (Y : Set (ℕ → A)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hY
    have hL0 : L = (0 : Language A) := by
      change prefixLanguage (Y : Set (ℕ → A)) = ∅; rw [hYe, prefixLanguage_empty]
    have hM1 : M = (1 : Language A) := by
      ext w; simp only [M, mem_minimalForbiddenLanguage_iff, Language.mem_one, hYe,
        prefixLanguage_empty, Set.mem_empty_iff_false, not_false_eq_true, true_and]
      refine ⟨fun h ↦ by by_contra hne; exact h [] List.nil_infix (Ne.symm hne), ?_⟩
      rintro rfl u hu hne; exact absurd (List.eq_nil_of_infix_nil hu) hne
    rw [hM1, hL0]; exact iff_of_true Language.isRegular_one Language.isRegular_zero

/-- **Regular forbidden language characterization of sofic shifts**:
`Y.IsSofic ↔ (forbiddenLanguage (Y : Set (ℕ → A))).IsRegular`. -/
theorem soficShift_iff_regularForbiddenLanguage {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℕ) :
    Y.IsSofic ↔ (forbiddenLanguage (Y : Set (ℕ → A))).IsRegular := by
  let L : Language A := prefixLanguage (Y : Set (ℕ → A))
  rw [Subshift.isSofic_iff_finite_followerSetFamily,
    ← prefixLanguage_isRegular_iff_finite_followerSetFamily, forbiddenLanguage_def]
  exact (Language.IsRegular_compl (L := L)).symm

/-- **Six-fold equivalence for one-sided sofic subshifts**. -/
theorem soficShift_tfae {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (Y : Subshift A ℕ) :
    List.TFAE
      [ Y.IsSofic, Language.IsRegular (prefixLanguage (Y : Set (ℕ → A))),
        (forbiddenLanguage (Y : Set (ℕ → A))).IsRegular,
        Finite (Computability.MyhillKernelLamport.SyntacticMonoid
          (prefixLanguage (Y : Set (ℕ → A)))),
        (minimalForbiddenLanguage (Y : Set (ℕ → A))).IsRegular,
        ∃ (V E : Type u) (_ : Finite V) (_ : TopologicalSpace E) (_ : DiscreteTopology E)
          (_ : Finite E) (G : EdgeSubshiftFiniteType V E) (ell : E → A),
          Y = labeledEdgeShift G.src G.tgt ell ] := by
  let L : Language A := prefixLanguage (Y : Set (ℕ → A))
  tfae_have 1 ↔ 2 := by
    rw [Subshift.isSofic_iff_finite_followerSetFamily,
      prefixLanguage_isRegular_iff_finite_followerSetFamily]
  tfae_have 2 ↔ 3 := (Language.IsRegular_compl (L := L)).symm
  tfae_have 2 ↔ 4 := (Computability.MyhillKernelLamport.myhillNerode_tfae L).out 1 3
  tfae_have 2 ↔ 5 := (minimalForbiddenLanguage_isRegular_iff Y).symm
  tfae_have 1 ↔ 6 := ⟨fun hY ↦ by
      obtain ⟨Q, _, _, hFQ, M, lbl, _, rfl⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp hY
      let E := {e : Q × Q // M e.1 e.2 = 1}
      let _ : TopologicalSpace E := ⊥; let _ : DiscreteTopology E := ⟨rfl⟩
      exact ⟨Q, E, hFQ, inferInstance, inferInstance, inferInstance,
        ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩, fun e ↦ lbl e.1.1,
        labeledMarkovShift_eq_labeledEdgeShift M lbl⟩,
    fun ⟨_, _, _, _, _, _, G, ell, h⟩ ↦ h ▸ labeledEdgeShift_isSofic _ _ _⟩
  tfae_finish

/-! ### Section 5: Non-Degenerate Positive and Negative Witnesses -/
/-- The `2 × 2` natural-number adjacency matrix `!![1, 1; 1, 0]` of the golden-mean shift. -/
def goldenMeanNatMatrix : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 1], ![1, 0]]

/-- The golden-mean edge shift graph `ofMatrix goldenMeanNatMatrix`. -/
def goldenMeanEdgeGraph :
    EdgeSubshiftFiniteType (Fin 2) (EdgeSubshiftFiniteType.MatrixEdge goldenMeanNatMatrix) :=
  EdgeSubshiftFiniteType.ofMatrix goldenMeanNatMatrix

/-- The golden-mean edge shift graph is essential. -/
theorem goldenMeanEdgeGraph_isEssential : goldenMeanEdgeGraph.IsEssential := by
  rw [goldenMeanEdgeGraph, EdgeSubshiftFiniteType.isEssential_ofMatrix_iff]
  exact ⟨fun i ↦ by fin_cases i <;> exact ⟨0, by decide⟩,
    fun j ↦ by fin_cases j <;> exact ⟨0, by decide⟩⟩

/-- The real golden-mean adjacency matrix is irreducible. -/
theorem isIrreducible_goldenMeanNatMatrix :
    (goldenMeanNatMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (A := goldenMeanNatMatrix.map (Nat.cast : ℕ → ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _)]
  intro i j; refine ⟨2, by decide, ?_⟩; rw [map_natCast_pow, Matrix.map_apply]
  have hpos : 0 < (goldenMeanNatMatrix ^ 2) i j := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  exact_mod_cast hpos

/-- The spectral radius of `goldenMeanNatMatrix` is the golden ratio `(1 + √5) / 2`. -/
theorem matrixSpectralRadius_goldenMeanNatMatrix :
    matrixSpectralRadius (goldenMeanNatMatrix.map (Nat.cast : ℕ → ℝ)) = (1 + Real.sqrt 5) / 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := goldenMeanNatMatrix.map (Nat.cast : ℕ → ℝ)
  let φ : ℝ := (1 + Real.sqrt 5) / 2; have hφ : 0 < φ := by positivity
  let u : Fin 2 → ℝ := ![φ, 1]; have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hAu : M *ᵥ u = φ • u := by
    ext i; fin_cases i <;> simp only [M, goldenMeanNatMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> norm_num
    dsimp only [φ]; nlinarith [hsq]
  obtain ⟨r, _, hspec, w, hw_nn, hw_ne, hMw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (A := M) (fun _ _ ↦ Nat.cast_nonneg _)
  have hr : r = φ := isIrreducible_goldenMeanNatMatrix.eq_of_mulVec_eq_smul_of_nonneg
    (fun i ↦ by fin_cases i <;> simp [u, hφ]) hAu hw_nn hw_ne hMw
  rw [matrixSpectralRadius_def, hspec, hr, ENNReal.toReal_ofReal hφ.le]

/-- **Golden-mean edge-shift entropy witness**: exact entropy `log ((1 + √5) / 2) ∈ (0, log 2)`. -/
theorem coverEntropy_goldenMeanEdgeGraph :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift _)
        (goldenMeanEdgeGraph.twoSidedShift :
          Set (ℤ → EdgeSubshiftFiniteType.MatrixEdge goldenMeanNatMatrix)) =
      ENNReal.log (ENNReal.ofReal ((1 + Real.sqrt 5) / 2)) ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift _)
          (goldenMeanEdgeGraph.twoSidedShift :
            Set (ℤ → EdgeSubshiftFiniteType.MatrixEdge goldenMeanNatMatrix)) ∈
        Set.Ioo 0 (ENNReal.log 2) := by
  have hent : Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift _)
      (goldenMeanEdgeGraph.twoSidedShift :
        Set (ℤ → EdgeSubshiftFiniteType.MatrixEdge goldenMeanNatMatrix)) =
      ENNReal.log (ENNReal.ofReal ((1 + Real.sqrt 5) / 2)) := by
    rw [sft_topologicalEntropy_eq_logSpectralRadius _ goldenMeanEdgeGraph_isEssential]
    change ENNReal.log (ENNReal.ofReal (matrixSpectralRadius
      ((EdgeSubshiftFiniteType.ofMatrix goldenMeanNatMatrix).adjMatrix.map Nat.cast))) = _
    rw [EdgeSubshiftFiniteType.adjMatrix_ofMatrix, matrixSpectralRadius_goldenMeanNatMatrix]
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hent, hent ▸ ⟨ENNReal.zero_lt_log_iff.mpr (ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)),
    ENNReal.log_lt_log ((show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp) ▸
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith))⟩⟩

/-- **Strictly sofic vs non-sofic forbidden-language witness**. -/
private theorem sunnySideUp_vs_increasingGap_witness :
    (¬ sunnySideUpSubshift.IsOfFiniteType ∧
        (forbiddenLanguage (sunnySideUpSubshift : Set (ℕ → Bool))).IsRegular ∧
        (minimalForbiddenLanguage (sunnySideUpSubshift : Set (ℕ → Bool))).IsRegular) ∧
      (¬ (forbiddenLanguage (increasingGapSubshift : Set (ℕ → Bool))).IsRegular ∧
        ¬ (minimalForbiddenLanguage (increasingGapSubshift : Set (ℕ → Bool))).IsRegular) := by
  have hssu := (soficShift_iff_regularForbiddenLanguage _).mp sunnySideUpSubshift_isSofic
  have hig : ¬ (forbiddenLanguage (increasingGapSubshift : Set (ℕ → Bool))).IsRegular := fun h ↦
    not_increasingGapSubshift_isSofic ((soficShift_iff_regularForbiddenLanguage _).mpr h)
  exact ⟨⟨not_sunnySideUpSubshift_isOfFiniteType, hssu,
      (minimalForbiddenLanguage_isRegular_iff _).mpr (Language.IsRegular_compl.mp hssu)⟩,
    ⟨hig, fun h ↦ hig (Language.IsRegular_compl.mpr
      ((minimalForbiddenLanguage_isRegular_iff _).mp h))⟩⟩

/-- **Positive strong shift equivalence witness**: `![![2]]` and `![![1, 1], ![1, 1]]` are
strongly shift equivalent with conjugate edge shifts and equal dynamical zeta polynomial. -/
theorem fullTwoShift_strongShiftEquiv_allOnes :
    StrongShiftEquiv (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ)
      (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℕ) ∧
      Nonempty (SubshiftEquiv
        (EdgeSubshiftFiniteType.ofMatrix
          (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ)).twoSidedShift
        (EdgeSubshiftFiniteType.ofMatrix
          (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℕ)).twoSidedShift) ∧
      dynamicalZetaPoly (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ) =
        dynamicalZetaPoly (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℕ) := by
  have hsse : StrongShiftEquiv (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ)
      (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℕ) :=
    StrongShiftEquiv.of_elementary ⟨Matrix.of ![![1, 1]], Matrix.of ![![1], ![1]],
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  exact ⟨hsse, strongShiftEquiv_nonempty_subshiftEquiv hsse,
    strongShiftEquiv_dynamicalZetaPoly hsse⟩

/-- **Negative Bowen–Franks sharpness witness**: `![![2]]` and `![![3]]` have distinct
Parry–Sullivan determinants (`-1 ≠ -2`) and non-isomorphic Bowen–Franks groups (`0` vs `ℤ/2ℤ`). -/
private theorem not_strongShiftEquiv_two_three_witness :
    Matrix.parrySullivanDet ((Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ).map Nat.cast) = -1 ∧
      Matrix.parrySullivanDet ((Matrix.of ![![3]] : Matrix (Fin 1) (Fin 1) ℕ).map Nat.cast) = -2 ∧
      IsEmpty (Matrix.BowenFranks ((Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ).map Nat.cast) ≃+
        Matrix.BowenFranks ((Matrix.of ![![3]] : Matrix (Fin 1) (Fin 1) ℕ).map Nat.cast)) ∧
      ¬ StrongShiftEquiv (Matrix.of ![![2]] : Matrix (Fin 1) (Fin 1) ℕ)
        (Matrix.of ![![3]] : Matrix (Fin 1) (Fin 1) ℕ) := by
  let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of ![![2]]
  let B : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of ![![3]]
  have htriv : Subsingleton (Matrix.BowenFranks (A.map (Nat.cast : ℕ → ℤ))) := ⟨fun x y ↦ by
    obtain ⟨v, rfl⟩ := Matrix.bowenFranksMk_surjective _ x
    obtain ⟨w, rfl⟩ := Matrix.bowenFranksMk_surjective _ y; rw [Matrix.bowenFranksMk_eq_iff]
    exact ⟨fun i ↦ -(v i - w i), by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]⟩⟩
  have hnontriv : Matrix.bowenFranksMk (B.map (Nat.cast : ℕ → ℤ)) (fun _ ↦ 1) ≠ 0 := by
    rw [ne_eq, Matrix.bowenFranksMk_eq_zero_iff]; rintro ⟨u, hu⟩; have h0 := congrFun hu 0
    simp only [B, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0
    omega
  have hempty : IsEmpty (Matrix.BowenFranks (A.map (Nat.cast : ℕ → ℤ)) ≃+
      Matrix.BowenFranks (B.map (Nat.cast : ℕ → ℤ))) := ⟨fun e ↦ hnontriv <| by
    simpa using congrArg e (Subsingleton.elim (e.symm (Matrix.bowenFranksMk _ (fun _ ↦ 1))) 0)⟩
  exact ⟨by rw [Matrix.parrySullivanDet_def, Matrix.det_fin_one]; simp,
    by rw [Matrix.parrySullivanDet_def, Matrix.det_fin_one]; simp, hempty,
    fun h ↦ hempty.false (strongShiftEquiv_preserves_bowenFranksGroup h).1.some⟩
end

end PaperLib.Dynamics.SoficSturmianGarside
