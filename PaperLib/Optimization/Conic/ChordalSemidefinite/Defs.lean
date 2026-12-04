module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Graph Sparsity Patterns, Projections, PSD Completability, and Chordal Extensions

Foundational matrix-sparsity and chordal-extension infrastructure on canonical `Matrix` and
`SimpleGraph` carriers under standard Lean axioms:

1. **Graph sparsity masks and projections**: `PaperLib.Matrix.graphMask G R` (`B_G`, with `1` on
   the diagonal and graph edges and `0` elsewhere), `PaperLib.Matrix.projGraph G M` (`Π_G(M)`),
   exact Hadamard-product equivalence `PaperLib.Matrix.projGraph_eq_graphMask_hadamard`, algebraic
   and symmetry preservation (`projGraph_add`, `projGraph_smul`, `projGraph_conjTranspose`,
   `PaperLib.Matrix.IsHermitian.projGraph`, `projGraph_projGraph`), and boundary cases `⊥` and `⊤`.
2. **Graph sparsity subspaces and PSD completability**: `PaperLib.Matrix.HasGraphSparsity G Q`,
   characterization `hasGraphSparsity_iff_projGraph_eq`, `PaperLib.Matrix.IsPsdCompletable G Q`
   (`Q ∈ Π_G(H_+^V)`), cone closure under addition and nonnegative scalar multiplication,
   antitonicity under graph inclusion `G ≤ H` (`IsPsdCompletable.mono`), and real/complex
   Frobenius inner-product adjointness and cone duality (`hermTraceInner_projGraph_left`,
   `IsPsdCompletable.hermTraceInner_nonneg`).
3. **Maximal chordal extension and universal-vertex extension**:
   `PaperLib.SimpleGraph.maximalChordalExt G` (completing each connected component into a clique),
   monotonicity under `G ≤ H`, chordality `PaperLib.SimpleGraph.isChordal_maximalChordalExt`, PSD
   preservation `PaperLib.Matrix.posSemidef_of_isPsdCompletable_maximalChordalExt`, and the
   universal-vertex extension `PaperLib.SimpleGraph.withUniversalVertex G` preserving chordality
   (`PaperLib.SimpleGraph.IsChordal.withUniversalVertex`).

## Main definitions

- `PaperLib.Matrix.graphMask`, `PaperLib.Matrix.projGraph`,
  `PaperLib.Matrix.HasGraphSparsity`, `PaperLib.Matrix.IsPsdCompletable`.
- `PaperLib.Matrix.HermFrobenius.graphSparsitySubmodule`,
  `PaperLib.Matrix.HermFrobenius.projGraphLM`, `PaperLib.Matrix.HermFrobenius.projGraphCLM`.
- `PaperLib.SimpleGraph.maximalChordalExt`, `PaperLib.SimpleGraph.withUniversalVertex`.

## Main results

- `PaperLib.Matrix.projGraph_eq_graphMask_hadamard`,
  `PaperLib.Matrix.hasGraphSparsity_iff_projGraph_eq`,
  `PaperLib.Matrix.IsPsdCompletable.hasGraphSparsity`,
  `PaperLib.Matrix.IsPsdCompletable.isHermitian`, `PaperLib.Matrix.IsPsdCompletable.mono`,
  `PaperLib.Matrix.IsPsdCompletable.of_posSemidef_of_hasGraphSparsity`.
- `PaperLib.Matrix.hermTraceInner_projGraph_left`,
  `PaperLib.Matrix.hermTraceInner_projGraph_right`,
  `PaperLib.Matrix.IsPsdCompletable.hermTraceInner_nonneg`,
  `PaperLib.Matrix.PosSemidef.hermTraceInner_nonneg_of_isPsdCompletable`,
  `PaperLib.Matrix.HermFrobenius.isSelfAdjoint_projGraphCLM`.
- `PaperLib.SimpleGraph.le_maximalChordalExt`, `PaperLib.SimpleGraph.maximalChordalExt_mono`,
  `PaperLib.SimpleGraph.isChordal_maximalChordalExt`,
  `PaperLib.Matrix.posSemidef_projGraph_maximalChordalExt`,
  `PaperLib.Matrix.posSemidef_of_isPsdCompletable_maximalChordalExt`.
- `PaperLib.SimpleGraph.withUniversalVertex_mono`,
  `PaperLib.SimpleGraph.IsChordal.withUniversalVertex`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  `doi:10.1017/cbo9781139020411`.
- L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization, Now Publishers (2015), `doi:10.1561/9781680830392`.
- R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124,
  `doi:10.1016/0024-3795(84)90207-6`.
- M. Fukuda, M. Kojima, K. Murota, and K. Nakata, *Exploiting Sparsity in Semidefinite
  Programming via Matrix Completion I: General Framework*, SIAM J. Optim. 11 (2001), 647–674,
  `doi:10.1137/s1052623400366218`.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

section SparsityMaskAndProj

variable {V R : Type*}

/-- The symmetric `{0, 1}`-valued sparsity mask matrix `B_G` of a simple graph `G` with ones on
the diagonal and on edges of `G`, and zeros elsewhere. -/
@[expose]
noncomputable def graphMask (G : SimpleGraph V) (R : Type*) [Zero R] [One R] : Matrix V V R := by
  classical exact Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then 1 else 0

/-- Definitional formula for `PaperLib.Matrix.graphMask`. -/
theorem graphMask_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] :
    graphMask G R = by classical exact Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then 1 else 0 :=
  rfl

/-- Entrywise formula for `PaperLib.Matrix.graphMask` with any decidability instances. -/
@[simp, grind =] theorem graphMask_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel (fun i j : V ↦ i = j ∨ G.Adj i j)] (i j : V) :
    graphMask G R i j = if i = j ∨ G.Adj i j then 1 else 0 := by
  classical
  simp only [graphMask_def, of_apply]
  split_ifs <;> rfl

@[simp] theorem graphMask_apply_self (G : SimpleGraph V) (R : Type*) [Zero R] [One R] (i : V) :
    graphMask G R i i = 1 := by
  classical simp [graphMask_apply]

theorem graphMask_apply_of_adj {G : SimpleGraph V} (R : Type*) [Zero R] [One R] {i j : V}
    (hij : G.Adj i j) : graphMask G R i j = 1 := by
  classical simp [graphMask_apply, hij]

theorem graphMask_apply_of_ne_of_not_adj {G : SimpleGraph V} (R : Type*) [Zero R] [One R]
    {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : graphMask G R i j = 0 := by
  classical simp [graphMask_apply, hne, hnadj]

@[simp] theorem graphMask_transpose (G : SimpleGraph V) (R : Type*) [Zero R] [One R] :
    (graphMask G R)ᵀ = graphMask G R := by
  classical
  ext i j
  simp [graphMask_apply, eq_comm, G.adj_comm]

@[simp] theorem graphMask_conjTranspose (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [StarRing R] :
    (graphMask G R)ᴴ = graphMask G R := by
  classical
  ext i j
  simp only [conjTranspose_apply, graphMask_apply, eq_comm, G.adj_comm]
  split_ifs <;> simp

@[simp] theorem graphMask_bot (V R : Type*) [Zero R] [One R] [DecidableEq V] :
    graphMask (⊥ : SimpleGraph V) R = 1 := by
  classical
  ext i j
  by_cases h : i = j <;> simp [graphMask_apply, Matrix.one_apply, h]

@[simp] theorem graphMask_top (V R : Type*) [Zero R] [One R] :
    graphMask (⊤ : SimpleGraph V) R = Matrix.of (fun _ _ : V ↦ (1 : R)) := by
  classical
  ext i j
  simp [graphMask_apply, em]

/-- Orthogonal projection `Π_G(M)` onto the graph sparsity pattern `G`, retaining diagonal entries
and entries on edges of `G` and zeroing all other entries. -/
@[expose]
noncomputable def projGraph (G : SimpleGraph V) [Zero R] (M : Matrix V V R) : Matrix V V R := by
  classical exact Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then M i j else 0

/-- Definitional formula for `PaperLib.Matrix.projGraph`. -/
theorem projGraph_def (G : SimpleGraph V) [Zero R] (M : Matrix V V R) :
    projGraph G M = by classical exact Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then M i j else 0 :=
  rfl

/-- Entrywise formula for `PaperLib.Matrix.projGraph`. -/
@[simp, grind =] theorem projGraph_apply (G : SimpleGraph V) [Zero R] (M : Matrix V V R)
    [DecidableRel (fun i j : V ↦ i = j ∨ G.Adj i j)] (i j : V) :
    projGraph G M i j = if i = j ∨ G.Adj i j then M i j else 0 := by
  classical
  simp only [projGraph_def, of_apply]
  split_ifs <;> rfl

@[simp] theorem projGraph_apply_self (G : SimpleGraph V) [Zero R] (M : Matrix V V R) (i : V) :
    projGraph G M i i = M i i := by
  classical simp [projGraph_apply]

theorem projGraph_apply_of_adj {G : SimpleGraph V} [Zero R] (M : Matrix V V R) {i j : V}
    (hij : G.Adj i j) : projGraph G M i j = M i j := by
  classical simp [projGraph_apply, hij]

theorem projGraph_apply_of_ne_of_not_adj {G : SimpleGraph V} [Zero R] (M : Matrix V V R) {i j : V}
    (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : projGraph G M i j = 0 := by
  classical simp [projGraph_apply, hne, hnadj]

/-- Entrywise characterization of `projGraph G M` as the Hadamard product `graphMask G R ⊙ M`. -/
theorem projGraph_eq_graphMask_hadamard [MulZeroOneClass R] (G : SimpleGraph V)
    (M : Matrix V V R) : projGraph G M = graphMask G R ⊙ M := by
  classical
  ext i j
  simp only [projGraph_apply, hadamard_apply, graphMask_apply]
  split_ifs <;> simp

@[simp] theorem projGraph_zero (G : SimpleGraph V) [Zero R] :
    projGraph G (0 : Matrix V V R) = 0 := by
  classical
  ext i j
  simp [projGraph_apply]

@[simp] theorem projGraph_add (G : SimpleGraph V) [AddZeroClass R] (M N : Matrix V V R) :
    projGraph G (M + N) = projGraph G M + projGraph G N := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j <;> simp [projGraph_apply, h]

@[simp] theorem projGraph_neg (G : SimpleGraph V) [AddGroup R] (M : Matrix V V R) :
    projGraph G (-M) = -projGraph G M := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j <;> simp [projGraph_apply, h]

@[simp] theorem projGraph_sub (G : SimpleGraph V) [AddGroup R] (M N : Matrix V V R) :
    projGraph G (M - N) = projGraph G M - projGraph G N := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j <;> simp [projGraph_apply, h]

@[simp] theorem projGraph_smul {α : Type*} (G : SimpleGraph V) [Zero R] [SMulZeroClass α R]
    (c : α) (M : Matrix V V R) :
    projGraph G (c • M) = c • projGraph G M := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j <;> simp [projGraph_apply, h]

@[simp] theorem projGraph_transpose (G : SimpleGraph V) [Zero R] (M : Matrix V V R) :
    (projGraph G M)ᵀ = projGraph G Mᵀ := by
  classical
  ext i j
  simp only [transpose_apply, projGraph_apply, eq_comm, G.adj_comm]

@[simp] theorem projGraph_conjTranspose (G : SimpleGraph V) [AddMonoid R] [StarAddMonoid R]
    (M : Matrix V V R) :
    (projGraph G M)ᴴ = projGraph G Mᴴ := by
  classical
  ext i j
  simp only [conjTranspose_apply, projGraph_apply, eq_comm, G.adj_comm]
  split_ifs <;> simp

/-- `projGraph G` preserves Hermiticity. -/
theorem IsHermitian.projGraph {G : SimpleGraph V} [AddMonoid R] [StarAddMonoid R]
    {M : Matrix V V R} (hM : M.IsHermitian) : (projGraph G M).IsHermitian := by
  rw [IsHermitian, projGraph_conjTranspose, hM.eq]

/-- `projGraph G` preserves symmetry. -/
theorem IsSymm.projGraph {G : SimpleGraph V} [Zero R] {M : Matrix V V R} (hM : M.IsSymm) :
    (projGraph G M).IsSymm := by
  rw [IsSymm, projGraph_transpose, hM.eq]

@[simp] theorem projGraph_projGraph (G : SimpleGraph V) [Zero R] (M : Matrix V V R) :
    projGraph G (projGraph G M) = projGraph G M := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j <;> simp [projGraph_apply, h]

/-- Projection composition along subgraph inclusion `G ≤ H`: `Π_G (Π_H M) = Π_G M`. -/
theorem projGraph_projGraph_of_le {G H : SimpleGraph V} (hGH : G ≤ H) [Zero R]
    (M : Matrix V V R) : projGraph G (projGraph H M) = projGraph G M := by
  classical
  ext i j
  by_cases h : i = j ∨ G.Adj i j
  · have hH : i = j ∨ H.Adj i j := h.imp_right fun hij ↦ hGH hij
    simp [projGraph_apply, h, hH]
  · simp [projGraph_apply, h]

@[simp] theorem projGraph_top (V : Type*) [Zero R] (M : Matrix V V R) :
    projGraph (⊤ : SimpleGraph V) M = M := by
  classical
  ext i j
  simp [projGraph_apply, em]

@[simp] theorem projGraph_bot (V : Type*) [Zero R] [DecidableEq V] (M : Matrix V V R) :
    projGraph (⊥ : SimpleGraph V) M = diagonal M.diag := by
  classical
  ext i j
  by_cases h : i = j <;> simp [projGraph_apply, h]

end SparsityMaskAndProj

section HasGraphSparsity

variable {V R : Type*}

/-- A matrix `Q : Matrix V V R` has sparsity pattern `G` (`Q ∈ H_G`) if every off-diagonal
non-edge entry `Q i j` (`i ≠ j`, `¬ G.Adj i j`) vanishes. -/
@[expose]
def HasGraphSparsity (G : SimpleGraph V) [Zero R] (Q : Matrix V V R) : Prop :=
  ∀ i j : V, i ≠ j → ¬ G.Adj i j → Q i j = 0

/-- Definitional formula for `PaperLib.Matrix.HasGraphSparsity`. -/
theorem hasGraphSparsity_def (G : SimpleGraph V) [Zero R] (Q : Matrix V V R) :
    HasGraphSparsity G Q = (∀ i j : V, i ≠ j → ¬ G.Adj i j → Q i j = 0) := rfl

/-- Characterization of `PaperLib.Matrix.HasGraphSparsity`. -/
@[grind =] theorem hasGraphSparsity_iff (G : SimpleGraph V) [Zero R] (Q : Matrix V V R) :
    HasGraphSparsity G Q ↔ ∀ i j : V, i ≠ j → ¬ G.Adj i j → Q i j = 0 := Iff.rfl

/-- A matrix has sparsity pattern `G` if and only if it is fixed by `projGraph G`. -/
theorem hasGraphSparsity_iff_projGraph_eq {G : SimpleGraph V} [Zero R] {Q : Matrix V V R} :
    HasGraphSparsity G Q ↔ projGraph G Q = Q := by
  classical
  refine ⟨fun hQ ↦ ?_, fun hQ i j hne hnadj ↦ ?_⟩
  · ext i j
    simp only [projGraph_apply]
    split_ifs with h
    · rfl
    · push Not at h
      exact (hQ i j h.1 h.2).symm
  · rw [← hQ, projGraph_apply_of_ne_of_not_adj Q hne hnadj]

/-- A matrix has sparsity pattern `G` if and only if `graphMask G R ⊙ Q = Q`. -/
theorem hasGraphSparsity_iff_graphMask_hadamard_eq [MulZeroOneClass R] {G : SimpleGraph V}
    {Q : Matrix V V R} : HasGraphSparsity G Q ↔ graphMask G R ⊙ Q = Q := by
  rw [hasGraphSparsity_iff_projGraph_eq, projGraph_eq_graphMask_hadamard]

theorem hasGraphSparsity_zero (G : SimpleGraph V) [Zero R] :
    HasGraphSparsity G (0 : Matrix V V R) :=
  fun _ _ _ _ ↦ rfl

theorem hasGraphSparsity_projGraph (G : SimpleGraph V) [Zero R] (M : Matrix V V R) :
    HasGraphSparsity G (projGraph G M) :=
  hasGraphSparsity_iff_projGraph_eq.mpr (projGraph_projGraph G M)

theorem HasGraphSparsity.add {G : SimpleGraph V} [AddZeroClass R] {P Q : Matrix V V R}
    (hP : HasGraphSparsity G P) (hQ : HasGraphSparsity G Q) : HasGraphSparsity G (P + Q) :=
  fun i j hne hnadj ↦ by simp [hP i j hne hnadj, hQ i j hne hnadj]

theorem HasGraphSparsity.neg {G : SimpleGraph V} [AddGroup R] {Q : Matrix V V R}
    (hQ : HasGraphSparsity G Q) : HasGraphSparsity G (-Q) :=
  fun i j hne hnadj ↦ by simp [hQ i j hne hnadj]

theorem HasGraphSparsity.sub {G : SimpleGraph V} [AddGroup R] {P Q : Matrix V V R}
    (hP : HasGraphSparsity G P) (hQ : HasGraphSparsity G Q) : HasGraphSparsity G (P - Q) :=
  fun i j hne hnadj ↦ by simp [hP i j hne hnadj, hQ i j hne hnadj]

theorem HasGraphSparsity.smul {α : Type*} {G : SimpleGraph V} [Zero R] [SMulZeroClass α R]
    (c : α) {Q : Matrix V V R} (hQ : HasGraphSparsity G Q) : HasGraphSparsity G (c • Q) :=
  fun i j hne hnadj ↦ by simp [hQ i j hne hnadj]

theorem HasGraphSparsity.transpose {G : SimpleGraph V} [Zero R] {Q : Matrix V V R}
    (hQ : HasGraphSparsity G Q) : HasGraphSparsity G Qᵀ :=
  fun i j hne hnadj ↦ hQ j i hne.symm (fun h ↦ hnadj h.symm)

theorem HasGraphSparsity.conjTranspose {G : SimpleGraph V} [AddMonoid R] [StarAddMonoid R]
    {Q : Matrix V V R} (hQ : HasGraphSparsity G Q) : HasGraphSparsity G Qᴴ :=
  fun i j hne hnadj ↦ by simp [hQ j i hne.symm (fun h ↦ hnadj h.symm)]

/-- Monotonicity of graph sparsity under subgraph inclusion `G ≤ H`. -/
theorem HasGraphSparsity.mono {G H : SimpleGraph V} (hGH : G ≤ H) [Zero R] {Q : Matrix V V R}
    (hQ : HasGraphSparsity G Q) : HasGraphSparsity H Q :=
  fun i j hne hnadj ↦ hQ i j hne (fun h ↦ hnadj (hGH h))

theorem hasGraphSparsity_top [Zero R] (Q : Matrix V V R) :
    HasGraphSparsity (⊤ : SimpleGraph V) Q :=
  fun _ _ hne hnadj ↦ (hnadj ((SimpleGraph.top_adj _ _).2 hne)).elim

theorem hasGraphSparsity_bot_iff [Zero R] {Q : Matrix V V R} :
    HasGraphSparsity (⊥ : SimpleGraph V) Q ↔ ∀ i j : V, i ≠ j → Q i j = 0 := by
  simp [HasGraphSparsity]

end HasGraphSparsity

section PsdCompletable

variable {V R : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- A matrix `Q : Matrix V V R` is **PSD completable** with respect to a simple graph `G`
(`Q ∈ Π_G(H_+^V)`) if it is the `projGraph G`-projection of some positive semidefinite matrix
`M : Matrix V V R`. -/
@[expose]
def IsPsdCompletable (G : SimpleGraph V) (Q : Matrix V V R) : Prop :=
  ∃ M : Matrix V V R, M.PosSemidef ∧ projGraph G M = Q

/-- Definitional formula for `PaperLib.Matrix.IsPsdCompletable`. -/
theorem isPsdCompletable_def (G : SimpleGraph V) (Q : Matrix V V R) :
    IsPsdCompletable G Q = ∃ M : Matrix V V R, M.PosSemidef ∧ projGraph G M = Q := rfl

/-- Characterization of `PaperLib.Matrix.IsPsdCompletable`. -/
@[grind =] theorem isPsdCompletable_iff (G : SimpleGraph V) (Q : Matrix V V R) :
    IsPsdCompletable G Q ↔ ∃ M : Matrix V V R, M.PosSemidef ∧ projGraph G M = Q := Iff.rfl

/-- Every `G`-PSD completable matrix has sparsity pattern `G`. -/
theorem IsPsdCompletable.hasGraphSparsity {G : SimpleGraph V} {Q : Matrix V V R}
    (hQ : IsPsdCompletable G Q) : HasGraphSparsity G Q := by
  obtain ⟨M, -, rfl⟩ := hQ
  exact hasGraphSparsity_projGraph G M

/-- Every `G`-PSD completable matrix is Hermitian. -/
theorem IsPsdCompletable.isHermitian {G : SimpleGraph V} {Q : Matrix V V R}
    (hQ : IsPsdCompletable G Q) : Q.IsHermitian := by
  obtain ⟨M, hM, rfl⟩ := hQ
  exact IsHermitian.projGraph hM.isHermitian

/-- Every positive semidefinite matrix with sparsity pattern `G` is `G`-PSD completable. -/
theorem IsPsdCompletable.of_posSemidef_of_hasGraphSparsity {G : SimpleGraph V} {Q : Matrix V V R}
    (hQpsd : Q.PosSemidef) (hQsp : HasGraphSparsity G Q) : IsPsdCompletable G Q :=
  ⟨Q, hQpsd, hasGraphSparsity_iff_projGraph_eq.mp hQsp⟩

/-- The `projGraph G` projection of any positive semidefinite matrix is `G`-PSD completable. -/
theorem isPsdCompletable_projGraph {G : SimpleGraph V} {M : Matrix V V R} (hM : M.PosSemidef) :
    IsPsdCompletable G (projGraph G M) :=
  ⟨M, hM, rfl⟩

/-- Antitonicity of PSD completability under subgraph inclusion `G ≤ H`: if `Q` has sparsity
pattern `G` and is `H`-PSD completable, then `Q` is `G`-PSD completable. -/
theorem IsPsdCompletable.mono {G H : SimpleGraph V} (hGH : G ≤ H) {Q : Matrix V V R}
    (hQsp : HasGraphSparsity G Q) (hQcomp : IsPsdCompletable H Q) : IsPsdCompletable G Q := by
  obtain ⟨M, hM, hMQ⟩ := hQcomp
  refine ⟨M, hM, ?_⟩
  rw [← projGraph_projGraph_of_le hGH M, hMQ, hasGraphSparsity_iff_projGraph_eq.mp hQsp]

/-- Zero is `G`-PSD completable. -/
theorem isPsdCompletable_zero (G : SimpleGraph V) :
    IsPsdCompletable G (0 : Matrix V V R) :=
  ⟨0, PosSemidef.zero, projGraph_zero G⟩

/-- Sums of `G`-PSD completable matrices are `G`-PSD completable. -/
theorem IsPsdCompletable.add [AddLeftMono R] {G : SimpleGraph V} {P Q : Matrix V V R}
    (hP : IsPsdCompletable G P) (hQ : IsPsdCompletable G Q) : IsPsdCompletable G (P + Q) := by
  obtain ⟨M₁, hM₁, rfl⟩ := hP
  obtain ⟨M₂, hM₂, rfl⟩ := hQ
  exact ⟨M₁ + M₂, hM₁.add hM₂, projGraph_add G M₁ M₂⟩

/-- Nonnegative real scalar multiples of `G`-PSD completable matrices are `G`-PSD completable. -/
theorem IsPsdCompletable.smul [Algebra ℝ R] [StarModule ℝ R] [PosSMulMono ℝ R]
    {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c) {Q : Matrix V V R} (hQ : IsPsdCompletable G Q) :
    IsPsdCompletable G (c • Q) := by
  obtain ⟨M, hM, rfl⟩ := hQ
  exact ⟨c • M, hM.smul hc, projGraph_smul G c M⟩

/-- On the complete graph `⊤`, `Q` is `⊤`-PSD completable iff `Q.PosSemidef`. -/
theorem isPsdCompletable_top_iff {Q : Matrix V V R} :
    IsPsdCompletable (⊤ : SimpleGraph V) Q ↔ Q.PosSemidef :=
  ⟨fun ⟨M, hM, hMQ⟩ ↦ by rw [projGraph_top] at hMQ; subst hMQ; exact hM,
    fun hQ ↦ ⟨Q, hQ, projGraph_top V Q⟩⟩

/-- On the edgeless graph `⊥`, `Q` is `⊥`-PSD completable iff `Q` has sparsity `⊥` and has
nonnegative diagonal entries `0 ≤ Q i i`. -/
theorem isPsdCompletable_bot_iff [StarOrderedRing R] {Q : Matrix V V R} :
    IsPsdCompletable (⊥ : SimpleGraph V) Q ↔
      HasGraphSparsity (⊥ : SimpleGraph V) Q ∧ ∀ i : V, 0 ≤ Q i i := by
  classical
  refine ⟨fun hQ ↦ ⟨hQ.hasGraphSparsity, fun i ↦ ?_⟩, fun ⟨hQsp, hdiag⟩ ↦ ?_⟩
  · obtain ⟨M, hM, rfl⟩ := hQ
    rw [projGraph_apply_self]
    exact hM.diag_nonneg
  · refine ⟨diagonal Q.diag, PosSemidef.diagonal hdiag, ?_⟩
    rw [projGraph_bot]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hasGraphSparsity_bot_iff.mp hQsp i j hij]

end PsdCompletable

section FrobeniusDuality

variable {V : Type*}

/-- `projGraph G` is symmetric with respect to the complex Hermitian Frobenius pairing
`Matrix.hermTraceInner`. -/
theorem hermTraceInner_projGraph_left [Fintype V] (G : SimpleGraph V)
    (A B : Matrix V V ℂ) :
    hermTraceInner (projGraph G A) B = hermTraceInner A (projGraph G B) := by
  classical
  simp only [hermTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    projGraph_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j ∨ G.Adj i j
  · have h' : j = i ∨ G.Adj j i := h.imp eq_comm.mp fun hij ↦ hij.symm
    simp [h, h']
  · have h' : ¬ (j = i ∨ G.Adj j i) := fun hji ↦ h (hji.imp eq_comm.mp fun hji ↦ hji.symm)
    simp [h, h']

/-- Right-argument symmetry of `projGraph G` with respect to `Matrix.hermTraceInner`. -/
theorem hermTraceInner_projGraph_right [Fintype V] (G : SimpleGraph V)
    (A B : Matrix V V ℂ) :
    hermTraceInner A (projGraph G B) = hermTraceInner (projGraph G A) B :=
  (hermTraceInner_projGraph_left G A B).symm

/-- Weak cone duality (forward): if `Q` is `G`-PSD completable and `Y` is PSD with sparsity
pattern `G`, then `0 ≤ hermTraceInner Q Y`. -/
theorem IsPsdCompletable.hermTraceInner_nonneg [Fintype V] {G : SimpleGraph V}
    {Q Y : Matrix V V ℂ} (hQ : IsPsdCompletable G Q) (hYpsd : Y.PosSemidef)
    (hYsp : HasGraphSparsity G Y) : 0 ≤ hermTraceInner Q Y := by
  obtain ⟨M, hM, rfl⟩ := hQ
  rw [hermTraceInner_projGraph_left, hasGraphSparsity_iff_projGraph_eq.mp hYsp]
  exact hM.hermTraceInner_nonneg hYpsd

/-- Weak cone duality (adjoint): if `Y` is PSD with sparsity pattern `G`, then
`0 ≤ hermTraceInner Q Y` for every `G`-PSD completable `Q`. -/
theorem PosSemidef.hermTraceInner_nonneg_of_isPsdCompletable [Fintype V] {G : SimpleGraph V}
    {Y Q : Matrix V V ℂ} (hYpsd : Y.PosSemidef) (hYsp : HasGraphSparsity G Y)
    (hQ : IsPsdCompletable G Q) : 0 ≤ hermTraceInner Q Y :=
  hQ.hermTraceInner_nonneg hYpsd hYsp

/-- Convexity of the `G`-sparse PSD cone `{Q | HasGraphSparsity G Q ∧ Q.PosSemidef}`. -/
theorem convex_setOf_hasGraphSparsity_posSemidef (G : SimpleGraph V) :
    Convex ℝ {Q : Matrix V V ℂ | HasGraphSparsity G Q ∧ Q.PosSemidef} := by
  intro P ⟨hPsp, hPpsd⟩ Q ⟨hQsp, hQpsd⟩ a b ha hb _
  exact ⟨(hPsp.smul a).add (hQsp.smul b), (hPpsd.smul ha).add (hQpsd.smul hb)⟩

/-- Convexity of the `G`-PSD completable cone `{Q | IsPsdCompletable G Q}` over `ℝ`. -/
theorem convex_setOf_isPsdCompletable (G : SimpleGraph V) :
    Convex ℝ {Q : Matrix V V ℂ | IsPsdCompletable G Q} :=
  fun _ hP _ hQ _ _ ha hb _ ↦ (hP.smul ha).add (hQ.smul hb)

namespace HermFrobenius

open _root_.Matrix (HermFrobenius)
open _root_.Matrix.HermFrobenius

/-- The real linear subspace `H_G ⊆ Matrix.HermFrobenius V` of Hermitian matrices with sparsity
`G`. -/
@[expose]
noncomputable def graphSparsitySubmodule (G : SimpleGraph V) : Submodule ℝ (HermFrobenius V) where
  carrier := {X | HasGraphSparsity G X.toMatrix}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact hasGraphSparsity_zero G
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, map_add]
    exact hX.add hY
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact hX.smul c

@[simp, grind =] theorem mem_graphSparsitySubmodule_iff (G : SimpleGraph V)
    (X : HermFrobenius V) :
    X ∈ graphSparsitySubmodule G ↔ HasGraphSparsity G X.toMatrix := Iff.rfl

/-- Orthogonal projection `HermFrobenius V →ₗ[ℝ] HermFrobenius V` onto
`graphSparsitySubmodule G`. -/
@[expose]
noncomputable def projGraphLM (G : SimpleGraph V) : HermFrobenius V →ₗ[ℝ] HermFrobenius V where
  toFun X := ofIsHermitian (projGraph G X.toMatrix) (IsHermitian.projGraph X.isHermitian_toMatrix)
  map_add' X Y := by ext i j; simp
  map_smul' c X := by
    ext i j
    simp only [toMatrix_ofIsHermitian, map_smul, RingHom.id_apply]
    change projGraph G (c • X.toMatrix) i j =
      (c • ofIsHermitian (projGraph G X.toMatrix)
        (IsHermitian.projGraph X.isHermitian_toMatrix)).toMatrix i j
    simp [projGraph_smul]

@[simp, grind =] theorem toMatrix_projGraphLM (G : SimpleGraph V) (X : HermFrobenius V) :
    (projGraphLM G X).toMatrix = projGraph G X.toMatrix := rfl

/-- Bounded `ℝ`-linear orthogonal projection `HermFrobenius V →L[ℝ] HermFrobenius V` onto
`graphSparsitySubmodule G`. -/
@[expose]
noncomputable def projGraphCLM [Fintype V] (G : SimpleGraph V) :
    HermFrobenius V →L[ℝ] HermFrobenius V :=
  (projGraphLM G).toContinuousLinearMap

@[simp, grind =] theorem toMatrix_projGraphCLM [Fintype V] (G : SimpleGraph V)
    (X : HermFrobenius V) :
    (projGraphCLM G X).toMatrix = projGraph G X.toMatrix := rfl

/-- `projGraphCLM G` is self-adjoint on the real Hilbert space `HermFrobenius V`. -/
theorem isSelfAdjoint_projGraphCLM [Fintype V] (G : SimpleGraph V) :
    IsSelfAdjoint (projGraphCLM G) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro X Y
  simp only [inner_eq_re_trace_mul, ← hermTraceInner_def]
  exact hermTraceInner_projGraph_left G X.toMatrix Y.toMatrix

end HermFrobenius

end FrobeniusDuality

end PaperLib.Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ChordalExtensions

variable {V : Type*}

/-- The **maximal chordal extension** of `G : SimpleGraph V`, connecting every pair of distinct
vertices that lie in the same connected component of `G`. -/
@[expose]
def maximalChordalExt (G : SimpleGraph V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ G.Reachable i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional formula for `PaperLib.SimpleGraph.maximalChordalExt`. -/
theorem maximalChordalExt_def (G : SimpleGraph V) :
    maximalChordalExt G =
      { Adj := fun i j ↦ i ≠ j ∧ G.Reachable i j
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.maximalChordalExt`. -/
@[simp, grind =] theorem maximalChordalExt_adj (G : SimpleGraph V) {i j : V} :
    (maximalChordalExt G).Adj i j ↔ i ≠ j ∧ G.Reachable i j := Iff.rfl

/-- Every simple graph `G` is a subgraph of `maximalChordalExt G`. -/
theorem le_maximalChordalExt (G : SimpleGraph V) : G ≤ maximalChordalExt G :=
  fun _ _ h ↦ ⟨h.ne, h.reachable⟩

/-- Monotonicity of `PaperLib.SimpleGraph.maximalChordalExt`: `G ≤ H` implies
`maximalChordalExt G ≤ maximalChordalExt H`. -/
theorem maximalChordalExt_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    maximalChordalExt G ≤ maximalChordalExt H :=
  fun _ _ ⟨hne, hreach⟩ ↦ ⟨hne, hreach.mono hGH⟩

/-- Each connected component of `G` induces a clique in `maximalChordalExt G`. -/
theorem isClique_maximalChordalExt_connectedComponent (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    (maximalChordalExt G).IsClique {v : V | G.connectedComponentMk v = c} := by
  intro u hu v hv hne
  exact ⟨hne, ConnectedComponent.eq.mp (hu.trans hv.symm)⟩

/-- `maximalChordalExt G` is always chordal. -/
theorem isChordal_maximalChordalExt (G : SimpleGraph V) : (maximalChordalExt G).IsChordal := by
  intro u c hc hlen hcl
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  have h01 : G.Reachable u (c.getVert 1) := by
    have hadj := c.adj_getVert_succ (by omega : 0 < c.length)
    rw [c.getVert_zero] at hadj
    exact hadj.2
  have h12 : G.Reachable (c.getVert 1) (c.getVert 2) :=
    (c.adj_getVert_succ (by omega : 1 < c.length)).2
  exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) ⟨hne, h01.trans h12⟩)

/-- Adjoining a universal vertex `none` to `G : SimpleGraph V` on `Option V`. -/
@[expose]
def withUniversalVertex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | some _, none => True
    | none, some _ => True
    | none, none => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [adj_comm]⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩

/-- Definitional formula for `PaperLib.SimpleGraph.withUniversalVertex`. -/
theorem withUniversalVertex_def (G : SimpleGraph V) :
    withUniversalVertex G =
      { Adj := fun a b ↦ match a, b with
          | some u, some v => G.Adj u v
          | some _, none => True
          | none, some _ => True
          | none, none => False
        symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [adj_comm]⟩
        loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩ } := rfl

@[simp, grind =] theorem withUniversalVertex_adj_some_some (G : SimpleGraph V) (u v : V) :
    (withUniversalVertex G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem withUniversalVertex_adj_none_some (G : SimpleGraph V) (v : V) :
    (withUniversalVertex G).Adj none (some v) := trivial

@[simp] theorem withUniversalVertex_adj_some_none (G : SimpleGraph V) (u : V) :
    (withUniversalVertex G).Adj (some u) none := trivial

theorem not_withUniversalVertex_adj_none_none (G : SimpleGraph V) :
    ¬ (withUniversalVertex G).Adj none none := id

/-- Monotonicity of `PaperLib.SimpleGraph.withUniversalVertex` under subgraph inclusion. -/
theorem withUniversalVertex_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    withUniversalVertex G ≤ withUniversalVertex H := by
  intro a b hab
  cases a <;> cases b <;> simp_all only [withUniversalVertex_adj_some_some,
    withUniversalVertex_adj_none_some, withUniversalVertex_adj_some_none,
    not_withUniversalVertex_adj_none_none]
  exact hGH hab

private lemma not_isChordless_withUniversalVertex_of_none_mem {G : SimpleGraph V}
    {u : Option V} {c : (withUniversalVertex G).Walk u u} (hc : c.IsCycle) (hlen : 4 ≤ c.length)
    (hnone : none ∈ c.support) : ¬ c.IsChordless := by
  classical
  intro hcl
  have hc' := hc.rotate hnone
  let cr := c.rotate none hnone
  have hlen_cr : 4 ≤ cr.length := by simpa [cr, Walk.length_rotate] using hlen
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc' hlen_cr
  have h2_mem : cr.getVert 2 ∈ c.support :=
    (Walk.mem_support_rotate_iff c none hnone).mp (cr.getVert_mem_support 2)
  have hget2_ne : cr.getVert 2 ≠ none := hne.symm
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hget2_ne
  have hadj : (withUniversalVertex G).Adj none (cr.getVert 2) := by
    rw [hv]; exact withUniversalVertex_adj_none_some G v
  have hmem_c : s(none, cr.getVert 2) ∈ c.edges :=
    hcl.mem_edges hnone h2_mem hadj
  exact hnotMem ((c.rotate_edges none hnone).mem_iff.mpr hmem_c)

private lemma isChordless_of_map {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ↪g H₂) {u v : W₁} {p : H₁.Walk u v} (hp : (p.map e.toHom).IsChordless) :
    p.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  have hmem := hp.mem_edges (Walk.support_map e.toHom p ▸ List.mem_map_of_mem hx)
    (Walk.support_map e.toHom p ▸ List.mem_map_of_mem hy) (e.map_adj_iff.2 hadj)
  rw [Walk.edges_map, List.mem_map] at hmem
  obtain ⟨ed, hed, heq⟩ := hmem
  induction ed with | h a b =>
  have heq' : Sym2.map e s(a, b) = Sym2.map e s(x, y) := heq
  exact (Sym2.map.injective e.injective heq') ▸ hed

/-- Adjoining a universal vertex preserves chordality: if `G` is chordal, then
`withUniversalVertex G` is chordal. -/
theorem IsChordal.withUniversalVertex {G : SimpleGraph V} (hG : G.IsChordal) :
    (PaperLib.SimpleGraph.withUniversalVertex G).IsChordal := by
  intro u c hc hlen hcl
  by_cases hnone : none ∈ c.support
  · exact not_isChordless_withUniversalVertex_of_none_mem hc hlen hnone hcl
  · let f : G ↪g PaperLib.SimpleGraph.withUniversalVertex G :=
      { toFun := some
        inj' := Option.some_injective V
        map_rel_iff' := Iff.rfl }
    have hsub : ∀ z ∈ c.support, z ∈ Set.range f := fun z hz ↦ by
      cases z with
      | none => exact (hnone hz).elim
      | some w => exact ⟨w, rfl⟩
    let c' := c.induce (Set.range f) hsub
    have hmap :
        c'.map
            (Embedding.induce (G := PaperLib.SimpleGraph.withUniversalVertex G)
              (Set.range f)).toHom = c :=
      Walk.map_induce c hsub
    have hc' : c'.IsCycle := Walk.IsCycle.of_map (by rwa [hmap])
    have hlen' : 4 ≤ c'.length := by
      have hl :
          (c'.map
              (Embedding.induce (G := PaperLib.SimpleGraph.withUniversalVertex G)
                (Set.range f)).toHom).length = c.length :=
        congrArg Walk.length hmap
      rw [Walk.length_map] at hl
      omega
    have hcl' : c'.IsChordless :=
      isChordless_of_map
        (Embedding.induce (G := PaperLib.SimpleGraph.withUniversalVertex G) (Set.range f))
        (by rwa [hmap])
    have hG' :
        ((PaperLib.SimpleGraph.withUniversalVertex G).induce (Set.range f)).IsChordal :=
      (f.isoInduceRange.isChordal_iff).mp hG
    exact hG' hc' hlen' hcl'

end ChordalExtensions

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open PaperLib.SimpleGraph

section MaximalChordalExtPSD

variable {V R : Type*} [Ring R] [PartialOrder R] [StarRing R]

omit [PartialOrder R] [StarRing R] in
private lemma projGraph_maximalChordalExt_eq_zero_of_ne_component
    (G : SimpleGraph V) (M : Matrix V V R) {i j : V}
    (hcomp : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    projGraph (maximalChordalExt G) M i j = 0 := by
  have hnreach : ¬ G.Reachable i j := fun h ↦ hcomp (SimpleGraph.ConnectedComponent.eq.mpr h)
  have hne : i ≠ j := fun h ↦ hcomp (congrArg G.connectedComponentMk h)
  exact projGraph_apply_of_ne_of_not_adj M hne (fun h ↦ hnreach h.2)

omit [PartialOrder R] [StarRing R] in
private lemma projGraph_maximalChordalExt_eq_of_eq_component
    (G : SimpleGraph V) (M : Matrix V V R) {i j : V}
    (hcomp : G.connectedComponentMk i = G.connectedComponentMk j) :
    projGraph (maximalChordalExt G) M i j = M i j := by
  by_cases hij : i = j
  · subst hij; exact projGraph_apply_self _ M i
  · exact projGraph_apply_of_adj M ⟨hij, SimpleGraph.ConnectedComponent.eq.mp hcomp⟩

private lemma posSemidef_projGraph_maximalChordalExt_fin [AddLeftMono R]
    (G : SimpleGraph V) {M : Matrix V V R} (hM : M.PosSemidef) (x : V →₀ R) :
    0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * projGraph (maximalChordalExt G) M i j * xj := by
  classical
  let comps : Finset G.ConnectedComponent := x.support.image G.connectedComponentMk
  let y : G.ConnectedComponent → (V →₀ R) := fun c ↦
    { support := x.support.filter fun v ↦ G.connectedComponentMk v = c
      toFun := fun v ↦ if G.connectedComponentMk v = c then x v else 0
      mem_support_toFun := fun v ↦ by
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq]
        refine ⟨fun ⟨hv, hc⟩ ↦ by simp [hc, hv], fun h ↦ ?_⟩
        by_cases hc : G.connectedComponentMk v = c
        · exact ⟨by simpa [hc] using h, hc⟩
        · simp [hc] at h }
  have hy_nonneg : ∀ c : G.ConnectedComponent,
      0 ≤ (y c).sum fun i yi ↦ (y c).sum fun j yj ↦ star yi * M i j * yj :=
    fun c ↦ hM.2 (y c)
  have hsum_comp : ∀ c : G.ConnectedComponent,
      ((y c).sum fun i yi ↦ (y c).sum fun j yj ↦ star yi * M i j * yj) =
        ∑ i ∈ x.support, ∑ j ∈ x.support,
          if G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c then
            star (x i) * M i j * x j else 0 := by
    intro c
    simp only [Finsupp.sum]
    have hinner : ∀ i,
        (∑ j ∈ (y c).support, star (y c i) * M i j * y c j) =
          ∑ j ∈ x.support,
            if G.connectedComponentMk j = c then star (y c i) * M i j * x j else 0 := by
      intro i
      change (∑ j ∈ x.support.filter (fun v ↦ G.connectedComponentMk v = c),
          star (y c i) * M i j * y c j) = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcj : G.connectedComponentMk j = c <;> simp [y, hcj]
    simp_rw [hinner]
    change (∑ i ∈ x.support.filter (fun v ↦ G.connectedComponentMk v = c),
        ∑ j ∈ x.support,
          if G.connectedComponentMk j = c then star (y c i) * M i j * x j else 0) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : G.connectedComponentMk i = c
    · simp only [hci, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcj : G.connectedComponentMk j = c <;> simp [y, hci, hcj]
    · simp [hci]
  have hpart : ∀ i ∈ x.support, ∀ j ∈ x.support,
      star (x i) * projGraph (maximalChordalExt G) M i j * x j =
        ∑ c ∈ comps, if G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c then
          star (x i) * M i j * x j else 0 := by
    intro i hi j _
    by_cases hcomp : G.connectedComponentMk i = G.connectedComponentMk j
    · rw [projGraph_maximalChordalExt_eq_of_eq_component G M hcomp]
      rw [Finset.sum_eq_single (G.connectedComponentMk i)]
      · simp [hcomp]
      · intro c _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot (Finset.mem_image_of_mem G.connectedComponentMk hi)).elim
    · rw [projGraph_maximalChordalExt_eq_zero_of_ne_component G M hcomp, mul_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hc
      · exact (hcomp (hc.1.trans hc.2.symm)).elim
      · rfl
  calc
    0 ≤ ∑ c ∈ comps, (y c).sum fun i yi ↦ (y c).sum fun j yj ↦ star yi * M i j * yj :=
      Finset.sum_nonneg fun c _ ↦ hy_nonneg c
    _ = ∑ c ∈ comps, ∑ i ∈ x.support, ∑ j ∈ x.support,
          if G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c then
            star (x i) * M i j * x j else 0 :=
      Finset.sum_congr rfl fun c _ ↦ hsum_comp c
    _ = ∑ i ∈ x.support, ∑ c ∈ comps, ∑ j ∈ x.support,
          if G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c then
            star (x i) * M i j * x j else 0 := Finset.sum_comm
    _ = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ c ∈ comps,
          if G.connectedComponentMk i = c ∧ G.connectedComponentMk j = c then
            star (x i) * M i j * x j else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * projGraph (maximalChordalExt G) M i j * xj := by
      simp only [Finsupp.sum]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ (hpart i hi j hj).symm

/-- For any simple graph `G` and positive semidefinite matrix `M`, the projection onto the maximal
chordal extension `projGraph (maximalChordalExt G) M` is positive semidefinite. -/
theorem posSemidef_projGraph_maximalChordalExt [AddLeftMono R] (G : SimpleGraph V)
    {M : Matrix V V R} (hM : M.PosSemidef) : (projGraph (maximalChordalExt G) M).PosSemidef := by
  exact ⟨IsHermitian.projGraph hM.isHermitian,
    fun x ↦ posSemidef_projGraph_maximalChordalExt_fin G hM x⟩

/-- Every matrix that is PSD completable with respect to the maximal chordal extension
`maximalChordalExt G` is already positive semidefinite. -/
theorem posSemidef_of_isPsdCompletable_maximalChordalExt [AddLeftMono R] {G : SimpleGraph V}
    {Q : Matrix V V R} (hQ : IsPsdCompletable (maximalChordalExt G) Q) : Q.PosSemidef := by
  obtain ⟨M, hM, rfl⟩ := hQ
  exact posSemidef_projGraph_maximalChordalExt G hM

end MaximalChordalExtPSD

end PaperLib.Matrix
