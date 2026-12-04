module

public import PaperLib.RingTheory.Noncommutative.ZeroDivisorGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Zero-Divisor Graphs and True-Twin Symmetric Groups of $2 \times 2$ Matrix Rings

This module specializes the theory of directed and undirected zero-divisor graphs
(`PaperLib.Digraph.zeroDivisorDigraph`, `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph`) to
$2 \times 2$ matrix rings `Matrix (Fin 2) (Fin 2) R` over associative rings, commutative integral
domains, fields, and additively torsion-free rings:

1. **Idempotent witness, non-completeness, and infinitude via Koh's theorem**:
   over any `[Ring R] [Nontrivial R]`, the elementary matrix `Matrix.of ![![1, 0], ![0, 0]]` lies
   in `PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R)`,
   `PaperLib.Digraph.zeroDivisorDigraph` is neither empty nor bidirectionally complete, and neither
   regular action of `(Matrix (Fin 2) (Fin 2) R)ˣ` on `PaperLib.Ring.nonZeroNonunits` is
   pretransitive; over any `[Ring R] [Infinite R]`, Koh's theorem yields
   `Infinite (PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R))`.
2. **Determinantal and rank characterizations**:
   over `[CommRing R] [IsDomain R]`,
   `A ∈ PaperLib.Ring.twoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R) ↔ A.det = 0` and
   `A ∈ PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R) ↔ A ≠ 0 ∧ A.det = 0`
   (via `Matrix.mul_adjugate`, `Matrix.adjugate_mul`, and `Matrix.adjugate_fin_two`); over
   `[Field K]`, `A ∈ PaperLib.Ring.twoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) K) ↔ A.rank ≤ 1`.
3. **Bounded integer multiples of square-zero matrices and $\mathfrak{S}_{2n}$-embeddings**:
   over `[Ring R] [Nontrivial R] [IsAddTorsionFree R]` (and in particular over any
   `[CommRing R] [IsDomain R] [CharZero R]`), for any `E : Matrix (Fin 2) (Fin 2) R` with `E ≠ 0`
   and `E * E = 0` (specifically
   `PaperLib.Matrix.nilpotentFinTwo R = Matrix.of ![![1, -1], ![1, -1]]`) and any `n : ℕ` (`1 ≤ n`),
   the bounded nonzero integer-multiple locus `PaperLib.Matrix.boundedIntZsmulZeroDivisors E n` has
   `Nat.card = 2 * n` and forms a true-twin bidirectional clique in
   `PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)`, inducing injective group
   homomorphisms from `Equiv.Perm (Fin (2 * n))` into both
   `(PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)).Iso _` and
   `(PaperLib.SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) R)).Aut`.

## Main definitions

* `PaperLib.Matrix.instInfiniteNonZeroTwoSidedZeroDivisorsFinTwo`,
  `PaperLib.Matrix.nilpotentFinTwo`, `PaperLib.Matrix.boundedIntZsmulZeroDivisors`,
  `PaperLib.Matrix.finEquivBoundedIntZsmulZeroDivisors`,
  `PaperLib.Matrix.permFinToZeroDivisorDigraphAut`,
  `PaperLib.Matrix.permFinToTwoSidedZeroDivisorGraphAut`,
  `PaperLib.Matrix.permFinToNilpotentFinTwoDigraphAut`,
  `PaperLib.Matrix.permFinToNilpotentFinTwoGraphAut`.

## Main results

* `PaperLib.Matrix.e11_mem_nonZeroTwoSidedZeroDivisors`,
  `PaperLib.Matrix.e12_mem_nonZeroTwoSidedZeroDivisors`,
  `PaperLib.Matrix.not_isCompleteOn_zeroDivisorDigraph_fin_two`,
  `PaperLib.Matrix.not_isPretransitive_units_nonZeroNonunits_fin_two`,
  `PaperLib.Matrix.not_isRightRegularPretransitive_fin_two`.
* `PaperLib.Matrix.mem_twoSidedZeroDivisors_fin_two_iff_det_eq_zero`,
  `PaperLib.Matrix.mem_nonZeroTwoSidedZeroDivisors_fin_two_iff_ne_zero_and_det_eq_zero`,
  `PaperLib.Matrix.mem_twoSidedZeroDivisors_fin_two_iff_rank_le_one`,
  `PaperLib.Matrix.tfae_mem_twoSidedZeroDivisors_fin_two`.
* `PaperLib.Matrix.natCard_boundedIntZsmulZeroDivisors`,
  `PaperLib.Matrix.boundedIntZsmulZeroDivisors_isClique`,
  `PaperLib.Matrix.boundedIntZsmulZeroDivisors_isTwin`,
  `PaperLib.Matrix.permFinToZeroDivisorDigraphAut_injective`,
  `PaperLib.Matrix.permFinToTwoSidedZeroDivisorGraphAut_injective`,
  `PaperLib.Matrix.permFinToNilpotentFinTwoDigraphAut_injective`,
  `PaperLib.Matrix.permFinToNilpotentFinTwoGraphAut_injective`,
  `PaperLib.Matrix.exists_not_twin_zmod_two_prod_int`.

## References

* S. P. Redmond, *Structure in the zero-divisor graph of a non-commutative ring*, Houston J. Math.
  30 (2004), no. 2, 345–355.
* S. Akbari and A. Mohammadian, *On the zero-divisor graph of a commutative ring*, J. Algebra 274
  (2004), no. 2, 847–855.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999.
-/

public section

namespace PaperLib.Matrix

/-! ### 1. Idempotent Witness, Non-Completeness, and Infinitude via Koh's Theorem -/

section RingWitnessAndInfinitude

/-- Over any nontrivial ring $R$, the elementary matrix
$\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ belongs to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R)`. -/
theorem e11_mem_nonZeroTwoSidedZeroDivisors {R : Type*} [Ring R] [Nontrivial R] :
    _root_.Matrix.of ![![(1 : R), 0], ![0, 0]] ∈
      Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
  rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
  refine ⟨fun h0 ↦ ?_, Or.inl ⟨_root_.Matrix.of ![![(0 : R), 0], ![0, 1]], fun h0 ↦ ?_, ?_⟩⟩
  · have h1 := congrFun (congrFun h0 0) 0
    simp at h1
  · have h1 := congrFun (congrFun h0 1) 1
    simp at h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any nontrivial ring $R$, the elementary nilpotent matrix
$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ belongs to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R)`. -/
theorem e12_mem_nonZeroTwoSidedZeroDivisors {R : Type*} [Ring R] [Nontrivial R] :
    _root_.Matrix.of ![![(0 : R), 1], ![0, 0]] ∈
      Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
  rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
  refine ⟨fun h0 ↦ ?_, Or.inl ⟨_root_.Matrix.of ![![(0 : R), 1], ![0, 0]], fun h0 ↦ ?_, ?_⟩⟩
  · have h1 := congrFun (congrFun h0 0) 1
    simp at h1
  · have h1 := congrFun (congrFun h0 0) 1
    simp at h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any nontrivial ring $R$,
`PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)` is not bidirectionally complete on
`Set.univ`. -/
theorem not_isCompleteOn_zeroDivisorDigraph_fin_two (R : Type*) [Ring R] [Nontrivial R] :
    ¬ (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).IsCompleteOn Set.univ := by
  intro hcomp
  let u : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) :=
    ⟨_root_.Matrix.of ![![(1 : R), 0], ![0, 0]], e11_mem_nonZeroTwoSidedZeroDivisors⟩
  let v : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) :=
    ⟨_root_.Matrix.of ![![(0 : R), 1], ![0, 0]], e12_mem_nonZeroTwoSidedZeroDivisors⟩
  have huv_ne : u ≠ v := by
    intro heq
    have h00 := congrFun (congrFun (congrArg Subtype.val heq) 0) 0
    simp [u, v] at h00
  have hadj := Digraph.zeroDivisorDigraph_adj.mp (hcomp (Set.mem_univ u) (Set.mem_univ v) huv_ne)
  have h01 := congrFun (congrFun hadj.2 0) 1
  simp [u, v, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Over any nontrivial ring $R$, the left regular action of `(Matrix (Fin 2) (Fin 2) R)ˣ` on
`PaperLib.Ring.nonZeroNonunits (Matrix (Fin 2) (Fin 2) R)` is not pretransitive. -/
theorem not_isPretransitive_units_nonZeroNonunits_fin_two (R : Type*) [Ring R] [Nontrivial R] :
    ¬ MulAction.IsPretransitive (_root_.Matrix (Fin 2) (Fin 2) R)ˣ
      (Ring.nonZeroNonunits (_root_.Matrix (Fin 2) (Fin 2) R)) :=
  fun _ ↦ not_isCompleteOn_zeroDivisorDigraph_fin_two R
    Digraph.isCompleteOn_zeroDivisorDigraph_of_isPretransitive_left

/-- Over any nontrivial ring $R$, `Matrix (Fin 2) (Fin 2) R` is not right-regularly pretransitive
on `PaperLib.Ring.nonZeroNonunits`. -/
theorem not_isRightRegularPretransitive_fin_two (R : Type*) [Ring R] [Nontrivial R] :
    ¬ Ring.IsRightRegularPretransitive (_root_.Matrix (Fin 2) (Fin 2) R) :=
  fun h ↦ not_isCompleteOn_zeroDivisorDigraph_fin_two R
    (Digraph.isCompleteOn_zeroDivisorDigraph_of_isRightRegularPretransitive h)

/-- Over any infinite associative ring $R$, the nonzero two-sided zero-divisors of
`Matrix (Fin 2) (Fin 2) R` form an infinite type (proved via Koh's theorem). -/
instance instInfiniteNonZeroTwoSidedZeroDivisorsFinTwo (R : Type*) [Ring R] [Infinite R] :
    Infinite (Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R)) := by
  have : Nonempty (Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R)) :=
    ⟨⟨_root_.Matrix.of ![![(1 : R), 0], ![0, 0]], e11_mem_nonZeroTwoSidedZeroDivisors⟩⟩
  rw [← not_finite_iff_infinite]
  intro hfin
  have hMfin : Finite (_root_.Matrix (Fin 2) (Fin 2) R) :=
    Ring.finite_of_nonempty_finite_nonZeroTwoSidedZeroDivisors
  have hinj : Function.Injective (fun r : R ↦ _root_.Matrix.of ![![r, 0], ![0, 0]]) := by
    intro r₁ r₂ h
    simpa using congrFun (congrFun h 0) 0
  have hRfin : Finite R := Finite.of_injective _ hinj
  exact not_finite R

end RingWitnessAndInfinitude

/-! ### 2. Determinantal and Rank Characterizations over Domains and Fields -/

section DomainAndField

/-- Over a commutative integral domain $R$, a $2 \times 2$ matrix $A$ is a two-sided zero-divisor
in `Matrix (Fin 2) (Fin 2) R` if and only if `A.det = 0`. -/
theorem mem_twoSidedZeroDivisors_fin_two_iff_det_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    A ∈ Ring.twoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) ↔ A.det = 0 := by
  constructor
  · intro hA
    rw [Ring.mem_twoSidedZeroDivisors_iff] at hA
    by_contra hdet
    rcases hA with ⟨B, hBne, hAB⟩ | ⟨B, hBne, hBA⟩
    · have hsmul : A.det • B = 0 := by
        calc
          A.det • B = (A.det • (1 : _root_.Matrix (Fin 2) (Fin 2) R)) * B := by
            rw [smul_mul_assoc, _root_.Matrix.one_mul]
          _ = (A.adjugate * A) * B := by rw [_root_.Matrix.adjugate_mul]
          _ = A.adjugate * (A * B) := by rw [_root_.Matrix.mul_assoc]
          _ = 0 := by rw [hAB, _root_.Matrix.mul_zero]
      refine hBne (_root_.Matrix.ext fun i j ↦ ?_)
      have hij : A.det * B i j = 0 := by simpa using congrFun (congrFun hsmul i) j
      exact (mul_eq_zero.mp hij).resolve_left hdet
    · have hsmul : A.det • B = 0 := by
        calc
          A.det • B = B * (A.det • (1 : _root_.Matrix (Fin 2) (Fin 2) R)) := by
            rw [mul_smul_comm, _root_.Matrix.mul_one]
          _ = B * (A * A.adjugate) := by rw [_root_.Matrix.mul_adjugate]
          _ = (B * A) * A.adjugate := by rw [_root_.Matrix.mul_assoc]
          _ = 0 := by rw [hBA, _root_.Matrix.zero_mul]
      refine hBne (_root_.Matrix.ext fun i j ↦ ?_)
      have hij : A.det * B i j = 0 := by simpa using congrFun (congrFun hsmul i) j
      exact (mul_eq_zero.mp hij).resolve_left hdet
  · intro hdet
    by_cases hA0 : A = 0
    · subst hA0
      exact Ring.zero_mem_twoSidedZeroDivisors
    · rw [Ring.mem_twoSidedZeroDivisors_iff]
      refine Or.inl ⟨A.adjugate, fun hadj0 ↦ hA0 ?_, ?_⟩
      · ext i j
        have h00 := congrFun (congrFun hadj0 1) 1
        have h01 := congrFun (congrFun hadj0 0) 1
        have h10 := congrFun (congrFun hadj0 1) 0
        have h11 := congrFun (congrFun hadj0 0) 0
        rw [_root_.Matrix.adjugate_fin_two] at h00 h01 h10 h11
        fin_cases i <;> fin_cases j
        · simpa using h00
        · simpa using neg_eq_zero.mp h01
        · simpa using neg_eq_zero.mp h10
        · simpa using h11
      · rw [_root_.Matrix.mul_adjugate, hdet, zero_smul]

/-- Over a commutative integral domain $R$, a $2 \times 2$ matrix $A$ belongs to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R)` if and only if
`A ≠ 0 ∧ A.det = 0`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_fin_two_iff_ne_zero_and_det_eq_zero
    {R : Type*} [CommRing R] [IsDomain R] {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) ↔
      A ≠ 0 ∧ A.det = 0 := by
  rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    mem_twoSidedZeroDivisors_fin_two_iff_det_eq_zero]

/-- Over a field $K$, a $2 \times 2$ matrix $A$ is a two-sided zero-divisor in
`Matrix (Fin 2) (Fin 2) K` if and only if `A.rank ≤ 1`. -/
theorem mem_twoSidedZeroDivisors_fin_two_iff_rank_le_one {K : Type*} [Field K]
    {A : _root_.Matrix (Fin 2) (Fin 2) K} :
    A ∈ Ring.twoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) K) ↔ A.rank ≤ 1 := by
  rw [mem_twoSidedZeroDivisors_fin_two_iff_det_eq_zero]
  have hle2 : A.rank ≤ 2 := A.rank_le_width
  refine ⟨fun hdet ↦ ?_, fun hle1 ↦ ?_⟩
  · by_contra hgt
    have hr2 : A.rank = 2 := by omega
    have hsurj : Function.Surjective A.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        (hr2.trans (Module.finrank_fin_fun K).symm)
    have hinj : Function.Injective A.mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    have hdet0 : A.mulVecLin (A.adjugate.mulVec ![1, 0]) = 0 := by
      rw [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_adjugate,
        hdet, zero_smul, _root_.Matrix.zero_mulVec]
    have hadj10 : A.adjugate.mulVec ![1, 0] = 0 :=
      hinj (hdet0.trans A.mulVecLin.map_zero.symm)
    have hadj01 : A.adjugate.mulVec ![0, 1] = 0 := by
      refine hinj (Eq.trans ?_ A.mulVecLin.map_zero.symm)
      rw [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_adjugate,
        hdet, zero_smul, _root_.Matrix.zero_mulVec]
    have hA0 : A = 0 := by
      have hcol00 := congrFun hadj10 0
      have hcol10 := congrFun hadj10 1
      have hcol01 := congrFun hadj01 0
      have hcol11 := congrFun hadj01 1
      rw [_root_.Matrix.adjugate_fin_two] at hcol00 hcol10 hcol01 hcol11
      simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.of_apply,
        _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        zero_add, Pi.zero_apply, neg_eq_zero] at hcol00 hcol10 hcol01 hcol11
      ext i j
      fin_cases i <;> fin_cases j
      · exact hcol11
      · exact hcol01
      · exact hcol10
      · exact hcol00
    rw [hA0, _root_.Matrix.rank_zero] at hr2
    omega
  · by_contra hdet
    have hr2 : A.rank = 2 := by
      simpa using A.rank_of_det_ne_zero hdet
    omega

/-- Over a field $K$, the following are equivalent for $A \in M_2(K)$:
(1) $A \in Z_{\mathrm{ts}}(M_2(K))$; (2) $\det(A) = 0$; (3) $\mathrm{rank}(A) \le 1$. -/
theorem tfae_mem_twoSidedZeroDivisors_fin_two {K : Type*} [Field K]
    (A : _root_.Matrix (Fin 2) (Fin 2) K) :
    [A ∈ Ring.twoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) K),
      A.det = 0,
      A.rank ≤ 1].TFAE := by
  tfae_have 1 ↔ 2 := mem_twoSidedZeroDivisors_fin_two_iff_det_eq_zero
  tfae_have 1 ↔ 3 := mem_twoSidedZeroDivisors_fin_two_iff_rank_le_one
  tfae_finish

end DomainAndField

/-! ### 3. Bounded Integer Multiples of Square-Zero Matrices and $\mathfrak{S}_{2n}$-Embeddings -/

section BoundedZsmulTwinClique

/-- The canonical nonzero square-zero matrix $\begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix}$ in
`Matrix (Fin 2) (Fin 2) R`. -/
def nilpotentFinTwo (R : Type*) [Ring R] : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of ![![(1 : R), -1], ![1, -1]]

/-- Definitional unfolding of `PaperLib.Matrix.nilpotentFinTwo`. -/
theorem nilpotentFinTwo_def (R : Type*) [Ring R] :
    nilpotentFinTwo R = _root_.Matrix.of ![![(1 : R), -1], ![1, -1]] := by
  rfl

/-- Over any nontrivial ring $R$, `PaperLib.Matrix.nilpotentFinTwo R` is nonzero. -/
theorem nilpotentFinTwo_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    nilpotentFinTwo R ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp [nilpotentFinTwo] at h00

/-- Over any ring $R$, `PaperLib.Matrix.nilpotentFinTwo R` squares to zero. -/
@[simp]
theorem nilpotentFinTwo_mul_self (R : Type*) [Ring R] :
    nilpotentFinTwo R * nilpotentFinTwo R = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpotentFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_zsmul_eq_zero_iff {m n R : Type*} [AddGroup R] [IsAddTorsionFree R]
    {k : ℤ} {X : _root_.Matrix m n R} : k • X = 0 ↔ X = 0 ∨ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hX ↦ by simp [hX]) (fun hk ↦ by simp [hk])⟩
  by_cases hk : k = 0
  · exact Or.inr hk
  · refine Or.inl (_root_.Matrix.ext fun i j ↦ ?_)
    have hij : k • X i j = 0 := congrFun (congrFun h i) j
    exact (IsAddTorsionFree.zsmul_eq_zero_iff.mp hij).resolve_right hk

/-- Over an additively torsion-free ring $R$, every nonzero integer multiple `k • E` of a nonzero
square-zero matrix `E` belongs to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) R)`. -/
theorem zsmul_mem_nonZeroTwoSidedZeroDivisors {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) {k : ℤ} (hk : k ≠ 0) :
    k • E ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
  rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
  refine ⟨fun h0 ↦ (matrix_zsmul_eq_zero_iff.mp h0).elim hE0 hk, Or.inl ⟨E, hE0, ?_⟩⟩
  rw [zsmul_eq_mul, _root_.Matrix.mul_assoc, hE2, _root_.Matrix.mul_zero]

/-- Over an additively torsion-free ring $R$, integer scalar multiplication on a nonzero matrix
`E` is injective. -/
theorem zsmul_injective_of_ne_zero {m n R : Type*} [AddGroup R] [IsAddTorsionFree R]
    {E : _root_.Matrix m n R} (hE0 : E ≠ 0) : Function.Injective (fun k : ℤ ↦ k • E) := by
  intro k₁ k₂ h
  change k₁ • E = k₂ • E at h
  have hsub : (k₁ - k₂) • E = 0 := by
    rw [sub_eq_add_neg, add_zsmul, neg_zsmul, h, add_neg_cancel]
  exact sub_eq_zero.mp ((matrix_zsmul_eq_zero_iff.mp hsub).resolve_left hE0)

/-- The set of vertices $v \in Z_{\mathrm{ts}}^*(M_2(R))$ of the form $k \cdot E$ for a nonzero
integer $k \in [-n, n] \setminus \{0\}$. -/
def boundedIntZsmulZeroDivisors {R : Type*} [Ring R]
    (E : _root_.Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    Set (Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R)) :=
  {v | ∃ k : ℤ, k ≠ 0 ∧ -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) ∧ v.1 = k • E}

/-- Definitional unfolding of `PaperLib.Matrix.boundedIntZsmulZeroDivisors`. -/
theorem boundedIntZsmulZeroDivisors_def {R : Type*} [Ring R]
    (E : _root_.Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    boundedIntZsmulZeroDivisors E n =
      {v | ∃ k : ℤ, k ≠ 0 ∧ -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) ∧ v.1 = k • E} := by
  rfl

@[grind =]
theorem mem_boundedIntZsmulZeroDivisors_iff {R : Type*} [Ring R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} {n : ℕ}
    {v : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R)} :
    v ∈ boundedIntZsmulZeroDivisors E n ↔
      ∃ k : ℤ, k ≠ 0 ∧ -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) ∧ v.1 = k • E := by
  rfl

/-- Explicit bijection between `Fin (2 * n)` and
`PaperLib.Matrix.boundedIntZsmulZeroDivisors E n` for any nonzero square-zero matrix `E` over an
additively torsion-free ring $R$. -/
noncomputable def finEquivBoundedIntZsmulZeroDivisors {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Fin (2 * n) ≃ boundedIntZsmulZeroDivisors E n := by
  let idx : Fin (2 * n) → ℤ := fun i ↦
    if i.val < n then (i.val + 1 : ℤ) else -((i.val - n + 1 : ℕ) : ℤ)
  have hidx_bounds : ∀ i : Fin (2 * n),
      idx i ≠ 0 ∧ -(n : ℤ) ≤ idx i ∧ idx i ≤ (n : ℤ) := fun i ↦ by
    have hi := i.isLt
    dsimp only [idx]
    split_ifs with hlt <;> omega
  refine Equiv.ofBijective
    (fun i ↦ ⟨⟨idx i • E, zsmul_mem_nonZeroTwoSidedZeroDivisors hE0 hE2 (hidx_bounds i).1⟩,
      idx i, (hidx_bounds i).1, (hidx_bounds i).2.1, (hidx_bounds i).2.2, rfl⟩)
    ⟨fun i j hij ↦ ?_, fun ⟨v, k, hk0, hk_lo, hk_hi, hv⟩ ↦ ?_⟩
  · have hval : idx i • E = idx j • E := congrArg (fun x ↦ x.1.1) hij
    have hidx_eq : idx i = idx j := zsmul_injective_of_ne_zero hE0 hval
    have _ := i.isLt
    have _ := j.isLt
    dsimp only [idx] at hidx_eq
    ext
    split_ifs at hidx_eq with h1 h2 h2 <;> omega
  · by_cases hk_pos : 0 < k
    · let m : ℕ := (k - 1).toNat
      have hm_lt : m < n := by omega
      let i : Fin (2 * n) := ⟨m, by omega⟩
      have hidx_i : idx i = k := by
        dsimp only [idx, i]
        simp only [hm_lt, ↓reduceIte]
        omega
      refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
      change idx i • E = v.1
      rw [hidx_i, hv]
    · have hk_neg : k < 0 := by omega
      let m : ℕ := (-k - 1).toNat
      have hm_lt : m < n := by omega
      let i : Fin (2 * n) := ⟨n + m, by omega⟩
      have hnl : ¬ n + m < n := by omega
      have hidx_i : idx i = k := by
        dsimp only [idx, i]
        simp only [hnl, ↓reduceIte]
        omega
      refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
      change idx i • E = v.1
      rw [hidx_i, hv]

/-- Over an additively torsion-free ring $R$, `PaperLib.Matrix.boundedIntZsmulZeroDivisors E n` has
exact cardinality `2 * n`. -/
theorem natCard_boundedIntZsmulZeroDivisors {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Nat.card (boundedIntZsmulZeroDivisors E n) = 2 * n := by
  rw [← Nat.card_congr (finEquivBoundedIntZsmulZeroDivisors hE0 hE2 n), Nat.card_fin]

/-- For any square-zero matrix `E`, `PaperLib.Matrix.boundedIntZsmulZeroDivisors E n` is a
bidirectional clique in `PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)`. -/
theorem boundedIntZsmulZeroDivisors_isClique {R : Type*} [Ring R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE2 : E * E = 0) (n : ℕ) :
    ∀ u ∈ boundedIntZsmulZeroDivisors E n,
      ∀ v ∈ boundedIntZsmulZeroDivisors E n,
        u ≠ v → (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj u v := by
  rintro u ⟨k, _, _, _, hu⟩ v ⟨l, _, _, _, hv⟩ huv
  rw [Digraph.zeroDivisorDigraph_adj]
  refine ⟨huv, ?_⟩
  rw [hu, hv, smul_mul_assoc, mul_smul_comm, hE2, smul_zero, smul_zero]

/-- Over an additively torsion-free ring $R$, `PaperLib.Matrix.boundedIntZsmulZeroDivisors E n`
satisfies the external true-twin condition in
`PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)`. -/
theorem boundedIntZsmulZeroDivisors_isTwin {R : Type*} [Ring R] [IsAddTorsionFree R]
    (E : _root_.Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∀ u ∈ boundedIntZsmulZeroDivisors E n,
      ∀ v ∈ boundedIntZsmulZeroDivisors E n,
        ∀ w ∉ boundedIntZsmulZeroDivisors E n,
          ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj u w ↔
            (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj v w) ∧
          ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj w u ↔
            (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj w v) := by
  intro u hu v hv w hw
  have huw_ne : u ≠ w := fun h ↦ hw (h ▸ hu)
  have hvw_ne : v ≠ w := fun h ↦ hw (h ▸ hv)
  rcases hu with ⟨k, hk0, _, _, hku⟩
  rcases hv with ⟨l, hl0, _, _, hlv⟩
  simp only [Digraph.zeroDivisorDigraph_adj, huw_ne, hvw_ne, huw_ne.symm, hvw_ne.symm,
    ne_eq, not_false_eq_true, true_and, hku, hlv, smul_mul_assoc, mul_smul_comm,
    matrix_zsmul_eq_zero_iff, hk0, hl0, or_false]

/-- Group homomorphism embedding `Equiv.Perm (Fin (2 * n))` into the automorphism group of
`PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)` via
`boundedIntZsmulZeroDivisors E n`. -/
noncomputable def permFinToZeroDivisorDigraphAut {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Equiv.Perm (Fin (2 * n)) →*
      ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Iso
        (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R))) :=
  let e := finEquivBoundedIntZsmulZeroDivisors hE0 hE2 n
  let permHom : Equiv.Perm (Fin (2 * n)) →* Equiv.Perm (boundedIntZsmulZeroDivisors E n) :=
    { toFun := Equiv.permCongr e
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
  (Digraph.twinCliquePermHomOfIsLoopless
    (Digraph.isLoopless_zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R))
    (boundedIntZsmulZeroDivisors_isClique hE2 n)
    (boundedIntZsmulZeroDivisors_isTwin E n)).comp permHom

/-- `PaperLib.Matrix.permFinToZeroDivisorDigraphAut` is injective. -/
theorem permFinToZeroDivisorDigraphAut_injective {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Function.Injective (permFinToZeroDivisorDigraphAut hE0 hE2 n) :=
  (Digraph.twinCliquePermHomOfIsLoopless_injective
    (Digraph.isLoopless_zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R))
    (boundedIntZsmulZeroDivisors_isClique hE2 n)
    (boundedIntZsmulZeroDivisors_isTwin E n)).comp
    (Equiv.permCongr _).injective

/-- Group homomorphism embedding `Equiv.Perm (Fin (2 * n))` into the automorphism group of
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) R)` via
`boundedIntZsmulZeroDivisors E n`. -/
noncomputable def permFinToTwoSidedZeroDivisorGraphAut {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Equiv.Perm (Fin (2 * n)) →*
      (SimpleGraph.twoSidedZeroDivisorGraph (_root_.Matrix (Fin 2) (Fin 2) R)).Aut :=
  (Digraph.autToSimpleGraphInclusiveHom
    (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R))).comp
    (permFinToZeroDivisorDigraphAut hE0 hE2 n)

/-- `PaperLib.Matrix.permFinToTwoSidedZeroDivisorGraphAut` is injective. -/
theorem permFinToTwoSidedZeroDivisorGraphAut_injective {R : Type*} [Ring R] [IsAddTorsionFree R]
    {E : _root_.Matrix (Fin 2) (Fin 2) R} (hE0 : E ≠ 0) (hE2 : E * E = 0) (n : ℕ) :
    Function.Injective (permFinToTwoSidedZeroDivisorGraphAut hE0 hE2 n) :=
  (Digraph.autToSimpleGraphInclusiveHom_injective _).comp
    (permFinToZeroDivisorDigraphAut_injective hE0 hE2 n)

/-- Canonical specialization over `[CommRing R] [IsDomain R] [CharZero R]` at
`PaperLib.Matrix.nilpotentFinTwo R = Matrix.of ![![1, -1], ![1, -1]]`: group homomorphism
embedding `Equiv.Perm (Fin (2 * n))` into the automorphism group of
`PaperLib.Digraph.zeroDivisorDigraph (Matrix (Fin 2) (Fin 2) R)`. -/
noncomputable def permFinToNilpotentFinTwoDigraphAut
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    Equiv.Perm (Fin (2 * n)) →*
      ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Iso
        (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R))) :=
  permFinToZeroDivisorDigraphAut (R := R) nilpotentFinTwo_ne_zero (nilpotentFinTwo_mul_self R) n

/-- `PaperLib.Matrix.permFinToNilpotentFinTwoDigraphAut` is injective for every `n : ℕ`. -/
theorem permFinToNilpotentFinTwoDigraphAut_injective
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    Function.Injective (permFinToNilpotentFinTwoDigraphAut R n) :=
  permFinToZeroDivisorDigraphAut_injective nilpotentFinTwo_ne_zero (nilpotentFinTwo_mul_self R) n

/-- Canonical specialization over `[CommRing R] [IsDomain R] [CharZero R]` at
`PaperLib.Matrix.nilpotentFinTwo R`: group homomorphism embedding `Equiv.Perm (Fin (2 * n))` into
`(PaperLib.SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) R)).Aut`. -/
noncomputable def permFinToNilpotentFinTwoGraphAut
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    Equiv.Perm (Fin (2 * n)) →*
      (SimpleGraph.twoSidedZeroDivisorGraph (_root_.Matrix (Fin 2) (Fin 2) R)).Aut :=
  permFinToTwoSidedZeroDivisorGraphAut (R := R) nilpotentFinTwo_ne_zero
    (nilpotentFinTwo_mul_self R) n

/-- `PaperLib.Matrix.permFinToNilpotentFinTwoGraphAut` is injective for every `n : ℕ`. -/
theorem permFinToNilpotentFinTwoGraphAut_injective
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) :
    Function.Injective (permFinToNilpotentFinTwoGraphAut R n) :=
  permFinToTwoSidedZeroDivisorGraphAut_injective nilpotentFinTwo_ne_zero
    (nilpotentFinTwo_mul_self R) n

/-- Sharpness counterexample (`\label{rem:rt-zdg-matrix-torsion-sharpness}`): in the
characteristic-zero commutative product ring `ℤ × ZMod 2` (which has additive `2`-torsion), the
bounded multiples `boundedIntZsmulZeroDivisors (nilpotentFinTwo (ℤ × ZMod 2)) 2` fail the external
true-twin condition. -/
theorem exists_not_twin_zmod_two_prod_int :
    ∃ (R : Type) (_ : CommRing R) (_ : CharZero R),
      ¬ ∀ u ∈ boundedIntZsmulZeroDivisors (nilpotentFinTwo R) 2,
          ∀ v ∈ boundedIntZsmulZeroDivisors (nilpotentFinTwo R) 2,
            ∀ w ∉ boundedIntZsmulZeroDivisors (nilpotentFinTwo R) 2,
              ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj u w ↔
                (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj v w) ∧
              ((Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj w u ↔
                (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj w v) := by
  let R := ℤ × ZMod 2
  have hchar : CharZero R := ⟨fun a b h ↦ Nat.cast_injective (R := ℤ) (congrArg Prod.fst h)⟩
  refine ⟨R, inferInstance, hchar, fun htwin ↦ ?_⟩
  let E := nilpotentFinTwo R
  have h1_mem :
      (1 : ℤ) • E ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
    rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
    refine ⟨fun h0 ↦ ?_, Or.inl ⟨E, nilpotentFinTwo_ne_zero, ?_⟩⟩
    · have h00 := congrArg Prod.fst (congrFun (congrFun h0 0) 0)
      simp [E, nilpotentFinTwo] at h00
    · rw [one_zsmul, nilpotentFinTwo_mul_self]
  have h2_mem :
      (2 : ℤ) • E ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
    rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
    refine ⟨fun h0 ↦ ?_, Or.inl ⟨E, nilpotentFinTwo_ne_zero, ?_⟩⟩
    · have h00 := congrArg Prod.fst (congrFun (congrFun h0 0) 0)
      simp [E, nilpotentFinTwo] at h00
    · rw [smul_mul_assoc, nilpotentFinTwo_mul_self, smul_zero]
  let W_mat : _root_.Matrix (Fin 2) (Fin 2) R :=
    _root_.Matrix.of ![![((0 : ℤ), (1 : ZMod 2)), 0], ![0, 0]]
  have hW_zd : W_mat ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := by
    rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff]
    refine ⟨fun h0 ↦ ?_,
      Or.inl ⟨_root_.Matrix.of ![![(0 : R), 0], ![0, (1 : R)]], fun h0 ↦ ?_, ?_⟩⟩
    · have h00 := congrArg Prod.snd (congrFun (congrFun h0 0) 0)
      simp [W_mat] at h00
    · have h11 := congrArg Prod.fst (congrFun (congrFun h0 1) 1)
      simp at h11
    · refine _root_.Matrix.ext fun i j ↦ Prod.ext ?_ ?_
      · fin_cases i <;> fin_cases j <;> simp [W_mat, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [W_mat, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  let u : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) :=
    ⟨(1 : ℤ) • E, h1_mem⟩
  let v : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) :=
    ⟨(2 : ℤ) • E, h2_mem⟩
  let w : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) R) := ⟨W_mat, hW_zd⟩
  have huB : u ∈ boundedIntZsmulZeroDivisors E 2 :=
    ⟨1, by decide, by decide, by decide, rfl⟩
  have hvB : v ∈ boundedIntZsmulZeroDivisors E 2 :=
    ⟨2, by decide, by decide, by decide, rfl⟩
  have hwB : w ∉ boundedIntZsmulZeroDivisors E 2 := by
    rintro ⟨k, hk0, _, _, hkw⟩
    have h10 := congrArg Prod.fst (congrFun (congrFun hkw 1) 0)
    simp [w, W_mat, E, nilpotentFinTwo] at h10
    exact hk0 h10.symm
  have hiff := (htwin u huB v hvB w hwB).2
  have hwv : (Digraph.zeroDivisorDigraph (_root_.Matrix (Fin 2) (Fin 2) R)).Adj w v := by
    rw [Digraph.zeroDivisorDigraph_adj]
    refine ⟨fun heq ↦ hwB (heq ▸ hvB), _root_.Matrix.ext fun i j ↦ Prod.ext ?_ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        dsimp only [w, v, W_mat, E, nilpotentFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two,
          _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
          _root_.Matrix.zero_apply] <;>
        decide
    · fin_cases i <;> fin_cases j <;>
        dsimp only [w, v, W_mat, E, nilpotentFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two,
          _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
          _root_.Matrix.zero_apply] <;>
        decide
  have hwu := Digraph.zeroDivisorDigraph_adj.mp (hiff.mpr hwv)
  have h00 := congrArg Prod.snd (congrFun (congrFun hwu.2 0) 0)
  simp [w, u, W_mat, E, nilpotentFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h00

end BoundedZsmulTwinClique

end PaperLib.Matrix
