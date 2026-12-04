/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Double Sequence Spaces and Classical Convergence Modes

This module develops classical double sequence spaces over real or complex scalars (and general
topological/normed groups where applicable): Pringsheim convergence ($\mathcal{C}_p$) and
nullness ($\mathcal{C}_{p0}$), bounded double sequences ($\mathcal{M}_u$), bounded Pringsheim
convergence ($\mathcal{C}_{bp}$, $\mathcal{C}_{bp0}$), Hardy's regular convergence
($\mathcal{C}_r$), the intersection null space $\mathcal{C}_r \cap \mathcal{C}_{p0}$, Móricz's
cofinite null space $c_{r0} = C_0(\mathbb{N} \times \mathbb{N}, \mathbb{K})$, absolutely
$q$-summable double sequences ($\mathcal{L}_q$, $\mathcal{L}_u$), bounded partial-sum series
($\mathcal{BS}$), $\vartheta$-convergent series ($\mathcal{CS}_\vartheta$), and double sequences
of bounded variation ($\mathcal{BV}$).

## Main definitions

* `PaperLib.DoubleSequence.constOneDoubleSeq`, `PaperLib.DoubleSequence.unitDoubleSeq`,
  `PaperLib.DoubleSequence.unitRowDoubleSeq`, `PaperLib.DoubleSequence.unitColDoubleSeq`,
  `PaperLib.DoubleSequence.partialSum2D`, `PaperLib.DoubleSequence.boxSum2D`,
  `PaperLib.DoubleSequence.supDoubleNorm`, `PaperLib.DoubleSequence.forwardDiff2D`,
  `PaperLib.DoubleSequence.backwardDiff2D`, `PaperLib.DoubleSequence.boundaryZeroProj`:
  double sequence primitives, partial and prefix box sums, supremum norm, and difference
  operators.
* `PaperLib.DoubleSequence.ConvMode`, `PaperLib.DoubleSequence.MemPringsheimConv`,
  `PaperLib.DoubleSequence.pringsheimLim`, `PaperLib.DoubleSequence.MemPringsheimNull`,
  `PaperLib.DoubleSequence.MemBoundedDoubleSeq`,
  `PaperLib.DoubleSequence.MemBoundedPringsheimConv`,
  `PaperLib.DoubleSequence.MemBoundedPringsheimNull`,
  `PaperLib.DoubleSequence.MemRegularConv`, `PaperLib.DoubleSequence.MemRegularNull`,
  `PaperLib.DoubleSequence.MemCofiniteNull`, `PaperLib.DoubleSequence.MemDoubleConv`,
  `PaperLib.DoubleSequence.MemLqDoubleSeq`, `PaperLib.DoubleSequence.MemL1DoubleSeq`,
  `PaperLib.DoubleSequence.MemBSDoubleSeq`, `PaperLib.DoubleSequence.MemCSDoubleSeq`,
  `PaperLib.DoubleSequence.series2DLim`, `PaperLib.DoubleSequence.MemBVDoubleSeq`,
  `PaperLib.DoubleSequence.boosDoubleSeq`: classical space predicates, limits, and Boos's
  separation sequence.

## Main results

* `PaperLib.DoubleSequence.boxSum2D_forwardDiff2D_eq`,
  `PaperLib.DoubleSequence.sum_forwardDiff2D_eq`,
  `PaperLib.DoubleSequence.forwardDiff2D_boxSum2D`,
  `PaperLib.DoubleSequence.forwardDiff2D_eq_zero_iff`,
  `PaperLib.DoubleSequence.sum_backwardDiff2D_eq`,
  `PaperLib.DoubleSequence.backwardDiff2D_partialSum2D`: telescoping and inversion identities for
  two-dimensional forward and backward differences.
* `PaperLib.DoubleSequence.memCofiniteNull_iff`,
  `PaperLib.DoubleSequence.MemRegularConv.memBoundedDoubleSeq` (Hardy),
  `PaperLib.DoubleSequence.MemRegularConv.tendsto_rowLim`,
  `PaperLib.DoubleSequence.MemRegularConv.tendsto_colLim`,
  `PaperLib.DoubleSequence.MemL1DoubleSeq.memCSDoubleSeq_regular`,
  `PaperLib.DoubleSequence.MemBVDoubleSeq.memRegularConv`: Hardy's boundedness theorem, iterated
  limits, cofinite nullity characterization, and space inclusions.

## References

* A. Pringsheim, *Zur Theorie der zweifach unendlichen Zahlenfolgen*, Math. Ann. **53** (1900),
  289–321, `doi:10.1007/bf01448977`.
* G. H. Hardy, *On the Convergence of Certain Multiple Series*, Proc. London Math. Soc. (2) **1**
  (1904), 124–128, `doi:10.1112/plms/s2-1.1.124`.
* F. Móricz, *Extensions of the spaces c and c0 from single to double sequences*,
  Acta Math. Hungar. **57** (1991), no. 1–2, 129–136, `doi:10.1007/bf01903811`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
-/

public section

open Filter Topology

namespace PaperLib.DoubleSequence

/-! ### Section 1: Double sequence primitives, partial sums, and difference operators -/

section Primitives

variable {𝕜 : Type*}

/-- The constant-one double sequence `e`, taking value `1` at every `(m, n)`. -/
@[expose] def constOneDoubleSeq [One 𝕜] : ℕ → ℕ → 𝕜 := fun _ _ ↦ 1

theorem constOneDoubleSeq_def [One 𝕜] : (constOneDoubleSeq : ℕ → ℕ → 𝕜) = fun _ _ ↦ 1 := (rfl)

@[simp]
theorem constOneDoubleSeq_apply [One 𝕜] (m n : ℕ) : (constOneDoubleSeq : ℕ → ℕ → 𝕜) m n = 1 :=
  (rfl)

/-- The unit coordinate double sequence `e^{kl}`, equal to `1` at `(k, l)` and `0` elsewhere. -/
@[expose] def unitDoubleSeq [Zero 𝕜] [One 𝕜] (k l : ℕ) : ℕ → ℕ → 𝕜 :=
  fun m n ↦ if m = k ∧ n = l then 1 else 0

theorem unitDoubleSeq_def [Zero 𝕜] [One 𝕜] (k l : ℕ) :
    (unitDoubleSeq k l : ℕ → ℕ → 𝕜) = fun m n ↦ if m = k ∧ n = l then 1 else 0 := (rfl)

theorem unitDoubleSeq_apply [Zero 𝕜] [One 𝕜] (k l m n : ℕ) :
    (unitDoubleSeq k l : ℕ → ℕ → 𝕜) m n = if m = k ∧ n = l then 1 else 0 := (rfl)

@[simp]
theorem unitDoubleSeq_self [Zero 𝕜] [One 𝕜] (k l : ℕ) :
    (unitDoubleSeq k l : ℕ → ℕ → 𝕜) k l = 1 := by
  simp [unitDoubleSeq]

@[simp]
theorem unitDoubleSeq_ne [Zero 𝕜] [One 𝕜] {k l m n : ℕ} (h : m ≠ k ∨ n ≠ l) :
    (unitDoubleSeq k l : ℕ → ℕ → 𝕜) m n = 0 := by
  rcases h with h | h <;> simp [unitDoubleSeq, h]

/-- The `k`-th row-unit double sequence `e_k`, equal to `1` on row `k` and `0` elsewhere. -/
@[expose] def unitRowDoubleSeq [Zero 𝕜] [One 𝕜] (k : ℕ) : ℕ → ℕ → 𝕜 :=
  fun m _ ↦ if m = k then 1 else 0

theorem unitRowDoubleSeq_def [Zero 𝕜] [One 𝕜] (k : ℕ) :
    (unitRowDoubleSeq k : ℕ → ℕ → 𝕜) = fun m _ ↦ if m = k then 1 else 0 := (rfl)

@[simp]
theorem unitRowDoubleSeq_apply [Zero 𝕜] [One 𝕜] (k m n : ℕ) :
    (unitRowDoubleSeq k : ℕ → ℕ → 𝕜) m n = if m = k then 1 else 0 := (rfl)

/-- The `l`-th column-unit double sequence `e^l`, equal to `1` on column `l` and `0` elsewhere. -/
@[expose] def unitColDoubleSeq [Zero 𝕜] [One 𝕜] (l : ℕ) : ℕ → ℕ → 𝕜 :=
  fun _ n ↦ if n = l then 1 else 0

theorem unitColDoubleSeq_def [Zero 𝕜] [One 𝕜] (l : ℕ) :
    (unitColDoubleSeq l : ℕ → ℕ → 𝕜) = fun _ n ↦ if n = l then 1 else 0 := (rfl)

@[simp]
theorem unitColDoubleSeq_apply [Zero 𝕜] [One 𝕜] (l m n : ℕ) :
    (unitColDoubleSeq l : ℕ → ℕ → 𝕜) m n = if n = l then 1 else 0 := (rfl)

/-- The `(m, n)`-th rectangular partial sum `∑_{i=0}^m ∑_{j=0}^n x_{ij}`. -/
@[expose] def partialSum2D [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) : 𝕜 :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), x i j

theorem partialSum2D_def [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    partialSum2D x m n = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), x i j := (rfl)

/-- The strict prefix box sum `∑_{i=0}^{m-1} ∑_{j=0}^{n-1} x_{ij}` (automatically `0` on axes
`m = 0` or `n = 0`). -/
@[expose] def boxSum2D [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) : 𝕜 :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, x i j

theorem boxSum2D_def [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    boxSum2D x m n = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, x i j := (rfl)

@[simp]
theorem boxSum2D_zero_left [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (n : ℕ) :
    boxSum2D x 0 n = 0 := by
  simp [boxSum2D]

@[simp]
theorem boxSum2D_zero_right [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m : ℕ) :
    boxSum2D x m 0 = 0 := by
  simp [boxSum2D]

theorem boxSum2D_succ_succ [AddCommMonoid 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    boxSum2D x (m + 1) (n + 1) = partialSum2D x m n := (rfl)

/-- The supremum norm `sup_{m, n} ‖x_{mn}‖` of a double sequence (defaulting to `0` if unbounded).
-/
@[expose] noncomputable def supDoubleNorm [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : ℝ :=
  sSup (Set.range fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖)

theorem supDoubleNorm_def [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    supDoubleNorm x = sSup (Set.range fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖) := (rfl)

/-- The four-dimensional forward difference operator
`(Δ x)_{mn} = x_{mn} - x_{m+1,n} - x_{m,n+1} + x_{m+1,n+1}`. -/
@[expose] def forwardDiff2D [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) : 𝕜 :=
  x m n - x (m + 1) n - x m (n + 1) + x (m + 1) (n + 1)

theorem forwardDiff2D_def [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D x m n = x m n - x (m + 1) n - x m (n + 1) + x (m + 1) (n + 1) := (rfl)

theorem forwardDiff2D_apply [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D x m n = x m n - x (m + 1) n - x m (n + 1) + x (m + 1) (n + 1) := (rfl)

/-- The four-dimensional backward difference operator
`(∇ x)_{kl} = x_{kl} - x_{k-1,l} - x_{k,l-1} + x_{k-1,l-1}` (with zero conventions outside
`ℕ × ℕ`). -/
@[expose] def backwardDiff2D [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜
  | 0, 0 => x 0 0
  | k + 1, 0 => x (k + 1) 0 - x k 0
  | 0, l + 1 => x 0 (l + 1) - x 0 l
  | k + 1, l + 1 => x (k + 1) (l + 1) - x k (l + 1) - x (k + 1) l + x k l

@[simp]
theorem backwardDiff2D_zero_zero [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) :
    backwardDiff2D x 0 0 = x 0 0 := (rfl)

@[simp]
theorem backwardDiff2D_succ_zero [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (k : ℕ) :
    backwardDiff2D x (k + 1) 0 = x (k + 1) 0 - x k 0 := (rfl)

@[simp]
theorem backwardDiff2D_zero_succ [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (l : ℕ) :
    backwardDiff2D x 0 (l + 1) = x 0 (l + 1) - x 0 l := (rfl)

@[simp]
theorem backwardDiff2D_succ_succ [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D x (k + 1) (l + 1) =
      x (k + 1) (l + 1) - x k (l + 1) - x (k + 1) l + x k l := (rfl)

/-- The boundary-zeroing projection `x_{kl} - x_{k,0} - x_{0,l} + x_{0,0}`, which preserves
`forwardDiff2D` and maps into the zero-boundary subspace. -/
@[expose] def boundaryZeroProj [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (k l : ℕ) : 𝕜 :=
  x k l - x k 0 - x 0 l + x 0 0

theorem boundaryZeroProj_def [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    boundaryZeroProj x k l = x k l - x k 0 - x 0 l + x 0 0 := (rfl)

@[simp]
theorem boundaryZeroProj_zero_left [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (l : ℕ) :
    boundaryZeroProj x 0 l = 0 := by
  simp [boundaryZeroProj]

@[simp]
theorem boundaryZeroProj_zero_right [AddCommGroup 𝕜] (x : ℕ → ℕ → 𝕜) (k : ℕ) :
    boundaryZeroProj x k 0 = 0 := by
  simp [boundaryZeroProj]

end Primitives

section AlgebraicIdentities

variable {𝕜 : Type*}

section MonoidSums

variable [AddCommMonoid 𝕜]

@[simp]
theorem partialSum2D_zero : partialSum2D (0 : ℕ → ℕ → 𝕜) = 0 := by
  ext m n; simp [partialSum2D]

@[simp]
theorem partialSum2D_add (x y : ℕ → ℕ → 𝕜) (m n : ℕ) :
    partialSum2D (x + y) m n = partialSum2D x m n + partialSum2D y m n := by
  simp [partialSum2D, Finset.sum_add_distrib]

@[simp]
theorem boxSum2D_zero : boxSum2D (0 : ℕ → ℕ → 𝕜) = 0 := by
  ext m n; simp [boxSum2D]

@[simp]
theorem boxSum2D_add (x y : ℕ → ℕ → 𝕜) (m n : ℕ) :
    boxSum2D (x + y) m n = boxSum2D x m n + boxSum2D y m n := by
  simp [boxSum2D, Finset.sum_add_distrib]

theorem partialSum2D_smul {R : Type*} [DistribSMul R 𝕜] (c : R) (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    partialSum2D (fun i j ↦ c • x i j) m n = c • partialSum2D x m n := by
  simp [partialSum2D, Finset.smul_sum]

theorem boxSum2D_smul {R : Type*} [DistribSMul R 𝕜] (c : R) (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    boxSum2D (fun i j ↦ c • x i j) m n = c • boxSum2D x m n := by
  simp [boxSum2D, Finset.smul_sum]

@[simp]
theorem partialSum2D_unitDoubleSeq [One 𝕜] (k l m n : ℕ) :
    partialSum2D (unitDoubleSeq k l : ℕ → ℕ → 𝕜) m n = if k ≤ m ∧ l ≤ n then 1 else 0 := by
  rw [partialSum2D]
  by_cases hkm : k ≤ m <;> by_cases hln : l ≤ n
  · simp only [hkm, hln, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [unitDoubleSeq_ne (Or.inr hjl)]
    · intro hl; exact (hl (Finset.mem_range.2 (Nat.lt_succ_of_le hln))).elim
    · intro i _ hik
      exact Finset.sum_eq_zero fun j _ ↦ unitDoubleSeq_ne (Or.inl hik)
    · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkm))).elim
  · simp only [hkm, hln, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hjl : j ≠ l := by have := Finset.mem_range.1 hj; omega
    exact unitDoubleSeq_ne (Or.inr hjl)
  · simp only [hkm, hln, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hik : i ≠ k := by have := Finset.mem_range.1 hi; omega
    exact unitDoubleSeq_ne (Or.inl hik)
  · simp only [hkm, hln, and_self, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hik : i ≠ k := by have := Finset.mem_range.1 hi; omega
    exact unitDoubleSeq_ne (Or.inl hik)

end MonoidSums

section GroupIdentities

variable [AddCommGroup 𝕜]

@[simp]
theorem partialSum2D_neg (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    partialSum2D (-x) m n = -partialSum2D x m n := by
  simp [partialSum2D]

@[simp]
theorem partialSum2D_sub (x y : ℕ → ℕ → 𝕜) (m n : ℕ) :
    partialSum2D (x - y) m n = partialSum2D x m n - partialSum2D y m n := by
  simp [partialSum2D]

@[simp]
theorem forwardDiff2D_zero : forwardDiff2D (0 : ℕ → ℕ → 𝕜) = 0 := by
  ext m n; simp [forwardDiff2D]

@[simp]
theorem forwardDiff2D_add (x y : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D (x + y) m n = forwardDiff2D x m n + forwardDiff2D y m n := by
  simp only [forwardDiff2D, Pi.add_apply]; abel

@[simp]
theorem forwardDiff2D_neg (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D (-x) m n = -forwardDiff2D x m n := by
  simp only [forwardDiff2D, Pi.neg_apply]; abel

@[simp]
theorem forwardDiff2D_sub (x y : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D (x - y) m n = forwardDiff2D x m n - forwardDiff2D y m n := by
  simp only [forwardDiff2D, Pi.sub_apply]; abel

theorem forwardDiff2D_smul {R : Type*} [Semiring R] [Module R 𝕜]
    (c : R) (x : ℕ → ℕ → 𝕜) (m n : ℕ) :
    forwardDiff2D (fun i j ↦ c • x i j) m n = c • forwardDiff2D x m n := by
  simp [forwardDiff2D, smul_add, smul_sub]

@[simp]
theorem forwardDiff2D_const (c : 𝕜) (m n : ℕ) :
    forwardDiff2D (fun _ _ ↦ c) m n = 0 := by
  simp [forwardDiff2D]

@[simp]
theorem backwardDiff2D_zero : backwardDiff2D (0 : ℕ → ℕ → 𝕜) = 0 := by
  ext k l
  cases k <;> cases l <;> simp [backwardDiff2D]

@[simp]
theorem backwardDiff2D_add (x y : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D (x + y) k l = backwardDiff2D x k l + backwardDiff2D y k l := by
  cases k <;> cases l <;> simp only [backwardDiff2D, Pi.add_apply] <;> abel

@[simp]
theorem backwardDiff2D_neg (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D (-x) k l = -backwardDiff2D x k l := by
  cases k <;> cases l <;> simp only [backwardDiff2D, Pi.neg_apply] <;> abel

@[simp]
theorem backwardDiff2D_sub (x y : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D (x - y) k l = backwardDiff2D x k l - backwardDiff2D y k l := by
  cases k <;> cases l <;> simp only [backwardDiff2D, Pi.sub_apply] <;> abel

theorem backwardDiff2D_smul {R : Type*} [Semiring R] [Module R 𝕜]
    (c : R) (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D (fun i j ↦ c • x i j) k l = c • backwardDiff2D x k l := by
  cases k <;> cases l <;> simp [backwardDiff2D, smul_add, smul_sub]

/-- Telescoping identity for `boxSum2D (forwardDiff2D x)`:
`∑_{i < k} ∑_{j < l} (Δ x)_{ij} = x_{k,l} + x_{0,0} - x_{k,0} - x_{0,l}`. -/
theorem boxSum2D_forwardDiff2D_eq (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    boxSum2D (forwardDiff2D x) k l = x k l + x 0 0 - x k 0 - x 0 l := by
  induction k with
  | zero => simp [boxSum2D]
  | succ k ihk =>
    rw [boxSum2D, Finset.sum_range_succ, ← boxSum2D_def, ihk]
    have hrow : ∀ m, (∑ j ∈ Finset.range m, forwardDiff2D x k j) =
        x k 0 - x (k + 1) 0 - x k m + x (k + 1) m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, forwardDiff2D]
        abel
    rw [hrow l]
    abel

/-- Telescoping identity for `partialSum2D (forwardDiff2D x)`:
`∑_{i=0}^k ∑_{j=0}^l (Δ x)_{ij} = x_{k+1,l+1} + x_{0,0} - x_{k+1,0} - x_{0,l+1}`. -/
theorem sum_forwardDiff2D_eq (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    partialSum2D (forwardDiff2D x) k l = x (k + 1) (l + 1) + x 0 0 - x (k + 1) 0 - x 0 (l + 1) :=
  boxSum2D_forwardDiff2D_eq x (k + 1) (l + 1)

/-- On double sequences vanishing on the two coordinate axes `k = 0` and `l = 0`, `boxSum2D` is a
left inverse of `forwardDiff2D`. -/
theorem boxSum2D_forwardDiff2D_eq_of_boundary_zero {x : ℕ → ℕ → 𝕜}
    (hx0 : ∀ k, x k 0 = 0) (hx1 : ∀ l, x 0 l = 0) (k l : ℕ) :
    boxSum2D (forwardDiff2D x) k l = x k l := by
  rw [boxSum2D_forwardDiff2D_eq, hx0 0, hx0 k, hx1 l]
  abel

/-- `forwardDiff2D` is a left inverse of `boxSum2D` on all double sequences. -/
@[simp]
theorem forwardDiff2D_boxSum2D (y : ℕ → ℕ → 𝕜) (k l : ℕ) :
    forwardDiff2D (boxSum2D y) k l = y k l := by
  rw [forwardDiff2D]
  have h1 : boxSum2D y (k + 1) l = boxSum2D y k l + ∑ j ∈ Finset.range l, y k j := by
    simp [boxSum2D, Finset.sum_range_succ]
  have h2 : boxSum2D y k (l + 1) = boxSum2D y k l + ∑ i ∈ Finset.range k, y i l := by
    simp only [boxSum2D, Finset.sum_range_succ, Finset.sum_add_distrib]
  have h3 : boxSum2D y (k + 1) (l + 1) =
      boxSum2D y k l + (∑ j ∈ Finset.range l, y k j) + (∑ i ∈ Finset.range k, y i l) + y k l := by
    simp only [boxSum2D, Finset.sum_range_succ, Finset.sum_add_distrib]
    abel
  rw [h1, h2, h3]
  abel

/-- Kernel characterization for `forwardDiff2D`:
`Δ x = 0` iff `x_{kl} = x_{k,0} + x_{0,l} - x_{0,0}` everywhere. -/
theorem forwardDiff2D_eq_zero_iff (x : ℕ → ℕ → 𝕜) :
    forwardDiff2D x = 0 ↔ ∀ k l, x k l = x k 0 + x 0 l - x 0 0 := by
  constructor
  · intro h k l
    have hsum : boxSum2D (forwardDiff2D x) k l = 0 := by simp [h]
    rw [boxSum2D_forwardDiff2D_eq] at hsum
    exact eq_of_sub_eq_zero (by rw [← hsum]; abel)
  · intro h
    ext k l
    simp only [forwardDiff2D, h k l, h (k + 1) l, h k (l + 1), h (k + 1) (l + 1), Pi.zero_apply]
    abel

/-- `boundaryZeroProj x` equals `boxSum2D (forwardDiff2D x)`. -/
theorem boundaryZeroProj_eq_boxSum2D_forwardDiff2D (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    boundaryZeroProj x k l = boxSum2D (forwardDiff2D x) k l := by
  rw [boundaryZeroProj, boxSum2D_forwardDiff2D_eq]
  abel

@[simp]
theorem forwardDiff2D_boundaryZeroProj (x : ℕ → ℕ → 𝕜) :
    forwardDiff2D (boundaryZeroProj x) = forwardDiff2D x := by
  ext k l
  rw [show boundaryZeroProj x = boxSum2D (forwardDiff2D x) from
    funext₂ (boundaryZeroProj_eq_boxSum2D_forwardDiff2D x)]
  exact forwardDiff2D_boxSum2D (forwardDiff2D x) k l

@[simp]
theorem boundaryZeroProj_boxSum2D (y : ℕ → ℕ → 𝕜) :
    boundaryZeroProj (boxSum2D y) = boxSum2D y := by
  ext k l
  simp [boundaryZeroProj]

/-- Telescoping identity for `backwardDiff2D`:
`∑_{i=0}^k ∑_{j=0}^l (∇ x)_{ij} = x_{kl}`. -/
theorem sum_backwardDiff2D_eq (x : ℕ → ℕ → 𝕜) (k l : ℕ) :
    partialSum2D (backwardDiff2D x) k l = x k l := by
  induction k with
  | zero =>
    rw [partialSum2D, Finset.sum_range_one]
    induction l with
    | zero => simp
    | succ l ihl =>
      rw [Finset.sum_range_succ, ihl, backwardDiff2D_zero_succ]
      abel
  | succ k ihk =>
    rw [partialSum2D, Finset.sum_range_succ, ← partialSum2D_def, ihk]
    have hrow : ∀ n, (∑ j ∈ Finset.range (n + 1), backwardDiff2D x (k + 1) j) =
        x (k + 1) n - x k n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, backwardDiff2D_succ_succ]
        abel
    rw [hrow l]
    abel

/-- `backwardDiff2D` is a two-sided inverse to `partialSum2D`. -/
@[simp]
theorem backwardDiff2D_partialSum2D (y : ℕ → ℕ → 𝕜) (k l : ℕ) :
    backwardDiff2D (partialSum2D y) k l = y k l := by
  have hs (m n : ℕ) : partialSum2D y m n = boxSum2D y (m + 1) (n + 1) := rfl
  cases k with
  | zero =>
    cases l with
    | zero => simp [partialSum2D]
    | succ l =>
      rw [backwardDiff2D_zero_succ, partialSum2D, partialSum2D,
        Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_succ]
      abel
  | succ k =>
    cases l with
    | zero =>
      rw [backwardDiff2D_succ_zero, partialSum2D, partialSum2D, Finset.sum_range_succ]
      simp only [zero_add, Finset.sum_range_one]
      abel
    | succ l =>
      rw [backwardDiff2D_succ_succ, hs, hs, hs, hs]
      have hfd := forwardDiff2D_boxSum2D y (k + 1) (l + 1)
      have hsub : boxSum2D y (k + 2) (l + 2) - boxSum2D y (k + 1) (l + 2) -
          boxSum2D y (k + 2) (l + 1) + boxSum2D y (k + 1) (l + 1) =
          forwardDiff2D (boxSum2D y) (k + 1) (l + 1) := by
        rw [forwardDiff2D]
        abel
      rw [hsub, hfd]

end GroupIdentities

section SupDoubleNormLemmas

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The supremum norm of a double sequence is nonnegative. -/
theorem supDoubleNorm_nonneg (x : ℕ → ℕ → 𝕜) : 0 ≤ supDoubleNorm x :=
  Real.sSup_nonneg <| Set.forall_mem_range.2 fun p ↦ norm_nonneg (x p.1 p.2)

/-- Every entry norm of a bounded double sequence is at most `supDoubleNorm x`. -/
theorem norm_apply_le_supDoubleNorm {x : ℕ → ℕ → 𝕜}
    (hx : BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖)) (m n : ℕ) :
    ‖x m n‖ ≤ supDoubleNorm x :=
  le_csSup hx ⟨(m, n), rfl⟩

/-- `supDoubleNorm x ≤ C` whenever every entry norm is bounded by `C`. -/
theorem supDoubleNorm_le {x : ℕ → ℕ → 𝕜} {C : ℝ} (hx : ∀ m n, ‖x m n‖ ≤ C) :
    supDoubleNorm x ≤ C :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 fun p ↦ hx p.1 p.2)

end SupDoubleNormLemmas

end AlgebraicIdentities

/-! ### Section 2: Classical double sequence spaces and inclusion chain -/

section ClassicalSpaces

/-- The classical convergence modes for double sequences and double series:
Pringsheim (`p`), bounded Pringsheim (`bp`), and Hardy regular (`r`). -/
inductive ConvMode where
  | pringsheim
  | boundedPringsheim
  | regular
  deriving DecidableEq, Repr

variable {𝕜 : Type*}

section Predicates

/-- Membership in `C_p`: double sequences convergent in Pringsheim's sense along `atTop ×ˢ atTop`.
-/
@[expose] def MemPringsheimConv [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  ∃ L : 𝕜, PringsheimTendsto x L

theorem memPringsheimConv_def [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemPringsheimConv x ↔ ∃ L : 𝕜, Tendsto (Function.uncurry x) (atTop ×ˢ atTop) (𝓝 L) :=
  Iff.rfl

theorem memPringsheimConv_iff_pringsheimTendsto [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemPringsheimConv x ↔ ∃ L : 𝕜, PringsheimTendsto x L :=
  Iff.rfl

/-- Explicit strict-inequality characterization of Pringsheim convergence:
`∃ L, ∀ ε > 0, ∃ N, ∀ m n, N < m → N < n → dist (x m n) L < ε`. -/
theorem memPringsheimConv_iff_strict [PseudoMetricSpace 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemPringsheimConv x ↔
      ∃ L : 𝕜, ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < m → N < n → dist (x m n) L < ε := by
  refine exists_congr fun L ↦ ?_
  rw [pringsheimTendsto_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.1 (h ε hε)
    obtain ⟨m₀, hm₀⟩ := Filter.mem_atTop_sets.1 hs
    obtain ⟨n₀, hn₀⟩ := Filter.mem_atTop_sets.1 ht
    exact ⟨max m₀ n₀, fun m n hm hn ↦ hst (Set.mk_mem_prod
      (hm₀ m ((le_max_left m₀ n₀).trans hm.le))
      (hn₀ n ((le_max_right m₀ n₀).trans hn.le)))⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    rw [Filter.eventually_prod_iff]
    exact ⟨fun m ↦ N < m, Filter.eventually_gt_atTop N, fun n ↦ N < n,
      Filter.eventually_gt_atTop N, fun {m} hm {n} hn ↦ hN m n hm hn⟩

/-- The Pringsheim limit `p-lim_{m,n → ∞} x_{mn}` of a double sequence. -/
@[expose]
noncomputable def pringsheimLim [TopologicalSpace 𝕜] [Nonempty 𝕜] (x : ℕ → ℕ → 𝕜) : 𝕜 :=
  limUnder (atTop ×ˢ atTop) (Function.uncurry x)

theorem pringsheimLim_def [TopologicalSpace 𝕜] [Nonempty 𝕜] (x : ℕ → ℕ → 𝕜) :
    pringsheimLim x = limUnder (atTop ×ˢ atTop) (Function.uncurry x) := (rfl)

theorem pringsheimLim_eq_of_tendsto [TopologicalSpace 𝕜] [T2Space 𝕜] [Nonempty 𝕜]
    {x : ℕ → ℕ → 𝕜} {L : 𝕜} (hx : Tendsto (Function.uncurry x) (atTop ×ˢ atTop) (𝓝 L)) :
    pringsheimLim x = L := by
  rw [pringsheimLim]
  exact hx.limUnder_eq

theorem tendsto_pringsheimLim [TopologicalSpace 𝕜] [Nonempty 𝕜] {x : ℕ → ℕ → 𝕜}
    (hx : MemPringsheimConv x) :
    Tendsto (Function.uncurry x) (atTop ×ˢ atTop) (𝓝 (pringsheimLim x)) := by
  rw [pringsheimLim]
  exact tendsto_nhds_limUnder hx

/-- Membership in `C_{p0}`: double sequences converging to `0` in Pringsheim's sense. -/
@[expose] def MemPringsheimNull [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  PringsheimTendsto x 0

theorem memPringsheimNull_def [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemPringsheimNull x ↔ Tendsto (Function.uncurry x) (atTop ×ˢ atTop) (𝓝 0) := Iff.rfl

theorem memPringsheimNull_iff_pringsheimTendsto [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemPringsheimNull x ↔ PringsheimTendsto x 0 :=
  Iff.rfl

/-- Membership in `M_u`: double sequences with uniformly bounded coordinate norms. -/
@[expose] def MemBoundedDoubleSeq [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖)

theorem memBoundedDoubleSeq_def [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemBoundedDoubleSeq x ↔ BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖) := Iff.rfl

/-- Membership in `C_{bp}`: bounded double sequences convergent in Pringsheim's sense. -/
@[expose]
def MemBoundedPringsheimConv [TopologicalSpace 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemPringsheimConv x ∧ MemBoundedDoubleSeq x

theorem memBoundedPringsheimConv_def [TopologicalSpace 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemBoundedPringsheimConv x ↔ MemPringsheimConv x ∧ MemBoundedDoubleSeq x := Iff.rfl

/-- Membership in `C_{bp0}`: bounded double sequences converging to `0` in Pringsheim's sense. -/
@[expose]
def MemBoundedPringsheimNull [TopologicalSpace 𝕜] [Zero 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemPringsheimNull x ∧ MemBoundedDoubleSeq x

theorem memBoundedPringsheimNull_def [TopologicalSpace 𝕜] [Zero 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemBoundedPringsheimNull x ↔ MemPringsheimNull x ∧ MemBoundedDoubleSeq x := Iff.rfl

/-- Membership in Hardy's regular convergence space `C_r`: Pringsheim convergent with every row
and every column convergent as a single sequence. -/
@[expose] def MemRegularConv [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemPringsheimConv x ∧ (∀ m, ∃ r, Tendsto (x m) atTop (𝓝 r)) ∧
    (∀ n, ∃ c, Tendsto (fun m ↦ x m n) atTop (𝓝 c))

theorem memRegularConv_def [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemRegularConv x ↔ MemPringsheimConv x ∧ (∀ m, ∃ r, Tendsto (x m) atTop (𝓝 r)) ∧
      (∀ n, ∃ c, Tendsto (fun m ↦ x m n) atTop (𝓝 c)) := Iff.rfl

/-- Membership in `C_r ∩ C_{p0}`: regularly convergent double sequences with Pringsheim limit `0`.
Note that row-unit sequences such as `e_0` lie in this space. -/
@[expose] def MemRegularNull [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemRegularConv x ∧ MemPringsheimNull x

theorem memRegularNull_def [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemRegularNull x ↔ MemRegularConv x ∧ MemPringsheimNull x := Iff.rfl

/-- Membership in Móricz's regular null space `c_{r0} = C_0(ℕ × ℕ, 𝕜)`: families vanishing along
the cofinite filter on `ℕ × ℕ` (equivalently Pringsheim null with all row and column limits `0`).
-/
@[expose] def MemCofiniteNull [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  Tendsto (Function.uncurry x) cofinite (𝓝 0)

theorem memCofiniteNull_def [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemCofiniteNull x ↔ Tendsto (Function.uncurry x) cofinite (𝓝 0) := Iff.rfl

/-- Unified membership in `C_ϑ` for `ϑ ∈ {p, bp, r}`. -/
@[expose]
def MemDoubleConv [TopologicalSpace 𝕜] [Norm 𝕜] (ϑ : ConvMode) (x : ℕ → ℕ → 𝕜) : Prop :=
  match ϑ with
  | .pringsheim => MemPringsheimConv x
  | .boundedPringsheim => MemBoundedPringsheimConv x
  | .regular => MemRegularConv x

@[simp]
theorem memDoubleConv_pringsheim [TopologicalSpace 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemDoubleConv .pringsheim x ↔ MemPringsheimConv x := Iff.rfl

@[simp]
theorem memDoubleConv_boundedPringsheim [TopologicalSpace 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemDoubleConv .boundedPringsheim x ↔ MemBoundedPringsheimConv x := Iff.rfl

@[simp]
theorem memDoubleConv_regular [TopologicalSpace 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemDoubleConv .regular x ↔ MemRegularConv x := Iff.rfl

/-- Membership in `L_q`: double sequences with `∑_{k,l} ‖x_{kl}‖^q < ∞`. -/
@[expose] def MemLqDoubleSeq [Norm 𝕜] (q : ℝ) (x : ℕ → ℕ → 𝕜) : Prop :=
  Summable fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖ ^ q

theorem memLqDoubleSeq_def [Norm 𝕜] (q : ℝ) (x : ℕ → ℕ → 𝕜) :
    MemLqDoubleSeq q x ↔ Summable fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖ ^ q := Iff.rfl

/-- Membership in `L_u = L_1`: absolutely summable double sequences. -/
@[expose] def MemL1DoubleSeq [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  Summable fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖

theorem memL1DoubleSeq_def [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemL1DoubleSeq x ↔ Summable fun p : ℕ × ℕ ↦ ‖x p.1 p.2‖ := Iff.rfl

theorem memLqDoubleSeq_one_iff [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemLqDoubleSeq 1 x ↔ MemL1DoubleSeq x := by
  simp [MemLqDoubleSeq, MemL1DoubleSeq]

/-- Membership in `BS`: double series whose rectangular partial sums are bounded. -/
@[expose] def MemBSDoubleSeq [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemBoundedDoubleSeq (partialSum2D x)

theorem memBSDoubleSeq_def [AddCommMonoid 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemBSDoubleSeq x ↔ MemBoundedDoubleSeq (partialSum2D x) := Iff.rfl

/-- Membership in `CS_ϑ`: double series whose rectangular partial sums belong to `C_ϑ`. -/
@[expose] def MemCSDoubleSeq [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [Norm 𝕜]
    (ϑ : ConvMode) (x : ℕ → ℕ → 𝕜) : Prop :=
  MemDoubleConv ϑ (partialSum2D x)

theorem memCSDoubleSeq_def [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [Norm 𝕜]
    (ϑ : ConvMode) (x : ℕ → ℕ → 𝕜) :
    MemCSDoubleSeq ϑ x ↔ MemDoubleConv ϑ (partialSum2D x) := Iff.rfl

/-- The `p`-limit of the rectangular partial sums of a double series `x`. -/
@[expose]
noncomputable def series2DLim [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) : 𝕜 :=
  pringsheimLim (partialSum2D x)

theorem series2DLim_def [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → ℕ → 𝕜) :
    series2DLim x = pringsheimLim (partialSum2D x) := (rfl)

/-- Membership in `BV`: double sequences of bounded variation, defined by `∇ x ∈ L_u`. -/
@[expose] def MemBVDoubleSeq [AddCommGroup 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) : Prop :=
  MemL1DoubleSeq (backwardDiff2D x)

theorem memBVDoubleSeq_def [AddCommGroup 𝕜] [Norm 𝕜] (x : ℕ → ℕ → 𝕜) :
    MemBVDoubleSeq x ↔ MemL1DoubleSeq (backwardDiff2D x) := Iff.rfl

end Predicates

section LinearityAndLimits

variable [SeminormedAddCommGroup 𝕜]

theorem MemPringsheimConv.add {x y : ℕ → ℕ → 𝕜}
    (hx : MemPringsheimConv x) (hy : MemPringsheimConv y) :
    MemPringsheimConv (x + y) := by
  obtain ⟨Lx, hLx⟩ := hx
  obtain ⟨Ly, hLy⟩ := hy
  exact ⟨Lx + Ly, hLx.add hLy⟩

theorem MemPringsheimConv.smul {R : Type*} [SMul R 𝕜] [ContinuousConstSMul R 𝕜]
    (c : R) {x : ℕ → ℕ → 𝕜} (hx : MemPringsheimConv x) :
    MemPringsheimConv (c • x) := by
  obtain ⟨L, hL⟩ := hx
  exact ⟨c • L, hL.const_smul c⟩

theorem pringsheimLim_add [T2Space 𝕜] {x y : ℕ → ℕ → 𝕜}
    (hx : MemPringsheimConv x) (hy : MemPringsheimConv y) :
    pringsheimLim (x + y) = pringsheimLim x + pringsheimLim y :=
  pringsheimLim_eq_of_tendsto <| by
    have hfn : Function.uncurry (x + y) =
        fun p ↦ Function.uncurry x p + Function.uncurry y p := rfl
    rw [hfn]
    exact (tendsto_pringsheimLim hx).add (tendsto_pringsheimLim hy)

theorem pringsheimLim_neg [T2Space 𝕜] {x : ℕ → ℕ → 𝕜} (hx : MemPringsheimConv x) :
    pringsheimLim (-x) = -pringsheimLim x :=
  pringsheimLim_eq_of_tendsto <| by
    have hfn : Function.uncurry (-x) = fun p ↦ -Function.uncurry x p := rfl
    rw [hfn]
    exact (tendsto_pringsheimLim hx).neg

theorem pringsheimLim_smul {R : Type*} [T2Space 𝕜] [SMul R 𝕜] [ContinuousConstSMul R 𝕜]
    (c : R) {x : ℕ → ℕ → 𝕜} (hx : MemPringsheimConv x) :
    pringsheimLim (c • x) = c • pringsheimLim x :=
  pringsheimLim_eq_of_tendsto <| by
    have hfn : Function.uncurry (c • x) = fun p ↦ c • Function.uncurry x p := rfl
    rw [hfn]
    exact (tendsto_pringsheimLim hx).const_smul c

theorem MemBoundedDoubleSeq.add {x y : ℕ → ℕ → 𝕜}
    (hx : MemBoundedDoubleSeq x) (hy : MemBoundedDoubleSeq y) :
    MemBoundedDoubleSeq (x + y) := by
  obtain ⟨Mx, hMx⟩ := hx
  obtain ⟨My, hMy⟩ := hy
  refine ⟨Mx + My, Set.forall_mem_range.2 fun p ↦ ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hMx ⟨p, rfl⟩) (hMy ⟨p, rfl⟩))

theorem MemBoundedDoubleSeq.smul {R : Type*} [SeminormedRing R] [Module R 𝕜] [IsBoundedSMul R 𝕜]
    (c : R) {x : ℕ → ℕ → 𝕜} (hx : MemBoundedDoubleSeq x) :
    MemBoundedDoubleSeq (c • x) := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨‖c‖ * M, Set.forall_mem_range.2 fun p ↦ ?_⟩
  exact (norm_smul_le c (x p.1 p.2)).trans
    (mul_le_mul_of_nonneg_left (hM ⟨p, rfl⟩) (norm_nonneg c))

theorem MemBoundedDoubleSeq.neg {x : ℕ → ℕ → 𝕜} (hx : MemBoundedDoubleSeq x) :
    MemBoundedDoubleSeq (-x) := by
  simpa only [MemBoundedDoubleSeq, Pi.neg_apply, norm_neg] using hx

theorem MemBoundedDoubleSeq.sub {x y : ℕ → ℕ → 𝕜}
    (hx : MemBoundedDoubleSeq x) (hy : MemBoundedDoubleSeq y) :
    MemBoundedDoubleSeq (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem MemRegularConv.add {x y : ℕ → ℕ → 𝕜}
    (hx : MemRegularConv x) (hy : MemRegularConv y) :
    MemRegularConv (x + y) :=
  ⟨hx.1.add hy.1,
    fun m ↦ let ⟨rx, hrx⟩ := hx.2.1 m; let ⟨ry, hry⟩ := hy.2.1 m; ⟨rx + ry, hrx.add hry⟩,
    fun n ↦ let ⟨cx, hcx⟩ := hx.2.2 n; let ⟨cy, hcy⟩ := hy.2.2 n; ⟨cx + cy, hcx.add hcy⟩⟩

theorem MemRegularConv.smul {R : Type*} [SMul R 𝕜] [ContinuousConstSMul R 𝕜]
    (c : R) {x : ℕ → ℕ → 𝕜} (hx : MemRegularConv x) :
    MemRegularConv (c • x) :=
  ⟨hx.1.smul c,
    fun m ↦ let ⟨rx, hrx⟩ := hx.2.1 m; ⟨c • rx, hrx.const_smul c⟩,
    fun n ↦ let ⟨cx, hcx⟩ := hx.2.2 n; ⟨c • cx, hcx.const_smul c⟩⟩

/-- Every sequence in `C_bp` satisfies `MemBoundedPringsheimNull (x - const L)`. -/
theorem MemBoundedPringsheimConv.sub_const_pringsheimLim {x : ℕ → ℕ → 𝕜}
    (hx : MemBoundedPringsheimConv x) :
    MemBoundedPringsheimNull (fun m n ↦ x m n - pringsheimLim x) := by
  have hL : Tendsto (Function.uncurry x) (atTop ×ˢ atTop) (𝓝 (pringsheimLim x)) :=
    tendsto_pringsheimLim hx.1
  refine ⟨?_, ?_⟩
  · have hfn : (Function.uncurry fun m n ↦ x m n - pringsheimLim x) =
        fun p ↦ Function.uncurry x p - pringsheimLim x := rfl
    rw [MemPringsheimNull, pringsheimTendsto_iff, hfn]
    simpa only [sub_self] using hL.sub (tendsto_const_nhds (x := pringsheimLim x))
  · obtain ⟨M, hM⟩ := hx.2
    refine ⟨M + ‖pringsheimLim x‖, Set.forall_mem_range.2 fun p ↦ ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM ⟨p, rfl⟩) le_rfl)

end LinearityAndLimits

section HardyAndCofinite

variable [NormedAddCommGroup 𝕜]

/-- **Hardy's boundedness theorem (`C_r ⊆ M_u`)**: every regularly convergent double sequence is
uniformly bounded. -/
theorem MemRegularConv.memBoundedDoubleSeq {x : ℕ → ℕ → 𝕜} (hx : MemRegularConv x) :
    MemBoundedDoubleSeq x := by
  obtain ⟨⟨L, hL⟩, hrow, hcol⟩ := hx
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    Filter.eventually_prod_iff.1 (Metric.tendsto_nhds.1 hL 1 zero_lt_one)
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hp
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 hq
  let N₀ := max N₁ N₂
  have htail : ∀ m ≥ N₀, ∀ n ≥ N₀, ‖x m n‖ ≤ ‖L‖ + 1 := fun m hm n hn ↦ by
    have hd : dist (x m n) L < 1 :=
      hpq (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ n ((le_max_right _ _).trans hn))
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (x m n) L]
  have hrow_bdd (m : ℕ) : ∃ B : ℝ, ∀ n, ‖x m n‖ ≤ B := by
    obtain ⟨r, hr⟩ := hrow m
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto (x m) hr)
    exact ⟨B, fun n ↦ hB (x m n) ⟨n, rfl⟩⟩
  have hcol_bdd (n : ℕ) : ∃ B : ℝ, ∀ m, ‖x m n‖ ≤ B := by
    obtain ⟨c, hc⟩ := hcol n
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto (fun m ↦ x m n) hc)
    exact ⟨B, fun m ↦ hB (x m n) ⟨m, rfl⟩⟩
  choose Br hBr using hrow_bdd
  choose Bc hBc using hcol_bdd
  let M_r : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N₀)⟩ Br
  let M_c : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N₀)⟩ Bc
  refine ⟨max (‖L‖ + 1) (max M_r M_c), Set.forall_mem_range.2 fun p ↦ ?_⟩
  rcases p with ⟨m, n⟩
  by_cases hm : m < N₀
  · have hle : Br m ≤ M_r := Finset.le_sup' Br (Finset.mem_range.2 (Nat.lt_succ_of_lt hm))
    exact (hBr m n).trans (hle.trans ((le_max_left M_r M_c).trans (le_max_right _ _)))
  · by_cases hn : n < N₀
    · have hle : Bc n ≤ M_c := Finset.le_sup' Bc (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))
      exact (hBc n m).trans (hle.trans ((le_max_right M_r M_c).trans (le_max_right _ _)))
    · exact (htail m (not_lt.1 hm) n (not_lt.1 hn)).trans (le_max_left _ _)

/-- Every regularly convergent double sequence belongs to `C_{bp}` (`C_r ⊆ C_{bp}`). -/
theorem MemRegularConv.memBoundedPringsheimConv {x : ℕ → ℕ → 𝕜} (hx : MemRegularConv x) :
    MemBoundedPringsheimConv x :=
  ⟨hx.1, hx.memBoundedDoubleSeq⟩

/-- In `C_r`, the row limits converge to the Pringsheim limit:
`lim_{m → ∞} (lim_{n → ∞} x_{mn}) = p-lim x`. -/
theorem MemRegularConv.tendsto_rowLim {x : ℕ → ℕ → 𝕜} (hx : MemRegularConv x) :
    Tendsto (fun m ↦ atTop.limUnder fun n ↦ x m n) atTop (𝓝 (pringsheimLim x)) :=
  Filter.tendsto_limUnder_of_tendsto_prod_left (tendsto_pringsheimLim hx.1)
    (Eventually.of_forall hx.2.1)

/-- In `C_r`, the column limits converge to the Pringsheim limit:
`lim_{n → ∞} (lim_{m → ∞} x_{mn}) = p-lim x`. -/
theorem MemRegularConv.tendsto_colLim {x : ℕ → ℕ → 𝕜} (hx : MemRegularConv x) :
    Tendsto (fun n ↦ atTop.limUnder fun m ↦ x m n) atTop (𝓝 (pringsheimLim x)) :=
  Filter.tendsto_limUnder_of_tendsto_prod (tendsto_pringsheimLim hx.1)
    (Eventually.of_forall hx.2.2)

/-- Characterization of Móricz's cofinite null space `c_{r0} = C_0(ℕ × ℕ, 𝕜)`: a double sequence
vanishes along the cofinite filter iff it is Pringsheim null and every row and column converges
to `0`. -/
theorem memCofiniteNull_iff {x : ℕ → ℕ → 𝕜} :
    MemCofiniteNull x ↔
      MemPringsheimNull x ∧ (∀ m, Tendsto (x m) atTop (𝓝 0)) ∧
        (∀ n, Tendsto (fun m ↦ x m n) atTop (𝓝 0)) := by
  constructor
  · intro hx
    have hprod : MemPringsheimNull x := by
      rw [MemCofiniteNull, Metric.tendsto_nhds] at hx
      rw [MemPringsheimNull, pringsheimTendsto_iff, Metric.tendsto_nhds]
      intro ε hε
      have hfin : {p : ℕ × ℕ | ¬ dist (Function.uncurry x p) 0 < ε}.Finite := by
        simpa [Filter.mem_cofinite] using hx ε hε
      let M₁ := hfin.toFinset.sup Prod.fst + 1
      let M₂ := hfin.toFinset.sup Prod.snd + 1
      rw [Filter.eventually_prod_iff]
      refine ⟨fun m ↦ M₁ ≤ m, eventually_ge_atTop M₁, fun n ↦ M₂ ≤ n, eventually_ge_atTop M₂,
        fun {m} hm {n} _ ↦ ?_⟩
      by_contra hbad
      have hmem : (m, n) ∈ hfin.toFinset := hfin.mem_toFinset.2 hbad
      have hle := Finset.le_sup (f := Prod.fst) hmem
      change m ≤ hfin.toFinset.sup Prod.fst at hle
      omega
    have hrow (m : ℕ) : Tendsto (x m) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hx.comp (Function.Injective.tendsto_cofinite (f := fun n ↦ (m, n))
        fun a b h ↦ (Prod.ext_iff.1 h).2)
    have hcol (n : ℕ) : Tendsto (fun m ↦ x m n) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hx.comp (Function.Injective.tendsto_cofinite (f := fun m ↦ (m, n))
        fun a b h ↦ (Prod.ext_iff.1 h).1)
    exact ⟨hprod, hrow, hcol⟩
  · rintro ⟨hp, hrow, hcol⟩
    rw [MemCofiniteNull, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.1 (Metric.tendsto_nhds.1 hp ε hε)
    obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.1 hs
    obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.1 ht
    have hrc : ∀ m < N₁, ∃ K : ℕ, ∀ n ≥ K, dist (x m n) 0 < ε := fun m _ ↦
      Filter.mem_atTop_sets.1 (Metric.tendsto_nhds.1 (hrow m) ε hε)
    have hcc : ∀ n < N₂, ∃ L : ℕ, ∀ m ≥ L, dist (x m n) 0 < ε := fun n _ ↦
      Filter.mem_atTop_sets.1 (Metric.tendsto_nhds.1 (hcol n) ε hε)
    choose K hK using hrc
    choose L hL using hcc
    let Kmax := N₂ + (Finset.range N₁).sup (fun m ↦ if h : m < N₁ then K m h else 0)
    let Lmax := N₁ + (Finset.range N₂).sup (fun n ↦ if h : n < N₂ then L n h else 0)
    rw [Filter.Eventually, Filter.mem_cofinite]
    refine ((Finset.range Lmax) ×ˢ (Finset.range Kmax)).finite_toSet.subset ?_
    rintro ⟨m, n⟩ hbad
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_coe,
      Finset.mem_range]
    by_contra hnot
    apply hbad
    change dist (x m n) 0 < ε
    by_cases hm : m < N₁
    · by_cases hn : n < Kmax
      · exfalso; apply hnot; exact ⟨lt_of_lt_of_le hm (Nat.le_add_right _ _), hn⟩
      · have hKge : K m hm ≤ n := by
          have := Finset.le_sup (f := fun i ↦ if h : i < N₁ then K i h else 0)
            (Finset.mem_range.2 hm)
          split_ifs at this
          omega
        exact hK m hm n hKge
    · by_cases hn : n < N₂
      · by_cases hm2 : m < Lmax
        · exfalso; apply hnot; exact ⟨hm2, lt_of_lt_of_le hn (Nat.le_add_right _ _)⟩
        · have hLge : L n hn ≤ m := by
            have := Finset.le_sup (f := fun j ↦ if h : j < N₂ then L j h else 0)
              (Finset.mem_range.2 hn)
            split_ifs at this
            omega
          exact hL n hn m hLge
      · exact hst (Set.mk_mem_prod (hN₁ m (not_lt.1 hm)) (hN₂ n (not_lt.1 hn)))

/-- Every cofinite-null sequence belongs to `C_r ∩ C_{p0}` (`c_{r0} ⊆ C_r ∩ C_{p0}`). -/
theorem MemCofiniteNull.memRegularNull {x : ℕ → ℕ → 𝕜} (hx : MemCofiniteNull x) :
    MemRegularNull x := by
  obtain ⟨hp, hrow, hcol⟩ := memCofiniteNull_iff.1 hx
  exact ⟨⟨⟨0, hp⟩, fun m ↦ ⟨0, hrow m⟩, fun n ↦ ⟨0, hcol n⟩⟩, hp⟩

/-- Every cofinite-null sequence is bounded (`c_{r0} ⊆ M_u`). -/
theorem MemCofiniteNull.memBoundedDoubleSeq {x : ℕ → ℕ → 𝕜} (hx : MemCofiniteNull x) :
    MemBoundedDoubleSeq x :=
  hx.memRegularNull.1.memBoundedDoubleSeq

end HardyAndCofinite

section SeriesAndVariationInclusions

variable [NormedAddCommGroup 𝕜]

private theorem tendsto_partialSum2D_of_summable {x : ℕ → ℕ → 𝕜}
    (hx : Summable (Function.uncurry x)) :
    Tendsto (Function.uncurry (partialSum2D x)) (atTop ×ˢ atTop)
      (𝓝 (∑' p : ℕ × ℕ, x p.1 p.2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.mem_atTop_sets.1 (Metric.tendsto_nhds.1 hx.hasSum ε hε)
  let M₁ := F.sup Prod.fst + 1
  let M₂ := F.sup Prod.snd + 1
  rw [Filter.eventually_prod_iff]
  refine ⟨fun m ↦ M₁ ≤ m, eventually_ge_atTop M₁, fun n ↦ M₂ ≤ n, eventually_ge_atTop M₂,
    fun {m} hm {n} hn ↦ ?_⟩
  have hsub : F ⊆ (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1)) := fun ⟨i, j⟩ hij ↦ by
    have hi := Finset.le_sup (f := Prod.fst) hij
    have hj := Finset.le_sup (f := Prod.snd) hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hsum_eq : partialSum2D x m n =
      ∑ p ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1)), Function.uncurry x p := by
    rw [partialSum2D, Finset.sum_product]
    rfl
  rw [Function.uncurry, hsum_eq]
  exact hF _ hsub

/-- Every absolutely summable double sequence yields a regularly convergent double series
(`L_u ⊆ CS_r`). -/
theorem MemL1DoubleSeq.memCSDoubleSeq_regular [CompleteSpace 𝕜] {x : ℕ → ℕ → 𝕜}
    (hx : MemL1DoubleSeq x) : MemCSDoubleSeq .regular x := by
  have hsum : Summable (Function.uncurry x) :=
    (hx : Summable fun p ↦ ‖Function.uncurry x p‖).of_norm
  refine ⟨⟨_, tendsto_partialSum2D_of_summable hsum⟩, fun m ↦ ?_, fun n ↦ ?_⟩
  · have hrow : Summable (fun j ↦ ∑ i ∈ Finset.range (m + 1), x i j) := by
      refine summable_sum fun i _ ↦ ?_
      have hinj : Function.Injective (fun j : ℕ ↦ (i, j)) := fun _ _ h ↦ (Prod.ext_iff.1 h).2
      exact hsum.comp_injective hinj
    refine ⟨∑' j, ∑ i ∈ Finset.range (m + 1), x i j, ?_⟩
    have hfun : (partialSum2D x m) = fun n ↦ ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (m + 1), x i j := by
      ext n; rw [partialSum2D, Finset.sum_comm]
    rw [hfun]
    exact hrow.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  · have hcol : Summable (fun i ↦ ∑ j ∈ Finset.range (n + 1), x i j) := by
      refine summable_sum fun j _ ↦ ?_
      have hinj : Function.Injective (fun i : ℕ ↦ (i, j)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
      exact hsum.comp_injective hinj
    refine ⟨∑' i, ∑ j ∈ Finset.range (n + 1), x i j, ?_⟩
    exact hcol.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem MemCSDoubleSeq.memCSDoubleSeq_bp {x : ℕ → ℕ → 𝕜} (hx : MemCSDoubleSeq .regular x) :
    MemCSDoubleSeq .boundedPringsheim x :=
  MemRegularConv.memBoundedPringsheimConv hx

theorem MemCSDoubleSeq.memCSDoubleSeq_pringsheim {x : ℕ → ℕ → 𝕜}
    (hx : MemCSDoubleSeq .boundedPringsheim x) : MemCSDoubleSeq .pringsheim x :=
  hx.1

theorem MemCSDoubleSeq.memBSDoubleSeq {x : ℕ → ℕ → 𝕜}
    (hx : MemCSDoubleSeq .boundedPringsheim x) : MemBSDoubleSeq x :=
  hx.2

/-- Every double sequence of bounded variation is regularly convergent (`BV ⊆ C_r`). -/
theorem MemBVDoubleSeq.memRegularConv [CompleteSpace 𝕜] {x : ℕ → ℕ → 𝕜} (hx : MemBVDoubleSeq x) :
    MemRegularConv x := by
  have hcs : MemCSDoubleSeq .regular (backwardDiff2D x) :=
    MemL1DoubleSeq.memCSDoubleSeq_regular hx
  simpa only [MemCSDoubleSeq, memDoubleConv_regular, show partialSum2D (backwardDiff2D x) = x from
    funext₂ (sum_backwardDiff2D_eq x)] using hcs

end SeriesAndVariationInclusions

section SeparationWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Boos's sequence `x_{0,n} = n`, `x_{mn} = 0` (`m ≥ 1`), separating `C_{p0}` from `M_u`. -/
@[expose] def boosDoubleSeq (m n : ℕ) : 𝕜 := if m = 0 then (n : 𝕜) else 0

@[simp]
theorem boosDoubleSeq_zero (n : ℕ) : boosDoubleSeq 𝕜 0 n = (n : 𝕜) := by
  simp [boosDoubleSeq]

@[simp]
theorem boosDoubleSeq_succ (m n : ℕ) : boosDoubleSeq 𝕜 (m + 1) n = 0 := by
  simp [boosDoubleSeq]

/-- Boos's sequence lies in `C_{p0}` (`p-lim = 0`). -/
theorem memPringsheimNull_boosDoubleSeq : MemPringsheimNull (boosDoubleSeq 𝕜) := by
  rw [MemPringsheimNull, pringsheimTendsto_iff, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_prod_iff]
  refine ⟨fun m ↦ 1 ≤ m, eventually_ge_atTop 1, fun _ ↦ True, Eventually.of_forall fun _ ↦ trivial,
    fun {m} hm {n} _ ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  simp [boosDoubleSeq, hm0, hε]

/-- Boos's sequence is unbounded (`∉ M_u`), proving `C_p ⊈ M_u` and `C_{p0} ⊈ M_u`. -/
theorem not_memBoundedDoubleSeq_boosDoubleSeq : ¬ MemBoundedDoubleSeq (boosDoubleSeq 𝕜) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : ‖boosDoubleSeq 𝕜 0 n‖ ≤ M := hM ⟨(0, n), rfl⟩
  rw [boosDoubleSeq_zero, RCLike.norm_natCast] at hle
  linarith

/-- Separation witness between `C_r ∩ C_{p0}` and Móricz's `c_{r0} = C_0(ℕ × ℕ, 𝕜)`: the first
row-unit sequence `e_0` lies in `C_r ∩ C_{p0}` yet fails `MemCofiniteNull`. -/
theorem memRegularNull_unitRowDoubleSeq_zero :
    MemRegularNull (unitRowDoubleSeq 0 : ℕ → ℕ → 𝕜) := by
  refine ⟨⟨⟨0, ?_⟩, fun m ↦ ?_, fun n ↦ ⟨0, ?_⟩⟩, ?_⟩
  · rw [pringsheimTendsto_iff, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_prod_iff]
    exact ⟨fun m ↦ 1 ≤ m, eventually_ge_atTop 1, fun _ ↦ True, Eventually.of_forall fun _ ↦ trivial,
      fun {m} hm {n} _ ↦ by simp [unitRowDoubleSeq, show m ≠ 0 by omega, hε]⟩
  · by_cases hm : m = 0
    · refine ⟨1, tendsto_const_nhds.congr fun _ ↦ by simp [unitRowDoubleSeq, hm]⟩
    · refine ⟨0, tendsto_const_nhds.congr fun _ ↦ by simp [unitRowDoubleSeq, hm]⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩
    simp [unitRowDoubleSeq, show m ≠ 0 by omega, hε]
  · rw [MemPringsheimNull, pringsheimTendsto_iff, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_prod_iff]
    exact ⟨fun m ↦ 1 ≤ m, eventually_ge_atTop 1, fun _ ↦ True, Eventually.of_forall fun _ ↦ trivial,
      fun {m} hm {n} _ ↦ by simp [unitRowDoubleSeq, show m ≠ 0 by omega, hε]⟩

theorem not_memCofiniteNull_unitRowDoubleSeq_zero :
    ¬ MemCofiniteNull (unitRowDoubleSeq 0 : ℕ → ℕ → 𝕜) := by
  intro h
  have hrow := (memCofiniteNull_iff.1 h).2.1 0
  have h1 : (1 : 𝕜) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun _ ↦ by simp [unitRowDoubleSeq]) hrow
  exact one_ne_zero h1

/-- Alternating double sequence `(-1)^{m+n}` separating `M_u` from `C_p`. -/
theorem memBoundedDoubleSeq_negOnePow :
    MemBoundedDoubleSeq (fun m n : ℕ ↦ ((-1 : 𝕜) ^ (m + n))) := by
  refine ⟨1, Set.forall_mem_range.2 fun p ↦ ?_⟩
  simp

theorem not_memPringsheimConv_negOnePow :
    ¬ MemPringsheimConv (fun m n : ℕ ↦ ((-1 : 𝕜) ^ (m + n))) := by
  rintro ⟨L, hL⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1
    (Metric.tendsto_nhds.1 hL (1 / 2) (by norm_num))
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.1 hp
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hq
  let k := 2 * (max M N + 1)
  have hk1 := hpq (hM k (by omega)) (hN k (by omega))
  have hk2 := hpq (hM (k + 1) (by omega)) (hN k (by omega))
  dsimp only [Function.uncurry] at hk1 hk2
  have he1 : ((-1 : 𝕜) ^ (k + k)) = 1 := by
    rw [show k + k = 2 * (2 * (max M N + 1)) by ring, pow_mul]
    norm_num
  have he2 : ((-1 : 𝕜) ^ (k + 1 + k)) = -1 := by
    rw [show k + 1 + k = 2 * (2 * (max M N + 1)) + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [he1] at hk1
  rw [he2] at hk2
  have h2 : ‖(1 : 𝕜) - (-1 : 𝕜)‖ < 1 := by
    calc ‖(1 : 𝕜) - (-1 : 𝕜)‖ = dist (1 : 𝕜) (-1 : 𝕜) := (dist_eq_norm _ _).symm
      _ ≤ dist (1 : 𝕜) L + dist L (-1 : 𝕜) := dist_triangle _ _ _
      _ = dist (1 : 𝕜) L + dist (-1 : 𝕜) L := by rw [dist_comm L _]
      _ < 1 / 2 + 1 / 2 := add_lt_add hk1 hk2
      _ = 1 := by norm_num
  rw [show (1 : 𝕜) - (-1 : 𝕜) = (2 : 𝕜) by norm_num, RCLike.norm_ofNat] at h2
  norm_num at h2

end SeparationWitnesses

end ClassicalSpaces

end PaperLib.DoubleSequence
