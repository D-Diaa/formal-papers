module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prony Annihilating Polynomials, Uniqueness, and Constructive Exponential-Sum Recovery

This module develops the annihilating-polynomial theory, uniqueness of discrete exponential
measures from `2R` consecutive moments, constructive Prony recovery over algebraically closed
fields, and DC-offset eigenvalue recovery:

- **Annihilating polynomial and 1D Toeplitz kernel**: `PaperLib.Matrix.pronyAnnihilatingPoly`,
  `PaperLib.Matrix.pronyAnnihilatingVec`, and `PaperLib.Matrix.kerKernelPoly`. Over any commutative
  ring `K`, `pronyAnnihilatingVec z` lies in the right kernel of
  `pronyToeplitz r (M + 1) (expSumSeq α z)`. Over any field `K`, when `z : Fin M → K` is injective
  and `∀ m, α m ≠ 0`, `LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin` is
  spanned by `pronyAnnihilatingVec z` (`PaperLib.Matrix.mem_ker_pronyToeplitz_iff`), and every
  nonzero kernel vector `h` satisfies `h 0 ≠ 0` and
  `(kerKernelPoly h).roots = Finset.univ.val.map z`
  (`PaperLib.Matrix.roots_kerKernelPoly_of_mem_ker`).
- **Discrete exponential measure and uniqueness**: `PaperLib.Matrix.expSumMeasure`, its support and
  moment-sum representations, `PaperLib.Matrix.vandermondeTransposeLinearEquiv`, and the `2R`-sample
  uniqueness theorem `PaperLib.Matrix.expSumMeasure_eq_of_eqOn_range`.
- **Constructive Prony recovery**: over `[Field K] [IsAlgClosed K]`, `PaperLib.Matrix.pronyRecover`
  recovers `expSumMeasure α z` from any `2R` consecutive samples with `M ≤ R`
  (`PaperLib.Matrix.pronyRecover_eq_expSumMeasure`), and `PaperLib.Matrix.pronyRecoverShifted`
  recovers `expSumMeasure α z` from any `p₀`-shifted window of `2R` consecutive samples when all
  nodes are nonzero (`PaperLib.Matrix.pronyRecoverShifted_eq_expSumMeasure`).
- **DC-offset eigenvalue recovery**: `PaperLib.Matrix.dcToeplitz` and
  `PaperLib.Matrix.dcToeplitz_mulVec_eq_smul` show that any nonzero vector `h` in the shifted Prony
  Toeplitz kernel is an eigenvector of `dcToeplitz M sTilde` with eigenvalue `cDC` and `h 0 ≠ 0`,
  yielding `cDC = (dcToeplitz M sTilde *ᵥ h) 0 / h 0`, under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.pronyAnnihilatingPoly`: the monic annihilating polynomial `∏ m, (X - C (z m))`.
- `PaperLib.Matrix.pronyAnnihilatingVec`: the reversed coefficient vector of
  `pronyAnnihilatingPoly z`.
- `PaperLib.Matrix.kerKernelPoly`: the polynomial `∑ j, C (h j) * X ^ (M - j)` associated with a
  vector `h`.
- `PaperLib.Matrix.expSumMeasure`: the finitely supported discrete exponential measure
  `∑ m, Finsupp.single (z m) (α m)`.
- `PaperLib.Matrix.vandermondeTransposeLinearEquiv`: the transposed Vandermonde `K`-linear
  equivalence for injective nodes.
- `PaperLib.Matrix.pronyRecoverCore`, `PaperLib.Matrix.pronyRecover`,
  `PaperLib.Matrix.pronyRecoverShifted`: constructive algebraic Prony recovery operators.
- `PaperLib.Matrix.dcToeplitz`: the `(M + 1) × (M + 1)` bilateral Toeplitz matrix for DC-offset
  recovery.

## Main results

- `PaperLib.Matrix.eval_pronyAnnihilatingPoly`, `PaperLib.Matrix.eval_pronyAnnihilatingPoly_self`,
  `PaperLib.Matrix.monic_pronyAnnihilatingPoly`, `PaperLib.Matrix.natDegree_pronyAnnihilatingPoly`,
  `PaperLib.Matrix.roots_pronyAnnihilatingPoly`.
- `PaperLib.Matrix.pronyToeplitz_mulVec_pronyAnnihilatingVec`,
  `PaperLib.Matrix.pronyAnnihilatingVec_mem_ker`, `PaperLib.Matrix.mem_ker_pronyToeplitz_iff`,
  `PaperLib.Matrix.kerKernelPoly_smul`, `PaperLib.Matrix.kerKernelPoly_pronyAnnihilatingVec`,
  `PaperLib.Matrix.card_roots_kerKernelPoly_of_ne_zero`,
  `PaperLib.Matrix.roots_kerKernelPoly_of_mem_ker`.
- `PaperLib.Matrix.expSumMeasure_support`, `PaperLib.Matrix.expSumSeq_eq_sum_support`,
  `PaperLib.Matrix.expSumMeasure_eq_of_eqOn_range`.
- `PaperLib.Matrix.exists_ne_zero_mem_ker_matrix`, `PaperLib.Matrix.pronyRecover_eq_of_eqOn`,
  `PaperLib.Matrix.pronyRecover_eq_expSumMeasure`,
  `PaperLib.Matrix.pronyRecoverShifted_eq_expSumMeasure`.
- `PaperLib.Matrix.dcToeplitz_mulVec_eq_smul`.

## References

- D. Bini and V. Y. Pan, *Polynomial and Matrix Computations: Fundamental Algorithms*,
  Birkhäuser, 1994, `doi:10.1007/978-1-4612-0265-3`.
- D. S. Watkins, *Fundamentals of Matrix Computations*, Wiley, 2002,
  `doi:10.1002/0471249718`.
- D. Potts and M. Tasche, *Parameter estimation for exponential sums by approximate Prony method*,
  Signal Processing (2009), `doi:10.1016/j.sigpro.2009.11.012`.
- D. Potts and M. Tasche, *Parameter estimation for nonincreasing exponential sums by Prony-like
  methods*, Linear Algebra and its Applications (2013), `doi:10.1016/j.laa.2012.10.036`.
- G. Beylkin and L. Monzón, *On approximation of functions by exponential sums*, Appl. Comput.
  Harmon. Anal. **19** (2005), no. 1, 17–48, `doi:10.1016/j.acha.2005.01.003`.
-/

public section

noncomputable section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Prony Annihilating Polynomial and 1D Toeplitz Kernel -/

section AnnihilatingPolynomial

/-- The monic Prony annihilating polynomial `∏ m : Fin M, (X - C (z m))` associated with nodes
`z : Fin M → K`. -/
@[expose]
def pronyAnnihilatingPoly {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) : Polynomial K :=
  ∏ m : Fin M, (Polynomial.X - Polynomial.C (z m))

/-- Definitional expansion of `PaperLib.Matrix.pronyAnnihilatingPoly`. -/
theorem pronyAnnihilatingPoly_def {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) :
    pronyAnnihilatingPoly z = ∏ m : Fin M, (Polynomial.X - Polynomial.C (z m)) :=
  rfl

/-- Evaluation of `PaperLib.Matrix.pronyAnnihilatingPoly` at `x : K`. -/
@[simp]
theorem eval_pronyAnnihilatingPoly {M : ℕ} {K : Type*} [CommRing K]
    (z : Fin M → K) (x : K) :
    (pronyAnnihilatingPoly z).eval x = ∏ m : Fin M, (x - z m) := by
  simp [pronyAnnihilatingPoly, Polynomial.eval_prod]

/-- Every node `z m` is a root of `PaperLib.Matrix.pronyAnnihilatingPoly z`. -/
theorem eval_pronyAnnihilatingPoly_self {M : ℕ} {K : Type*} [CommRing K]
    (z : Fin M → K) (m : Fin M) :
    (pronyAnnihilatingPoly z).eval (z m) = 0 := by
  rw [eval_pronyAnnihilatingPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (sub_self (z m))

/-- `PaperLib.Matrix.pronyAnnihilatingPoly z` is monic over any commutative ring. -/
theorem monic_pronyAnnihilatingPoly {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) :
    (pronyAnnihilatingPoly z).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (z m)

/-- Over any nontrivial commutative ring, `PaperLib.Matrix.pronyAnnihilatingPoly z` has
degree `M`. -/
@[simp]
theorem natDegree_pronyAnnihilatingPoly {M : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (z : Fin M → K) :
    (pronyAnnihilatingPoly z).natDegree = M := by
  rw [pronyAnnihilatingPoly, Polynomial.natDegree_prod_of_monic _ _
    fun m _ ↦ Polynomial.monic_X_sub_C (z m)]
  simp

/-- Over any commutative domain, the root multiset of `PaperLib.Matrix.pronyAnnihilatingPoly z` is
`Finset.univ.val.map z`. -/
@[simp]
theorem roots_pronyAnnihilatingPoly {M : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (z : Fin M → K) :
    (pronyAnnihilatingPoly z).roots = Finset.univ.val.map z := by
  rw [pronyAnnihilatingPoly, Polynomial.roots_prod _ _ (monic_pronyAnnihilatingPoly z).ne_zero]
  simp

/-- The reversed coefficient vector `j ↦ (pronyAnnihilatingPoly z).coeff (M - j.1)` in
`Fin (M + 1) → K`. -/
@[expose]
def pronyAnnihilatingVec {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) :
    Fin (M + 1) → K :=
  fun j ↦ (pronyAnnihilatingPoly z).coeff (M - j.1)

/-- Definitional expansion of `PaperLib.Matrix.pronyAnnihilatingVec`. -/
theorem pronyAnnihilatingVec_def {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) :
    pronyAnnihilatingVec z = fun j ↦ (pronyAnnihilatingPoly z).coeff (M - j.1) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.pronyAnnihilatingVec`. -/
@[simp, grind =]
theorem pronyAnnihilatingVec_apply {M : ℕ} {K : Type*} [CommRing K]
    (z : Fin M → K) (j : Fin (M + 1)) :
    pronyAnnihilatingVec z j = (pronyAnnihilatingPoly z).coeff (M - j.1) :=
  rfl

/-- The leading entry `pronyAnnihilatingVec z 0` equals `1`. -/
theorem pronyAnnihilatingVec_zero {M : ℕ} {K : Type*} [CommRing K] (z : Fin M → K) :
    pronyAnnihilatingVec z 0 = 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  · simp only [pronyAnnihilatingVec_apply, Fin.val_zero, Nat.sub_zero]
    have hlc := (monic_pronyAnnihilatingPoly z).coeff_natDegree
    rwa [natDegree_pronyAnnihilatingPoly z] at hlc

/-- Over any nontrivial commutative ring, `PaperLib.Matrix.pronyAnnihilatingVec z` is nonzero. -/
theorem pronyAnnihilatingVec_ne_zero {M : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (z : Fin M → K) :
    pronyAnnihilatingVec z ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  rw [pronyAnnihilatingVec_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

private theorem sum_pow_sub_mul_coeff_pronyAnnihilatingPoly {M : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (z : Fin M → K) (m : Fin M) :
    ∑ j : Fin (M + 1), z m ^ (M - j.1) * (pronyAnnihilatingPoly z).coeff (M - j.1) = 0 := by
  have hrev : (∑ j : Fin (M + 1),
      z m ^ (M - j.1) * (pronyAnnihilatingPoly z).coeff (M - j.1)) =
      ∑ k : Fin (M + 1), (pronyAnnihilatingPoly z).coeff k.1 * z m ^ k.1 := by
    refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun k ↦ ?_
    simp only [Fin.val_rev, mul_comm]
    congr 2 <;> omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun k ↦ (pronyAnnihilatingPoly z).coeff k * z m ^ k)]
  have heval : (∑ k ∈ Finset.range (M + 1), (pronyAnnihilatingPoly z).coeff k * z m ^ k) =
      (pronyAnnihilatingPoly z).eval (z m) := by
    rw [Polynomial.eval_eq_sum_range]; simp [natDegree_pronyAnnihilatingPoly]
  rw [heval, eval_pronyAnnihilatingPoly_self]

/-- Over any commutative ring, `pronyAnnihilatingVec z` is annihilated by
`pronyToeplitz r (M + 1) (expSumSeq α z)` for every row count `r`. -/
theorem pronyToeplitz_mulVec_pronyAnnihilatingVec {M r : ℕ} {K : Type*} [CommRing K]
    (α z : Fin M → K) :
    (pronyToeplitz r (M + 1) (expSumSeq α z)) *ᵥ pronyAnnihilatingVec z = 0 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  · ext i
    simp only [Matrix.mulVec, dotProduct, pronyToeplitz_apply, expSumSeq_apply,
      pronyAnnihilatingVec_apply, Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hterm : (∑ j : Fin (M + 1),
        α m * z m ^ (M + 1 - 1 + i.1 - j.1) * (pronyAnnihilatingPoly z).coeff (M - j.1)) =
        α m * z m ^ i.1 * ∑ j : Fin (M + 1),
          z m ^ (M - j.1) * (pronyAnnihilatingPoly z).coeff (M - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show M + 1 - 1 + i.1 - j.1 = i.1 + (M - j.1) by omega, pow_add]
      ring
    rw [hterm, sum_pow_sub_mul_coeff_pronyAnnihilatingPoly, mul_zero]

/-- `pronyAnnihilatingVec z` lies in the right kernel of
`pronyToeplitz r (M + 1) (expSumSeq α z)`. -/
theorem pronyAnnihilatingVec_mem_ker {M r : ℕ} {K : Type*} [CommRing K]
    (α z : Fin M → K) :
    pronyAnnihilatingVec z ∈
      LinearMap.ker (pronyToeplitz r (M + 1) (expSumSeq α z)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact pronyToeplitz_mulVec_pronyAnnihilatingVec α z

/-- Over any field, when `z : Fin M → K` is injective and `∀ m, α m ≠ 0`, the kernel of
`(pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin` consists precisely of scalar multiples of
`pronyAnnihilatingVec z`. -/
theorem mem_ker_pronyToeplitz_iff {M : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) (h : Fin (M + 1) → K) :
    h ∈ LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin ↔
      ∃ c : K, h = c • pronyAnnihilatingVec z := by
  constructor
  · intro hh
    set kerSub := LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin
    have hle : Submodule.span K {pronyAnnihilatingVec z} ≤ kerSub :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (pronyAnnihilatingVec_mem_ker α z))
    have hdim : Module.finrank K (Submodule.span K {pronyAnnihilatingVec z}) =
        Module.finrank K kerSub := by
      rw [finrank_span_singleton (pronyAnnihilatingVec_ne_zero z),
        finrank_ker_pronyToeplitz_expSumSeq hz hα]
    have heq : Submodule.span K {pronyAnnihilatingVec z} = kerSub :=
      Submodule.eq_of_le_of_finrank_eq hle hdim
    rw [← heq, Submodule.mem_span_singleton] at hh
    obtain ⟨c, rfl⟩ := hh
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (pronyAnnihilatingVec_mem_ker α z)

private theorem eq_zero_smul_pronyAnnihilatingVec_of_mem_ker {M : ℕ} {K : Type*} [Field K]
    {α z : Fin M → K} (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0)
    {h : Fin (M + 1) → K}
    (hh : h ∈ LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin) :
    h = h 0 • pronyAnnihilatingVec z := by
  obtain ⟨c, rfl⟩ := (mem_ker_pronyToeplitz_iff hz hα h).mp hh
  simp only [Pi.smul_apply, smul_eq_mul, pronyAnnihilatingVec_zero, mul_one]

/-- The polynomial `∑ j : Fin (M + 1), C (h j) * X ^ (M - j.1)` associated with a vector
`h : Fin (M + 1) → K`. -/
@[expose]
def kerKernelPoly {M : ℕ} {K : Type*} [Semiring K] (h : Fin (M + 1) → K) : Polynomial K :=
  ∑ j : Fin (M + 1), Polynomial.C (h j) * Polynomial.X ^ (M - j.1)

/-- Definitional expansion of `PaperLib.Matrix.kerKernelPoly`. -/
theorem kerKernelPoly_def {M : ℕ} {K : Type*} [Semiring K] (h : Fin (M + 1) → K) :
    kerKernelPoly h = ∑ j : Fin (M + 1), Polynomial.C (h j) * Polynomial.X ^ (M - j.1) :=
  rfl

/-- `PaperLib.Matrix.kerKernelPoly` scales `K`-linearly under scalar multiplication. -/
@[simp]
theorem kerKernelPoly_smul {M : ℕ} {K : Type*} [CommSemiring K]
    (c : K) (h : Fin (M + 1) → K) :
    kerKernelPoly (c • h) = Polynomial.C c * kerKernelPoly h := by
  simp only [kerKernelPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

/-- Applying `PaperLib.Matrix.kerKernelPoly` to `pronyAnnihilatingVec z` recovers
`pronyAnnihilatingPoly z`. -/
@[simp]
theorem kerKernelPoly_pronyAnnihilatingVec {M : ℕ} {K : Type*} [CommRing K]
    (z : Fin M → K) :
    kerKernelPoly (pronyAnnihilatingVec z) = pronyAnnihilatingPoly z := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  · rw [kerKernelPoly]
    have hrev : (∑ j : Fin (M + 1),
        Polynomial.C (pronyAnnihilatingVec z j) * Polynomial.X ^ (M - j.1)) =
        ∑ k : Fin (M + 1),
          Polynomial.C ((pronyAnnihilatingPoly z).coeff k.1) * Polynomial.X ^ k.1 := by
      refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun k ↦ ?_
      simp only [pronyAnnihilatingVec_apply, Fin.val_rev]
      rw [show M - k.1 = M + 1 - (k.1 + 1) by omega]
    rw [hrev, Fin.sum_univ_eq_sum_range
      (fun k ↦ Polynomial.C ((pronyAnnihilatingPoly z).coeff k) * Polynomial.X ^ k)]
    have has := (Polynomial.as_sum_range_C_mul_X_pow (pronyAnnihilatingPoly z)).symm
    rwa [natDegree_pronyAnnihilatingPoly z] at has

private theorem finset_sum_coeff_poly {ι K : Type*} [Semiring K]
    (s : Finset ι) (f : ι → Polynomial K) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_kerKernelPoly {M : ℕ} {K : Type*} [Semiring K]
    (h : Fin (M + 1) → K) (k : ℕ) :
    (kerKernelPoly h).coeff k = if hk : k ≤ M then h ⟨M - k, by omega⟩ else 0 := by
  rw [kerKernelPoly, finset_sum_coeff_poly]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem (⟨M - k, by omega⟩ : Fin (M + 1)) (Finset.mem_univ _)]
    · dsimp only; split_ifs <;> [rfl; omega]
    · intro j _ hj
      have hjle := Nat.lt_succ_iff.mp j.2
      exact ite_eq_right fun hsub ↦ hj (Fin.ext (by dsimp only; omega))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjle := Nat.lt_succ_iff.mp j.2
    exact ite_eq_right fun hsub ↦ by omega

/-- Over an algebraically closed field, if `h 0 ≠ 0`, then `(kerKernelPoly h).roots.card = M`. -/
theorem card_roots_kerKernelPoly_of_ne_zero {M : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {h : Fin (M + 1) → K} (h0 : h 0 ≠ 0) :
    (kerKernelPoly h).roots.card = M := by
  have hdeg : (kerKernelPoly h).natDegree = M := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_kerKernelPoly, dite_eq_right (fun hle ↦ by omega)]
    · rw [coeff_kerKernelPoly, dite_eq_left le_rfl]
      simpa using h0
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (kerKernelPoly h)), hdeg]

/-- Over any field, if `z : Fin M → K` is injective, `∀ m, α m ≠ 0`, and `h` is a nonzero
vector in `LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin`, then `h 0 ≠ 0`
and `(kerKernelPoly h).roots = Finset.univ.val.map z`. -/
theorem roots_kerKernelPoly_of_mem_ker {M : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) {h : Fin (M + 1) → K}
    (hh : h ∈ LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin)
    (hne : h ≠ 0) :
    h 0 ≠ 0 ∧ (kerKernelPoly h).roots = Finset.univ.val.map z := by
  have heq : h = h 0 • pronyAnnihilatingVec z :=
    eq_zero_smul_pronyAnnihilatingVec_of_mem_ker hz hα hh
  have h0 : h 0 ≠ 0 := fun hz0 ↦ hne (by rw [heq, hz0, zero_smul])
  refine ⟨h0, ?_⟩
  conv_lhs => rw [heq]
  rw [kerKernelPoly_smul, kerKernelPoly_pronyAnnihilatingVec,
    Polynomial.roots_C_mul _ h0, roots_pronyAnnihilatingPoly]

end AnnihilatingPolynomial

/-! ### 2. Discrete Exponential Measure and Uniqueness Theorem -/

section ExponentialMeasure

/-- The finitely supported discrete exponential measure `∑ m : Fin M, Finsupp.single (z m) (α m)`
associating each node `z m` with amplitude `α m`. -/
@[expose]
def expSumMeasure {M : ℕ} {K : Type*} [AddCommMonoid K] (α z : Fin M → K) : K →₀ K :=
  ∑ m : Fin M, Finsupp.single (z m) (α m)

/-- Definitional expansion of `PaperLib.Matrix.expSumMeasure`. -/
theorem expSumMeasure_def {M : ℕ} {K : Type*} [AddCommMonoid K] (α z : Fin M → K) :
    expSumMeasure α z = ∑ m : Fin M, Finsupp.single (z m) (α m) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Matrix.expSumMeasure`. -/
theorem expSumMeasure_apply {M : ℕ} {K : Type*} [AddCommMonoid K]
    (α z : Fin M → K) (x : K) :
    expSumMeasure α z x = ∑ m : Fin M, Finsupp.single (z m) (α m) x := by
  simp [expSumMeasure]

/-- When `z : Fin M → K` is injective, `PaperLib.Matrix.expSumMeasure α z (z m) = α m`. -/
@[simp]
theorem expSumMeasure_apply_self {M : ℕ} {K : Type*} [AddCommMonoid K]
    {α z : Fin M → K} (hz : Function.Injective z) (m : Fin M) :
    expSumMeasure α z (z m) = α m := by
  rw [expSumMeasure_apply, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    exact Finsupp.single_eq_of_ne (hz.ne hm'.symm)
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Outside the range of `z`, `PaperLib.Matrix.expSumMeasure α z` vanishes. -/
theorem expSumMeasure_apply_of_ne {M : ℕ} {K : Type*} [AddCommMonoid K]
    {α z : Fin M → K} {x : K} (hx : ∀ m, z m ≠ x) :
    expSumMeasure α z x = 0 := by
  rw [expSumMeasure_apply]
  exact Finset.sum_eq_zero fun m _ ↦ Finsupp.single_eq_of_ne (hx m).symm

private theorem expSumMeasure_comp_equiv {M : ℕ} {K : Type*} [AddCommMonoid K]
    (e : Fin M ≃ Fin M) (α z : Fin M → K) :
    expSumMeasure (α ∘ e) (z ∘ e) = expSumMeasure α z := by
  rw [expSumMeasure_def, expSumMeasure_def]
  exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

/-- When `z : Fin M → K` is injective and `∀ m, α m ≠ 0`, the support of
`PaperLib.Matrix.expSumMeasure α z` is `Finset.univ.image z`. -/
theorem expSumMeasure_support {M : ℕ} {K : Type*} [AddCommMonoid K] [DecidableEq K]
    {α z : Fin M → K} (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    (expSumMeasure α z).support = Finset.univ.image z := by
  ext x
  simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx; by_contra hne; push Not at hne; exact hx (expSumMeasure_apply_of_ne hne)
  · rintro ⟨m, rfl⟩; rw [expSumMeasure_apply_self hz m]; exact hα m

/-- Every moment `expSumSeq α z k` equals the support sum
`∑ w ∈ (expSumMeasure α z).support, expSumMeasure α z w * w ^ k`. -/
theorem expSumSeq_eq_sum_support {M : ℕ} {K : Type*} [Semiring K]
    (α z : Fin M → K) (k : ℕ) :
    expSumSeq α z k =
      ∑ w ∈ (expSumMeasure α z).support, expSumMeasure α z w * w ^ k := by
  change expSumSeq α z k = (expSumMeasure α z).sum fun w v ↦ v * w ^ k
  rw [expSumMeasure_def, expSumSeq_apply]
  induction (Finset.univ : Finset (Fin M)) using Finset.induction with
  | empty => simp
  | insert m s hm ih =>
    have hsum : (∑ x ∈ insert m s, Finsupp.single (z x) (α x)) =
        Finsupp.single (z m) (α m) + ∑ x ∈ s, Finsupp.single (z x) (α x) :=
      Finset.sum_insert hm
    rw [Finset.sum_insert hm, hsum]
    rw [Finsupp.sum_add_index' (fun w ↦ zero_mul (w ^ k)) (fun w b₁ b₂ ↦ add_mul b₁ b₂ (w ^ k))]
    rw [Finsupp.sum_single_index (zero_mul _), ih]

private theorem det_vandermonde_transpose_ne_zero {M : ℕ} {K : Type*} [Field K]
    {z : Fin M → K} (hz : Function.Injective z) :
    ((Matrix.vandermonde z)ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hj).ne')

private theorem mulVec_vandermonde_transpose {M : ℕ} {K : Type*} [CommRing K]
    (z α : Fin M → K) :
    (fun i : Fin M ↦ expSumSeq α z i.1) = (Matrix.vandermonde z)ᵀ *ᵥ α := by
  ext i
  simp only [expSumSeq_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Over any field, when `z : Fin M → K` is injective, the transposed Vandermonde map
`α ↦ (fun i : Fin M ↦ expSumSeq α z i.1)` is a `K`-linear equivalence with inverse
`y ↦ ((Matrix.vandermonde z)ᵀ)⁻¹ *ᵥ y`. -/
@[expose]
def vandermondeTransposeLinearEquiv {M : ℕ} {K : Type*} [Field K]
    (z : Fin M → K) (hz : Function.Injective z) :
    (Fin M → K) ≃ₗ[K] (Fin M → K) where
  toFun α i := expSumSeq α z i.1
  invFun y := ((Matrix.vandermonde z)ᵀ)⁻¹ *ᵥ y
  map_add' α₁ α₂ := by ext i; exact expSumSeq_add_left α₁ α₂ z i.1
  map_smul' c α := by ext i; exact expSumSeq_smul_left c α z i.1
  left_inv α := by
    dsimp only
    rw [mulVec_vandermonde_transpose, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_vandermonde_transpose_ne_zero hz)),
      Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [mulVec_vandermonde_transpose, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_vandermonde_transpose_ne_zero hz)),
      Matrix.one_mulVec]

/-- Forward evaluation of `PaperLib.Matrix.vandermondeTransposeLinearEquiv`. -/
@[simp]
theorem vandermondeTransposeLinearEquiv_apply {M : ℕ} {K : Type*} [Field K]
    (z : Fin M → K) (hz : Function.Injective z) (α : Fin M → K) (i : Fin M) :
    vandermondeTransposeLinearEquiv z hz α i = expSumSeq α z i.1 :=
  rfl

/-- Inverse evaluation of `PaperLib.Matrix.vandermondeTransposeLinearEquiv`. -/
@[simp]
theorem vandermondeTransposeLinearEquiv_symm_apply {M : ℕ} {K : Type*} [Field K]
    (z : Fin M → K) (hz : Function.Injective z) (y : Fin M → K) :
    (vandermondeTransposeLinearEquiv z hz).symm y = ((Matrix.vandermonde z)ᵀ)⁻¹ *ᵥ y :=
  rfl

private theorem exists_equiv_of_map_eq {M : ℕ} {K : Type*} {z₁ z₂ : Fin M → K}
    (hz₂ : Function.Injective z₂)
    (hmap : Finset.univ.val.map z₁ = Finset.univ.val.map z₂) :
    ∃ e : Fin M ≃ Fin M, ∀ m, z₁ (e m) = z₂ m := by
  have hmem : ∀ m : Fin M, ∃ m' : Fin M, z₁ m' = z₂ m := fun m ↦ by
    have hm : z₂ m ∈ Finset.univ.val.map z₁ := by
      rw [hmap]; exact Multiset.mem_map_of_mem z₂ (Finset.mem_univ m)
    simpa using hm
  let σ : Fin M → Fin M := fun m ↦ Classical.choose (hmem m)
  have hσ : ∀ m : Fin M, z₁ (σ m) = z₂ m := fun m ↦ Classical.choose_spec (hmem m)
  have hinj : Function.Injective σ := fun m₁ m₂ hm ↦ hz₂ (by rw [← hσ m₁, ← hσ m₂, hm])
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, rfl⟩), hσ⟩

/-- **Prony uniqueness theorem.** Over any field `K`, if two non-degenerate exponential sums of
orders `M₁ ≤ R` and `M₂ ≤ R` agree on the first `2 * R` moments `k < 2 * R`, then `M₁ = M₂` and
their discrete exponential measures coincide. -/
theorem expSumMeasure_eq_of_eqOn_range {M₁ M₂ R : ℕ} {K : Type*} [Field K]
    {α₁ z₁ : Fin M₁ → K} {α₂ z₂ : Fin M₂ → K}
    (hM₁ : M₁ ≤ R) (hM₂ : M₂ ≤ R)
    (hz₁ : Function.Injective z₁) (hα₁ : ∀ m, α₁ m ≠ 0)
    (hz₂ : Function.Injective z₂) (hα₂ : ∀ m, α₂ m ≠ 0)
    (hb : ∀ k < 2 * R, expSumSeq α₁ z₁ k = expSumSeq α₂ z₂ k) :
    M₁ = M₂ ∧ expSumMeasure α₁ z₁ = expSumMeasure α₂ z₂ := by
  have hhankel : hankel R R (expSumSeq α₁ z₁) = hankel R R (expSumSeq α₂ z₂) :=
    hankel_eq_of_eqOn fun k hk ↦ hb k (by simp only [Set.mem_Iio] at hk; omega)
  have hM : M₁ = M₂ := by
    rw [← rank_hankel_expSumSeq_eq hM₁ hz₁ hα₁, hhankel, rank_hankel_expSumSeq_eq hM₂ hz₂ hα₂]
  refine ⟨hM, ?_⟩
  subst hM
  have htoep : pronyToeplitz M₁ (M₁ + 1) (expSumSeq α₁ z₁) =
      pronyToeplitz M₁ (M₁ + 1) (expSumSeq α₂ z₂) :=
    pronyToeplitz_eq_of_eqOn fun k hk ↦ hb k (by simp only [Set.mem_Iio] at hk; omega)
  have hker : pronyAnnihilatingVec z₁ ∈
      LinearMap.ker (pronyToeplitz M₁ (M₁ + 1) (expSumSeq α₂ z₂)).mulVecLin := by
    rw [← htoep]; exact pronyAnnihilatingVec_mem_ker α₁ z₁
  have hroots : Finset.univ.val.map z₁ = Finset.univ.val.map z₂ := by
    have hr := (roots_kerKernelPoly_of_mem_ker hz₂ hα₂ hker
      (pronyAnnihilatingVec_ne_zero z₁)).2
    simpa [kerKernelPoly_pronyAnnihilatingVec, roots_pronyAnnihilatingPoly] using hr
  obtain ⟨e, he_spec⟩ := exists_equiv_of_map_eq hz₂ hroots
  have hα_eq : α₁ ∘ e = α₂ := by
    apply (vandermondeTransposeLinearEquiv z₂ hz₂).injective
    ext i
    simp only [vandermondeTransposeLinearEquiv_apply, expSumSeq_apply, Function.comp_apply]
    have hsum : (∑ m : Fin M₁, α₁ (e m) * z₂ m ^ i.1) =
        ∑ m : Fin M₁, α₁ (e m) * z₁ (e m) ^ i.1 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [he_spec m]
    rw [hsum, Equiv.sum_comp e (fun m ↦ α₁ m * z₁ m ^ i.1)]
    exact hb i.1 (by omega)
  rw [← expSumMeasure_comp_equiv e α₁ z₁, hα_eq, show z₁ ∘ e = z₂ from funext he_spec]

end ExponentialMeasure

/-! ### 3. Constructive Prony Recovery -/

section PronyRecovery

/-- Every `M × (M + 1)` matrix over a field admits a nonzero right kernel vector. -/
theorem exists_ne_zero_mem_ker_matrix {M : ℕ} {K : Type*} [Field K]
    (T : Matrix (Fin M) (Fin (M + 1)) K) :
    ∃ h : Fin (M + 1) → K, h ∈ LinearMap.ker T.mulVecLin ∧ h ≠ 0 := by
  have hfin : 0 < Module.finrank K (LinearMap.ker T.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    have hrange : Module.finrank K (LinearMap.range T.mulVecLin) ≤ M := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (LinearMap.range T.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  obtain ⟨⟨h, hh⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin
  exact ⟨h, hh, fun hzero ↦ hne (Subtype.ext hzero)⟩

private theorem multiset_map_finRange_getElem {K : Type*} {M : ℕ} (s : Multiset K)
    (hs : s.card = M) :
    Finset.univ.val.map (fun m : Fin M ↦ s.toList[m.1]'(m.2.trans_eq (by simp [hs]))) = s := by
  have hl : s.toList.length = M := by simp [hs]
  rw [show (Finset.univ : Finset (Fin M)).val = (List.finRange M : Multiset (Fin M)) from rfl,
    Multiset.map_coe]
  have hlist : (List.finRange M).map
      (fun m : Fin M ↦ s.toList[m.1]'(m.2.trans_eq (by simp [hs]))) = s.toList := by
    subst hl; exact List.map_getElem_finRange s.toList
  rw [hlist, Multiset.coe_toList]

/-- Core algebraic Prony recovery step given order `M`, `M × (M + 1)` matrix `T`, and initial
moment vector `v : Fin M → K`. -/
noncomputable def pronyRecoverCore {K : Type*} [Field K] [IsAlgClosed K]
    (M : ℕ) (T : Matrix (Fin M) (Fin (M + 1)) K) (v : Fin M → K) : K →₀ K :=
  let h := Classical.choose (exists_ne_zero_mem_ker_matrix T)
  @dite (K →₀ K) (h 0 = 0) (Classical.propDecidable _)
    (fun _ ↦ 0)
    (fun h0 ↦
      let hcard : (kerKernelPoly h).roots.card = M := card_roots_kerKernelPoly_of_ne_zero h0
      let zHat : Fin M → K :=
        fun m ↦ (kerKernelPoly h).roots.toList[m.1]'(m.2.trans_eq (by simp [hcard]))
      expSumMeasure (((Matrix.vandermonde zHat)ᵀ)⁻¹ *ᵥ v) zHat)

/-- Constructive Prony recovery operator over an algebraically closed field `K`: given a rank
upper bound `R` and sequence `b : ℕ → K`, extracts `M = (hankel R R b).rank`, solves the
`M × (M + 1)` Prony Toeplitz kernel, extracts the `M` roots of `kerKernelPoly h`, and inverts
the transposed Vandermonde system on `(b 0, ..., b (M - 1))`. -/
noncomputable def pronyRecover {K : Type*} [Field K] [IsAlgClosed K]
    (R : ℕ) (b : ℕ → K) : K →₀ K :=
  let M := (hankel R R b).rank
  pronyRecoverCore M (pronyToeplitz M (M + 1) b) (fun i : Fin M ↦ b i.1)

/-- `PaperLib.Matrix.pronyRecover R b` depends only on the first `2 * R` values `b k`
(`k < 2 * R`). -/
theorem pronyRecover_eq_of_eqOn {K : Type*} [Field K] [IsAlgClosed K]
    {R : ℕ} {b₁ b₂ : ℕ → K} (hb : ∀ k < 2 * R, b₁ k = b₂ k) :
    pronyRecover R b₁ = pronyRecover R b₂ := by
  have hhankel : hankel R R b₁ = hankel R R b₂ :=
    hankel_eq_of_eqOn fun k hk ↦ hb k (by simp only [Set.mem_Iio] at hk; omega)
  have hMle : (hankel R R b₁).rank ≤ R := Matrix.rank_le_width (hankel R R b₁)
  have htoep : pronyToeplitz (hankel R R b₁).rank ((hankel R R b₁).rank + 1) b₁ =
      pronyToeplitz (hankel R R b₁).rank ((hankel R R b₁).rank + 1) b₂ :=
    pronyToeplitz_eq_of_eqOn fun k hk ↦ hb k (by simp only [Set.mem_Iio] at hk; omega)
  have hvec : (fun i : Fin (hankel R R b₁).rank ↦ b₁ i.1) =
      (fun i : Fin (hankel R R b₁).rank ↦ b₂ i.1) := by
    ext i; exact hb i.1 (by omega)
  dsimp only [pronyRecover]
  rw [hhankel] at htoep hvec
  rw [hhankel, htoep, hvec]

/-- **Constructive Prony recovery theorem.** Over an algebraically closed field `K`, if `M ≤ R`,
`z : Fin M → K` is injective, `∀ m, α m ≠ 0`, and `∀ k < 2 * R, b k = expSumSeq α z k`, then
`pronyRecover R b = expSumMeasure α z`. -/
theorem pronyRecover_eq_expSumMeasure {M R : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {α z : Fin M → K} (hMR : M ≤ R) (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0)
    {b : ℕ → K} (hb : ∀ k < 2 * R, b k = expSumSeq α z k) :
    pronyRecover R b = expSumMeasure α z := by
  have hhankel : hankel R R b = hankel R R (expSumSeq α z) :=
    hankel_eq_of_eqOn fun k hk ↦ hb k (by simp only [Set.mem_Iio] at hk; omega)
  have hM : (hankel R R b).rank = M := by
    rw [hhankel, rank_hankel_expSumSeq_eq hMR hz hα]
  dsimp only [pronyRecover, pronyRecoverCore]
  set Mhat := (hankel R R b).rank
  set T := pronyToeplitz Mhat (Mhat + 1) b
  let h := Classical.choose (exists_ne_zero_mem_ker_matrix T)
  have hh_spec := Classical.choose_spec (exists_ne_zero_mem_ker_matrix T)
  let eM : Fin Mhat ≃ Fin M := (Fin.castOrderIso hM).toEquiv
  let z' : Fin Mhat → K := z ∘ eM
  let α' : Fin Mhat → K := α ∘ eM
  have hz' : Function.Injective z' := hz.comp eM.injective
  have hα' : ∀ m, α' m ≠ 0 := fun m ↦ hα (eM m)
  have hexp' : ∀ k : ℕ, expSumSeq α' z' k = expSumSeq α z k := fun k ↦
    Fintype.sum_bijective eM eM.bijective _ _ fun _ ↦ rfl
  have htoep : T = pronyToeplitz Mhat (Mhat + 1) (expSumSeq α' z') :=
    pronyToeplitz_eq_of_eqOn fun k hk ↦ by
      rw [hexp', hb k (by simp only [Set.mem_Iio] at hk; omega)]
  have hh_ker : h ∈ LinearMap.ker (pronyToeplitz Mhat (Mhat + 1) (expSumSeq α' z')).mulVecLin := by
    rw [← htoep]; exact hh_spec.1
  obtain ⟨h0, hroots⟩ := roots_kerKernelPoly_of_mem_ker hz' hα' hh_ker hh_spec.2
  rw [dite_eq_right (fun hzero ↦ absurd hzero h0)]
  set hcard : (kerKernelPoly h).roots.card = Mhat := card_roots_kerKernelPoly_of_ne_zero h0
  let zHat : Fin Mhat → K :=
    fun m ↦ (kerKernelPoly h).roots.toList[m.1]'(m.2.trans_eq (by simp [hcard]))
  have hmap : Finset.univ.val.map zHat = Finset.univ.val.map z' := by
    rw [← hroots]; exact multiset_map_finRange_getElem (kerKernelPoly h).roots hcard
  have hnodup_list : (kerKernelPoly h).roots.toList.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList, hroots]
    exact Finset.univ.nodup.map_on fun a _ b _ hab ↦ hz' hab
  have hzHat : Function.Injective zHat := fun m₁ m₂ hm ↦
    Fin.ext (hnodup_list.getElem_inj_iff.mp hm)
  obtain ⟨e, he_spec⟩ := exists_equiv_of_map_eq hzHat hmap.symm
  have hαHat : ((Matrix.vandermonde zHat)ᵀ)⁻¹ *ᵥ (fun i : Fin Mhat ↦ b i.1) = α' ∘ e := by
    have hvec : (fun i : Fin Mhat ↦ b i.1) =
        vandermondeTransposeLinearEquiv zHat hzHat (α' ∘ e) := by
      ext i
      simp only [vandermondeTransposeLinearEquiv_apply, expSumSeq_apply, Function.comp_apply]
      have hsum : (∑ m : Fin Mhat, α' (e m) * zHat m ^ i.1) =
          ∑ m : Fin Mhat, α' (e m) * z' (e m) ^ i.1 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [he_spec m]
      rw [hsum, Equiv.sum_comp e (fun m ↦ α' m * z' m ^ i.1)]
      exact (hb i.1 (by omega)).trans (hexp' i.1).symm
    rw [← vandermondeTransposeLinearEquiv_symm_apply zHat hzHat, hvec,
      LinearEquiv.symm_apply_apply]
  have hexp_meas : expSumMeasure α' z' = expSumMeasure α z := by
    rw [expSumMeasure_def, expSumMeasure_def]
    exact Fintype.sum_bijective eM eM.bijective _ _ fun _ ↦ rfl
  change expSumMeasure (((Matrix.vandermonde zHat)ᵀ)⁻¹ *ᵥ (fun i : Fin Mhat ↦ b i.1)) zHat =
    expSumMeasure α z
  rw [hαHat, show zHat = z' ∘ e from (funext he_spec).symm, expSumMeasure_comp_equiv, hexp_meas]

/-- Shifted-window Prony recovery operator: recovers the exponential measure from `2R` consecutive
samples starting at offset `p₀` by applying `PaperLib.Matrix.pronyRecover R` to
`k ↦ b (p₀ + k)` and rescaling each atom `w` by `w⁻¹ ^ p₀`. -/
noncomputable def pronyRecoverShifted {K : Type*} [Field K] [IsAlgClosed K]
    (R p₀ : ℕ) (b : ℕ → K) : K →₀ K :=
  ∑ w ∈ (pronyRecover R (fun k ↦ b (p₀ + k))).support,
    Finsupp.single w ((pronyRecover R (fun k ↦ b (p₀ + k)) w) * w⁻¹ ^ p₀)

private theorem finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Pointwise evaluation of `PaperLib.Matrix.pronyRecoverShifted`. -/
@[simp]
theorem pronyRecoverShifted_apply {K : Type*} [Field K] [IsAlgClosed K]
    (R p₀ : ℕ) (b : ℕ → K) (w : K) :
    pronyRecoverShifted R p₀ b w = (pronyRecover R (fun k ↦ b (p₀ + k)) w) * w⁻¹ ^ p₀ := by
  classical
  set g := pronyRecover R (fun k ↦ b (p₀ + k))
  change (∑ u ∈ g.support, Finsupp.single u (g u * u⁻¹ ^ p₀)) w = g w * w⁻¹ ^ p₀
  rw [finset_sum_finsupp_apply]
  by_cases hw : w ∈ g.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hu; exact Finsupp.single_eq_of_ne hu.symm
    · intro hnot; exact absurd hw hnot
  · rw [Finsupp.notMem_support_iff.mp hw, zero_mul]
    exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hw hu)

/-- **Shifted-window Prony recovery theorem.** Over an algebraically closed field `K`, if
`M ≤ R`, `z : Fin M → K` is injective with `∀ m, z m ≠ 0`, `∀ m, α m ≠ 0`, and
`∀ k < 2 * R, b (p₀ + k) = expSumSeq α z (p₀ + k)`, then
`pronyRecoverShifted R p₀ b = expSumMeasure α z`. -/
theorem pronyRecoverShifted_eq_expSumMeasure {M R p₀ : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {α z : Fin M → K} (hMR : M ≤ R) (hz : Function.Injective z) (hz0 : ∀ m, z m ≠ 0)
    (hα : ∀ m, α m ≠ 0) {b : ℕ → K}
    (hb : ∀ k < 2 * R, b (p₀ + k) = expSumSeq α z (p₀ + k)) :
    pronyRecoverShifted R p₀ b = expSumMeasure α z := by
  let α' : Fin M → K := fun m ↦ α m * z m ^ p₀
  have hα' : ∀ m, α' m ≠ 0 := fun m ↦ mul_ne_zero (hα m) (pow_ne_zero p₀ (hz0 m))
  have hb' : ∀ k < 2 * R, (fun j ↦ b (p₀ + j)) k = expSumSeq α' z k := fun k hk ↦
    (hb k hk).trans (expSumSeq_shift α z p₀ k)
  have hrec : pronyRecover R (fun k ↦ b (p₀ + k)) = expSumMeasure α' z :=
    pronyRecover_eq_expSumMeasure hMR hz hα' hb'
  ext w
  rw [pronyRecoverShifted_apply, hrec]
  by_cases hw : ∃ m : Fin M, z m = w
  · obtain ⟨m, rfl⟩ := hw
    rw [expSumMeasure_apply_self hz m, expSumMeasure_apply_self hz m]
    simp only [α']
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hz0 m), one_pow, mul_one]
  · push Not at hw
    rw [expSumMeasure_apply_of_ne hw, expSumMeasure_apply_of_ne hw, zero_mul]

end PronyRecovery

/-! ### 4. DC-Offset Eigenvalue Recovery and Witnesses -/

section DcOffsetRecovery

/-- The `(M + 1) × (M + 1)` bilateral Toeplitz matrix associated with a two-sided sequence
`sTilde : ℤ → K`, with `(i, j)`-th entry `sTilde ((i.1 : ℤ) - (j.1 : ℤ))`. -/
@[expose]
def dcToeplitz (M : ℕ) {K : Type*} (sTilde : ℤ → K) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) K :=
  Matrix.of fun i j ↦ sTilde ((i.1 : ℤ) - (j.1 : ℤ))

/-- Definitional expansion of `PaperLib.Matrix.dcToeplitz`. -/
theorem dcToeplitz_def (M : ℕ) {K : Type*} (sTilde : ℤ → K) :
    dcToeplitz M sTilde = Matrix.of fun i j ↦ sTilde ((i.1 : ℤ) - (j.1 : ℤ)) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.dcToeplitz`. -/
@[simp, grind =]
theorem dcToeplitz_apply (M : ℕ) {K : Type*} (sTilde : ℤ → K) (i j : Fin (M + 1)) :
    dcToeplitz M sTilde i j = sTilde ((i.1 : ℤ) - (j.1 : ℤ)) :=
  rfl

/-- `PaperLib.Matrix.dcToeplitz` is additive in the two-sided generating sequence. -/
theorem dcToeplitz_add (M : ℕ) {K : Type*} [Add K] (s₁ s₂ : ℤ → K) :
    dcToeplitz M (s₁ + s₂) = dcToeplitz M s₁ + dcToeplitz M s₂ :=
  rfl

/-- `PaperLib.Matrix.dcToeplitz` is equivariant with respect to scalar multiplication. -/
theorem dcToeplitz_smul (M : ℕ) {S K : Type*} [SMul S K] (c : S) (s : ℤ → K) :
    dcToeplitz M (c • s) = c • dcToeplitz M s :=
  rfl

private theorem dcToeplitz_mulVec_pronyAnnihilatingVec {M : ℕ} {K : Type*} [Field K]
    {α z : Fin M → K} (hz0 : ∀ m, z m ≠ 0)
    {sHat : ℤ → K} (hsHat : ∀ ℓ : ℤ, sHat ℓ = ∑ m : Fin M, α m * z m ^ ℓ) :
    dcToeplitz M sHat *ᵥ pronyAnnihilatingVec z = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, dcToeplitz_apply, hsHat, pronyAnnihilatingVec_apply,
    Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hterm : (∑ j : Fin (M + 1),
      α m * z m ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (pronyAnnihilatingPoly z).coeff (M - j.1)) =
      α m * z m ^ ((i.1 : ℤ) - (M : ℤ)) * ∑ j : Fin (M + 1),
        z m ^ (M - j.1) * (pronyAnnihilatingPoly z).coeff (M - j.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (i.1 : ℤ) - (j.1 : ℤ) = ((i.1 : ℤ) - (M : ℤ)) + ((M - j.1 : ℕ) : ℤ) by omega,
      zpow_add₀ (hz0 m), zpow_natCast]
    ring
  rw [hterm, sum_pow_sub_mul_coeff_pronyAnnihilatingPoly, mul_zero]

/-- **DC-offset eigenvalue recovery theorem.** Over any field `K`, suppose `z : Fin M → K` is
injective with `∀ m, z m ≠ 0`, `α : Fin M → K` satisfies `∀ m, α m ≠ 0`,
`sHat ℓ = ∑ m : Fin M, α m * z m ^ ℓ`, and `sTilde ℓ = sHat ℓ + (if ℓ = 0 then cDC else 0)`.
Then any nonzero vector `h` in
`LinearMap.ker (pronyToeplitz M (M + 1) (fun n : ℕ ↦ sTilde (1 + (n : ℤ)))).mulVecLin`
is an eigenvector of `dcToeplitz M sTilde` with eigenvalue `cDC`, satisfies `h 0 ≠ 0`, and
recovers `cDC = (dcToeplitz M sTilde *ᵥ h) 0 / h 0`. -/
theorem dcToeplitz_mulVec_eq_smul {M : ℕ} {K : Type*} [Field K]
    {α z : Fin M → K} (hz : Function.Injective z) (hz0 : ∀ m, z m ≠ 0)
    (hα : ∀ m, α m ≠ 0) {sHat sTilde : ℤ → K} {cDC : K}
    (hsHat : ∀ ℓ : ℤ, sHat ℓ = ∑ m : Fin M, α m * z m ^ ℓ)
    (hsTilde : ∀ ℓ : ℤ, sTilde ℓ = sHat ℓ + if ℓ = 0 then cDC else 0)
    {h : Fin (M + 1) → K}
    (hh : h ∈ LinearMap.ker (pronyToeplitz M (M + 1)
      (fun n : ℕ ↦ sTilde (1 + (n : ℤ)))).mulVecLin)
    (hne : h ≠ 0) :
    dcToeplitz M sTilde *ᵥ h = cDC • h ∧ h 0 ≠ 0 ∧ cDC = (dcToeplitz M sTilde *ᵥ h) 0 / h 0 := by
  have hseq : (fun n : ℕ ↦ sTilde (1 + (n : ℤ))) = expSumSeq (fun m ↦ α m * z m) z := by
    ext n
    rw [hsTilde, ite_eq_right (by omega : (1 + (n : ℤ)) ≠ 0), add_zero, hsHat, expSumSeq_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [zpow_add₀ (hz0 m), zpow_one, zpow_natCast, mul_assoc]
  have hα' : ∀ m, (fun m ↦ α m * z m) m ≠ 0 := fun m ↦ mul_ne_zero (hα m) (hz0 m)
  have hh' : h ∈ LinearMap.ker
      (pronyToeplitz M (M + 1) (expSumSeq (fun m ↦ α m * z m) z)).mulVecLin := by
    simpa only [hseq] using hh
  have heq : h = h 0 • pronyAnnihilatingVec z :=
    eq_zero_smul_pronyAnnihilatingVec_of_mem_ker hz hα' hh'
  have h0 : h 0 ≠ 0 := fun hz0' ↦ hne (by rw [heq, hz0', zero_smul])
  have hdc : dcToeplitz M sTilde *ᵥ h = cDC • h := by
    rw [show sTilde = sHat + fun ℓ : ℤ ↦ if ℓ = 0 then cDC else 0 from funext hsTilde,
      dcToeplitz_add, Matrix.add_mulVec]
    have h1 : dcToeplitz M sHat *ᵥ h = 0 := by
      conv_lhs => rw [heq]
      rw [Matrix.mulVec_smul, dcToeplitz_mulVec_pronyAnnihilatingVec hz0 hsHat, smul_zero]
    have h2 : dcToeplitz M (fun ℓ : ℤ ↦ if ℓ = 0 then cDC else 0) *ᵥ h = cDC • h := by
      ext i
      simp only [Matrix.mulVec, dotProduct, dcToeplitz_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij
        simp [show (i.1 : ℤ) - (j.1 : ℤ) ≠ 0 from fun hsub ↦ hij (Fin.ext (by omega))]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, zero_add]
  refine ⟨hdc, h0, ?_⟩
  rw [hdc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ cDC h0]

-- Non-vacuity witness over `ℚ`: for `M = 2`, `α = ![1, 2]`, and `z = ![1, 3]`, the
-- annihilating polynomial is `X^2 - 4X + 3`, its reversed vector is `![1, -4, 3]`, the transposed
-- Vandermonde linear equivalence maps `![1, 2] ↦ ![3, 7]` and back, and `expSumMeasure α z`
-- assigns masses `1` at `1`, `2` at `3`, and `0` at `0`.
private theorem prony_recovery_nonvacuity_witness :
    let α : Fin 2 → ℚ := ![1, 2]
    let z : Fin 2 → ℚ := ![1, 3]
    have hz : Function.Injective z := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [z]
    pronyAnnihilatingPoly z = Polynomial.X ^ 2 - 4 * Polynomial.X + 3 ∧
      pronyAnnihilatingVec z = ![1, -4, 3] ∧
      vandermondeTransposeLinearEquiv z hz α = ![3, 7] ∧
      (vandermondeTransposeLinearEquiv z hz).symm ![3, 7] = α ∧
      expSumMeasure α z 1 = 1 ∧
      expSumMeasure α z 3 = 2 ∧
      expSumMeasure α z 0 = 0 := by
  intro α z hz
  have hpoly : pronyAnnihilatingPoly z = Polynomial.X ^ 2 - 4 * Polynomial.X + 3 := by
    rw [pronyAnnihilatingPoly, Fin.prod_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (Polynomial.C 1 : Polynomial ℚ) = 1 := map_one _
    have h3 : (Polynomial.C 3 : Polynomial ℚ) = 3 := rfl
    rw [h1, h3]
    ring
  refine ⟨hpoly, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    rw [pronyAnnihilatingVec_apply, hpoly]
    change (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 3 :
      Polynomial ℚ).coeff (2 - j.1) = ![1, -4, 3] j
    fin_cases j <;> dsimp only <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;>
      norm_num
  · ext i; fin_cases i <;>
      · rw [vandermondeTransposeLinearEquiv_apply, expSumSeq_apply, Fin.sum_univ_two]
        norm_num [α, z]
  · apply (vandermondeTransposeLinearEquiv z hz).injective
    rw [LinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;>
      · rw [vandermondeTransposeLinearEquiv_apply, expSumSeq_apply, Fin.sum_univ_two]
        norm_num [α, z]
  · exact expSumMeasure_apply_self hz 0
  · exact expSumMeasure_apply_self hz 1
  · exact expSumMeasure_apply_of_ne fun m ↦ by fin_cases m <;> norm_num [z]

-- Non-vacuity witness over `ℂ`: for `M = 2`, `R = 3`, `p₀ = 2`, amplitudes `α = ![2, 3]`, and
-- nodes `z = ![1, Complex.I]`, both `pronyRecover 3 (expSumSeq α z)` and
-- `pronyRecoverShifted 3 2 (expSumSeq α z)` recover `expSumMeasure α z` exactly.
private theorem pronyRecover_complex_nonvacuity_witness :
    let α : Fin 2 → ℂ := ![2, 3]
    let z : Fin 2 → ℂ := ![1, Complex.I]
    pronyRecover 3 (expSumSeq α z) = expSumMeasure α z ∧
      pronyRecoverShifted 3 2 (expSumSeq α z) = expSumMeasure α z ∧
      pronyRecover 3 (expSumSeq α z) 1 = 2 ∧
      pronyRecover 3 (expSumSeq α z) Complex.I = 3 ∧
      pronyRecover 3 (expSumSeq α z) 0 = 0 := by
  intro α z
  have hz : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have hre := congr_arg Complex.re hij; simp [z] at hre)
  have hz0 : ∀ m, z m ≠ 0 := fun m ↦ by fin_cases m <;> simp [z]
  have hα : ∀ m, α m ≠ 0 := fun m ↦ by fin_cases m <;> norm_num [α]
  have hrec : pronyRecover 3 (expSumSeq α z) = expSumMeasure α z :=
    pronyRecover_eq_expSumMeasure (by omega : 2 ≤ 3) hz hα fun _ _ ↦ rfl
  have hsh : pronyRecoverShifted 3 2 (expSumSeq α z) = expSumMeasure α z :=
    pronyRecoverShifted_eq_expSumMeasure (by omega : 2 ≤ 3) hz hz0 hα fun _ _ ↦ rfl
  refine ⟨hrec, hsh, ?_, ?_, ?_⟩
  · rw [hrec]; exact expSumMeasure_apply_self hz 0
  · rw [hrec]; exact expSumMeasure_apply_self hz 1
  · rw [hrec]; exact expSumMeasure_apply_of_ne fun m ↦ by fin_cases m <;> simp [z]

-- Non-vacuity witness for DC-offset eigenvalue recovery over `ℚ`: for `M = 1`, `α = ![2]`,
-- `z = ![3]`, `cDC = 5`, `sHat ℓ = ∑ m : Fin 1, α m * z m ^ ℓ`,
-- `sTilde ℓ = sHat ℓ + if ℓ = 0 then 5 else 0`, and `h = ![1, -3]`,
-- `dcToeplitz 1 sTilde *ᵥ h = (5 : ℚ) • h` and `(dcToeplitz 1 sTilde *ᵥ h) 0 / h 0 = 5`.
private theorem dcToeplitz_nonvacuity_witness :
    let α : Fin 1 → ℚ := ![2]
    let z : Fin 1 → ℚ := ![3]
    let sHat : ℤ → ℚ := fun ℓ ↦ ∑ m : Fin 1, α m * z m ^ ℓ
    let sTilde : ℤ → ℚ := fun ℓ ↦ sHat ℓ + if ℓ = 0 then 5 else 0
    let h : Fin 2 → ℚ := ![1, -3]
    h ∈ LinearMap.ker (pronyToeplitz 1 2 (fun n : ℕ ↦ sTilde (1 + (n : ℤ)))).mulVecLin ∧
      dcToeplitz 1 sTilde *ᵥ h = (5 : ℚ) • h ∧
      (dcToeplitz 1 sTilde *ᵥ h) 0 / h 0 = 5 := by
  intro α z sHat sTilde h
  have hz : Function.Injective z := fun i j _ ↦ Subsingleton.elim i j
  have hz0 : ∀ m, z m ≠ 0 := fun m ↦ by fin_cases m; norm_num [z]
  have hα : ∀ m, α m ≠ 0 := fun m ↦ by fin_cases m; norm_num [α]
  have hh : h ∈ LinearMap.ker (pronyToeplitz 1 2 (fun n : ℕ ↦ sTilde (1 + (n : ℤ)))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i
    simp [pronyToeplitz_apply, sTilde, sHat, α, z, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hne : h ≠ 0 := fun hzero ↦ by have h0 := congr_fun hzero 0; norm_num [h] at h0
  obtain ⟨hdc, _, hdiv⟩ :=
    dcToeplitz_mulVec_eq_smul hz hz0 hα (fun _ ↦ rfl) (fun _ ↦ rfl) hh hne
  exact ⟨hh, hdc, hdiv.symm⟩

-- Sharpness witness over `ℂ`: for `M = 1`, `b₁ = expSumSeq ![1] ![2]` and
-- `b₂ = expSumSeq ![1] ![3]` agree on `k < 1` (`2M - 1 = 1` sample), yet `pronyRecover 1 b₁`
-- and `pronyRecover 1 b₂` differ at `2`.
private theorem pronyRecover_sample_count_sharpness_witness :
    let b₁ : ℕ → ℂ := expSumSeq ![1] ![2]
    let b₂ : ℕ → ℂ := expSumSeq ![1] ![3]
    (∀ k < 1, b₁ k = b₂ k) ∧ pronyRecover 1 b₁ ≠ pronyRecover 1 b₂ := by
  intro b₁ b₂
  refine ⟨fun k hk ↦ by obtain rfl := Nat.lt_one_iff.mp hk; simp [b₁, b₂], fun hrec ↦ ?_⟩
  have h1 : pronyRecover 1 b₁ = expSumMeasure ![1] ![2] :=
    pronyRecover_eq_expSumMeasure le_rfl (fun i j _ ↦ Subsingleton.elim i j)
      (fun m ↦ by fin_cases m; norm_num) fun _ _ ↦ rfl
  have h2 : pronyRecover 1 b₂ = expSumMeasure ![1] ![3] :=
    pronyRecover_eq_expSumMeasure le_rfl (fun i j _ ↦ Subsingleton.elim i j)
      (fun m ↦ by fin_cases m; norm_num) fun _ _ ↦ rfl
  have heval := DFunLike.congr_fun hrec (2 : ℂ)
  rw [h1, h2] at heval
  have hv1 : expSumMeasure (![1] : Fin 1 → ℂ) ![2] 2 = 1 :=
    expSumMeasure_apply_self (fun i j _ ↦ Subsingleton.elim i j) 0
  have hv2 : expSumMeasure (![1] : Fin 1 → ℂ) ![3] 2 = 0 :=
    expSumMeasure_apply_of_ne fun m ↦ by fin_cases m; norm_num
  rw [hv1, hv2] at heval
  exact one_ne_zero heval

end DcOffsetRecovery

end PaperLib.Matrix

end

end
