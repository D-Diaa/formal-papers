module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Polynomial Parity-Check Matrices, Support Polynomials, and Tanner Graphs

This module develops foundational algebraic and graph-theoretic infrastructure for convolutional
codes represented by polynomial parity-check matrices $H(D) \in R[X]^{r \times n}$:

1. **Polynomial matrix coefficients, memory, constraint length, and polynomial codewords**:
   - `PaperLib.InformationTheory.polyMatrixCoeff`: the $\ell$-th scalar coefficient matrix
     $H_\ell \in R^{r \times n}$.
   - `PaperLib.InformationTheory.polyMatrixMemory`: the matrix memory
     $M = \max_{i,j} \deg H_{i,j}$.
   - `PaperLib.InformationTheory.constraintLength`: the row-wise constraint length
     $\nu = \sum_i \max_j \deg H_{i,j}$.
   - `PaperLib.InformationTheory.IsPolyCodeword`: the polynomial syndrome condition
     $H(D) c(D) = 0$ and its unbounded and memory-truncated time-domain convolution
     characterizations (`PaperLib.InformationTheory.isPolyCodeword_iff_forall_coeff_eq_zero`,
     `PaperLib.InformationTheory.isPolyCodeword_iff_forall_coeff_trunc_eq_zero`).
2. **Support-induced parity-check polynomials and systematic matrices**:
   - `PaperLib.InformationTheory.supportPoly`: the indicator polynomial
     $\sum_{a \in S} X^a \in R[X]$ for $S \subseteq \mathbb{N}$, with coefficient, support, degree,
     cardinality, and polynomial reflection (`PaperLib.InformationTheory.supportPoly_reflect`)
     identities.
   - `PaperLib.InformationTheory.dtsParityCheckMatrix`: the systematic $1 \times (k + 1)$
     parity-check matrix $[h_0(D), \dots, h_{k-1}(D), 1]$ associated to support sets
     $L_0, \dots, L_{k-1}$ and its exact memory evaluation
     (`PaperLib.InformationTheory.polyMatrixMemory_dtsParityCheckMatrix_eq`).
   - `PaperLib.InformationTheory.blockSupportParityCheckMatrix`: the $r \times n$ matrix whose
     $(i, j)$ entry is supported on $T_i \cap S_j$, together with its degree-by-degree sum
     decomposition (`PaperLib.InformationTheory.blockSupportParityCheckMatrix_eq_sum`).
3. **Windowed and sliding Tanner graphs**:
   - `PaperLib.InformationTheory.windowTannerGraph` and
     `PaperLib.InformationTheory.windowTannerGraphIso`: the finite bipartite Tanner graph on
     `Fin k ⊕ Fin (M + 1)` and its graph isomorphism under support reflection and check
     permutation.
   - `PaperLib.InformationTheory.slidingTannerGraph` and
     `PaperLib.InformationTheory.slidingTannerGraphIso`: the bi-infinite time-invariant Tanner
     graph on `ℤ ⊕ (ℤ × Fin (k + 1))` and its graph isomorphism under support reflection and check
     permutation.

## Main declarations

- `PaperLib.InformationTheory.polyMatrixCoeff`, `PaperLib.InformationTheory.polyMatrixMemory`,
  `PaperLib.InformationTheory.natDegree_le_polyMatrixMemory`,
  `PaperLib.InformationTheory.polyMatrixCoeff_eq_zero_of_gt_memory`,
  `PaperLib.InformationTheory.polyMatrixCoeff_memory_ne_zero`,
  `PaperLib.InformationTheory.constraintLength`,
  `PaperLib.InformationTheory.polyMatrixMemory_le_constraintLength`.
- `PaperLib.InformationTheory.IsPolyCodeword`, `PaperLib.InformationTheory.isPolyCodeword_add`,
  `PaperLib.InformationTheory.isPolyCodeword_smul`,
  `PaperLib.InformationTheory.isPolyCodeword_iff_forall_coeff_eq_zero`,
  `PaperLib.InformationTheory.isPolyCodeword_iff_forall_coeff_trunc_eq_zero`.
- `PaperLib.InformationTheory.supportPoly`, `PaperLib.InformationTheory.support_supportPoly`,
  `PaperLib.InformationTheory.natDegree_supportPoly_le`,
  `PaperLib.InformationTheory.natDegree_supportPoly_eq`,
  `PaperLib.InformationTheory.card_support_supportPoly`,
  `PaperLib.InformationTheory.supportPoly_reflect`.
- `PaperLib.InformationTheory.dtsParityCheckMatrix`,
  `PaperLib.InformationTheory.polyMatrixMemory_dtsParityCheckMatrix_le`,
  `PaperLib.InformationTheory.polyMatrixMemory_dtsParityCheckMatrix_eq`,
  `PaperLib.InformationTheory.blockSupportParityCheckMatrix`,
  `PaperLib.InformationTheory.blockSupportParityCheckMatrix_eq_sum`.
- `PaperLib.InformationTheory.windowTannerGraph`,
  `PaperLib.InformationTheory.windowTannerGraphIso`,
  `PaperLib.InformationTheory.slidingTannerGraph`,
  `PaperLib.InformationTheory.slidingTannerGraphIso`.
-/

public section

open Finset Matrix
open scoped Polynomial

namespace PaperLib.InformationTheory

noncomputable section

/-! ### 1. Polynomial matrix coefficients, memory, and codewords -/

section PolyMatrix

variable {R : Type*} [Semiring R] {r n : ℕ}

/-- The `ℓ`-th scalar coefficient matrix of a polynomial matrix `H : Matrix (Fin r) (Fin n) R[X]`.
-/
@[expose]
def polyMatrixCoeff (H : Matrix (Fin r) (Fin n) R[X]) (ℓ : ℕ) : Matrix (Fin r) (Fin n) R :=
  H.map fun p ↦ p.coeff ℓ

/-- Definitional unfolding of `PaperLib.InformationTheory.polyMatrixCoeff`. -/
lemma polyMatrixCoeff_def (H : Matrix (Fin r) (Fin n) R[X]) (ℓ : ℕ) :
    polyMatrixCoeff H ℓ = H.map fun p ↦ p.coeff ℓ := rfl

@[simp, grind =]
lemma polyMatrixCoeff_apply (H : Matrix (Fin r) (Fin n) R[X]) (ℓ : ℕ) (i : Fin r) (j : Fin n) :
    polyMatrixCoeff H ℓ i j = (H i j).coeff ℓ := rfl

@[simp]
lemma polyMatrixCoeff_zero (ℓ : ℕ) :
    polyMatrixCoeff (0 : Matrix (Fin r) (Fin n) R[X]) ℓ = 0 := by
  ext i j
  simp

@[simp]
lemma polyMatrixCoeff_add (H₁ H₂ : Matrix (Fin r) (Fin n) R[X]) (ℓ : ℕ) :
    polyMatrixCoeff (H₁ + H₂) ℓ = polyMatrixCoeff H₁ ℓ + polyMatrixCoeff H₂ ℓ := by
  ext i j
  simp

/-- Transposing commutes with extracting the `ℓ`-th coefficient matrix. -/
lemma polyMatrixCoeff_transpose (H : Matrix (Fin r) (Fin n) R[X]) (ℓ : ℕ) :
    (polyMatrixCoeff H ℓ)ᵀ = polyMatrixCoeff Hᵀ ℓ := by
  ext i j
  rfl

/-- The memory `polyMatrixMemory H` of a polynomial matrix `H`, defined as the maximum `natDegree`
among all entries of `H`. -/
@[expose]
def polyMatrixMemory (H : Matrix (Fin r) (Fin n) R[X]) : ℕ :=
  Finset.univ.sup fun p : Fin r × Fin n ↦ (H p.1 p.2).natDegree

/-- Definitional unfolding of `PaperLib.InformationTheory.polyMatrixMemory`. -/
lemma polyMatrixMemory_def (H : Matrix (Fin r) (Fin n) R[X]) :
    polyMatrixMemory H = Finset.univ.sup fun p : Fin r × Fin n ↦ (H p.1 p.2).natDegree := rfl

@[simp]
lemma polyMatrixMemory_zero :
    polyMatrixMemory (0 : Matrix (Fin r) (Fin n) R[X]) = 0 := by
  simp [polyMatrixMemory_def]

/-- Every entry of `H` has `natDegree` bounded above by `polyMatrixMemory H`. -/
lemma natDegree_le_polyMatrixMemory (H : Matrix (Fin r) (Fin n) R[X]) (i : Fin r) (j : Fin n) :
    (H i j).natDegree ≤ polyMatrixMemory H :=
  Finset.le_sup (f := fun p : Fin r × Fin n ↦ (H p.1 p.2).natDegree) (Finset.mem_univ (i, j))

/-- Every coefficient matrix `polyMatrixCoeff H ℓ` at lag `ℓ > polyMatrixMemory H` vanishes. -/
lemma polyMatrixCoeff_eq_zero_of_gt_memory (H : Matrix (Fin r) (Fin n) R[X]) {ℓ : ℕ}
    (hℓ : polyMatrixMemory H < ℓ) : polyMatrixCoeff H ℓ = 0 := by
  ext i j
  rw [polyMatrixCoeff_apply, Matrix.zero_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_le_polyMatrixMemory H i j).trans_lt hℓ)

/-- For any nonzero polynomial matrix `H`, the coefficient matrix at `polyMatrixMemory H` is
nonzero. -/
lemma polyMatrixCoeff_memory_ne_zero {H : Matrix (Fin r) (Fin n) R[X]} (hH : H ≠ 0) :
    polyMatrixCoeff H (polyMatrixMemory H) ≠ 0 := by
  have hex : ∃ p : Fin r × Fin n, H p.1 p.2 ≠ 0 := by
    by_contra! h
    apply hH
    ext1 i j
    exact h (i, j)
  rcases hex with ⟨p₀, hp₀⟩
  have hne : (Finset.univ : Finset (Fin r × Fin n)).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    fun q : Fin r × Fin n ↦ (H q.1 q.2).natDegree
  have hmem : (H p.1 p.2).natDegree = polyMatrixMemory H := hp.symm
  by_cases hm : polyMatrixMemory H = 0
  · have hdeg : (H p₀.1 p₀.2).natDegree = polyMatrixMemory H :=
      (Nat.eq_zero_of_le_zero (hm ▸ natDegree_le_polyMatrixMemory H p₀.1 p₀.2)).trans hm.symm
    intro hzero
    have hcoeff : (H p₀.1 p₀.2).coeff (H p₀.1 p₀.2).natDegree = 0 := by
      rw [hdeg, ← polyMatrixCoeff_apply, hzero, Matrix.zero_apply]
    rw [Polynomial.coeff_natDegree] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hp₀ hcoeff
  · have hp_ne : H p.1 p.2 ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.natDegree_zero] at hmem
      exact hm hmem.symm
    intro hzero
    have hcoeff : (H p.1 p.2).coeff (H p.1 p.2).natDegree = 0 := by
      rw [hmem, ← polyMatrixCoeff_apply, hzero, Matrix.zero_apply]
    rw [Polynomial.coeff_natDegree] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne hcoeff

/-- The overall constraint length of `H`, defined as the sum over rows of the maximum entry
`natDegree` in each row. -/
@[expose]
def constraintLength (H : Matrix (Fin r) (Fin n) R[X]) : ℕ :=
  ∑ i : Fin r, Finset.univ.sup fun j : Fin n ↦ (H i j).natDegree

/-- Definitional unfolding of `PaperLib.InformationTheory.constraintLength`. -/
lemma constraintLength_def (H : Matrix (Fin r) (Fin n) R[X]) :
    constraintLength H = ∑ i : Fin r, Finset.univ.sup fun j : Fin n ↦ (H i j).natDegree := rfl

@[simp]
lemma constraintLength_zero :
    constraintLength (0 : Matrix (Fin r) (Fin n) R[X]) = 0 := by
  simp [constraintLength_def]

/-- The matrix memory is bounded above by the constraint length. -/
lemma polyMatrixMemory_le_constraintLength (H : Matrix (Fin r) (Fin n) R[X]) :
    polyMatrixMemory H ≤ constraintLength H := by
  rw [polyMatrixMemory_def, constraintLength_def]
  refine Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_
  refine (Finset.le_sup (f := fun j' : Fin n ↦ (H i j').natDegree) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum
    (f := fun i' : Fin r ↦ Finset.univ.sup fun j' : Fin n ↦ (H i' j').natDegree)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- A polynomial vector `c : Fin n → R[X]` is a polynomial codeword for `H` when `H *ᵥ c = 0`. -/
@[expose]
def IsPolyCodeword (H : Matrix (Fin r) (Fin n) R[X]) (c : Fin n → R[X]) : Prop :=
  H *ᵥ c = 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsPolyCodeword`. -/
lemma isPolyCodeword_def (H : Matrix (Fin r) (Fin n) R[X]) (c : Fin n → R[X]) :
    IsPolyCodeword H c ↔ H *ᵥ c = 0 := Iff.rfl

@[simp]
lemma isPolyCodeword_zero (H : Matrix (Fin r) (Fin n) R[X]) :
    IsPolyCodeword H 0 := by
  simp [IsPolyCodeword]

/-- The sum of two polynomial codewords is a polynomial codeword. -/
lemma isPolyCodeword_add {H : Matrix (Fin r) (Fin n) R[X]} {c₁ c₂ : Fin n → R[X]}
    (hc₁ : IsPolyCodeword H c₁) (hc₂ : IsPolyCodeword H c₂) :
    IsPolyCodeword H (c₁ + c₂) := by
  rw [isPolyCodeword_def, Matrix.mulVec_add, hc₁, hc₂, add_zero]

/-- Over a commutative semiring, a polynomial scalar multiple of a polynomial codeword is a
polynomial codeword. -/
lemma isPolyCodeword_smul {S : Type*} [CommSemiring S] {H : Matrix (Fin r) (Fin n) S[X]}
    {c : Fin n → S[X]} (a : S[X]) (hc : IsPolyCodeword H c) :
    IsPolyCodeword H (a • c) := by
  rw [isPolyCodeword_def, Matrix.mulVec_smul, hc, smul_zero]

/-- Time-domain parity-check equation: `H *ᵥ c = 0` holds if and only if the causal discrete
convolution `∑ ℓ ≤ t, H_ℓ *ᵥ c_{t - ℓ}` vanishes for every time index `t : ℕ`. -/
theorem isPolyCodeword_iff_forall_coeff_eq_zero (H : Matrix (Fin r) (Fin n) R[X])
    (c : Fin n → R[X]) :
    IsPolyCodeword H c ↔
      ∀ t : ℕ, ∑ ℓ ∈ Finset.range (t + 1),
        (polyMatrixCoeff H ℓ) *ᵥ (fun j ↦ (c j).coeff (t - ℓ)) = 0 := by
  rw [isPolyCodeword_def, funext_iff]
  simp_rw [Pi.zero_apply, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, Polynomial.coeff_zero]
  rw [forall_comm]
  refine forall_congr' fun t ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Finset.sum_apply]
  have hmul : ((H *ᵥ c) i).coeff t =
      ∑ ℓ ∈ Finset.range (t + 1),
        ((polyMatrixCoeff H ℓ) *ᵥ (fun j ↦ (c j).coeff (t - ℓ))) i := by
    have h1 : ((H *ᵥ c) i).coeff t = ∑ j : Fin n, (H i j * c j).coeff t :=
      Polynomial.finsetSum_coeff Finset.univ (fun j ↦ H i j * c j) t
    have h2 : ∀ j : Fin n, (H i j * c j).coeff t =
        ∑ ℓ ∈ Finset.range (t + 1), (H i j).coeff ℓ * (c j).coeff (t - ℓ) := fun j ↦ by
      rw [Polynomial.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (H i j).coeff x * (c j).coeff y) t
    rw [h1]
    simp_rw [h2]
    exact Finset.sum_comm
  rw [hmul]

/-- Memory-truncated time-domain parity-check equation: `H *ᵥ c = 0` holds if and only if
`∑ ℓ ≤ min (polyMatrixMemory H) t, H_ℓ *ᵥ c_{t - ℓ} = 0` for every `t : ℕ`. -/
theorem isPolyCodeword_iff_forall_coeff_trunc_eq_zero (H : Matrix (Fin r) (Fin n) R[X])
    (c : Fin n → R[X]) :
    IsPolyCodeword H c ↔
      ∀ t : ℕ, ∑ ℓ ∈ Finset.Iic (min (polyMatrixMemory H) t),
        (polyMatrixCoeff H ℓ) *ᵥ (fun j ↦ (c j).coeff (t - ℓ)) = 0 := by
  rw [isPolyCodeword_iff_forall_coeff_eq_zero]
  refine forall_congr' fun t ↦ ?_
  have hsum :
      ∑ ℓ ∈ Finset.Iic (min (polyMatrixMemory H) t),
        (polyMatrixCoeff H ℓ) *ᵥ (fun j ↦ (c j).coeff (t - ℓ)) =
      ∑ ℓ ∈ Finset.range (t + 1),
        (polyMatrixCoeff H ℓ) *ᵥ (fun j ↦ (c j).coeff (t - ℓ)) := by
    rw [Nat.range_succ_eq_Iic]
    refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_right _ _)) ?_
    intro ℓ hℓt hℓmin
    rw [Finset.mem_Iic] at hℓt hℓmin
    have hgt : polyMatrixMemory H < ℓ := by omega
    rw [polyMatrixCoeff_eq_zero_of_gt_memory H hgt, Matrix.zero_mulVec]
  rw [hsum]

end PolyMatrix

/-! ### 2. Support-induced parity-check polynomials and systematic matrices -/

section SupportPoly

variable (R : Type*) [Semiring R]

/-- The support indicator polynomial `∑ a ∈ S, X ^ a` in `R[X]` associated to `S : Finset ℕ`. -/
@[expose]
def supportPoly (S : Finset ℕ) : R[X] :=
  ∑ a ∈ S, Polynomial.X ^ a

/-- Definitional unfolding of `PaperLib.InformationTheory.supportPoly`. -/
lemma supportPoly_def (S : Finset ℕ) :
    supportPoly R S = ∑ a ∈ S, Polynomial.X ^ a := rfl

@[simp, grind =]
lemma coeff_supportPoly (S : Finset ℕ) (n : ℕ) :
    (supportPoly R S).coeff n = if n ∈ S then 1 else 0 := by
  rw [supportPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter]
  by_cases hn : n ∈ S
  · have hfilt : S.filter (fun x ↦ n = x) = {n} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hn, h.symm⟩⟩
    rw [hfilt, Finset.sum_singleton, ite_eq_left hn]
  · have hfilt : S.filter (fun x ↦ n = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hx rfl
      exact hn hx
    rw [hfilt, Finset.sum_empty, ite_eq_right hn]

@[simp]
lemma supportPoly_empty : supportPoly R ∅ = 0 := by
  simp [supportPoly_def]

@[simp]
lemma supportPoly_singleton (a : ℕ) : supportPoly R {a} = Polynomial.X ^ a := by
  simp [supportPoly_def]

/-- Over a nontrivial semiring, the polynomial support of `supportPoly R S` equals `S`. -/
lemma support_supportPoly [Nontrivial R] (S : Finset ℕ) :
    (supportPoly R S).support = S := by
  ext n
  simp

/-- The `natDegree` of `supportPoly R S` is bounded above by `S.sup id`. -/
lemma natDegree_supportPoly_le (S : Finset ℕ) :
    (supportPoly R S).natDegree ≤ S.sup id := by
  rw [supportPoly_def]
  refine (Polynomial.natDegree_sum_le S fun a ↦ (Polynomial.X ^ a : R[X])).trans ?_
  exact Finset.sup_mono_fun fun a _ ↦ Polynomial.natDegree_X_pow_le a

/-- Over a nontrivial semiring, for a nonempty finite set `S : Finset ℕ`, the `natDegree` of
`supportPoly R S` equals `S.max' hS`. -/
lemma natDegree_supportPoly_eq [Nontrivial R] {S : Finset ℕ} (hS : S.Nonempty) :
    (supportPoly R S).natDegree = S.max' hS := by
  have hne : supportPoly R S ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := hS
    have hc : (supportPoly R S).coeff a = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [coeff_supportPoly, ite_eq_left ha] at hc
    exact one_ne_zero hc
  rw [Polynomial.natDegree_eq_support_max' hne]
  congr 1
  exact support_supportPoly R S

/-- Over a nontrivial semiring, the number of nonzero terms of `supportPoly R S` equals `S.card`.
-/
lemma card_support_supportPoly [Nontrivial R] (S : Finset ℕ) :
    #(supportPoly R S).support = S.card := by
  rw [support_supportPoly]

/-- Reflecting `supportPoly R S` at degree bound `M` (when `∀ a ∈ S, a ≤ M`) yields
`supportPoly R (S.image (Polynomial.revAt M))`. -/
lemma supportPoly_reflect (S : Finset ℕ) (M : ℕ) (hS : ∀ a ∈ S, a ≤ M) :
    (supportPoly R S).reflect M = supportPoly R (S.image (Polynomial.revAt M)) := by
  ext n
  rw [Polynomial.coeff_reflect, coeff_supportPoly, coeff_supportPoly]
  have hmem : Polynomial.revAt M n ∈ S ↔ n ∈ S.image (Polynomial.revAt M) := by
    constructor
    · intro hn
      exact Finset.mem_image.mpr ⟨Polynomial.revAt M n, hn, Polynomial.revAt_invol⟩
    · intro hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      have haM : a ≤ M := hS a ha
      rw [Polynomial.revAt_le haM, Polynomial.revAt_le (Nat.sub_le M a), Nat.sub_sub_self haM]
      exact ha
  by_cases hn : n ∈ S.image (Polynomial.revAt M)
  · rw [ite_eq_left (hmem.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (mt hmem.mp hn), ite_eq_right hn]

/-- The systematic `1 × (k + 1)` polynomial parity-check matrix
`[supportPoly R (L 0), ..., supportPoly R (L (k - 1)), 1]`. -/
@[expose]
def dtsParityCheckMatrix {k : ℕ} (L : Fin k → Finset ℕ) : Matrix (Fin 1) (Fin (k + 1)) R[X] :=
  Matrix.of fun _ j ↦ Fin.lastCases 1 (fun i ↦ supportPoly R (L i)) j

/-- Definitional unfolding of `PaperLib.InformationTheory.dtsParityCheckMatrix`. -/
lemma dtsParityCheckMatrix_def {k : ℕ} (L : Fin k → Finset ℕ) :
    dtsParityCheckMatrix R L =
      Matrix.of fun _ j ↦ Fin.lastCases 1 (fun i ↦ supportPoly R (L i)) j := rfl

@[simp, grind =]
lemma dtsParityCheckMatrix_castSucc {k : ℕ} (L : Fin k → Finset ℕ) (r₀ : Fin 1) (i : Fin k) :
    dtsParityCheckMatrix R L r₀ (Fin.castSucc i) = supportPoly R (L i) := by
  simp [dtsParityCheckMatrix]

@[simp, grind =]
lemma dtsParityCheckMatrix_last {k : ℕ} (L : Fin k → Finset ℕ) (r₀ : Fin 1) :
    dtsParityCheckMatrix R L r₀ (Fin.last k) = 1 := by
  simp [dtsParityCheckMatrix]

/-- Upper bound on the memory of `dtsParityCheckMatrix R L` in terms of the support suprema. -/
lemma polyMatrixMemory_dtsParityCheckMatrix_le {k : ℕ} (L : Fin k → Finset ℕ) :
    polyMatrixMemory (dtsParityCheckMatrix R L) ≤ Finset.univ.sup fun i ↦ (L i).sup id := by
  rw [polyMatrixMemory_def]
  refine Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_
  fin_cases i
  induction j using Fin.lastCases with
  | last => simp
  | cast m =>
    simp only [dtsParityCheckMatrix_castSucc]
    exact (natDegree_supportPoly_le R (L m)).trans
      (Finset.le_sup (f := fun i ↦ (L i).sup id) (Finset.mem_univ m))

/-- Exact memory of `dtsParityCheckMatrix R L` when `[Nontrivial R]`, every `L i ⊆ Finset.Iic M`,
and `M ∈ L i` for some `i : Fin k`. -/
lemma polyMatrixMemory_dtsParityCheckMatrix_eq [Nontrivial R] {k : ℕ} (L : Fin k → Finset ℕ)
    (M : ℕ) (hL : ∀ i, L i ⊆ Finset.Iic M) (hM : ∃ i, M ∈ L i) :
    polyMatrixMemory (dtsParityCheckMatrix R L) = M := by
  refine le_antisymm ?_ ?_
  · refine (polyMatrixMemory_dtsParityCheckMatrix_le R L).trans (Finset.sup_le fun i _ ↦ ?_)
    exact Finset.sup_le fun a ha ↦ Finset.mem_Iic.mp (hL i ha)
  · obtain ⟨i, hi⟩ := hM
    have hne : (L i).Nonempty := ⟨M, hi⟩
    calc
      M ≤ (L i).max' hne := Finset.le_max' (L i) M hi
      _ = (supportPoly R (L i)).natDegree := (natDegree_supportPoly_eq R hne).symm
      _ = (dtsParityCheckMatrix R L 0 (Fin.castSucc i)).natDegree := by
        rw [dtsParityCheckMatrix_castSucc]
      _ ≤ polyMatrixMemory (dtsParityCheckMatrix R L) :=
        natDegree_le_polyMatrixMemory (dtsParityCheckMatrix R L) 0 (Fin.castSucc i)

/-- The `r × n` block-support polynomial parity-check matrix whose `(i, j)` entry is
`supportPoly R (T i ∩ S j)`. -/
@[expose]
def blockSupportParityCheckMatrix {r n : ℕ} (T : Fin r → Finset ℕ) (S : Fin n → Finset ℕ) :
    Matrix (Fin r) (Fin n) R[X] :=
  Matrix.of fun i j ↦ supportPoly R (T i ∩ S j)

/-- Definitional unfolding of `PaperLib.InformationTheory.blockSupportParityCheckMatrix`. -/
lemma blockSupportParityCheckMatrix_def {r n : ℕ} (T : Fin r → Finset ℕ) (S : Fin n → Finset ℕ) :
    blockSupportParityCheckMatrix R T S = Matrix.of fun i j ↦ supportPoly R (T i ∩ S j) := rfl

@[simp, grind =]
lemma blockSupportParityCheckMatrix_apply {r n : ℕ} (T : Fin r → Finset ℕ) (S : Fin n → Finset ℕ)
    (i : Fin r) (j : Fin n) :
    blockSupportParityCheckMatrix R T S i j = supportPoly R (T i ∩ S j) := rfl

/-- Degree-by-degree sum decomposition of `blockSupportParityCheckMatrix R T S`. -/
lemma blockSupportParityCheckMatrix_eq_sum {r n : ℕ}
    (T : Fin r → Finset ℕ) (S : Fin n → Finset ℕ) :
    blockSupportParityCheckMatrix R T S =
      ∑ a ∈ Finset.univ.biUnion T,
        Matrix.of fun i j ↦ if a ∈ T i ∩ S j then Polynomial.X ^ a else 0 := by
  ext1 i j
  rw [blockSupportParityCheckMatrix_apply, supportPoly_def]
  change ∑ a ∈ T i ∩ S j, Polynomial.X ^ a =
    (∑ a ∈ Finset.univ.biUnion T,
      fun i' j' ↦ if a ∈ T i' ∩ S j' then Polynomial.X ^ a else (0 : R[X])) i j
  rw [Finset.sum_apply, Finset.sum_apply]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  refine ⟨fun h ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp h).1⟩, h⟩,
    fun h ↦ (Finset.mem_filter.mp h).2⟩

end SupportPoly

/-! ### 3. Windowed and sliding Tanner graphs -/

section TannerGraphs

/-- The windowed bipartite Tanner graph on check vertices `Fin k` and variable vertices
`Fin (M + 1)`, where `inl i` and `inr a` are adjacent iff `a.1 ∈ L i ∧ a.1 ≤ M`. -/
@[expose]
def windowTannerGraph {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ) :
    SimpleGraph (Fin k ⊕ Fin (M + 1)) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr a => a.1 ∈ L i ∧ a.1 ≤ M
    | Sum.inr a, Sum.inl i => a.1 ∈ L i ∧ a.1 ≤ M
    | _, _ => False
  symm := ⟨by rintro (i | a) (j | b) h <;> simp_all⟩
  loopless := ⟨by rintro (i | a) h <;> simp at h⟩

@[simp]
lemma windowTannerGraph_adj_inl_inr {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (i : Fin k) (a : Fin (M + 1)) :
    (windowTannerGraph L M).Adj (Sum.inl i) (Sum.inr a) ↔ a.1 ∈ L i ∧ a.1 ≤ M := Iff.rfl

@[simp]
lemma windowTannerGraph_adj_inr_inl {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (a : Fin (M + 1)) (i : Fin k) :
    (windowTannerGraph L M).Adj (Sum.inr a) (Sum.inl i) ↔ a.1 ∈ L i ∧ a.1 ≤ M := Iff.rfl

@[simp]
lemma windowTannerGraph_adj_inl_inl {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ) (i j : Fin k) :
    ¬ (windowTannerGraph L M).Adj (Sum.inl i) (Sum.inl j) := by
  simp [windowTannerGraph]

@[simp]
lemma windowTannerGraph_adj_inr_inr {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (a b : Fin (M + 1)) :
    ¬ (windowTannerGraph L M).Adj (Sum.inr a) (Sum.inr b) := by
  simp [windowTannerGraph]

/-- Graph isomorphism between `windowTannerGraph L M` and the reflected-permuted windowed Tanner
graph `windowTannerGraph (fun j ↦ (L (π j)).image (Polynomial.revAt M)) M` when
`∀ i, L i ⊆ Finset.Iic M`. -/
@[expose]
def windowTannerGraphIso {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) :
    windowTannerGraph L M ≃g
      windowTannerGraph (fun j ↦ (L (π j)).image (Polynomial.revAt M)) M where
  toEquiv := Equiv.sumCongr π.symm
    { toFun := fun a ↦ ⟨M - a.1, by omega⟩
      invFun := fun a ↦ ⟨M - a.1, by omega⟩
      left_inv := fun a ↦ by
        ext
        exact Nat.sub_sub_self (Nat.lt_succ_iff.mp a.isLt)
      right_inv := fun a ↦ by
        ext
        exact Nat.sub_sub_self (Nat.lt_succ_iff.mp a.isLt) }
  map_rel_iff' := by
    have hadj : ∀ (i : Fin k) (a : Fin (M + 1)),
        ((M - a.1) ∈ (L (π (π.symm i))).image (Polynomial.revAt M) ∧ M - a.1 ≤ M) ↔
          (a.1 ∈ L i ∧ a.1 ≤ M) := by
      intro i a
      have haM : a.1 ≤ M := Nat.lt_succ_iff.mp a.isLt
      simp only [Equiv.apply_symm_apply, haM, Nat.sub_le, and_true, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, hba⟩
        have hbM : b ≤ M := Finset.mem_Iic.mp (hL i hb)
        rw [Polynomial.revAt_le hbM] at hba
        have heq : b = a.1 := by omega
        exact heq ▸ hb
      · intro ha
        exact ⟨a.1, ha, Polynomial.revAt_le haM⟩
    rintro (i | a) (j | b)
    · simp
    · exact hadj i b
    · exact hadj j a
    · simp

@[simp]
lemma windowTannerGraphIso_apply_inl {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) (i : Fin k) :
    windowTannerGraphIso L M π hL (Sum.inl i) = Sum.inl (π.symm i) := rfl

@[simp]
lemma windowTannerGraphIso_apply_inr {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) (a : Fin (M + 1)) :
    windowTannerGraphIso L M π hL (Sum.inr a) = Sum.inr ⟨M - a.1, by omega⟩ := rfl

/-- The bi-infinite sliding Tanner graph on check vertices `ℤ` and variable vertices
`ℤ × Fin (k + 1)` associated to `dtsParityCheckMatrix R L`: check `t : ℤ` is adjacent to
`(u, Fin.castSucc i)` iff `0 ≤ t - u ∧ (t - u).toNat ∈ L i`, and to `(u, Fin.last k)` iff
`t = u`. -/
@[expose]
def slidingTannerGraph {k : ℕ} (L : Fin k → Finset ℕ) :
    SimpleGraph (ℤ ⊕ (ℤ × Fin (k + 1))) where
  Adj u v := match u, v with
    | Sum.inl t, Sum.inr (w, j) =>
      Fin.lastCases (t = w) (fun i ↦ 0 ≤ t - w ∧ (t - w).toNat ∈ L i) j
    | Sum.inr (w, j), Sum.inl t =>
      Fin.lastCases (t = w) (fun i ↦ 0 ≤ t - w ∧ (t - w).toNat ∈ L i) j
    | _, _ => False
  symm := ⟨by rintro (t | ⟨w, j⟩) (t' | ⟨w', j'⟩) h <;> simp_all⟩
  loopless := ⟨by rintro (t | ⟨w, j⟩) h <;> simp at h⟩

@[simp]
lemma slidingTannerGraph_adj_inl_inr_castSucc {k : ℕ} (L : Fin k → Finset ℕ)
    (t u : ℤ) (i : Fin k) :
    (slidingTannerGraph L).Adj (Sum.inl t) (Sum.inr (u, Fin.castSucc i)) ↔
      0 ≤ t - u ∧ (t - u).toNat ∈ L i := by
  simp [slidingTannerGraph]

@[simp]
lemma slidingTannerGraph_adj_inr_castSucc_inl {k : ℕ} (L : Fin k → Finset ℕ)
    (u : ℤ) (i : Fin k) (t : ℤ) :
    (slidingTannerGraph L).Adj (Sum.inr (u, Fin.castSucc i)) (Sum.inl t) ↔
      0 ≤ t - u ∧ (t - u).toNat ∈ L i := by
  simp [slidingTannerGraph]

@[simp]
lemma slidingTannerGraph_adj_inl_inr_last {k : ℕ} (L : Fin k → Finset ℕ) (t u : ℤ) :
    (slidingTannerGraph L).Adj (Sum.inl t) (Sum.inr (u, Fin.last k)) ↔ t = u := by
  simp [slidingTannerGraph]

@[simp]
lemma slidingTannerGraph_adj_inr_last_inl {k : ℕ} (L : Fin k → Finset ℕ) (u t : ℤ) :
    (slidingTannerGraph L).Adj (Sum.inr (u, Fin.last k)) (Sum.inl t) ↔ t = u := by
  simp [slidingTannerGraph]

@[simp]
lemma slidingTannerGraph_adj_inl_inl {k : ℕ} (L : Fin k → Finset ℕ) (t₁ t₂ : ℤ) :
    ¬ (slidingTannerGraph L).Adj (Sum.inl t₁) (Sum.inl t₂) := by
  simp [slidingTannerGraph]

@[simp]
lemma slidingTannerGraph_adj_inr_inr {k : ℕ} (L : Fin k → Finset ℕ)
    (x₁ x₂ : ℤ × Fin (k + 1)) :
    ¬ (slidingTannerGraph L).Adj (Sum.inr x₁) (Sum.inr x₂) := by
  simp [slidingTannerGraph]

/-- Graph isomorphism between `slidingTannerGraph L` and the reflected-permuted sliding Tanner
graph `slidingTannerGraph (fun j ↦ (L (π j)).image (Polynomial.revAt M))` when
`∀ i, L i ⊆ Finset.Iic M`. -/
@[expose]
def slidingTannerGraphIso {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) :
    slidingTannerGraph L ≃g
      slidingTannerGraph (fun j ↦ (L (π j)).image (Polynomial.revAt M)) where
  toEquiv := Equiv.sumCongr (Equiv.neg ℤ)
    { toFun := fun x ↦
        Fin.lastCases (-x.1, Fin.last k)
          (fun i ↦ (-x.1 - (M : ℤ), Fin.castSucc (π.symm i))) x.2
      invFun := fun x ↦
        Fin.lastCases (-x.1, Fin.last k)
          (fun i ↦ (-x.1 - (M : ℤ), Fin.castSucc (π i))) x.2
      left_inv := by
        rintro ⟨u, j⟩
        induction j using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Fin.lastCases_castSucc, Equiv.apply_symm_apply]
          ext <;> simp
      right_inv := by
        rintro ⟨u, j⟩
        induction j using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
          ext <;> simp }
  map_rel_iff' := by
    have hadj : ∀ (t : ℤ) (x : ℤ × Fin (k + 1)),
        (slidingTannerGraph (fun j ↦ (L (π j)).image (Polynomial.revAt M))).Adj
          (Sum.inl (-t))
          (Sum.inr (Fin.lastCases (-x.1, Fin.last k)
            (fun i ↦ (-x.1 - (M : ℤ), Fin.castSucc (π.symm i))) x.2)) ↔
          (slidingTannerGraph L).Adj (Sum.inl t) (Sum.inr x) := by
      rintro t ⟨u, j⟩
      induction j using Fin.lastCases with
      | last =>
        simp
      | cast i =>
        simp only [Fin.lastCases_castSucc, slidingTannerGraph_adj_inl_inr_castSucc,
          Equiv.apply_symm_apply, Finset.mem_image]
        have hdiff : -t - (-u - (M : ℤ)) = (M : ℤ) - (t - u) := by ring
        rw [hdiff]
        constructor
        · rintro ⟨h0, a, ha, heq⟩
          have haM : a ≤ M := Finset.mem_Iic.mp (hL i ha)
          rw [Polynomial.revAt_le haM] at heq
          have hcast : (((M : ℤ) - (t - u)).toNat : ℤ) = (M : ℤ) - (t - u) :=
            Int.toNat_of_nonneg h0
          have hsub : ((M - a : ℕ) : ℤ) = (M : ℤ) - (a : ℤ) := Int.ofNat_sub haM
          have htu : t - u = (a : ℤ) := by
            have h1 : (M : ℤ) - (t - u) = (M : ℤ) - (a : ℤ) := by
              rw [← hcast, ← heq, hsub]
            omega
          rw [htu]
          exact ⟨Int.natCast_nonneg a, by simpa using ha⟩
        · rintro ⟨h0, ha⟩
          set a := (t - u).toNat
          have haM : a ≤ M := Finset.mem_Iic.mp (hL i ha)
          have hcast : (a : ℤ) = t - u := Int.toNat_of_nonneg h0
          have hnonneg : 0 ≤ (M : ℤ) - (t - u) := by omega
          refine ⟨hnonneg, a, ha, ?_⟩
          rw [Polynomial.revAt_le haM]
          have hsub : (M : ℤ) - (t - u) = ((M - a : ℕ) : ℤ) := by
            rw [← hcast, Int.ofNat_sub haM]
          rw [hsub, Int.toNat_natCast]
    rintro (t | x) (t' | x')
    · simp
    · exact hadj t x'
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := slidingTannerGraph L)]
      exact hadj t' x
    · simp

@[simp]
lemma slidingTannerGraphIso_apply_inl {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) (t : ℤ) :
    slidingTannerGraphIso L M π hL (Sum.inl t) = Sum.inl (-t) := rfl

@[simp]
lemma slidingTannerGraphIso_apply_inr_castSucc {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) (u : ℤ) (i : Fin k) :
    slidingTannerGraphIso L M π hL (Sum.inr (u, Fin.castSucc i)) =
      Sum.inr (-u - (M : ℤ), Fin.castSucc (π.symm i)) := by
  change Sum.inr (Fin.lastCases (motive := fun _ ↦ ℤ × Fin (k + 1)) (-u, Fin.last k)
    (fun i' ↦ (-u - (M : ℤ), Fin.castSucc (π.symm i'))) (Fin.castSucc i)) = _
  rw [Fin.lastCases_castSucc]

@[simp]
lemma slidingTannerGraphIso_apply_inr_last {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) (u : ℤ) :
    slidingTannerGraphIso L M π hL (Sum.inr (u, Fin.last k)) =
      Sum.inr (-u, Fin.last k) := by
  change Sum.inr (Fin.lastCases (motive := fun _ ↦ ℤ × Fin (k + 1)) (-u, Fin.last k)
    (fun i' ↦ (-u - (M : ℤ), Fin.castSucc (π.symm i'))) (Fin.last k)) = _
  rw [Fin.lastCases_last]

end TannerGraphs

end

end PaperLib.InformationTheory
