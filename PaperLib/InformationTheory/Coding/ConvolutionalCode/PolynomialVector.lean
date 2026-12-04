module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.InformationTheory.Coding.Equivalence

/-!
# Polynomial Vectors and Convolutional Codes

This module develops the algebraic foundations of polynomial vectors `ι → R[X]` and finite-length
convolutional codes `Submodule F[X] (Fin n → F[X])` over a field `F`:

1. **Coefficient extraction (`polyVecCoeff`, `polyVecCoeffLinearMap`)**: degree-`i` coefficient
   slices `fun ℓ ↦ (c ℓ).coeff i` as an `R`-linear map `(ι → R[X]) →ₗ[R] (ι → R)`, together with
   linearity, `C r` scaling, `X` and `X ^ k` shift formulas, and coefficient extensionality.
2. **Interval truncations (`polyVecTrunc`, `polyVecTruncLinearMap`)**: polynomial vector
   truncations $c_{[h, j]} = \sum_{i = h}^j c_i X^i$ as `R`-linear maps, coefficient formulas,
   shift identities `polyVecTrunc (X • c) 0 (j + 1) = X • polyVecTrunc c 0 j`, interval splitting,
   nested truncation, and stabilization above `polyVecNatDegree`.
3. **Support and Hamming-polynomial weight (`polyVecSupport`, `polyVecWeight`)**: the total
   nonzero coefficient count `(polyVecSupport c).ncard`, equalities with the sum of coordinate
   polynomial support cardinalities and the sum of slice Hamming weights, slice-splitting
   additivity, shift invariance under `X • ·`, and invariance under scalar monomial
   transformations in `(ι → Rˣ) × Equiv.Perm ι`.
4. **Degree and leading-coefficient vectors (`polyVecNatDegree`, `polyVecDegree`,
   `leadingCoeffVec`)**: natural and `WithBot ℕ` vector degrees, leading-coefficient vectors,
   nonvanishing characterization `leadingCoeffVec c ≠ 0 ↔ c ≠ 0`, and degree characterization via
   singleton slice weights.
5. **Subspace truncations (`submoduleTrunc`, `evalZeroSubmodule`)**: `R`-linear images of
   `R[X]`-submodules under interval truncation and degree-`0` evaluation, together with the
   `finrank` equality `finrank F (submoduleTrunc V 0 0) = finrank F (evalZeroSubmodule V)`.
6. **Convolutional generator matrices and rank (`IsConvGenMatrix`, `convRank`)**: full-row-rank
   polynomial generator matrices `Matrix (Fin k) (Fin n) F[X]`, equality of row count with
   `convRank C = Module.finrank F[X] C`, existence of a generator matrix for every convolutional
   code via the PID structure theorem (`Submodule.nonempty_basis_of_pid`).

## Main declarations

* `PaperLib.InformationTheory.polyVecCoeff`, `PaperLib.InformationTheory.polyVecCoeffLinearMap`,
  `PaperLib.InformationTheory.polyVecCoeff_inj`, `PaperLib.InformationTheory.polyVec_ext_coeff`.
* `PaperLib.InformationTheory.polyVecTrunc`, `PaperLib.InformationTheory.polyVecTruncLinearMap`,
  `PaperLib.InformationTheory.polyVecCoeff_polyVecTrunc`,
  `PaperLib.InformationTheory.polyVecTrunc_X_mul_succ`,
  `PaperLib.InformationTheory.polyVecTrunc_split`,
  `PaperLib.InformationTheory.polyVecTrunc_trunc`.
* `PaperLib.InformationTheory.polyVecSupport`, `PaperLib.InformationTheory.polyVecWeight`,
  `PaperLib.InformationTheory.polyVecWeight_eq_sum_card_support`,
  `PaperLib.InformationTheory.polyVecWeight_eq_sum_hammingNorm`,
  `PaperLib.InformationTheory.polyVecWeight_polyVecTrunc_succ`,
  `PaperLib.InformationTheory.polyVecWeight_X_mul`,
  `PaperLib.InformationTheory.polyVecWeight_eq_zero_iff`,
  `PaperLib.InformationTheory.polyVecWeight_monomialEquiv`.
* `PaperLib.InformationTheory.polyVecNatDegree`, `PaperLib.InformationTheory.polyVecDegree`,
  `PaperLib.InformationTheory.leadingCoeffVec`,
  `PaperLib.InformationTheory.polyVecCoeff_eq_zero_of_natDegree_lt`,
  `PaperLib.InformationTheory.leadingCoeffVec_ne_zero_iff`,
  `PaperLib.InformationTheory.polyVecNatDegree_eq_iff_polyVecWeight_slice`.
* `PaperLib.InformationTheory.submoduleTrunc`, `PaperLib.InformationTheory.evalZeroSubmodule`,
  `PaperLib.InformationTheory.finrank_submoduleTrunc_zero_zero_eq_finrank_evalZeroSubmodule`.
* `PaperLib.InformationTheory.IsConvGenMatrix`, `PaperLib.InformationTheory.convRank`,
  `PaperLib.InformationTheory.IsConvGenMatrix.convRank_eq`,
  `PaperLib.InformationTheory.exists_isConvGenMatrix`.
-/

public section

noncomputable section

open Polynomial TauCeti

namespace PaperLib.InformationTheory

/-! ### Coefficient vectors -/

section Coeff

variable {R ι : Type*}

section Semiring

variable [Semiring R]

/-- The degree-`i` coefficient vector of a polynomial vector `c : ι → R[X]`. -/
@[expose]
def polyVecCoeff (c : ι → R[X]) (i : ℕ) : ι → R :=
  fun ℓ ↦ (c ℓ).coeff i

/-- Definitional unfolding of `polyVecCoeff`. -/
theorem polyVecCoeff_def (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff c i = fun ℓ ↦ (c ℓ).coeff i := rfl

theorem polyVecCoeff_apply (c : ι → R[X]) (i : ℕ) (ℓ : ι) :
    polyVecCoeff c i ℓ = (c ℓ).coeff i := rfl

@[simp]
theorem polyVecCoeff_zero (i : ℕ) : polyVecCoeff (0 : ι → R[X]) i = 0 := by
  ext ℓ; simp [polyVecCoeff_apply]

@[simp]
theorem polyVecCoeff_add (c d : ι → R[X]) (i : ℕ) :
    polyVecCoeff (c + d) i = polyVecCoeff c i + polyVecCoeff d i := by
  ext ℓ; simp [polyVecCoeff_apply]

@[simp]
theorem polyVecCoeff_smul {S : Type*} [SMulZeroClass S R] (s : S) (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff (s • c) i = s • polyVecCoeff c i := by
  ext ℓ; simp [polyVecCoeff_apply]

@[simp]
theorem polyVecCoeff_C_smul (r : R) (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff (Polynomial.C r • c) i = r • polyVecCoeff c i := by
  ext ℓ; simp [polyVecCoeff_apply]

@[simp]
theorem polyVecCoeff_X_mul (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff ((Polynomial.X : R[X]) • c) i = if i = 0 then 0 else polyVecCoeff c (i - 1) := by
  ext ℓ; cases i <;> simp [polyVecCoeff_apply]

theorem polyVecCoeff_X_mul_zero (c : ι → R[X]) :
    polyVecCoeff ((Polynomial.X : R[X]) • c) 0 = 0 := by simp

theorem polyVecCoeff_X_mul_succ (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff ((Polynomial.X : R[X]) • c) (i + 1) = polyVecCoeff c i := by simp

@[simp]
theorem polyVecCoeff_X_pow_mul (k : ℕ) (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff ((Polynomial.X : R[X]) ^ k • c) i =
      if i < k then 0 else polyVecCoeff c (i - k) := by
  ext ℓ
  by_cases hik : i < k <;> simp [polyVecCoeff_apply, hik, coeff_X_pow_mul']

theorem polyVecCoeff_X_pow_mul_add (k : ℕ) (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff ((Polynomial.X : R[X]) ^ k • c) (i + k) = polyVecCoeff c i := by simp

/-- Two polynomial vectors with the same coefficient vectors at every degree are equal. -/
theorem polyVec_ext_coeff {c d : ι → R[X]} (h : ∀ i, polyVecCoeff c i = polyVecCoeff d i) :
    c = d := by
  ext ℓ i; exact congr_fun (h i) ℓ

/-- Extracting all degree-`i` coefficient vectors is injective on polynomial vectors. -/
theorem polyVecCoeff_inj : Function.Injective (polyVecCoeff (R := R) (ι := ι)) :=
  fun _ _ h ↦ polyVec_ext_coeff (congr_fun h)

@[simp]
theorem polyVecCoeff_inj_iff {c d : ι → R[X]} : polyVecCoeff c = polyVecCoeff d ↔ c = d :=
  polyVecCoeff_inj.eq_iff

variable (R ι) in
/-- Degree-`i` coefficient extraction as an `R`-linear map `(ι → R[X]) →ₗ[R] (ι → R)`. -/
@[expose]
def polyVecCoeffLinearMap (i : ℕ) : (ι → R[X]) →ₗ[R] (ι → R) where
  toFun c := polyVecCoeff c i
  map_add' c d := polyVecCoeff_add c d i
  map_smul' r c := polyVecCoeff_smul r c i

@[simp]
theorem polyVecCoeffLinearMap_apply (i : ℕ) (c : ι → R[X]) :
    polyVecCoeffLinearMap R ι i c = polyVecCoeff c i := rfl

end Semiring

section Ring

variable [Ring R]

@[simp]
theorem polyVecCoeff_neg (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff (-c) i = -polyVecCoeff c i := by
  ext ℓ; simp [polyVecCoeff_apply]

@[simp]
theorem polyVecCoeff_sub (c d : ι → R[X]) (i : ℕ) :
    polyVecCoeff (c - d) i = polyVecCoeff c i - polyVecCoeff d i := by
  ext ℓ; simp [polyVecCoeff_apply]

end Ring

end Coeff

/-! ### Interval truncations -/

section Trunc

variable {R ι : Type*}

section Semiring

variable [Semiring R]

/-- The degree-interval truncation `c_{[h, j]}` retaining degrees `i ∈ [h, j]`. -/
@[expose]
def polyVecTrunc (c : ι → R[X]) (h j : ℕ) : ι → R[X] :=
  fun ℓ ↦ ∑ i ∈ Finset.Icc h j, Polynomial.monomial i ((c ℓ).coeff i)

/-- Definitional unfolding of `polyVecTrunc`. -/
theorem polyVecTrunc_def (c : ι → R[X]) (h j : ℕ) :
    polyVecTrunc c h j = fun ℓ ↦ ∑ i ∈ Finset.Icc h j, Polynomial.monomial i ((c ℓ).coeff i) :=
  rfl

theorem polyVecTrunc_apply (c : ι → R[X]) (h j : ℕ) (ℓ : ι) :
    polyVecTrunc c h j ℓ = ∑ i ∈ Finset.Icc h j, Polynomial.monomial i ((c ℓ).coeff i) :=
  rfl

@[simp]
theorem polyVecCoeff_polyVecTrunc (c : ι → R[X]) (h j i : ℕ) (ℓ : ι) :
    polyVecCoeff (polyVecTrunc c h j) i ℓ =
      if h ≤ i ∧ i ≤ j then polyVecCoeff c i ℓ else 0 := by
  rw [polyVecCoeff_apply, polyVecTrunc_apply, finsetSum_coeff]
  simp only [coeff_monomial, polyVecCoeff_apply]
  by_cases hi : i ∈ Finset.Icc h j
  · rw [Finset.sum_eq_single i]
    · simp [Finset.mem_Icc.mp hi]
    · intro k _ hki; simp [hki]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    · simp [Finset.mem_Icc.not.mp hi]
    · intro k hk; have hki : k ≠ i := fun h ↦ hi (h ▸ hk); simp [hki]

theorem polyVecCoeff_polyVecTrunc_eq (c : ι → R[X]) (h j i : ℕ) :
    polyVecCoeff (polyVecTrunc c h j) i = if h ≤ i ∧ i ≤ j then polyVecCoeff c i else 0 := by
  ext ℓ; rw [polyVecCoeff_polyVecTrunc]; split_ifs <;> rfl

@[simp]
theorem polyVecTrunc_zero (h j : ℕ) : polyVecTrunc (0 : ι → R[X]) h j = 0 := by
  apply polyVec_ext_coeff; intro i; ext ℓ; simp

@[simp]
theorem polyVecTrunc_of_lt (c : ι → R[X]) {h j : ℕ} (hjh : j < h) :
    polyVecTrunc c h j = 0 := by
  ext ℓ; simp [polyVecTrunc_apply, Finset.Icc_eq_empty_of_lt hjh]

@[simp]
theorem polyVecTrunc_add (c d : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (c + d) h j = polyVecTrunc c h j + polyVecTrunc d h j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_add, Pi.add_apply, polyVecCoeff_polyVecTrunc]
  split_ifs <;> simp

@[simp]
theorem polyVecTrunc_smul {S : Type*} [SMulZeroClass S R] (s : S) (c : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (s • c) h j = s • polyVecTrunc c h j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_smul, Pi.smul_apply, polyVecCoeff_polyVecTrunc]
  split_ifs <;> simp

@[simp]
theorem polyVecTrunc_C_smul (r : R) (c : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (Polynomial.C r • c) h j = Polynomial.C r • polyVecTrunc c h j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_C_smul, Pi.smul_apply, smul_eq_mul, polyVecCoeff_polyVecTrunc]
  split_ifs <;> simp

theorem polyVecTrunc_C_smul_eq (r : R) (c : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (Polynomial.C r • c) h j = r • polyVecTrunc c h j := by
  rw [polyVecTrunc_C_smul]
  ext ℓ
  simp [C_mul']

variable (R ι) in
/-- Interval truncation `c ↦ c_{[h, j]}` as an `R`-linear map `(ι → R[X]) →ₗ[R] (ι → R[X])`. -/
@[expose]
def polyVecTruncLinearMap (h j : ℕ) : (ι → R[X]) →ₗ[R] (ι → R[X]) where
  toFun c := polyVecTrunc c h j
  map_add' c d := polyVecTrunc_add c d h j
  map_smul' r c := polyVecTrunc_smul r c h j

@[simp]
theorem polyVecTruncLinearMap_apply (h j : ℕ) (c : ι → R[X]) :
    polyVecTruncLinearMap R ι h j c = polyVecTrunc c h j := rfl

/-- Shifting by `X` advances the prefix truncation window `[0, j]` to `[0, j + 1]`. -/
theorem polyVecTrunc_X_mul_succ (c : ι → R[X]) (j : ℕ) :
    polyVecTrunc ((Polynomial.X : R[X]) • c) 0 (j + 1) =
      (Polynomial.X : R[X]) • polyVecTrunc c 0 j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  cases i <;> simp

/-- Shifting by `X ^ k` advances `[0, j]` to `[0, j + k]`. -/
theorem polyVecTrunc_X_pow_mul_add (k : ℕ) (c : ι → R[X]) (j : ℕ) :
    polyVecTrunc ((Polynomial.X : R[X]) ^ k • c) 0 (j + k) =
      (Polynomial.X : R[X]) ^ k • polyVecTrunc c 0 j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_polyVecTrunc, Nat.zero_le, true_and, polyVecCoeff_X_pow_mul]
  by_cases hik : i < k <;> simp [hik]

/-- Splitting a prefix truncation `[0, i]` at an interior positive index `0 < h ≤ i`. -/
theorem polyVecTrunc_split (c : ι → R[X]) {h i : ℕ} (hh : 0 < h) (hi : h ≤ i) :
    polyVecTrunc c 0 i = polyVecTrunc c 0 (h - 1) + polyVecTrunc c h i := by
  apply polyVec_ext_coeff; intro m; ext ℓ
  simp only [polyVecCoeff_add, Pi.add_apply, polyVecCoeff_polyVecTrunc, Nat.zero_le, true_and]
  by_cases hm1 : m ≤ h - 1
  · simp [hm1, show ¬ (h ≤ m) by omega, show m ≤ i by omega]
  · simp [hm1, show h ≤ m by omega]

/-- Splitting an interval truncation `[a, j]` at `0 < h` with `a ≤ h ≤ j`. -/
theorem polyVecTrunc_split_of_le (c : ι → R[X]) {a h j : ℕ}
    (hh : 0 < h) (hah : a ≤ h) (hhj : h ≤ j) :
    polyVecTrunc c a j = polyVecTrunc c a (h - 1) + polyVecTrunc c h j := by
  apply polyVec_ext_coeff; intro m; ext ℓ
  simp only [polyVecCoeff_add, Pi.add_apply, polyVecCoeff_polyVecTrunc]
  by_cases hm1 : m ≤ h - 1
  · simp [hm1, show ¬ (h ≤ m) by omega, show m ≤ j by omega]
  · simp [hm1, show h ≤ m by omega, show a ≤ m by omega]

@[simp]
theorem polyVecTrunc_trunc (c : ι → R[X]) (h₁ j₁ h₂ j₂ : ℕ) :
    polyVecTrunc (polyVecTrunc c h₁ j₁) h₂ j₂ = polyVecTrunc c (max h₁ h₂) (min j₁ j₂) := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_polyVecTrunc, max_le_iff, le_min_iff]
  by_cases hA : h₂ ≤ i ∧ i ≤ j₂ <;> by_cases hB : h₁ ≤ i ∧ i ≤ j₁ <;> simp [hA, hB]
  tauto

theorem polyVecTrunc_trunc_of_le (c : ι → R[X]) {h₁ j₁ h₂ j₂ : ℕ} (hh : h₁ ≤ h₂) (hj : j₂ ≤ j₁) :
    polyVecTrunc (polyVecTrunc c h₁ j₁) h₂ j₂ = polyVecTrunc c h₂ j₂ := by
  simp [max_eq_right hh, min_eq_right hj]

/-- Each coordinate of `polyVecTrunc c h j` has `natDegree ≤ j`. -/
theorem natDegree_polyVecTrunc_le (c : ι → R[X]) (h j : ℕ) (ℓ : ι) :
    (polyVecTrunc c h j ℓ).natDegree ≤ j := by
  rw [polyVecTrunc_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  exact (natDegree_monomial_le _).trans (Finset.mem_Icc.mp hi).2

/-- Prefix truncation `[0, j]` is the identity when every coordinate has `natDegree ≤ j`. -/
theorem polyVecTrunc_eq_self_of_forall_natDegree_le {c : ι → R[X]} {j : ℕ}
    (hc : ∀ ℓ, (c ℓ).natDegree ≤ j) : polyVecTrunc c 0 j = c := by
  funext ℓ
  have hIcc : Finset.Icc 0 j = Finset.range (j + 1) := by ext k; simp
  rw [polyVecTrunc_apply, hIcc]
  exact (as_sum_range' (c ℓ) (j + 1) (Nat.lt_succ_of_le (hc ℓ))).symm

end Semiring

section Ring

variable [Ring R]

@[simp]
theorem polyVecTrunc_neg (c : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (-c) h j = -polyVecTrunc c h j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_neg, Pi.neg_apply, polyVecCoeff_polyVecTrunc]
  split_ifs <;> simp

@[simp]
theorem polyVecTrunc_sub (c d : ι → R[X]) (h j : ℕ) :
    polyVecTrunc (c - d) h j = polyVecTrunc c h j - polyVecTrunc d h j := by
  apply polyVec_ext_coeff; intro i; ext ℓ
  simp only [polyVecCoeff_sub, Pi.sub_apply, polyVecCoeff_polyVecTrunc]
  split_ifs <;> simp

end Ring

end Trunc

/-! ### Support and polynomial-vector weight -/

section SupportAndWeight

variable {R ι : Type*}

section Semiring

variable [Semiring R]

/-- The support of a polynomial vector `c : ι → R[X]` as the set of `(ℓ, i)` with
`(c ℓ).coeff i ≠ 0`. -/
@[expose]
def polyVecSupport (c : ι → R[X]) : Set (ι × ℕ) :=
  { p | (c p.1).coeff p.2 ≠ 0 }

/-- Definitional unfolding of `polyVecSupport`. -/
theorem polyVecSupport_def (c : ι → R[X]) :
    polyVecSupport c = { p | (c p.1).coeff p.2 ≠ 0 } := rfl

@[simp]
theorem mem_polyVecSupport_iff (c : ι → R[X]) (p : ι × ℕ) :
    p ∈ polyVecSupport c ↔ (c p.1).coeff p.2 ≠ 0 := Iff.rfl

@[simp]
theorem polyVecSupport_zero : polyVecSupport (0 : ι → R[X]) = ∅ := by ext p; simp

@[simp]
theorem polyVecSupport_eq_empty_iff {c : ι → R[X]} : polyVecSupport c = ∅ ↔ c = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ polyVec_ext_coeff fun i ↦ funext fun ℓ ↦ not_not.mp (h (ℓ, i)),
    fun h p hp ↦ by simp [h] at hp⟩

/-- On a finite coordinate type `ι`, every polynomial vector has finite support. -/
theorem polyVecSupport_finite [Finite ι] (c : ι → R[X]) : (polyVecSupport c).Finite := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Set.Finite.subset (Set.finite_univ.prod
    (Finset.univ.biUnion fun ℓ ↦ (c ℓ).support).finite_toSet) ?_
  rintro ⟨ℓ, i⟩ hli
  exact ⟨Set.mem_univ ℓ, Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, mem_support_iff.mpr hli⟩)⟩

/-- The total weight (number of nonzero polynomial coefficients across all coordinates) of `c`. -/
@[expose]
def polyVecWeight (c : ι → R[X]) : ℕ :=
  (polyVecSupport c).ncard

/-- Definitional unfolding of `polyVecWeight`. -/
theorem polyVecWeight_def (c : ι → R[X]) :
    polyVecWeight c = (polyVecSupport c).ncard := rfl

@[simp]
theorem polyVecWeight_zero :
    polyVecWeight (0 : ι → R[X]) = 0 := by simp [polyVecWeight_def]

@[simp]
theorem polyVecWeight_eq_zero_iff [Finite ι] {c : ι → R[X]} :
    polyVecWeight c = 0 ↔ c = 0 := by
  rw [polyVecWeight_def, Set.ncard_eq_zero (polyVecSupport_finite c),
    polyVecSupport_eq_empty_iff]

theorem polyVecWeight_pos_iff [Finite ι] {c : ι → R[X]} :
    0 < polyVecWeight c ↔ c ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, polyVecWeight_eq_zero_iff]

/-- The weight of `c` equals the sum of the support cardinalities of its coordinates. -/
theorem polyVecWeight_eq_sum_card_support [Fintype ι] (c : ι → R[X]) :
    polyVecWeight c = ∑ ℓ, (c ℓ).support.card := by
  classical
  let S : Finset (ι × ℕ) := Finset.univ.biUnion fun ℓ ↦ (c ℓ).support.image (Prod.mk ℓ)
  have hS : (S : Set (ι × ℕ)) = polyVecSupport c := by
    ext ⟨ℓ, i⟩
    simp only [S, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, mem_support_iff,
      Prod.mk.injEq, mem_polyVecSupport_iff]
    exact ⟨fun ⟨ℓ', i', hne, h1, h2⟩ ↦ h1 ▸ h2 ▸ hne, fun hne ↦ ⟨ℓ, i, hne, rfl, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι)
      fun ℓ ↦ (c ℓ).support.image (Prod.mk ℓ) := by
    intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨ℓ, i⟩ h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, ha1⟩
    rcases h2 with ⟨_, _, ha2⟩
    exact hne ((Prod.mk.inj ha1).1.trans (Prod.mk.inj ha2).1.symm)
  rw [polyVecWeight_def, ← hS, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ℓ _ ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2

/-- The weight of `c` equals the sum of Hamming weights of its coefficient slices `polyVecCoeff c i`
over any range `Finset.range N` strictly above all coordinate `natDegree`s. -/
theorem polyVecWeight_eq_sum_hammingNorm [Fintype ι] [DecidableEq R]
    {c : ι → R[X]} {N : ℕ} (hN : ∀ ℓ, (c ℓ).natDegree < N) :
    polyVecWeight c = ∑ i ∈ Finset.range N, hammingNorm (polyVecCoeff c i) := by
  rw [polyVecWeight_eq_sum_card_support]
  have hsupp : ∀ ℓ, (c ℓ).support = (Finset.range N).filter fun i ↦ (c ℓ).coeff i ≠ 0 := by
    intro ℓ; ext i
    simp only [mem_support_iff, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨lt_of_le_of_lt (le_natDegree_of_ne_zero hi) (hN ℓ), hi⟩, fun h ↦ h.2⟩
  simp_rw [hsupp, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [polyVecCoeff_apply, ne_eq]
  by_cases h : (c ℓ).coeff i = 0 <;> simp [h]

/-- The weight of `polyVecTrunc c 0 j` is the sum of slice Hamming weights for `0 ≤ i ≤ j`. -/
theorem polyVecWeight_polyVecTrunc_zero [Fintype ι] [DecidableEq R] (c : ι → R[X]) (j : ℕ) :
    polyVecWeight (polyVecTrunc c 0 j) =
      ∑ i ∈ Finset.range (j + 1), hammingNorm (polyVecCoeff c i) := by
  rw [polyVecWeight_eq_sum_hammingNorm (N := j + 1) fun ℓ ↦
    Nat.lt_succ_of_le (natDegree_polyVecTrunc_le c 0 j ℓ)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1; ext ℓ; simp [hij]

/-- The weight of a singleton slice `polyVecTrunc c j j` equals `hammingNorm (polyVecCoeff c j)`. -/
theorem polyVecWeight_polyVecTrunc_singleton [Fintype ι] [DecidableEq R]
    (c : ι → R[X]) (j : ℕ) :
    polyVecWeight (polyVecTrunc c j j) = hammingNorm (polyVecCoeff c j) := by
  rw [polyVecWeight_eq_sum_hammingNorm (N := j + 1) fun ℓ ↦
    Nat.lt_succ_of_le (natDegree_polyVecTrunc_le c j j ℓ)]
  rw [Finset.sum_eq_single j]
  · congr 1; ext ℓ; simp
  · intro i _ hij
    have hzero : polyVecCoeff (polyVecTrunc c j j) i = 0 := by
      ext ℓ; simp only [polyVecCoeff_polyVecTrunc]
      split_ifs with h
      · exact absurd (le_antisymm h.2 h.1) hij
      · rfl
    rw [hzero, hammingNorm_zero]
  · intro hnj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnj

/-- Extending a prefix truncation from `[0, j]` to `[0, j + 1]` adds the weight of the
`j + 1` slice. -/
theorem polyVecWeight_polyVecTrunc_succ [Finite ι] (c : ι → R[X]) (j : ℕ) :
    polyVecWeight (polyVecTrunc c 0 (j + 1)) =
      polyVecWeight (polyVecTrunc c 0 j) + polyVecWeight (polyVecTrunc c (j + 1) (j + 1)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [polyVecWeight_polyVecTrunc_zero, polyVecWeight_polyVecTrunc_zero,
    polyVecWeight_polyVecTrunc_singleton, Finset.sum_range_succ]

@[simp]
theorem polyVecWeight_X_mul [Finite ι] (c : ι → R[X]) :
    polyVecWeight ((Polynomial.X : R[X]) • c) = polyVecWeight c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [polyVecWeight_eq_sum_card_support ((Polynomial.X : R[X]) • c),
    polyVecWeight_eq_sum_card_support c]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let s : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hsupp : ((Polynomial.X : R[X]) * c ℓ).support = (c ℓ).support.map s := by
    ext i; cases i with | zero => simp [s] | succ k => simp [s]
  simp only [Pi.smul_apply, smul_eq_mul, hsupp, Finset.card_map]

@[simp]
theorem polyVecWeight_X_pow_mul [Finite ι] (k : ℕ) (c : ι → R[X]) :
    polyVecWeight ((Polynomial.X : R[X]) ^ k • c) = polyVecWeight c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, polyVecWeight_X_mul, ih]

end Semiring

section Ring

variable [Ring R] [Finite ι]

@[simp]
theorem polyVecWeight_neg (c : ι → R[X]) : polyVecWeight (-c) = polyVecWeight c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simp [polyVecWeight_eq_sum_card_support]

/-- Subadditivity of polynomial-vector weight. -/
theorem polyVecWeight_add_le (c d : ι → R[X]) :
    polyVecWeight (c + d) ≤ polyVecWeight c + polyVecWeight d := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [polyVecWeight_eq_sum_card_support (c + d), polyVecWeight_eq_sum_card_support c,
    polyVecWeight_eq_sum_card_support d, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact (Finset.card_le_card (support_add (p := c ℓ) (q := d ℓ))).trans
    (Finset.card_union_le _ _)

end Ring

section CommSemiring

variable [CommSemiring R]

/-- Scalar monomial equivalence commutes with extracting degree-`i` coefficient vectors. -/
theorem polyVecCoeff_monomialEquiv {κ : Type*} (u : ι → Rˣ) (e : ι ≃ κ)
    (c : ι → R[X]) (i : ℕ) :
    polyVecCoeff (monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) e c) i =
      monomialEquiv u e (polyVecCoeff c i) := by
  ext j; simp [polyVecCoeff_apply]

/-- Monomial transformations in `(ι → Rˣ) × (ι ≃ κ)` preserve `polyVecWeight`. -/
theorem polyVecWeight_monomialEquiv_congr {κ : Type*} [Finite ι] [Finite κ]
    (u : ι → Rˣ) (e : ι ≃ κ) (c : ι → R[X]) :
    polyVecWeight (monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) e c) =
      polyVecWeight c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  let N := (Finset.univ.sup fun ℓ ↦ (c ℓ).natDegree) + 1
  have hN1 : ∀ ℓ, (c ℓ).natDegree < N := fun ℓ ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ℓ ↦ (c ℓ).natDegree) (Finset.mem_univ ℓ))
  have hN2 : ∀ j, (monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) e c j).natDegree < N := by
    intro j
    simp only [monomialEquiv_apply, Function.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (hN1 (e.symm j))
  rw [polyVecWeight_eq_sum_hammingNorm hN2, polyVecWeight_eq_sum_hammingNorm hN1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyVecCoeff_monomialEquiv, hammingNorm_monomialEquiv]

/-- Monomial transformations in `(ι → Rˣ) × Equiv.Perm ι` preserve `polyVecWeight`. -/
@[simp]
theorem polyVecWeight_monomialEquiv [Finite ι]
    (u : ι → Rˣ) (e : Equiv.Perm ι) (c : ι → R[X]) :
    polyVecWeight (monomialEquiv (Units.map (Polynomial.C : R →+* R[X]) ∘ u) e c) =
      polyVecWeight c :=
  polyVecWeight_monomialEquiv_congr u e c

end CommSemiring

end SupportAndWeight

/-! ### Polynomial vector degree and leading coefficient vector -/

section Degree

variable {R ι : Type*} [Semiring R] [Fintype ι]

/-- The natural degree of a polynomial vector `c : ι → R[X]`, defined as the supremum of the
coordinate `natDegree`s. -/
@[expose]
def polyVecNatDegree (c : ι → R[X]) : ℕ :=
  Finset.univ.sup fun ℓ ↦ (c ℓ).natDegree

/-- Definitional unfolding of `polyVecNatDegree`. -/
theorem polyVecNatDegree_def (c : ι → R[X]) :
    polyVecNatDegree c = Finset.univ.sup fun ℓ ↦ (c ℓ).natDegree := rfl

@[simp]
theorem polyVecNatDegree_zero : polyVecNatDegree (0 : ι → R[X]) = 0 := by
  simp [polyVecNatDegree_def]

/-- Every coordinate's `natDegree` is bounded above by `polyVecNatDegree c`. -/
theorem natDegree_le_polyVecNatDegree (c : ι → R[X]) (ℓ : ι) :
    (c ℓ).natDegree ≤ polyVecNatDegree c :=
  Finset.le_sup (f := fun ℓ ↦ (c ℓ).natDegree) (Finset.mem_univ ℓ)

theorem polyVecNatDegree_le_iff {c : ι → R[X]} {d : ℕ} :
    polyVecNatDegree c ≤ d ↔ ∀ ℓ, (c ℓ).natDegree ≤ d := by
  simp [polyVecNatDegree_def]

/-- Prefix truncation `[0, j]` stabilizes on `c` once `polyVecNatDegree c ≤ j`. -/
theorem polyVecTrunc_eq_self_of_natDegree_le {c : ι → R[X]} {j : ℕ}
    (hc : polyVecNatDegree c ≤ j) : polyVecTrunc c 0 j = c :=
  polyVecTrunc_eq_self_of_forall_natDegree_le (polyVecNatDegree_le_iff.mp hc)

/-- The `WithBot ℕ`-valued degree of a polynomial vector `c : ι → R[X]`. -/
@[expose]
def polyVecDegree (c : ι → R[X]) : WithBot ℕ :=
  Finset.univ.sup fun ℓ ↦ (c ℓ).degree

/-- Definitional unfolding of `polyVecDegree`. -/
theorem polyVecDegree_def (c : ι → R[X]) :
    polyVecDegree c = Finset.univ.sup fun ℓ ↦ (c ℓ).degree := rfl

@[simp]
theorem polyVecDegree_zero : polyVecDegree (0 : ι → R[X]) = ⊥ := by
  simp [polyVecDegree_def]

/-- Every coordinate's `degree` is bounded above by `polyVecDegree c`. -/
theorem degree_le_polyVecDegree (c : ι → R[X]) (ℓ : ι) :
    (c ℓ).degree ≤ polyVecDegree c :=
  Finset.le_sup (f := fun ℓ ↦ (c ℓ).degree) (Finset.mem_univ ℓ)

theorem polyVecDegree_le_iff {c : ι → R[X]} {d : WithBot ℕ} :
    polyVecDegree c ≤ d ↔ ∀ ℓ, (c ℓ).degree ≤ d := by
  simp [polyVecDegree_def]

@[simp]
theorem polyVecDegree_eq_bot_iff {c : ι → R[X]} : polyVecDegree c = ⊥ ↔ c = 0 := by
  rw [← le_bot_iff, polyVecDegree_le_iff]
  simp [funext_iff]

/-- For a nonzero polynomial vector `c`, `polyVecDegree c` coerces from `polyVecNatDegree c`. -/
theorem polyVecDegree_eq_natCast_of_ne_zero {c : ι → R[X]} (hc : c ≠ 0) :
    polyVecDegree c = (polyVecNatDegree c : WithBot ℕ) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
    exact hc (funext fun ℓ ↦ isEmptyElim ℓ)
  obtain ⟨ℓ₀, -, hℓ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun ℓ ↦ (c ℓ).degree
  have hcℓ₀ : c ℓ₀ ≠ 0 := by
    intro h0
    exact hc (polyVecDegree_eq_bot_iff.mp (by rw [polyVecDegree_def, hℓ₀, h0, degree_zero]))
  have hnat : polyVecNatDegree c = (c ℓ₀).natDegree := by
    apply le_antisymm
    · rw [polyVecNatDegree_le_iff]
      intro ℓ
      by_cases hℓ : c ℓ = 0
      · simp [hℓ]
      · have hdeg : (c ℓ).degree ≤ (c ℓ₀).degree := hℓ₀ ▸ degree_le_polyVecDegree c ℓ
        rwa [degree_eq_natDegree hℓ, degree_eq_natDegree hcℓ₀, Nat.cast_le] at hdeg
    · exact natDegree_le_polyVecNatDegree c ℓ₀
  rw [polyVecDegree_def, hℓ₀, degree_eq_natDegree hcℓ₀, hnat]

/-- The leading-coefficient vector of `c`, given by `polyVecCoeff c (polyVecNatDegree c)`. -/
@[expose]
def leadingCoeffVec (c : ι → R[X]) : ι → R :=
  polyVecCoeff c (polyVecNatDegree c)

/-- Definitional unfolding of `leadingCoeffVec`. -/
theorem leadingCoeffVec_def (c : ι → R[X]) :
    leadingCoeffVec c = polyVecCoeff c (polyVecNatDegree c) := rfl

@[simp]
theorem leadingCoeffVec_zero : leadingCoeffVec (0 : ι → R[X]) = 0 := by
  simp [leadingCoeffVec_def]

/-- Every coefficient slice strictly above `polyVecNatDegree c` vanishes. -/
theorem polyVecCoeff_eq_zero_of_natDegree_lt {c : ι → R[X]} {i : ℕ}
    (hi : polyVecNatDegree c < i) : polyVecCoeff c i = 0 := by
  ext ℓ
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_polyVecNatDegree c ℓ) hi)

/-- The leading-coefficient vector of `c` is nonzero if and only if `c` is nonzero. -/
theorem leadingCoeffVec_ne_zero_iff {c : ι → R[X]} : leadingCoeffVec c ≠ 0 ↔ c ≠ 0 := by
  constructor
  · intro h hc; subst hc; exact h leadingCoeffVec_zero
  · intro hc
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
      exact hc (funext fun ℓ ↦ isEmptyElim ℓ)
    obtain ⟨ℓ₁, -, hℓ₁⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun ℓ ↦ (c ℓ).natDegree
    by_cases hcℓ₁ : c ℓ₁ = 0
    · have hd0 : polyVecNatDegree c = 0 := by rw [polyVecNatDegree_def, hℓ₁, hcℓ₁, natDegree_zero]
      obtain ⟨ℓ₀, hcℓ₀⟩ := Function.ne_iff.mp hc
      have hdeg0 : (c ℓ₀).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (hd0 ▸ natDegree_le_polyVecNatDegree c ℓ₀)
      intro hzero
      have hentry := congr_fun hzero ℓ₀
      rw [leadingCoeffVec_def, polyVecCoeff_apply, hd0, ← hdeg0] at hentry
      exact hcℓ₀ (leadingCoeff_eq_zero.mp hentry)
    · intro hzero
      have hentry := congr_fun hzero ℓ₁
      rw [leadingCoeffVec_def, polyVecCoeff_apply, polyVecNatDegree_def, hℓ₁] at hentry
      exact hcℓ₁ (leadingCoeff_eq_zero.mp hentry)

@[simp]
theorem leadingCoeffVec_eq_zero_iff {c : ι → R[X]} : leadingCoeffVec c = 0 ↔ c = 0 :=
  not_iff_not.mp leadingCoeffVec_ne_zero_iff

/-- Characterization of `polyVecNatDegree c ≤ d` via vanishing of higher singleton slices. -/
theorem polyVecNatDegree_le_iff_polyVecWeight_slice (c : ι → R[X]) (d : ℕ) :
    polyVecNatDegree c ≤ d ↔ ∀ i, d < i → polyVecWeight (polyVecTrunc c i i) = 0 := by
  classical
  rw [polyVecNatDegree_le_iff]
  simp_rw [polyVecWeight_polyVecTrunc_singleton, hammingNorm_eq_zero, funext_iff,
    polyVecCoeff_apply, Pi.zero_apply]
  exact ⟨fun hc i hi ℓ ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hc ℓ) hi),
    fun h ℓ ↦ natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ h i hi ℓ⟩

/-- Characterization of `polyVecNatDegree c = d` via singleton slice weights. -/
theorem polyVecNatDegree_eq_iff_polyVecWeight_slice (c : ι → R[X]) (d : ℕ) :
    polyVecNatDegree c = d ↔
      (d = 0 ∨ polyVecWeight (polyVecTrunc c d d) ≠ 0) ∧
        ∀ i, d < i → polyVecWeight (polyVecTrunc c i i) = 0 := by
  classical
  constructor
  · rintro rfl
    refine ⟨?_, (polyVecNatDegree_le_iff_polyVecWeight_slice c _).mp le_rfl⟩
    by_cases hc : c = 0
    · left; simp [hc]
    · right
      rw [polyVecWeight_polyVecTrunc_singleton, ne_eq, hammingNorm_eq_zero]
      exact leadingCoeffVec_ne_zero_iff.mpr hc
  · rintro ⟨hd0 | hwd, hhi⟩
    · subst hd0
      exact Nat.eq_zero_of_le_zero ((polyVecNatDegree_le_iff_polyVecWeight_slice c 0).mpr hhi)
    · have hle : polyVecNatDegree c ≤ d :=
        (polyVecNatDegree_le_iff_polyVecWeight_slice c d).mpr hhi
      have hge : d ≤ polyVecNatDegree c := by
        by_contra hlt
        rw [polyVecWeight_polyVecTrunc_singleton,
          polyVecCoeff_eq_zero_of_natDegree_lt (lt_of_not_ge hlt), hammingNorm_zero] at hwd
        exact hwd rfl
      exact le_antisymm hle hge

/-- For a nonzero polynomial vector `c`, `polyVecNatDegree c = d` iff the `d`-slice has nonzero
weight and all higher singleton slices have zero weight. -/
theorem polyVecNatDegree_eq_iff_polyVecWeight_slice_of_ne_zero
    {c : ι → R[X]} (hc : c ≠ 0) (d : ℕ) :
    polyVecNatDegree c = d ↔
      polyVecWeight (polyVecTrunc c d d) ≠ 0 ∧
        ∀ i, d < i → polyVecWeight (polyVecTrunc c i i) = 0 := by
  classical
  constructor
  · rintro rfl
    refine ⟨?_, (polyVecNatDegree_le_iff_polyVecWeight_slice c _).mp le_rfl⟩
    rw [polyVecWeight_polyVecTrunc_singleton, ne_eq, hammingNorm_eq_zero]
    exact leadingCoeffVec_ne_zero_iff.mpr hc
  · rintro ⟨hwd, hhi⟩
    exact (polyVecNatDegree_eq_iff_polyVecWeight_slice c d).mpr ⟨Or.inr hwd, hhi⟩

/-- Characterization of `polyVecDegree c = d` for `d : ℕ` via singleton slice weights. -/
theorem polyVecDegree_eq_natCast_iff_polyVecWeight_slice
    (c : ι → R[X]) (d : ℕ) :
    polyVecDegree c = (d : WithBot ℕ) ↔
      polyVecWeight (polyVecTrunc c d d) ≠ 0 ∧
        ∀ i, d < i → polyVecWeight (polyVecTrunc c i i) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [polyVecDegree_eq_natCast_of_ne_zero hc, Nat.cast_inj,
      polyVecNatDegree_eq_iff_polyVecWeight_slice_of_ne_zero hc d]

end Degree

/-! ### Subspace truncations -/

section SubspaceTrunc

variable {R ι : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The `R`-submodule obtained by truncating every polynomial vector in `V` to degrees `[h, j]`. -/
@[expose]
def submoduleTrunc (V : Submodule R[X] (ι → R[X])) (h j : ℕ) : Submodule R (ι → R[X]) :=
  (V.restrictScalars R).map (polyVecTruncLinearMap R ι h j)

/-- Definitional unfolding of `submoduleTrunc`. -/
theorem submoduleTrunc_def (V : Submodule R[X] (ι → R[X])) (h j : ℕ) :
    submoduleTrunc V h j = (V.restrictScalars R).map (polyVecTruncLinearMap R ι h j) := rfl

theorem mem_submoduleTrunc_iff {V : Submodule R[X] (ι → R[X])} {h j : ℕ} {x : ι → R[X]} :
    x ∈ submoduleTrunc V h j ↔ ∃ c ∈ V, polyVecTrunc c h j = x := Iff.rfl

@[simp]
theorem submoduleTrunc_bot (h j : ℕ) :
    submoduleTrunc (⊥ : Submodule R[X] (ι → R[X])) h j = ⊥ := by simp [submoduleTrunc_def]

/-- Submodule truncation is monotone with respect to inclusion of submodules. -/
theorem submoduleTrunc_mono {V W : Submodule R[X] (ι → R[X])} (hVW : V ≤ W) (h j : ℕ) :
    submoduleTrunc V h j ≤ submoduleTrunc W h j := Submodule.map_mono hVW

/-- The `R`-submodule of degree-`0` coefficient vectors of elements of `V`. -/
@[expose]
def evalZeroSubmodule (V : Submodule R[X] (ι → R[X])) : Submodule R (ι → R) :=
  (V.restrictScalars R).map (polyVecCoeffLinearMap R ι 0)

/-- Definitional unfolding of `evalZeroSubmodule`. -/
theorem evalZeroSubmodule_def (V : Submodule R[X] (ι → R[X])) :
    evalZeroSubmodule V = (V.restrictScalars R).map (polyVecCoeffLinearMap R ι 0) := rfl

theorem mem_evalZeroSubmodule_iff {V : Submodule R[X] (ι → R[X])} {v : ι → R} :
    v ∈ evalZeroSubmodule V ↔ ∃ c ∈ V, polyVecCoeff c 0 = v := Iff.rfl

@[simp]
theorem evalZeroSubmodule_bot :
    evalZeroSubmodule (⊥ : Submodule R[X] (ι → R[X])) = ⊥ := by simp [evalZeroSubmodule_def]

/-- Degree-`0` evaluation submodule is monotone with respect to inclusion of submodules. -/
theorem evalZeroSubmodule_mono {V W : Submodule R[X] (ι → R[X])} (hVW : V ≤ W) :
    evalZeroSubmodule V ≤ evalZeroSubmodule W := Submodule.map_mono hVW

end CommSemiring

section Field

private def constPolyVecLinearMap (F ι : Type*) [Field F] : (ι → F) →ₗ[F] (ι → F[X]) where
  toFun v ℓ := Polynomial.C (v ℓ)
  map_add' u v := by ext ℓ; simp
  map_smul' r v := by ext ℓ; simp

private lemma constPolyVecLinearMap_polyVecCoeff_zero {F ι : Type*} [Field F] (c : ι → F[X]) :
    constPolyVecLinearMap F ι (polyVecCoeff c 0) = polyVecTrunc c 0 0 := by
  ext ℓ; simp [constPolyVecLinearMap, polyVecTrunc_apply, polyVecCoeff_apply]

private lemma polyVecCoeff_zero_constPolyVecLinearMap {F ι : Type*} [Field F] (v : ι → F) :
    polyVecCoeff (constPolyVecLinearMap F ι v) 0 = v := by
  ext ℓ; simp [constPolyVecLinearMap, polyVecCoeff_apply]

/-- Over a field `F`, the `[0, 0]` truncation of `V` and its degree-`0` evaluation submodule have
the same `F`-dimension. -/
theorem finrank_submoduleTrunc_zero_zero_eq_finrank_evalZeroSubmodule
    {F ι : Type*} [Field F] (V : Submodule F[X] (ι → F[X])) :
    Module.finrank F (submoduleTrunc V 0 0) = Module.finrank F (evalZeroSubmodule V) := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    ((polyVecCoeffLinearMap F ι 0).restrict (p := submoduleTrunc V 0 0)
      (q := evalZeroSubmodule V) fun _ ⟨c, hc, hcx⟩ ↦ by
        subst hcx
        refine ⟨c, hc, ?_⟩
        simp only [polyVecCoeffLinearMap_apply, polyVecTruncLinearMap_apply]
        ext ℓ; simp)
    ((constPolyVecLinearMap F ι).restrict (p := evalZeroSubmodule V)
      (q := submoduleTrunc V 0 0) fun _ ⟨c, hc, hcv⟩ ↦ by
        subst hcv
        exact ⟨c, hc, (constPolyVecLinearMap_polyVecCoeff_zero c).symm⟩)
    (LinearMap.ext fun v ↦ Subtype.ext (polyVecCoeff_zero_constPolyVecLinearMap v.1))
    (LinearMap.ext fun ⟨_, c, hc, rfl⟩ ↦
      Subtype.ext (by simp [constPolyVecLinearMap_polyVecCoeff_zero])))

end Field

end SubspaceTrunc

/-! ### Convolutional generator matrices and rank -/

section GeneratorMatrix

open Matrix

variable {F : Type*} [Field F]

/-- A matrix `G : Matrix (Fin k) (Fin n) F[X]` is a convolutional generator matrix for
`C : Submodule F[X] (Fin n → F[X])` when its rows are `F[X]`-linearly independent and span `C`. -/
@[expose]
def IsConvGenMatrix {k n : ℕ} (C : Submodule F[X] (Fin n → F[X]))
    (G : Matrix (Fin k) (Fin n) F[X]) : Prop :=
  LinearIndependent F[X] G.row ∧ Submodule.span F[X] (Set.range G.row) = C

/-- Definitional unfolding of `IsConvGenMatrix`. -/
theorem isConvGenMatrix_def {k n : ℕ} (C : Submodule F[X] (Fin n → F[X]))
    (G : Matrix (Fin k) (Fin n) F[X]) :
    IsConvGenMatrix C G ↔
      LinearIndependent F[X] G.row ∧ Submodule.span F[X] (Set.range G.row) = C := Iff.rfl

/-- The rows of a convolutional generator matrix are `F[X]`-linearly independent. -/
theorem IsConvGenMatrix.linearIndependent {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    LinearIndependent F[X] G.row := hG.1

/-- The rows of a convolutional generator matrix span `C` over `F[X]`. -/
theorem IsConvGenMatrix.span_row {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    Submodule.span F[X] (Set.range G.row) = C := hG.2

/-- Every row of a convolutional generator matrix belongs to `C`. -/
theorem IsConvGenMatrix.row_mem {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) (i : Fin k) :
    G.row i ∈ C := by
  rw [← hG.2]; exact Submodule.subset_span (Set.mem_range_self i)

theorem IsConvGenMatrix.mem_iff_exists_vecMul {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) (c : Fin n → F[X]) :
    c ∈ C ↔ ∃ u : Fin k → F[X], u ᵥ* G = c := by
  simp only [← hG.2, ← range_vecMulLinear, LinearMap.mem_range, Matrix.vecMulLinear_apply]

/-- The `F[X]`-basis of `C` formed by the rows of a convolutional generator matrix `G`. -/
def IsConvGenMatrix.basis {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    Module.Basis (Fin k) F[X] C :=
  (Module.Basis.span hG.1).map (LinearEquiv.ofEq _ _ hG.2)

@[simp]
theorem IsConvGenMatrix.coe_basis_apply {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) (i : Fin k) :
    (hG.basis i : Fin n → F[X]) = G.row i := by simp [IsConvGenMatrix.basis]

/-- The rank (dimension over `F[X]`) of a convolutional code `C : Submodule F[X] (Fin n → F[X])`. -/
@[expose]
def convRank {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : ℕ :=
  Module.finrank F[X] C

/-- Definitional unfolding of `convRank`. -/
theorem convRank_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convRank C = Module.finrank F[X] C := rfl

@[simp]
theorem convRank_bot (n : ℕ) : convRank (⊥ : Submodule F[X] (Fin n → F[X])) = 0 := by
  rw [convRank_def, finrank_bot]

/-- The rank of a convolutional code in `Fin n → F[X]` is at most `n`. -/
theorem convRank_le {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : convRank C ≤ n := by
  simpa [convRank_def] using Submodule.finrank_le C

/-- Any convolutional generator matrix `G : Matrix (Fin k) (Fin n) F[X]` for `C` has
`convRank C = k`. -/
theorem IsConvGenMatrix.convRank_eq {k n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : IsConvGenMatrix C G) :
    convRank C = k := by
  rw [convRank_def, Module.finrank_eq_card_basis hG.basis, Fintype.card_fin]

/-- Every convolutional code `C : Submodule F[X] (Fin n → F[X])` admits a convolutional generator
matrix with `convRank C` rows. -/
theorem exists_isConvGenMatrix {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    ∃ G : Matrix (Fin (convRank C)) (Fin n) F[X], IsConvGenMatrix C G := by
  obtain ⟨k, ⟨b⟩⟩ := C.nonempty_basis_of_pid (Pi.basisFun F[X] (Fin n))
  let G₀ : Matrix (Fin k) (Fin n) F[X] := Matrix.of fun i ↦ (b i : Fin n → F[X])
  have hG₀ : IsConvGenMatrix C G₀ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.row_of]
      exact b.linearIndependent.map' C.subtype C.ker_subtype
    · rw [Matrix.row_of]
      exact (Submodule.span_range_subtype_eq_top_iff C fun i ↦ (b i).2).1 b.span_eq
  obtain rfl : convRank C = k := hG₀.convRank_eq
  exact ⟨G₀, hG₀⟩

/-- Every convolutional code `C : Submodule F[X] (Fin n → F[X])` admits a convolutional generator
matrix for some row count `k : ℕ`. -/
theorem exists_fin_isConvGenMatrix {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    ∃ (k : ℕ) (G : Matrix (Fin k) (Fin n) F[X]), IsConvGenMatrix C G :=
  ⟨convRank C, exists_isConvGenMatrix C⟩

end GeneratorMatrix

/-! ### Non-vacuity witness: rate-1/2 convolutional code -/

section Witness

/-- Benchmark witness: over `ℚ`, the rate-`1 / 2` convolutional code generated by `![1, 1 + X]` has
generator matrix `![1, 1 + X]`, `convRank = 1`, `polyVecNatDegree = 1`, and `polyVecWeight = 3`. -/
private theorem exists_rateHalfConvCode_witness :
    ∃ (C : Submodule ℚ[X] (Fin 2 → ℚ[X])) (G : Matrix (Fin 1) (Fin 2) ℚ[X]),
      IsConvGenMatrix C G ∧ convRank C = 1 ∧
        polyVecNatDegree (G.row 0) = 1 ∧ polyVecWeight (G.row 0) = 3 := by
  let G : Matrix (Fin 1) (Fin 2) ℚ[X] := Matrix.of fun _ ↦ ![1, 1 + Polynomial.X]
  let C : Submodule ℚ[X] (Fin 2 → ℚ[X]) := Submodule.span ℚ[X] (Set.range G.row)
  have hli : LinearIndependent ℚ[X] G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i; fin_cases i
    exact by simpa [G] using congr_fun ha 0
  have hG : IsConvGenMatrix C G := ⟨hli, rfl⟩
  refine ⟨C, G, hG, hG.convRank_eq, ?_, ?_⟩
  · simp [polyVecNatDegree_def, G, Fin.univ_succ]
  · rw [polyVecWeight_eq_sum_card_support, Fin.sum_univ_two]
    have hrow0 : G.row 0 0 = 1 := rfl
    have hrow1 : G.row 0 1 = 1 + (Polynomial.X : ℚ[X]) := rfl
    have hsupp0 : (1 : ℚ[X]).support = {0} := by
      ext k; cases k <;> simp [coeff_one]
    have hsupp1 : (1 + (Polynomial.X : ℚ[X])).support = {0, 1} := by
      ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]
    rw [hrow0, hrow1, hsupp0, hsupp1, Finset.card_singleton, Finset.card_pair (by decide)]

end Witness

end PaperLib.InformationTheory
