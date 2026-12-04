module

public import PaperLib.AlgebraicTopology.Singular.FiltrationMorse.Basic
public import TauCeti.AlgebraicTopology.Singular.Triple.Finrank

import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank

/-!
# Strong Morse Polynomial Inequalities and Lacunary Equality for Filtrations

Building on `PaperLib.AlgebraicTopology.Singular.FiltrationMorse.Basic` and
`TauCeti.AlgebraicTopology.Singular.Triple.Finrank`, this module proves the exact polynomial
remainder identities and strong Morse inequalities along topological triples and finite monotone
subspace filtrations, together with lacunary equality criteria.

1. **Topological triple remainder identity**: `TauCeti.TopTriple.connectingRankPoly`, the exact
   polynomial defect `P_m(A, B; V) + P_m(X, A; V) - P_m(X, B; V) = (1 + X) * Q_{T, m} + q_m X^m`,
   and Morse polynomial dominance whenever `range δ_{m+1} = ⊥` (in particular when either
   `H_{m+1}(X, A; V)` or `H_m(A, B; V)` vanishes).
2. **Global strong Morse inequalities for finite filtrations**:
   `TauCeti.filtrationConnectingRankPoly`, telescoping exact remainder identity along a monotone
   filtration `A 0 ⊆ A 1 ⊆ ⋯ ⊆ A (N + 1)`, global finite-dimensionality and Morse dominance, and
   general, odd-vanishing, and even-vanishing lacunary Morse equality theorems.

## Main declarations

* `TauCeti.TopTriple.connectingRankPoly`, `TauCeti.TopTriple.coeff_connectingRankPoly`,
  `TauCeti.TopTriple.hasNonnegCoeffs_connectingRankPoly`,
  `TauCeti.TopTriple.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair`,
  `TauCeti.TopTriple.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair_of_range_eq_bot`,
  `TauCeti.TopTriple.morseLe_truncatedPoincarePoly_totalPair_of_range_eq_bot`,
  `TauCeti.TopTriple.morseLe_truncatedPoincarePoly_totalPair_of_isZero_outerPair`,
  `TauCeti.TopTriple.morseLe_truncatedPoincarePoly_totalPair_of_isZero_innerPair`.
* `TauCeti.filtrationConnectingRankPoly`, `TauCeti.coeff_filtrationConnectingRankPoly`,
  `TauCeti.hasNonnegCoeffs_filtrationConnectingRankPoly`,
  `TauCeti.sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly`,
  `TauCeti.morseLe_truncatedPoincarePoly_of_monotone`,
  `TauCeti.morseLe_truncatedPoincarePoly_of_monotone_of_gt`,
  `TauCeti.isZero_singularHomology_ofInclusion_of_monotone`,
  `TauCeti.filtrationConnectingRankPoly_eq_zero_of_isZero`,
  `TauCeti.truncatedPoincarePoly_eq_sum_of_isZero`,
  `TauCeti.filtrationConnectingRankPoly_eq_zero_of_odd_isZero`,
  `TauCeti.truncatedPoincarePoly_eq_sum_of_odd_isZero`,
  `TauCeti.filtrationConnectingRankPoly_eq_zero_of_even_isZero`,
  `TauCeti.truncatedPoincarePoly_eq_sum_of_even_isZero`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology Module Polynomial

universe w

/-! ### Strong Morse Polynomial Identity Along Topological Triples -/

namespace TauCeti.TopTriple

section TripleMorse

variable (T : TopTriple.{w}) {k : Type*} [DivisionRing k] (V : ModuleCat.{w} k)

/-- The degree-`< m` connecting-rank polynomial
$Q_{T, m}(X) = \sum_{n=0}^{m-1} q_n X^n \in \mathbb{Z}[X]$ of a topological triple
`T = (B ⊆ A ⊆ X)` over `k` with coefficients in `V`, where
$q_n = \dim_k \mathrm{im}(\delta_{n+1} : H_{n+1}(X, A; V) \to H_n(A, B; V))$. -/
def connectingRankPoly (m : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.range m,
    Polynomial.C (Module.finrank k
      (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) : ℤ) * Polynomial.X ^ n

/-- Unfolding equation for `TauCeti.TopTriple.connectingRankPoly`. -/
theorem connectingRankPoly_def (m : ℕ) :
    T.connectingRankPoly V m =
      ∑ n ∈ Finset.range m,
        Polynomial.C (Module.finrank k
          (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) : ℤ) * Polynomial.X ^ n := rfl

/-- Degree-`n` coefficient of `TauCeti.TopTriple.connectingRankPoly`. -/
@[simp, grind =]
theorem coeff_connectingRankPoly (m n : ℕ) :
    (T.connectingRankPoly V m).coeff n =
      if n < m then
        (Module.finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) : ℤ)
      else 0 := by
  rw [connectingRankPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · exact fun j _ hj ↦ ite_eq_right hj.symm
    · exact fun hn ↦ absurd (Finset.mem_range.mpr h) hn
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    rintro rfl; exact h (Finset.mem_range.mp hj)

/-- At `m = 0`, `TauCeti.TopTriple.connectingRankPoly` vanishes. -/
@[simp]
theorem connectingRankPoly_zero : T.connectingRankPoly V 0 = 0 := by simp [connectingRankPoly_def]

/-- Degree-`(m + 1)` recursion for `TauCeti.TopTriple.connectingRankPoly`. -/
theorem connectingRankPoly_succ (m : ℕ) :
    T.connectingRankPoly V (m + 1) =
      T.connectingRankPoly V m +
        Polynomial.C (Module.finrank k
          (LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom) : ℤ) * Polynomial.X ^ m := by
  rw [connectingRankPoly_def, connectingRankPoly_def, Finset.sum_range_succ]

/-- Every triple connecting-rank polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_connectingRankPoly (m : ℕ) :
    (T.connectingRankPoly V m).HasNonnegCoeffs := fun n ↦ by
  rw [coeff_connectingRankPoly]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

private lemma finrank_defect_zero
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] :
    (finrank k ((innerPair.obj T).singularHomology V 0 : ModuleCat.{w} k) : ℤ) +
      finrank k ((outerPair.obj T).singularHomology V 0 : ModuleCat.{w} k) -
      finrank k ((totalPair.obj T).singularHomology V 0 : ModuleCat.{w} k) =
      finrank k (LinearMap.range (T.singularHomologyδ V 1 0 rfl).hom) := by
  have h0 : ∑ i ∈ Finset.range (0 + 1), (-1 : ℤ) ^ (0 - i) *
      ((finrank k ((innerPair.obj T).singularHomology V i : ModuleCat.{w} k) : ℤ) -
        finrank k ((totalPair.obj T).singularHomology V i : ModuleCat.{w} k) +
        finrank k ((outerPair.obj T).singularHomology V i : ModuleCat.{w} k)) =
      finrank k (LinearMap.range (T.singularHomologyδ V 1 0 rfl).hom) :=
    T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V 0
      (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  rw [Finset.sum_range_one] at h0; simp only [Nat.sub_self, pow_zero, one_mul] at h0; linarith

private lemma finrank_defect_succ
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] (n : ℕ) :
    (finrank k ((innerPair.obj T).singularHomology V (n + 1) : ModuleCat.{w} k) : ℤ) +
      finrank k ((outerPair.obj T).singularHomology V (n + 1) : ModuleCat.{w} k) -
      finrank k ((totalPair.obj T).singularHomology V (n + 1) : ModuleCat.{w} k) =
      (finrank k (LinearMap.range (T.singularHomologyδ V (n + 2) (n + 1) rfl).hom) : ℤ) +
        finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) := by
  let d : ℕ → ℤ := fun i ↦
    (finrank k ((innerPair.obj T).singularHomology V i : ModuleCat.{w} k) : ℤ) -
      finrank k ((totalPair.obj T).singularHomology V i : ModuleCat.{w} k) +
      finrank k ((outerPair.obj T).singularHomology V i : ModuleCat.{w} k)
  have hn : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * d i =
      finrank k (LinearMap.range (T.singularHomologyδ V (n + 1) n rfl).hom) :=
    T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V n
      (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  have hn1 : ∑ i ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ (n + 1 - i) * d i =
      finrank k (LinearMap.range (T.singularHomologyδ V (n + 2) (n + 1) rfl).hom) :=
    T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V (n + 1)
      (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  have hrec := TauCeti.sum_range_succ_neg_one_pow_sub_mul d n
  change ∑ i ∈ Finset.range (n + 1 + 1), (-1 : ℤ) ^ (n + 1 - i) * d i = _ at hrec
  rw [hn1, hn] at hrec; dsimp only [d] at hrec; linarith

/-- **Exact polynomial remainder along a topological triple.**
If `H_i(A, B; V)` and `H_i(X, A; V)` are finite-dimensional over `k` in every degree, then
`P_m(A, B; V) + P_m(X, A; V) - P_m(X, B; V) = (1 + X) * Q_{T, m} + q_m * X ^ m`. -/
theorem truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] (m : ℕ) :
    (innerPair.obj T).truncatedPoincarePoly V m + (outerPair.obj T).truncatedPoincarePoly V m -
        (totalPair.obj T).truncatedPoincarePoly V m =
      (1 + Polynomial.X) * T.connectingRankPoly V m +
        Polynomial.C (finrank k
          (LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom) : ℤ) * Polynomial.X ^ m := by
  induction m with
  | zero =>
    rw [TopPair.truncatedPoincarePoly_zero, TopPair.truncatedPoincarePoly_zero,
      TopPair.truncatedPoincarePoly_zero, connectingRankPoly_zero, mul_zero, zero_add, pow_zero,
      mul_one, ← map_add, ← map_sub, T.finrank_defect_zero V]
  | succ m ih =>
    rw [TopPair.truncatedPoincarePoly_succ, TopPair.truncatedPoincarePoly_succ,
      TopPair.truncatedPoincarePoly_succ, connectingRankPoly_succ]
    have hC :
        Polynomial.C (finrank k
            ((innerPair.obj T).singularHomology V (m + 1) : ModuleCat.{w} k) : ℤ) +
          Polynomial.C (finrank k
            ((outerPair.obj T).singularHomology V (m + 1) : ModuleCat.{w} k) : ℤ) -
          Polynomial.C (finrank k
            ((totalPair.obj T).singularHomology V (m + 1) : ModuleCat.{w} k) : ℤ) =
          Polynomial.C (finrank k
            (LinearMap.range (T.singularHomologyδ V (m + 2) (m + 1) rfl).hom) : ℤ) +
            Polynomial.C (finrank k
              (LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom) : ℤ) := by
      rw [← map_add, ← map_sub, ← map_add, T.finrank_defect_succ V m]
    linear_combination ih + hC * Polynomial.X ^ (m + 1)

/-- When `range δ_{m+1} = ⊥`, the trailing term vanishes and
`P_m(A, B; V) + P_m(X, A; V) - P_m(X, B; V) = (1 + X) * Q_{T, m}`. -/
theorem truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair_of_range_eq_bot
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] {m : ℕ}
    (hbot : LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom = ⊥) :
    (innerPair.obj T).truncatedPoincarePoly V m + (outerPair.obj T).truncatedPoincarePoly V m -
        (totalPair.obj T).truncatedPoincarePoly V m =
      (1 + Polynomial.X) * T.connectingRankPoly V m := by
  rw [T.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair V m, hbot, finrank_bot,
    Nat.cast_zero, map_zero, zero_mul, add_zero]

/-- Morse polynomial dominance along a topological triple when `range δ_{m+1} = ⊥`. -/
theorem morseLe_truncatedPoincarePoly_totalPair_of_range_eq_bot
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] {m : ℕ}
    (hbot : LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom = ⊥) :
    Polynomial.MorseLe ((totalPair.obj T).truncatedPoincarePoly V m)
      ((innerPair.obj T).truncatedPoincarePoly V m +
        (outerPair.obj T).truncatedPoincarePoly V m) :=
  ⟨T.connectingRankPoly V m, T.hasNonnegCoeffs_connectingRankPoly V m,
    T.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair_of_range_eq_bot V hbot⟩

/-- Morse polynomial dominance along a topological triple when `H_{m+1}(X, A; V)` vanishes. -/
theorem morseLe_truncatedPoincarePoly_totalPair_of_isZero_outerPair
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] {m : ℕ}
    (hz : IsZero ((outerPair.obj T).singularHomology V (m + 1))) :
    Polynomial.MorseLe ((totalPair.obj T).truncatedPoincarePoly V m)
      ((innerPair.obj T).truncatedPoincarePoly V m +
        (outerPair.obj T).truncatedPoincarePoly V m) :=
  T.morseLe_truncatedPoincarePoly_totalPair_of_range_eq_bot V <| by
    rw [hz.eq_of_src (T.singularHomologyδ V (m + 1) m rfl) 0, ModuleCat.hom_zero,
      LinearMap.range_zero]

/-- Morse polynomial dominance along a topological triple when `H_m(A, B; V)` vanishes. -/
theorem morseLe_truncatedPoincarePoly_totalPair_of_isZero_innerPair
    [∀ n, Module.Finite k ((innerPair.obj T).singularHomology V n : ModuleCat.{w} k)]
    [∀ n, Module.Finite k ((outerPair.obj T).singularHomology V n : ModuleCat.{w} k)] {m : ℕ}
    (hz : IsZero ((innerPair.obj T).singularHomology V m)) :
    Polynomial.MorseLe ((totalPair.obj T).truncatedPoincarePoly V m)
      ((innerPair.obj T).truncatedPoincarePoly V m +
        (outerPair.obj T).truncatedPoincarePoly V m) :=
  T.morseLe_truncatedPoincarePoly_totalPair_of_range_eq_bot V <| by
    rw [hz.eq_of_tgt (T.singularHomologyδ V (m + 1) m rfl) 0, ModuleCat.hom_zero,
      LinearMap.range_zero]

end TripleMorse

end TauCeti.TopTriple

/-! ### Global Strong Morse Inequalities and Lacunary Equality for Finite Filtrations -/

namespace TauCeti

section FiltrationMorse

variable {Y : TopCat.{w}} {A : ℕ → Set Y} (hA : Monotone A) {k : Type*} [DivisionRing k]
  (V : ModuleCat.{w} k)

/-- The filtration connecting-rank remainder polynomial
$Q(X) = \sum_{j=0}^{N-1} \sum_{n=0}^{m-1} (\dim_k \mathrm{im}\,\delta_{j, n+1}) X^n$
of a monotone subspace filtration `A 0 ⊆ A 1 ⊆ ⋯ ⊆ A (N + 1)` of `Y`. -/
def filtrationConnectingRankPoly (N m : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range N,
    (TopTriple.ofInclusions (hA (Nat.zero_le (j + 1))) (hA (j + 1).le_succ)).connectingRankPoly V m

/-- Unfolding equation for `TauCeti.filtrationConnectingRankPoly`. -/
theorem filtrationConnectingRankPoly_def (N m : ℕ) :
    filtrationConnectingRankPoly hA V N m =
      ∑ j ∈ Finset.range N,
        (TopTriple.ofInclusions (hA (Nat.zero_le (j + 1)))
          (hA (j + 1).le_succ)).connectingRankPoly V m := rfl

/-- Degree-`n` coefficient of `TauCeti.filtrationConnectingRankPoly`. -/
@[simp, grind =]
theorem coeff_filtrationConnectingRankPoly (N m n : ℕ) :
    (filtrationConnectingRankPoly hA V N m).coeff n =
      if n < m then
        ∑ j ∈ Finset.range N,
          (Module.finrank k (LinearMap.range
            ((TopTriple.ofInclusions (hA (Nat.zero_le (j + 1)))
              (hA (j + 1).le_succ)).singularHomologyδ V (n + 1) n rfl).hom) : ℤ)
      else 0 := by
  rw [filtrationConnectingRankPoly_def, finsetSum_coeff]
  split_ifs with h
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [TopTriple.coeff_connectingRankPoly, ite_eq_left h]
  · exact Finset.sum_eq_zero fun j _ ↦ by rw [TopTriple.coeff_connectingRankPoly, ite_eq_right h]

/-- At length `N = 0`, `TauCeti.filtrationConnectingRankPoly` vanishes. -/
@[simp]
theorem filtrationConnectingRankPoly_zero_left (m : ℕ) :
    filtrationConnectingRankPoly hA V 0 m = 0 := by simp [filtrationConnectingRankPoly_def]

/-- Step recursion in `N` for `TauCeti.filtrationConnectingRankPoly`. -/
theorem filtrationConnectingRankPoly_succ_left (N m : ℕ) :
    filtrationConnectingRankPoly hA V (N + 1) m =
      filtrationConnectingRankPoly hA V N m +
        (TopTriple.ofInclusions (hA (Nat.zero_le (N + 1)))
          (hA (N + 1).le_succ)).connectingRankPoly V m := by
  rw [filtrationConnectingRankPoly_def, filtrationConnectingRankPoly_def, Finset.sum_range_succ]

/-- Every filtration connecting-rank polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_filtrationConnectingRankPoly (N m : ℕ) :
    (filtrationConnectingRankPoly hA V N m).HasNonnegCoeffs :=
  Polynomial.HasNonnegCoeffs.sum _ fun _ _ ↦
    TopTriple.hasNonnegCoeffs_connectingRankPoly _ V m

/-- **Global strong Morse polynomial identity for finite filtrations.**
If every step `H_i(A (j + 1), A j; V)` (`j ≤ N`) is finite-dimensional in every degree `i` and
vanishes at `i = m + 1`, then
`(∑ j ∈ Finset.range (N + 1), P_m(A (j + 1), A j; V)) - P_m(A (N + 1), A 0; V) =
  (1 + X) * filtrationConnectingRankPoly hA V N m`. -/
theorem sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N,
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (m + 1))) :
    (∑ j ∈ Finset.range (N + 1),
        (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m) -
      (TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m =
      (1 + Polynomial.X) * filtrationConnectingRankPoly hA V N m := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, filtrationConnectingRankPoly_zero_left, mul_zero]; exact sub_self _
  | succ N ih =>
    have hfin' (j : ℕ) (hj : j ≤ N) (i : ℕ) := hfin j (hj.trans N.le_succ) i
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have : ∀ i, Module.Finite k
        ((TopTriple.innerPair.obj T).singularHomology V i : ModuleCat.{w} k) :=
      fun i ↦ finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦ hfin' j hj i
    have : ∀ i, Module.Finite k
        ((TopTriple.outerPair.obj T).singularHomology V i : ModuleCat.{w} k) := hfin (N + 1) le_rfl
    have hz_out : IsZero ((TopTriple.outerPair.obj T).singularHomology V (m + 1)) :=
      hvan (N + 1) le_rfl
    have hbot : LinearMap.range (T.singularHomologyδ V (m + 1) m rfl).hom = ⊥ := by
      rw [hz_out.eq_of_src (T.singularHomologyδ V (m + 1) m rfl) 0, ModuleCat.hom_zero,
        LinearMap.range_zero]
    have hT := T.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair_of_range_eq_bot V hbot
    change (TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m +
        (TopPair.ofInclusion (hA (N + 1).le_succ)).truncatedPoincarePoly V m -
        (TopPair.ofInclusion (hA (Nat.zero_le (N + 1 + 1)))).truncatedPoincarePoly V m =
        (1 + Polynomial.X) * T.connectingRankPoly V m at hT
    rw [Finset.sum_range_succ _ (N + 1), filtrationConnectingRankPoly_succ_left]
    linear_combination ih hfin' (fun j hj ↦ hvan j (hj.trans N.le_succ)) + hT

/-- **Global strong Morse inequalities for finite filtrations.**
Under finite-dimensionality of all steps `H_i(A (j + 1), A j; V)` (`j ≤ N`) and vanishing at degree
`m + 1`, `H_i(A (N + 1), A 0; V)` is finite-dimensional in every degree and
`P_m(A (N + 1), A 0; V)` is Morse-dominated by `∑ j ≤ N, P_m(A (j + 1), A j; V)`. -/
theorem morseLe_truncatedPoincarePoly_of_monotone {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N,
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (m + 1))) :
    (∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i : ModuleCat.{w} k)) ∧
      Polynomial.MorseLe
        ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m)
        (∑ j ∈ Finset.range (N + 1),
          (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m) :=
  ⟨fun i ↦ finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦ hfin j hj i,
    ⟨filtrationConnectingRankPoly hA V N m, hasNonnegCoeffs_filtrationConnectingRankPoly hA V N m,
      sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly hA V hfin hvan⟩⟩

/-- Specialization of `morseLe_truncatedPoincarePoly_of_monotone` when every step vanishes in all
degrees `i > m`. -/
theorem morseLe_truncatedPoincarePoly_of_monotone_of_gt {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N, ∀ i, m < i →
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    Polynomial.MorseLe
      ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m)
      (∑ j ∈ Finset.range (N + 1),
        (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m) :=
  (morseLe_truncatedPoincarePoly_of_monotone hA V hfin fun j hj ↦ hvan j hj (m + 1)
    (Nat.lt_succ_self m)).2

/-- Propagation of vanishing along a monotone filtration at degree `i`. -/
theorem isZero_singularHomology_ofInclusion_of_monotone {N i : ℕ}
    (hz : ∀ j ≤ N, IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    IsZero ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i) := by
  induction N with
  | zero => exact hz 0 le_rfl
  | succ N ih =>
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    exact T.isZero_singularHomology_totalPair V i
      (ih fun j hj ↦ hz j (hj.trans N.le_succ)) (hz (N + 1) le_rfl)

/-- **Lacunary vanishing of `filtrationConnectingRankPoly`.**
If for every `j < N` and `n < m`, either `H_{n+1}(A (j + 2), A (j + 1); V)` or
`H_n(A (j + 1), A 0; V)` vanishes, then `filtrationConnectingRankPoly hA V N m = 0`. -/
theorem filtrationConnectingRankPoly_eq_zero_of_isZero {N m : ℕ}
    (hlac : ∀ j < N, ∀ n < m,
      IsZero ((TopPair.ofInclusion (hA (j + 1).le_succ)).singularHomology V (n + 1)) ∨
        IsZero ((TopPair.ofInclusion (hA (Nat.zero_le (j + 1)))).singularHomology V n)) :
    filtrationConnectingRankPoly hA V N m = 0 := by
  ext n; rw [coeff_filtrationConnectingRankPoly, coeff_zero]
  split_ifs with hnm
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    let T := TopTriple.ofInclusions (hA (Nat.zero_le (j + 1))) (hA (j + 1).le_succ)
    have hzero : T.singularHomologyδ V (n + 1) n rfl = 0 :=
      (hlac j (Finset.mem_range.mp hj) n hnm).elim (fun h ↦ h.eq_of_src _ 0) fun h ↦ h.eq_of_tgt _ 0
    rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  · rfl

/-- **Lacunary Morse equality criterion.**
Under finite-dimensionality and vanishing at degree `m + 1`, pairwise vanishing of either the
domain or the codomain of `δ_{j, n+1}` (`j < N`, `n < m`) forces exact polynomial additivity. -/
theorem truncatedPoincarePoly_eq_sum_of_isZero {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N,
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (m + 1)))
    (hlac : ∀ j < N, ∀ n < m,
      IsZero ((TopPair.ofInclusion (hA (j + 1).le_succ)).singularHomology V (n + 1)) ∨
        IsZero ((TopPair.ofInclusion (hA (Nat.zero_le (j + 1)))).singularHomology V n)) :
    (TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m =
      ∑ j ∈ Finset.range (N + 1),
        (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m := by
  have hsub := sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly hA V hfin hvan
  rw [filtrationConnectingRankPoly_eq_zero_of_isZero hA V hlac, mul_zero, sub_eq_zero] at hsub
  exact hsub.symm

/-- Odd-degree lacunarity: vanishing of all odd degrees `i ≤ m + 1` across the steps forces
`filtrationConnectingRankPoly hA V N m = 0`. -/
theorem filtrationConnectingRankPoly_eq_zero_of_odd_isZero {N m : ℕ}
    (hodd : ∀ j ≤ N, ∀ i ≤ m + 1, Odd i →
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    filtrationConnectingRankPoly hA V N m = 0 :=
  filtrationConnectingRankPoly_eq_zero_of_isZero hA V fun j hj n hn ↦
    (Nat.even_or_odd n).imp
      (fun hev ↦ hodd (j + 1) (Nat.succ_le_of_lt hj) (n + 1) (by omega) hev.add_one)
      fun hod ↦ isZero_singularHomology_ofInclusion_of_monotone hA V fun l hl ↦
        hodd l (hl.trans (Nat.le_of_lt hj)) n (by omega) hod

/-- **Odd-vanishing lacunary Morse equality.** -/
theorem truncatedPoincarePoly_eq_sum_of_odd_isZero {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N,
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (m + 1)))
    (hodd : ∀ j ≤ N, ∀ i ≤ m + 1, Odd i →
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    (TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m =
      ∑ j ∈ Finset.range (N + 1),
        (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m := by
  have hsub := sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly hA V hfin hvan
  rw [filtrationConnectingRankPoly_eq_zero_of_odd_isZero hA V hodd, mul_zero, sub_eq_zero] at hsub
  exact hsub.symm

/-- Even-degree lacunarity: vanishing of all even degrees `i ≤ m + 1` across the steps forces
`filtrationConnectingRankPoly hA V N m = 0`. -/
theorem filtrationConnectingRankPoly_eq_zero_of_even_isZero {N m : ℕ}
    (heven : ∀ j ≤ N, ∀ i ≤ m + 1, Even i →
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    filtrationConnectingRankPoly hA V N m = 0 :=
  filtrationConnectingRankPoly_eq_zero_of_isZero hA V fun j hj n hn ↦
    (Nat.even_or_odd n).symm.imp
      (fun hod ↦ heven (j + 1) (Nat.succ_le_of_lt hj) (n + 1) (by omega) hod.add_one)
      fun hev ↦ isZero_singularHomology_ofInclusion_of_monotone hA V fun l hl ↦
        heven l (hl.trans (Nat.le_of_lt hj)) n (by omega) hev

/-- **Even-vanishing lacunary Morse equality.** -/
theorem truncatedPoincarePoly_eq_sum_of_even_isZero {N m : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat.{w} k))
    (hvan : ∀ j ≤ N,
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (m + 1)))
    (heven : ∀ j ≤ N, ∀ i ≤ m + 1, Even i →
      IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i)) :
    (TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).truncatedPoincarePoly V m =
      ∑ j ∈ Finset.range (N + 1),
        (TopPair.ofInclusion (hA j.le_succ)).truncatedPoincarePoly V m := by
  have hsub := sum_truncatedPoincarePoly_sub_eq_filtrationConnectingRankPoly hA V hfin hvan
  rw [filtrationConnectingRankPoly_eq_zero_of_even_isZero hA V heven, mul_zero,
    sub_eq_zero] at hsub
  exact hsub.symm

end FiltrationMorse

end TauCeti

end
