module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Hessenberg

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Left Eigenvectors, Mahler's Determinant Relation, and Pairing Nonvanishing

Left spectral theory for the `N × N` stepline banded Hessenberg matrix
`Polynomial.bandedHessenberg r (steplineRecCoeff μ) N` and automatic biorthogonal pairing
nonvanishing at simple zeros of `P_N`:

1. **Truncated Type I matrix-vector identities (`Polynomial.bandedHessenberg_map_ringHom`,
   `Polynomial.vecMul_bandedHessenberg_eq`,
   `Polynomial.stepline_vecMul_bandedHessenberg_poly`,
   `Polynomial.stepline_vecMul_bandedHessenberg`,
   `Polynomial.stepline_vecMul_bandedHessenberg_two`)**: ring-homomorphism functoriality and
   row-vector action of `bandedHessenberg`
   on Type I stepline polynomials, general scalar linear combinations, and the explicit `r = 2`
   boundary remainder in `Pi.single` form.
2. **Mahler determinant relation (`Polynomial.mahler_relation_stepline_two`)**: elementary proof
   that `A_{N+1} B_{N+2} - A_{N+2} B_{N+1} = C c₃ * P_N` with `c₃ ≠ 0` for `r = 2` under stepline
   normality `≤ N + 2`.
3. **Left eigenspace characterization (`Polynomial.exists_left_eigenvector_coeffs`,
   `Polynomial.left_eigenvector_of_coeffs`, `Polynomial.left_eigenvector_ne_zero_of_coeffs`,
   `Polynomial.finrank_ker_bandedHessenberg_transpose_sub_smul`,
   `Polynomial.typeIIMOP_eval_eq_zero_of_vecMul_eq_smul`,
   `Polynomial.vecMul_bandedHessenberg_two_eq_smul_iff_of_coeffs`,
   `Polynomial.vecMul_bandedHessenberg_two_eq_smul_iff`)**: Van Assche's Property 6 and full
   rank-nullity characterization of the 1-dimensional left eigenspace at every eigenvalue `lam`.
4. **Simple-root pairing nonvanishing (`Polynomial.dotProduct_left_right_eigenvector_ne_zero`)**:
   for general `1 ≤ r` and `1 ≤ N`, any nonzero left and right eigenvectors at a simple root of
   `P_N` satisfy `u ⬝ᵥ v ≠ 0`.

## Main declarations

* `Polynomial.bandedHessenberg_map_ringHom`,
  `Polynomial.vecMul_bandedHessenberg_eq`,
  `Polynomial.stepline_vecMul_bandedHessenberg_poly`,
  `Polynomial.stepline_vecMul_bandedHessenberg`,
  `Polynomial.stepline_vecMul_bandedHessenberg_two`.
* `Polynomial.mahler_relation_stepline_two`.
* `Polynomial.exists_left_eigenvector_coeffs`, `Polynomial.left_eigenvector_of_coeffs`,
  `Polynomial.left_eigenvector_ne_zero_of_coeffs`,
  `Polynomial.finrank_ker_bandedHessenberg_transpose_sub_smul`,
  `Polynomial.typeIIMOP_eval_eq_zero_of_vecMul_eq_smul`,
  `Polynomial.vecMul_bandedHessenberg_two_eq_smul_iff_of_coeffs`,
  `Polynomial.vecMul_bandedHessenberg_two_eq_smul_iff`.
* `Polynomial.dotProduct_left_right_eigenvector_ne_zero`.
-/

public section
noncomputable section

open Finset MeasureTheory
open scoped Matrix

namespace Polynomial

/-! ### Truncated Type I matrix-vector identities -/

/-- Applying a ring homomorphism entrywise to `bandedHessenberg r c N` pushes through to the
recurrence array `c`. -/
@[simp, grind =]
theorem bandedHessenberg_map_ringHom {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (r : ℕ) (c : ℕ → ℕ → R) (N : ℕ) :
    (bandedHessenberg r c N).map f = bandedHessenberg r (fun a b ↦ f (c a b)) N := by
  ext i j
  simp only [Matrix.map_apply, bandedHessenberg_apply]
  split_ifs <;> simp

/-- General truncated row-vector multiplication identity for `bandedHessenberg r c N`: if `Q 0 = 0`
and `x * Q (m + 1) = Q m + ∑ j ∈ range (r + 1), c (m + j) j * Q (m + j + 1)` for `m < N`, then
the `m`-th coordinate of `(Q (k + 1))_{k < N} ᵥ* H_N` plus the boundary remainder equals
`x * Q (m + 1)`. -/
theorem vecMul_bandedHessenberg_eq {R : Type*} [CommRing R] {r : ℕ} {c : ℕ → ℕ → R} {N : ℕ}
    (x : R) (Q : ℕ → R) (hQ0 : Q 0 = 0)
    (hrec : ∀ m < N, x * Q (m + 1) =
      Q m + ∑ j ∈ Finset.range (r + 1), c (m + j) j * Q (m + j + 1))
    (m : Fin N) :
    ((fun k : Fin N ↦ Q (k + 1)) ᵥ* bandedHessenberg r c N) m +
        (∑ j ∈ Finset.range (r + 1),
          if N ≤ (m : ℕ) + j then c (m + j) j * Q (m + j + 1) else 0) =
      x * Q (m + 1) := by
  rw [Matrix.vecMul, dotProduct]
  have hsplit : ∑ k : Fin N, Q (k + 1) * bandedHessenberg r c N k m =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) = (k : ℕ) + 1),
        Q (k + 1) * bandedHessenberg r c N k m) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (m : ℕ) ≤ r),
        Q (k + 1) * bandedHessenberg r c N k m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun k : Fin N ↦ (m : ℕ) = (k : ℕ) + 1)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) ≠ (k : ℕ) + 1))
      (fun k : Fin N ↦ (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (m : ℕ) ≤ r)]
    have hrem0 : ∑ k ∈ (Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) ≠ (k : ℕ) + 1)).filter
        (fun k : Fin N ↦ ¬((m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (m : ℕ) ≤ r)),
        Q (k + 1) * bandedHessenberg r c N k m = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [bandedHessenberg_apply, ite_eq_right hk.1, ite_eq_right hk.2, mul_zero]
    rw [hrem0, add_zero, Finset.filter_filter]
    refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by omega, h⟩⟩
  have hsup : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) = (k : ℕ) + 1),
      Q (k + 1) * bandedHessenberg r c N k m = Q m := by
    by_cases hm0 : (m : ℕ) = 0
    · have hempty : Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) = (k : ℕ) + 1) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty, hm0, hQ0]
    · have hm_lt : (m : ℕ) - 1 < N := by have := m.isLt; omega
      have hsing : Finset.univ.filter (fun k : Fin N ↦ (m : ℕ) = (k : ℕ) + 1) =
          {⟨(m : ℕ) - 1, hm_lt⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hsing, Finset.sum_singleton]
      have heq : (m : ℕ) = ((⟨(m : ℕ) - 1, hm_lt⟩ : Fin N) : ℕ) + 1 := by dsimp; omega
      rw [bandedHessenberg_apply, ite_eq_left heq, mul_one, show (m : ℕ) - 1 + 1 = m by omega]
  have hsub : ∑ k ∈ Finset.univ.filter
        (fun k : Fin N ↦ (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (m : ℕ) ≤ r),
        Q (k + 1) * bandedHessenberg r c N k m =
      ∑ j ∈ Finset.range (r + 1),
        if (m : ℕ) + j < N then c (m + j) j * Q (m + j + 1) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - (m : ℕ))
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega),
          by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hk₁).2
        have := (Finset.mem_filter.mp hk₂).2; omega))
      (fun j hj ↦ by
        obtain ⟨hjr, hmjl⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hjr
        exact ⟨⟨(m : ℕ) + j, hmjl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        rw [bandedHessenberg_apply, ite_eq_right (by omega), ite_eq_left hk',
          show (m : ℕ) + ((k : ℕ) - (m : ℕ)) = k by omega, mul_comm])
  have hfull : ∀ j, (if (m : ℕ) + j < N then c (m + j) j * Q (m + j + 1) else 0) +
      (if N ≤ (m : ℕ) + j then c (m + j) j * Q (m + j + 1) else 0) =
      c (m + j) j * Q (m + j + 1) := fun j ↦ by
    split_ifs <;> first | omega | simp
  rw [hsplit, hsup, hsub, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ ↦ hfull j, ← hrec m m.isLt]

/-- Polynomial truncated Type I matrix-vector identity along the stepline (`1 ≤ r`):
row-vector action of `(bandedHessenberg r (steplineRecCoeff μ) N).map C` on the `i`-th component of
`(typeIMOP μ (steplineIndex r (k + 1)))_{k < N}` with explicit boundary remainder. -/
theorem stepline_vecMul_bandedHessenberg_poly {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ}
    {N : ℕ} (hn : ∀ m ≤ N + r, IsNormalMultiIndex μ (steplineIndex r m)) (i : Fin r)
    (m : Fin N) :
    ((fun k : Fin N ↦ typeIMOP μ (steplineIndex r (k + 1)) i) ᵥ*
          (bandedHessenberg r (steplineRecCoeff μ) N).map C) m +
        (∑ j ∈ Finset.range (r + 1),
          if N ≤ (m : ℕ) + j then
            C (steplineRecCoeff μ (m + j) j) * typeIMOP μ (steplineIndex r (m + j + 1)) i
          else 0) =
      X * typeIMOP μ (steplineIndex r (m + 1)) i := by
  have hQ0 : typeIMOP μ (steplineIndex r 0) i = 0 := by
    rw [steplineIndex_zero, typeIMOP_zero, Pi.zero_apply]
  have hrec : ∀ k < N, X * typeIMOP μ (steplineIndex r (k + 1)) i =
      typeIMOP μ (steplineIndex r k) i +
        ∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ (k + j) j) * typeIMOP μ (steplineIndex r (k + j + 1)) i := by
    intro k hk
    have hvec := congrFun
      (stepline_recurrence_typeI hr (by omega : 1 ≤ k + 1) (fun p hp ↦ hn p (by omega))) i
    simpa only [Nat.add_sub_cancel, add_right_comm] using hvec
  rw [bandedHessenberg_map_ringHom]
  exact vecMul_bandedHessenberg_eq (R := ℝ[X]) (c := fun a b ↦ C (steplineRecCoeff μ a b)) X
    (fun k ↦ typeIMOP μ (steplineIndex r k) i) hQ0 hrec m

/-- Scalar truncated Type I matrix-vector identity along the stepline (`1 ≤ r`): for any weight
vector `α : Fin r → ℝ` and `u k = ∑ i, α i * (typeIMOP μ (steplineIndex r (k + 1)) i).eval x`,
expresses `(u ᵥ* H_N) m` plus the boundary remainder as `x * u m`. -/
theorem stepline_vecMul_bandedHessenberg {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ} {N : ℕ}
    (α : Fin r → ℝ) (hn : ∀ m ≤ N + r, IsNormalMultiIndex μ (steplineIndex r m)) (x : ℝ)
    (m : Fin N) :
    ((fun k : Fin N ↦ ∑ i : Fin r, α i * (typeIMOP μ (steplineIndex r (k + 1)) i).eval x) ᵥ*
          bandedHessenberg r (steplineRecCoeff μ) N) m +
        (∑ j ∈ Finset.range (r + 1),
          if N ≤ (m : ℕ) + j then
            steplineRecCoeff μ (m + j) j *
              ∑ i : Fin r, α i * (typeIMOP μ (steplineIndex r (m + j + 1)) i).eval x
          else 0) =
      x * ∑ i : Fin r, α i * (typeIMOP μ (steplineIndex r (m + 1)) i).eval x := by
  let Q : ℕ → ℝ := fun k ↦ ∑ i : Fin r, α i * (typeIMOP μ (steplineIndex r k) i).eval x
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hrec : ∀ k < N, x * Q (k + 1) =
      Q k + ∑ j ∈ Finset.range (r + 1), steplineRecCoeff μ (k + j) j * Q (k + j + 1) := by
    intro k hk
    have hvec := congrFun
      (stepline_recurrence_typeI hr (by omega : 1 ≤ k + 1) (fun p hp ↦ hn p (by omega)))
    have hterm (i : Fin r) :
        x * (α i * (typeIMOP μ (steplineIndex r (k + 1)) i).eval x) =
          α i * (typeIMOP μ (steplineIndex r k) i).eval x +
            ∑ j ∈ Finset.range (r + 1), steplineRecCoeff μ (k + j) j *
              (α i * (typeIMOP μ (steplineIndex r (k + j + 1)) i).eval x) := by
      have hi := congrArg (fun p : ℝ[X] ↦ p.eval x) (hvec i)
      simp only [eval_mul, eval_X, eval_add, eval_finsetSum, eval_C, Nat.add_sub_cancel] at hi
      rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [show k + 1 + j - 1 = k + j by omega, show k + 1 + j = k + j + 1 by omega]] at hi
      have hmul := congrArg (α i * ·) hi
      rw [mul_add, Finset.mul_sum] at hmul
      calc
        x * (α i * (typeIMOP μ (steplineIndex r (k + 1)) i).eval x)
            = α i * (x * (typeIMOP μ (steplineIndex r (k + 1)) i).eval x) := mul_left_comm ..
        _ = α i * (typeIMOP μ (steplineIndex r k) i).eval x +
              ∑ j ∈ Finset.range (r + 1), α i * (steplineRecCoeff μ (k + j) j *
                (typeIMOP μ (steplineIndex r (k + j + 1)) i).eval x) := hmul
        _ = _ := by congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm ..
    simp only [Q, Finset.mul_sum, hterm, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  exact vecMul_bandedHessenberg_eq x Q hQ0 hrec m

/-- Explicit `r = 2` truncated Type I matrix-vector identity in `Pi.single` boundary form (`1 ≤ N`),
matching both `N = 1` and `2 ≤ N`. -/
theorem stepline_vecMul_bandedHessenberg_two {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (C₁ C₂ : ℝ) (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (x : ℝ) :
    ((fun k : Fin N ↦
          C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
            C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ᵥ*
          bandedHessenberg 2 (steplineRecCoeff μ) N) +
        (if hN2 : 2 ≤ N then
          Pi.single ⟨N - 2, by omega⟩
            (steplineRecCoeff μ N 2 *
              (C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
                C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x))
        else 0) +
        Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          (steplineRecCoeff μ N 1 *
              (C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
                C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x) +
            steplineRecCoeff μ (N + 1) 2 *
              (C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x +
                C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x)) =
      x • fun k : Fin N ↦
        C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x := by
  let Q : ℕ → ℝ := fun m ↦
    C₁ * (typeIMOP μ (steplineIndex 2 m) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 m) 1).eval x
  ext m
  have hm := stepline_vecMul_bandedHessenberg (hr := by omega) ![C₁, C₂] hn x m
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  change ((fun k : Fin N ↦ Q (k + 1)) ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N) m +
      (∑ j ∈ Finset.range 3,
        if N ≤ (m : ℕ) + j then steplineRecCoeff μ (m + j) j * Q (m + j + 1) else 0) =
    x * Q (m + 1) at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero] at hm
  rw [ite_eq_right (by have := m.isLt; omega : ¬(N ≤ (m : ℕ))), zero_add] at hm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change ((fun k : Fin N ↦ Q (k + 1)) ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N) m +
      (if hN2 : 2 ≤ N then
        (Pi.single ⟨N - 2, by omega⟩ (steplineRecCoeff μ N 2 * Q (N + 1)) : Fin N → ℝ)
      else 0) m +
      (Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (steplineRecCoeff μ N 1 * Q (N + 1) + steplineRecCoeff μ (N + 1) 2 * Q (N + 2)) :
        Fin N → ℝ) m = x * Q (m + 1)
  rw [← hm, add_assoc]
  congr 1
  have hm_lt : (m : ℕ) < N := m.isLt
  by_cases hlast : (m : ℕ) = N - 1
  · have hsing2 : (if hN2 : 2 ≤ N then
        (Pi.single ⟨N - 2, by omega⟩ (steplineRecCoeff μ N 2 * Q (N + 1)) : Fin N → ℝ)
      else 0) m = 0 := by
      split_ifs with hN2
      · exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
      · rfl
    have hsing1 : (Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (steplineRecCoeff μ N 1 * Q (N + 1) + steplineRecCoeff μ (N + 1) 2 * Q (N + 2)) :
        Fin N → ℝ) m =
        steplineRecCoeff μ N 1 * Q (N + 1) + steplineRecCoeff μ (N + 1) 2 * Q (N + 2) := by
      rw [show m = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ from Fin.ext hlast, Pi.single_eq_same]
    rw [hsing2, zero_add, hsing1, ite_eq_left (by omega : N ≤ (m : ℕ) + 1),
      ite_eq_left (by omega : N ≤ (m : ℕ) + 2),
      show (m : ℕ) + 1 = N by omega, show (m : ℕ) + 2 = N + 1 by omega]
  · have hsing1 : (Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (steplineRecCoeff μ N 1 * Q (N + 1) + steplineRecCoeff μ (N + 1) 2 * Q (N + 2)) :
        Fin N → ℝ) m = 0 :=
      Pi.single_eq_of_ne (fun h ↦ hlast (by simpa using congrArg Fin.val h)) _
    rw [ite_eq_right (by omega : ¬(N ≤ (m : ℕ) + 1)), zero_add, hsing1, add_zero]
    by_cases hpen : (m : ℕ) + 2 = N
    · have hN2 : 2 ≤ N := by omega
      have hm_val : (m : ℕ) = N - 2 := by omega
      have hm_eq : m = ⟨N - 2, by omega⟩ := Fin.ext hm_val
      rw [dite_eq_left hN2, ite_eq_left (by omega : N ≤ (m : ℕ) + 2), hm_eq, Pi.single_eq_same]
      simp [Nat.sub_add_cancel hN2]
    · rw [ite_eq_right (by omega : ¬(N ≤ (m : ℕ) + 2))]
      split_ifs with hN2
      · exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
      · rfl

/-! ### Elementary `r = 2` Mahler determinant relation -/

private lemma eq_C_of_mem_degreeLT_one {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ 1) :
    p = C (p.coeff 0) := by
  have hdeg : p.degree ≤ 0 := by
    simpa only [Nat.cast_zero] using Order.le_of_lt_succ (Polynomial.mem_degreeLT.mp hp)
  exact Polynomial.eq_C_of_degree_le_zero hdeg

private lemma eq_zero_of_mem_degreeLT_zero {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ 0) :
    p = 0 := by
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hp
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at hp
  exact absurd hp (not_lt.mpr (by exact_mod_cast Nat.zero_le _))

private lemma stepline_two_base {μ : Fin 2 → Measure ℝ}
    (h0 : IsNormalMultiIndex μ (steplineIndex 2 0))
    (h1 : IsNormalMultiIndex μ (steplineIndex 2 1))
    (h2 : IsNormalMultiIndex μ (steplineIndex 2 2)) :
    ∃ a₁ b₂ a₂ : ℝ, a₁ ≠ 0 ∧ b₂ ≠ 0 ∧
      typeIMOP μ (steplineIndex 2 1) 0 = C a₁ ∧
      typeIMOP μ (steplineIndex 2 1) 1 = 0 ∧
      typeIMOP μ (steplineIndex 2 2) 0 = C a₂ ∧
      typeIMOP μ (steplineIndex 2 2) 1 = C b₂ := by
  have hs0 : steplineIndex 2 0 = 0 := steplineIndex_zero 2
  have hs1 : steplineIndex 2 1 = ![1, 0] := steplineIndex_two_odd 0
  have hs2 : steplineIndex 2 2 = ![1, 1] := steplineIndex_two_even 1
  have hA1 : typeIMOP μ (steplineIndex 2 1) 0 = C ((typeIMOP μ (steplineIndex 2 1) 0).coeff 0) :=
    eq_C_of_mem_degreeLT_one (by simpa [hs1] using typeIMOP_mem_degreeLT μ (steplineIndex 2 1) 0)
  have hB1 : typeIMOP μ (steplineIndex 2 1) 1 = 0 :=
    eq_zero_of_mem_degreeLT_zero
      (by simpa [hs1] using typeIMOP_mem_degreeLT μ (steplineIndex 2 1) 1)
  have hA2 : typeIMOP μ (steplineIndex 2 2) 0 = C ((typeIMOP μ (steplineIndex 2 2) 0).coeff 0) :=
    eq_C_of_mem_degreeLT_one (by simpa [hs2] using typeIMOP_mem_degreeLT μ (steplineIndex 2 2) 0)
  have hB2 : typeIMOP μ (steplineIndex 2 2) 1 = C ((typeIMOP μ (steplineIndex 2 2) 1).coeff 0) :=
    eq_C_of_mem_degreeLT_one (by simpa [hs2] using typeIMOP_mem_degreeLT μ (steplineIndex 2 2) 1)
  have ha1_mul := typeIMOP_coeff_mul_integral (μ := μ) (n := ![1, 0]) (i := 0) (by simp)
    (by
      have hsub : (![1, 0] : Fin 2 → ℕ) - Pi.single 0 1 = 0 := by ext j; fin_cases j <;> simp
      rwa [hsub, ← hs0])
    (by rwa [← hs1])
  have hb2_mul := typeIMOP_coeff_mul_integral (μ := μ) (n := ![1, 1]) (i := 1) (by simp)
    (by
      have hsub : (![1, 1] : Fin 2 → ℕ) - Pi.single 1 1 = ![1, 0] := by
        ext j; fin_cases j <;> simp
      rwa [hsub, ← hs1])
    (by rwa [← hs2])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self] at ha1_mul hb2_mul
  rw [← hs1] at ha1_mul
  rw [← hs2] at hb2_mul
  exact ⟨_, _, _, left_ne_zero_of_mul_eq_one ha1_mul, left_ne_zero_of_mul_eq_one hb2_mul,
    hA1, hB1, hA2, hB2⟩

private lemma stepline_charmatrix_row_lincomb_two {μ : Fin 2 → Measure ℝ} {N : ℕ}
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (i₀ : Fin 2) (j : Fin N) :
    (∑ k : Fin N, typeIMOP μ (steplineIndex 2 (k + 1)) i₀ •
        (bandedHessenberg 2 (steplineRecCoeff μ) N).charmatrix k) j =
      ∑ l ∈ Finset.range 3,
        if N ≤ (j : ℕ) + l then
          C (steplineRecCoeff μ (j + l) l) * typeIMOP μ (steplineIndex 2 (j + l + 1)) i₀
        else 0 := by
  let H := bandedHessenberg 2 (steplineRecCoeff μ) N
  let M := H.charmatrix
  let Q : ℕ → ℝ[X] := fun m ↦ typeIMOP μ (steplineIndex 2 m) i₀
  have hsum_apply :
      (∑ k : Fin N, Q (k + 1) • M k) j = ∑ k : Fin N, Q (k + 1) * M k j := by
    simp [Finset.sum_apply, smul_eq_mul]
  have hM_sub : ∑ k : Fin N, Q (k + 1) * M k j =
      X * Q (j + 1) - ((fun k : Fin N ↦ Q (k + 1)) ᵥ* H.map C) j := by
    have hM_eq (k : Fin N) : M k j = (if k = j then X else 0) - C (H k j) := by
      by_cases hkj : k = j
      · subst hkj; simp [M, Matrix.charmatrix_apply_eq]
      · simp [M, hkj, Matrix.charmatrix_apply_ne]
    simp_rw [hM_eq, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
    have hz : ∑ k ∈ Finset.univ.erase j, Q (k + 1) * (if k = j then X else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    rw [hz, add_zero, mul_comm]
  rw [hsum_apply, hM_sub]
  have hpoly := stepline_vecMul_bandedHessenberg_poly (r := 2) (by omega) hn i₀ j
  rw [show (2 + 1 : ℕ) = 3 by rfl] at hpoly
  dsimp only [H, Q]
  linear_combination -hpoly

private lemma stepline_mahler_row_eval {μ : Fin 2 → Measure ℝ} (K : ℕ)
    (hn : ∀ m ≤ K + 4, IsNormalMultiIndex μ (steplineIndex 2 m)) (i₀ : Fin 2)
    (j : Fin (K + 2)) :
    (∑ k : Fin (K + 2), typeIMOP μ (steplineIndex 2 (k + 1)) i₀ •
        (bandedHessenberg 2 (steplineRecCoeff μ) (K + 2)).charmatrix k) j =
      if (j : ℕ) = K then
        C (steplineRecCoeff μ (K + 2) 2) * typeIMOP μ (steplineIndex 2 (K + 3)) i₀
      else if (j : ℕ) = K + 1 then
        C (steplineRecCoeff μ (K + 2) 1) * typeIMOP μ (steplineIndex 2 (K + 3)) i₀ +
          C (steplineRecCoeff μ (K + 3) 2) * typeIMOP μ (steplineIndex 2 (K + 4)) i₀
      else 0 := by
  rw [stepline_charmatrix_row_lincomb_two (N := K + 2) (fun m hm ↦ hn m (by omega)) i₀ j]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
  rw [ite_eq_right (by have := j.isLt; omega : ¬(K + 2 ≤ (j : ℕ))), zero_add]
  by_cases hjK : (j : ℕ) = K
  · rw [ite_eq_right (by omega : ¬(K + 2 ≤ (j : ℕ) + 1)),
      ite_eq_left (by omega : K + 2 ≤ (j : ℕ) + 2), zero_add, ite_eq_left hjK, hjK]
  · by_cases hjK1 : (j : ℕ) = K + 1
    · rw [ite_eq_left (by omega : K + 2 ≤ (j : ℕ) + 1),
        ite_eq_left (by omega : K + 2 ≤ (j : ℕ) + 2), ite_eq_right hjK, ite_eq_left hjK1,
        hjK1]
    · rw [ite_eq_right (by have := j.isLt; omega : ¬(K + 2 ≤ (j : ℕ) + 1)),
        ite_eq_right (by have := j.isLt; omega : ¬(K + 2 ≤ (j : ℕ) + 2)),
        ite_eq_right hjK, ite_eq_right hjK1, add_zero]

private lemma stepline_mahler_M₂_det {μ : Fin 2 → Measure ℝ} (K : ℕ)
    (hn : ∀ m ≤ K + 4, IsNormalMultiIndex μ (steplineIndex 2 m))
    (M : Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ[X])
    (hM : M = (bandedHessenberg 2 (steplineRecCoeff μ) (K + 2)).charmatrix)
    (rQ : Fin 2 → Fin (K + 2) → ℝ[X])
    (hrQ : ∀ i₀, rQ i₀ = ∑ k : Fin (K + 2), typeIMOP μ (steplineIndex 2 (k + 1)) i₀ • M k) :
    ((M.updateRow 0 (rQ 0)).updateRow ⟨1, by omega⟩ (rQ 1)).det =
      C ((∏ i : Fin K, (-steplineRecCoeff μ ((i : ℕ) + 2) 2)) *
          (steplineRecCoeff μ (K + 2) 2 * steplineRecCoeff μ (K + 3) 2)) *
        (typeIMOP μ (steplineIndex 2 (K + 3)) 0 * typeIMOP μ (steplineIndex 2 (K + 4)) 1 -
          typeIMOP μ (steplineIndex 2 (K + 4)) 0 * typeIMOP μ (steplineIndex 2 (K + 3)) 1) := by
  let idx1 : Fin (K + 2) := ⟨1, by omega⟩
  have hidx01 : (0 : Fin (K + 2)) ≠ idx1 := by simp [idx1]
  let M₁ := M.updateRow 0 (rQ 0)
  let M₂ := M₁.updateRow idx1 (rQ 1)
  let σ : Equiv.Perm (Fin (K + 2)) := Equiv.addRight 1 * Equiv.addRight 1
  have hσ_sign : Equiv.Perm.sign σ = 1 := by simp only [σ, map_mul, Int.units_mul_self]
  let Bblk : Matrix (Fin K ⊕ Fin 2) (Fin K ⊕ Fin 2) ℝ[X] :=
    (M₂.submatrix σ id).submatrix finSumFinEquiv finSumFinEquiv
  have hBblk_det : Bblk.det = M₂.det := by
    rw [Matrix.det_submatrix_equiv_self finSumFinEquiv (M₂.submatrix σ id),
      Matrix.det_permute σ M₂, hσ_sign]
    simp
  have hσ_val (x : Fin (K + 2)) : (σ x : ℕ) = ((x : ℕ) + 2) % (K + 2) := by
    have h1 : ((1 : Fin (K + 2)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    change (((x + 1) + 1 : Fin (K + 2)) : ℕ) = _
    simp only [Fin.val_add, h1, Nat.mod_add_mod]
  have hσ_inl (i : Fin K) : σ (Fin.castAdd 2 i) = ⟨(i : ℕ) + 2, by omega⟩ := by
    ext; rw [hσ_val]; simp only [Fin.val_castAdd]; exact Nat.mod_eq_of_lt (by omega)
  have hσ_inr (j : Fin 2) : σ (Fin.natAdd K j) = ⟨(j : ℕ), by omega⟩ := by
    ext; rw [hσ_val]; simp only [Fin.val_natAdd]
    rw [show K + (j : ℕ) + 2 = (j : ℕ) + (K + 2) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hM₂_row (i : Fin 2) (col : Fin (K + 2)) : M₂ ⟨(i : ℕ), by omega⟩ col = rQ i col := by
    fin_cases i
    · change M₂ 0 col = rQ 0 col
      simp [M₂, M₁, Matrix.updateRow_ne hidx01]
    · change M₂ idx1 col = rQ 1 col
      simp [M₂]
  have h21 : Bblk.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    simp only [Bblk, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hσ_inr, Matrix.zero_apply]
    rw [hM₂_row i (Fin.castAdd 2 j), hrQ i, hM, stepline_mahler_row_eval K hn i (Fin.castAdd 2 j)]
    have hjlt : ((Fin.castAdd 2 j : Fin (K + 2)) : ℕ) < K := by simp
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hB11_eq (i j : Fin K) :
      Bblk.toBlocks₁₁ i j = M ⟨(i : ℕ) + 2, by omega⟩ (Fin.castAdd 2 j) := by
    simp only [Bblk, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      finSumFinEquiv_apply_left, hσ_inl]
    have hne1 : (⟨(i : ℕ) + 2, by omega⟩ : Fin (K + 2)) ≠ idx1 := by simp [Fin.ext_iff, idx1]
    have hne0 : (⟨(i : ℕ) + 2, by omega⟩ : Fin (K + 2)) ≠ 0 := by simp [Fin.ext_iff]
    dsimp only [M₂, M₁]
    rw [Matrix.updateRow_ne hne1, Matrix.updateRow_ne hne0]
  have hB11_tri : Bblk.toBlocks₁₁.IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have hne : (⟨(i : ℕ) + 2, by omega⟩ : Fin (K + 2)) ≠ Fin.castAdd 2 j := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd] at hv
      exact absurd hv (by omega)
    rw [hB11_eq i j, hM, Matrix.charmatrix_apply_ne _ _ _ hne, bandedHessenberg_apply,
      ite_eq_right (by simp only [Fin.val_castAdd]; omega),
      ite_eq_right (by simp only [Fin.val_castAdd]; omega),
      map_zero, neg_zero]
  have hB11_diag (i : Fin K) :
      Bblk.toBlocks₁₁ i i = C (-steplineRecCoeff μ ((i : ℕ) + 2) 2) := by
    rw [hB11_eq i i, hM, Matrix.charmatrix_apply_ne _ _ _ (by simp [Fin.ext_iff]),
      bandedHessenberg_apply,
      ite_eq_right (by simp only [Fin.val_castAdd]; omega), ite_eq_left (by simp)]
    simp only [Fin.val_castAdd, Nat.add_sub_cancel_left, map_neg]
  have hB11_det : Bblk.toBlocks₁₁.det =
      C (∏ i : Fin K, (-steplineRecCoeff μ ((i : ℕ) + 2) 2)) := by
    rw [Matrix.det_of_isUpperTriangular hB11_tri]
    simp_rw [hB11_diag, map_prod]
  have hB22_col (i j : Fin 2) : Bblk.toBlocks₂₂ i j = rQ i (Fin.natAdd K j) := by
    simp only [Bblk, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      finSumFinEquiv_apply_right, hσ_inr]
    exact hM₂_row i (Fin.natAdd K j)
  have hB22_det : Bblk.toBlocks₂₂.det =
      C (steplineRecCoeff μ (K + 2) 2 * steplineRecCoeff μ (K + 3) 2) *
        (typeIMOP μ (steplineIndex 2 (K + 3)) 0 * typeIMOP μ (steplineIndex 2 (K + 4)) 1 -
          typeIMOP μ (steplineIndex 2 (K + 4)) 0 * typeIMOP μ (steplineIndex 2 (K + 3)) 1) := by
    have hc0 (i : Fin 2) : Bblk.toBlocks₂₂ i 0 =
        C (steplineRecCoeff μ (K + 2) 2) * typeIMOP μ (steplineIndex 2 (K + 3)) i := by
      rw [hB22_col i 0, hrQ i, hM, stepline_mahler_row_eval K hn i (Fin.natAdd K 0)]
      simp [Fin.val_natAdd]
    have hc1 (i : Fin 2) : Bblk.toBlocks₂₂ i 1 =
        C (steplineRecCoeff μ (K + 2) 1) * typeIMOP μ (steplineIndex 2 (K + 3)) i +
          C (steplineRecCoeff μ (K + 3) 2) * typeIMOP μ (steplineIndex 2 (K + 4)) i := by
      rw [hB22_col i 1, hrQ i, hM, stepline_mahler_row_eval K hn i (Fin.natAdd K 1)]
      simp [Fin.val_natAdd]
    rw [Matrix.det_fin_two, hc0 0, hc0 1, hc1 0, hc1 1, map_mul]
    ring
  have hBblk_prod : Bblk.det = Bblk.toBlocks₁₁.det * Bblk.toBlocks₂₂.det := by
    conv_lhs => rw [← Bblk.fromBlocks_toBlocks, h21]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  change M₂.det = _
  rw [← hBblk_det, hBblk_prod, hB11_det, hB22_det, ← mul_assoc, ← map_mul]

private lemma mahler_relation_stepline_two_of_two_le {μ : Fin 2 → Measure ℝ} (K : ℕ)
    (hn : ∀ m ≤ K + 4, IsNormalMultiIndex μ (steplineIndex 2 m))
    {a₁ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hA1 : typeIMOP μ (steplineIndex 2 1) 0 = C a₁)
    (hB1 : typeIMOP μ (steplineIndex 2 1) 1 = 0)
    (hB2 : typeIMOP μ (steplineIndex 2 2) 1 = C b₂) :
    ∃ c₃ : ℝ, c₃ ≠ 0 ∧
      typeIMOP μ (steplineIndex 2 (K + 3)) 0 * typeIMOP μ (steplineIndex 2 (K + 4)) 1 -
        typeIMOP μ (steplineIndex 2 (K + 4)) 0 * typeIMOP μ (steplineIndex 2 (K + 3)) 1 =
      C c₃ * typeIIMOP μ (steplineIndex 2 (K + 2)) := by
  let H := bandedHessenberg 2 (steplineRecCoeff μ) (K + 2)
  let M := H.charmatrix
  have hM_det : M.det = typeIIMOP μ (steplineIndex 2 (K + 2)) :=
    bandedHessenberg_charpoly (by omega) (K + 2) (fun m hm ↦ hn m (by omega))
  let rQ (i₀ : Fin 2) : Fin (K + 2) → ℝ[X] :=
    ∑ k : Fin (K + 2), typeIMOP μ (steplineIndex 2 (k + 1)) i₀ • M k
  let M₁ := M.updateRow 0 (rQ 0)
  have hM₁_det : M₁.det = C a₁ * M.det := by
    have h := Matrix.det_updateRow_sum M 0
      (fun k : Fin (K + 2) ↦ typeIMOP μ (steplineIndex 2 (k + 1)) 0)
    simpa only [M₁, rQ, smul_eq_mul, Fin.val_zero, zero_add, hA1] using h
  let idx1 : Fin (K + 2) := ⟨1, by omega⟩
  have hrB_M₁ : ∑ k : Fin (K + 2), typeIMOP μ (steplineIndex 2 (k + 1)) 1 • M₁ k = rQ 1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      have hB1' : typeIMOP μ (steplineIndex 2 (0 + 1)) 1 = 0 := by simpa only [zero_add] using hB1
      simp [hB1']
    · simp [M₁, Matrix.updateRow_ne hk0]
  let M₂ := M₁.updateRow idx1 (rQ 1)
  have hM₂_det : M₂.det = C (a₁ * b₂) * M.det := by
    have h := Matrix.det_updateRow_sum M₁ idx1
      (fun k : Fin (K + 2) ↦ typeIMOP μ (steplineIndex 2 (k + 1)) 1)
    rw [hrB_M₁] at h
    change M₂.det = typeIMOP μ (steplineIndex 2 ((idx1 : ℕ) + 1)) 1 • M₁.det at h
    rw [h, show (idx1 : ℕ) + 1 = 2 by rfl, hB2, smul_eq_mul, hM₁_det, ← mul_assoc, ← map_mul,
      mul_comm b₂ a₁]
  have hM₂_blk := stepline_mahler_M₂_det K hn M rfl rQ (fun _ ↦ rfl)
  let p₁ : ℝ := ∏ i : Fin K, (-steplineRecCoeff μ ((i : ℕ) + 2) 2)
  let dK2 : ℝ := steplineRecCoeff μ (K + 2) 2
  let dK3 : ℝ := steplineRecCoeff μ (K + 3) 2
  have hp₁ : p₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr
    (steplineRecCoeff_r_ne_zero (hr := by omega) (hrn := by omega) (fun m hm ↦ hn m (by omega)))
  have hdK2 : dK2 ≠ 0 :=
    steplineRecCoeff_r_ne_zero (hr := by omega) (hrn := by omega) (fun m hm ↦ hn m (by omega))
  have hdK3 : dK3 ≠ 0 :=
    steplineRecCoeff_r_ne_zero (hr := by omega) (hrn := by omega) (fun m hm ↦ hn m (by omega))
  let denom : ℝ := p₁ * (dK2 * dK3)
  have hdenom : denom ≠ 0 := mul_ne_zero hp₁ (mul_ne_zero hdK2 hdK3)
  have hmaster : C denom *
      (typeIMOP μ (steplineIndex 2 (K + 3)) 0 * typeIMOP μ (steplineIndex 2 (K + 4)) 1 -
        typeIMOP μ (steplineIndex 2 (K + 4)) 0 * typeIMOP μ (steplineIndex 2 (K + 3)) 1) =
      C (a₁ * b₂) * typeIIMOP μ (steplineIndex 2 (K + 2)) := by
    rw [← hM₂_blk, hM₂_det, hM_det]
  refine ⟨(a₁ * b₂) / denom, div_ne_zero (mul_ne_zero ha₁ hb₂) hdenom, ?_⟩
  have hinv : C denom⁻¹ * C denom = (1 : ℝ[X]) := by rw [← map_mul, inv_mul_cancel₀ hdenom, map_one]
  rw [← one_mul (_ * _ - _ * _), ← hinv, mul_assoc, hmaster, ← mul_assoc, ← map_mul, div_eq_inv_mul]

/-- **Mahler determinant relation (`r = 2`)**: under stepline normality up to `N + 2`, there exists
a nonzero constant `c₃ : ℝ` such that
`A_{N + 1} * B_{N + 2} - A_{N + 2} * B_{N + 1} = C c₃ * P_N`. -/
theorem mahler_relation_stepline_two {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    ∃ c₃ : ℝ, c₃ ≠ 0 ∧
      typeIMOP μ (steplineIndex 2 (N + 1)) 0 * typeIMOP μ (steplineIndex 2 (N + 2)) 1 -
        typeIMOP μ (steplineIndex 2 (N + 2)) 0 * typeIMOP μ (steplineIndex 2 (N + 1)) 1 =
      C c₃ * typeIIMOP μ (steplineIndex 2 N) := by
  obtain ⟨a₁, b₂, a₂, ha₁, hb₂, hA1, hB1, hA2, hB2⟩ :=
    stepline_two_base (hn 0 (by omega)) (hn 1 (by omega)) (hn 2 (by omega))
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · obtain rfl : N = 0 := by omega
    refine ⟨a₁ * b₂, mul_ne_zero ha₁ hb₂, ?_⟩
    simp only [zero_add]
    rw [hA1, hB2, hB1, mul_zero, sub_zero, ← map_mul, steplineIndex_zero, typeIIMOP_zero, mul_one]
  · have hd2 : steplineRecCoeff μ 2 2 ≠ 0 :=
      steplineRecCoeff_r_ne_zero (hr := by omega) (hrn := le_rfl) (fun m hm ↦ hn m (by omega))
    have hrec_A := congrFun (stepline_recurrence_typeI (r := 2) (by omega) (n := 1) le_rfl
      (fun m hm ↦ hn m (by omega))) 0
    have hrec_B := congrFun (stepline_recurrence_typeI (r := 2) (by omega) (n := 1) le_rfl
      (fun m hm ↦ hn m (by omega))) 1
    have hrec_P := stepline_recurrence_typeII (r := 2) (by omega) 0 (fun m hm ↦ hn m (by omega))
    have hs01 : steplineRecCoeff μ 0 1 = 0 := steplineRecCoeff_of_lt μ (by omega)
    have hs02 : steplineRecCoeff μ 0 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
      steplineIndex_zero, typeIIMOP_zero, hs01, hs02, map_zero, zero_mul, add_zero] at hrec_P
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
      steplineIndex_zero, typeIMOP_zero, Pi.zero_apply] at hrec_A hrec_B
    have hP1 : typeIIMOP μ (steplineIndex 2 1) = X - C (steplineRecCoeff μ 0 0) := by
      linear_combination -hrec_P
    have hmul_det : C (steplineRecCoeff μ 2 2) *
        (typeIMOP μ (steplineIndex 2 (1 + 1)) 0 * typeIMOP μ (steplineIndex 2 (1 + 2)) 1 -
          typeIMOP μ (steplineIndex 2 (1 + 2)) 0 * typeIMOP μ (steplineIndex 2 (1 + 1)) 1) =
        C (-(a₁ * b₂)) * typeIIMOP μ (steplineIndex 2 1) := by
      simp only [show (1 + 1 : ℕ) = 2 by rfl, show (1 + 2 : ℕ) = 3 by rfl,
        show (2 - 1 : ℕ) = 1 by rfl, show (3 - 1 : ℕ) = 2 by rfl,
        hP1, map_neg, map_mul] at hrec_A hrec_B ⊢
      rw [hA1, hA2] at hrec_A
      rw [hB1, hB2] at hrec_B
      rw [hA2, hB2]
      linear_combination C b₂ * hrec_A - C a₂ * hrec_B
    refine ⟨-(a₁ * b₂) / steplineRecCoeff μ 2 2,
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha₁ hb₂)) hd2, ?_⟩
    have hinv : C (steplineRecCoeff μ 2 2)⁻¹ * C (steplineRecCoeff μ 2 2) = (1 : ℝ[X]) := by
      rw [← map_mul, inv_mul_cancel₀ hd2, map_one]
    rw [← one_mul (_ * _ - _ * _), ← hinv, mul_assoc, hmul_det, ← mul_assoc, ← map_mul,
      div_eq_inv_mul]
  · obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, (Nat.sub_add_cancel hN2).symm⟩
    simpa only [show K + 2 + 1 = K + 3 by omega, show K + 2 + 2 = K + 4 by omega] using
      mahler_relation_stepline_two_of_two_le K hn ha₁ hb₂ hA1 hB1 hB2

/-! ### Property 6 and left eigenspace characterization -/

/-- Existence of a nontrivial coefficient pair `(C₁, C₂) ≠ (0, 0)` annihilating the `N + 1` and
`N + 2` Type I stepline polynomials at any root `x` of `P_N` (`r = 2`). -/
theorem exists_left_eigenvector_coeffs {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex 2 N)).eval x = 0) :
    ∃ C₁ C₂ : ℝ, (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧
      C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
        C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x = 0 ∧
      C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x +
        C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x = 0 := by
  obtain ⟨c₃, _, hmah⟩ := mahler_relation_stepline_two N hn
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval x) hmah
  simp only [eval_sub, eval_mul, eval_C, hx, mul_zero] at hev
  let a11 := (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x
  let b12 := (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x
  let a21 := (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x
  let b22 := (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x
  by_cases h1 : a11 ≠ 0 ∨ b12 ≠ 0
  · refine ⟨b12, -a11, ?_, by change b12 * a11 + (-a11) * b12 = 0; ring, ?_⟩
    · rcases h1 with ha | hb
      · exact Or.inr (neg_ne_zero.mpr ha)
      · exact Or.inl hb
    · change b12 * a21 + (-a11) * b22 = 0
      change a11 * b22 - a21 * b12 = 0 at hev
      linear_combination -hev
  · push Not at h1
    dsimp only [a11, b12] at h1
    by_cases h2 : a21 ≠ 0 ∨ b22 ≠ 0
    · refine ⟨b22, -a21, ?_, by simp [h1.1, h1.2], by change b22 * a21 + (-a21) * b22 = 0; ring⟩
      rcases h2 with ha | hb
      · exact Or.inr (neg_ne_zero.mpr ha)
      · exact Or.inl hb
    · push Not at h2
      dsimp only [a21, b22] at h2
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1], by simp [h2.1]⟩

/-- Any pair `(C₁, C₂)` satisfying the boundary system at `x` generates a left eigenvector of
`bandedHessenberg 2 (steplineRecCoeff μ) N` for `x` (`1 ≤ N`). -/
theorem left_eigenvector_of_coeffs {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x C₁ C₂ : ℝ}
    (h1 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x = 0)
    (h2 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x = 0) :
    (fun k : Fin N ↦
        C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ᵥ*
      bandedHessenberg 2 (steplineRecCoeff μ) N =
      x • fun k : Fin N ↦
        C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x := by
  simpa [h1, h2] using stepline_vecMul_bandedHessenberg_two hN C₁ C₂ hn x

/-- Nonvanishing of the generated Type I left eigenvector whenever `(C₁, C₂) ≠ (0, 0)` and the
first boundary condition holds at `x` (`1 ≤ N`). -/
theorem left_eigenvector_ne_zero_of_coeffs {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x C₁ C₂ : ℝ}
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0)
    (h1 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x = 0) :
    (fun k : Fin N ↦
      C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
        C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ≠ 0 := by
  obtain ⟨a₁, b₂, _, ha₁, hb₂, hA1, hB1, _, hB2⟩ :=
    stepline_two_base (hn 0 (by omega)) (hn 1 (by omega)) (hn 2 (by omega))
  intro hu0
  have hu0_fst := congrFun hu0 ⟨0, hN⟩
  dsimp only at hu0_fst
  rw [zero_add, hA1, hB1, eval_C, eval_zero, mul_zero, add_zero] at hu0_fst
  have hC₁ : C₁ = 0 := (mul_eq_zero.mp hu0_fst).resolve_right ha₁
  have hC₂ : C₂ = 0 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · rw [hC₁, zero_mul, zero_add, show 1 + 1 = 2 by rfl, hB2, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_right hb₂
    · have hu0_snd := congrFun hu0 ⟨1, hN2⟩
      dsimp only at hu0_snd
      rw [hC₁, zero_mul, zero_add, show 1 + 1 = 2 by rfl, hB2, eval_C] at hu0_snd
      exact (mul_eq_zero.mp hu0_snd).resolve_right hb₂
  rcases hC with hne | hne
  · exact hne hC₁
  · exact hne hC₂

/-- Dimension of the left eigenspace of `bandedHessenberg r (steplineRecCoeff μ) N` at `lam : ℝ`
for general `1 ≤ r` and `1 ≤ N`: equals `1` if `P_N(lam) = 0` and `0` otherwise. -/
theorem finrank_ker_bandedHessenberg_transpose_sub_smul {r : ℕ} (hr : 1 ≤ r)
    {μ : Fin r → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex r m)) (lam : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin
        ((bandedHessenberg r (steplineRecCoeff μ) N)ᵀ -
          lam • (1 : Matrix (Fin N) (Fin N) ℝ)))) =
      if (typeIIMOP μ (steplineIndex r N)).eval lam = 0 then 1 else 0 := by
  let H := bandedHessenberg r (steplineRecCoeff μ) N
  let A := H - lam • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hAT : Hᵀ - lam • (1 : Matrix (Fin N) (Fin N) ℝ) = Aᵀ := by simp [A]
  have hrank : Aᵀ.rank = A.rank := Matrix.rank_transpose A
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℝ (Fin N → ℝ) at h1
  change Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
    Module.finrank ℝ (Fin N → ℝ) at h2
  rw [hAT, show Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) by omega]
  exact finrank_ker_bandedHessenberg_sub_smul hr hN hn lam

/-- Every eigenvalue corresponding to a nonzero left eigenvector of
`bandedHessenberg r (steplineRecCoeff μ) N` (`1 ≤ r`, `1 ≤ N`) is a root of `P_N`. -/
theorem typeIIMOP_eval_eq_zero_of_vecMul_eq_smul {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hn : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex r m)) {lam : ℝ}
    {u : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg r (steplineRecCoeff μ) N = lam • u) :
    (typeIIMOP μ (steplineIndex r N)).eval lam = 0 := by
  by_contra hne
  let L := Matrix.mulVecLin ((bandedHessenberg r (steplineRecCoeff μ) N)ᵀ -
    lam • (1 : Matrix (Fin N) (Fin N) ℝ))
  have hmem : u ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_transpose, hu, sub_self]
  have hdim : Module.finrank ℝ (LinearMap.ker L) = 0 := by
    rw [finrank_ker_bandedHessenberg_transpose_sub_smul hr hN hn lam, ite_eq_right hne]
  have hbot : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp hdim
  rw [hbot, Submodule.mem_bot] at hmem
  exact hu_ne hmem

/-- Given a fixed nontrivial solution `(C₁, C₂)` of the boundary system at `lam`, every left
eigenvector for `lam` is a scalar multiple of the generated Type I vector (`r = 2`, `1 ≤ N`). -/
theorem vecMul_bandedHessenberg_two_eq_smul_iff_of_coeffs {μ : Fin 2 → Measure ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {lam C₁ C₂ : ℝ}
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0)
    (h1 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval lam +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval lam = 0)
    (h2 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval lam +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval lam = 0)
    (u : Fin N → ℝ) :
    u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = lam • u ↔
      ∃ α : ℝ,
        u = α • fun k : Fin N ↦
          C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval lam +
            C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval lam := by
  let H := bandedHessenberg 2 (steplineRecCoeff μ) N
  let u₀ : Fin N → ℝ := fun k ↦
    C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval lam +
      C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval lam
  have hu₀_eig : u₀ ᵥ* H = lam • u₀ := left_eigenvector_of_coeffs hN hn h1 h2
  have hu₀_ne : u₀ ≠ 0 :=
    left_eigenvector_ne_zero_of_coeffs hN (fun m hm ↦ hn m (by omega)) hC h1
  constructor
  · intro hu
    let L := Matrix.mulVecLin (Hᵀ - lam • (1 : Matrix (Fin N) (Fin N) ℝ))
    have hmem_u : u ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_transpose, hu, sub_self]
    have hmem_u₀ : u₀ ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_transpose, hu₀_eig, sub_self]
    have hroot : (typeIIMOP μ (steplineIndex 2 N)).eval lam = 0 :=
      typeIIMOP_eval_eq_zero_of_vecMul_eq_smul (by omega) hN (fun m hm ↦ hn m (by omega))
        hu₀_ne hu₀_eig
    have hdim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
      rw [finrank_ker_bandedHessenberg_transpose_sub_smul (by omega) hN
        (fun m hm ↦ hn m (by omega)) lam, ite_eq_left hroot]
    obtain ⟨v₀, _, hv₀⟩ := finrank_eq_one_iff'.mp hdim
    obtain ⟨a, ha⟩ := hv₀ ⟨u, hmem_u⟩
    obtain ⟨b, hb⟩ := hv₀ ⟨u₀, hmem_u₀⟩
    have hb_ne : b ≠ 0 := fun hb0 ↦ hu₀_ne (by simpa [hb0] using (congrArg Subtype.val hb).symm)
    refine ⟨a / b, ?_⟩
    have ha_val := congrArg Subtype.val ha
    have hb_val := congrArg Subtype.val hb
    dsimp only [SetLike.val_smul] at ha_val hb_val
    calc
      u = a • v₀.1 := ha_val.symm
      _ = (a / b) • (b • v₀.1) := by rw [smul_smul, div_mul_cancel₀ a hb_ne]
      _ = (a / b) • u₀ := by rw [hb_val]
  · rintro ⟨α, rfl⟩
    rw [Matrix.smul_vecMul, hu₀_eig, smul_comm]

/-- **Complete left eigenspace characterization (`r = 2`, `1 ≤ N`)**: `u ᵥ* H_N = lam • u` holds
if and only if `u` is a linear combination of the Type I stepline polynomials at `lam` satisfying
both boundary equations `C₁ A_{N + 1}(lam) + C₂ B_{N + 1}(lam) = 0` and
`C₁ A_{N + 2}(lam) + C₂ B_{N + 2}(lam) = 0`. -/
theorem vecMul_bandedHessenberg_two_eq_smul_iff {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (lam : ℝ) (u : Fin N → ℝ) :
    u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = lam • u ↔
      ∃ C₁ C₂ : ℝ,
        C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval lam +
          C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval lam = 0 ∧
        C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval lam +
          C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval lam = 0 ∧
        u = fun k : Fin N ↦
          C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval lam +
            C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval lam := by
  constructor
  · intro hu
    by_cases hu0 : u = 0
    · refine ⟨0, 0, by simp, by simp, ?_⟩
      ext k; simp [hu0]
    · have hroot := typeIIMOP_eval_eq_zero_of_vecMul_eq_smul (by omega) hN
        (fun m hm ↦ hn m (by omega)) hu0 hu
      obtain ⟨C₁₀, C₂₀, hC, h1, h2⟩ := exists_left_eigenvector_coeffs N hn hroot
      obtain ⟨α, hα⟩ :=
        (vecMul_bandedHessenberg_two_eq_smul_iff_of_coeffs hN hn hC h1 h2 u).mp hu
      refine ⟨α * C₁₀, α * C₂₀, by linear_combination α * h1, by linear_combination α * h2, ?_⟩
      ext k
      have hk := congrFun hα k
      simp only [Pi.smul_apply, smul_eq_mul] at hk
      linarith
  · rintro ⟨C₁, C₂, h1, h2, rfl⟩
    exact left_eigenvector_of_coeffs hN hn h1 h2

/-! ### Simple-root biorthogonal pairing nonvanishing -/

/-- **Automatic pairing nonvanishing at simple roots (`1 ≤ r`, `1 ≤ N`)**: if `x` is a simple
root of `P_N` (`P_N(x) = 0` and `P_N'(x) ≠ 0`), then every nonzero left eigenvector `u` and nonzero
right eigenvector `v` of `bandedHessenberg r (steplineRecCoeff μ) N` for `x` satisfy
`dotProduct u v ≠ 0`. -/
theorem dotProduct_left_right_eigenvector_ne_zero {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hn : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex r m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex r N)).eval x = 0)
    (hx' : (typeIIMOP μ (steplineIndex r N)).derivative.eval x ≠ 0)
    {u v : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg r (steplineRecCoeff μ) N = x • u)
    (hv_ne : v ≠ 0)
    (hv : bandedHessenberg r (steplineRecCoeff μ) N *ᵥ v = x • v) :
    dotProduct u v ≠ 0 := by
  intro hdot
  let H := bandedHessenberg r (steplineRecCoeff μ) N
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    Matrix.mulVecLin (H - x • (1 : Matrix (Fin N) (Fin N) ℝ))
  let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := dotProduct u
      map_add' := fun a b ↦ dotProduct_add u a b
      map_smul' := fun c a ↦ by simp [dotProduct_smul] }
  have hle : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change dotProduct u ((H - x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) = 0
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hu,
      sub_self, zero_dotProduct]
  have hrange_T : Module.finrank ℝ (LinearMap.range T) = N - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hker : Module.finrank ℝ (LinearMap.ker T) = 1 := by
      rw [finrank_ker_bandedHessenberg_sub_smul hr hN hn x, ite_eq_left hx]
    rw [Module.finrank_fin_fun ℝ, hker] at hsum
    omega
  have hrange_φ : LinearMap.range φ = ⊤ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    have hi₀' : u i₀ ≠ 0 := by simpa using hi₀
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨(c / u i₀) • Pi.single i₀ 1, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, dotProduct_single, smul_eq_mul,
      mul_one]
    exact div_mul_cancel₀ c hi₀'
  have hker_φ : Module.finrank ℝ (LinearMap.ker φ) = N - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, finrank_top, Module.finrank_self, Module.finrank_fin_fun ℝ] at hsum
    omega
  have hv_mem : v ∈ LinearMap.range T := by
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrange_T.trans hker_φ.symm), LinearMap.mem_ker]
    exact hdot
  obtain ⟨w, hw⟩ := hv_mem
  have hTv : T v = 0 := by
    change (H - x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
  have hHw : H *ᵥ w = v + x • w := by
    change (H - x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w = v at hw
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hw
    exact hw
  let f : Fin 2 → (Fin N → ℝ) := ![v, w]
  have hlin : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • v + g 1 • w = 0 := by simpa [f, Fin.sum_univ_two] using hg
    have hTg : T (g 0 • v + g 1 • w) = 0 := by rw [hg', map_zero]
    rw [map_add, map_smul, map_smul, hTv, hw, smul_zero, zero_add] at hTg
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hTg).resolve_right hv_ne
    rw [hg1, zero_smul, add_zero] at hg'
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg').resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  classical
  let b := Module.Basis.sumExtend hlin
  let ι := Module.Basis.sumExtendIndex hlin
  have hfin_idx : Finite (Fin 2 ⊕ ι) := Module.Finite.finite_basis b
  have hfin_ι : Finite ι := @Finite.of_injective ι (Fin 2 ⊕ ι) hfin_idx Sum.inr Sum.inr_injective
  let _ : Fintype ι := @Fintype.ofFinite ι hfin_ι
  have hb_inl (i : Fin 2) : b (Sum.inl i) = f i := by
    simp only [b, Module.Basis.sumExtend, Module.Basis.coe_reindex, Function.comp_apply,
      Module.Basis.coe_extend]
    rfl
  have hbv : b (Sum.inl 0) = v := hb_inl 0
  have hbw : b (Sum.inl 1) = w := hb_inl 1
  let M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ := LinearMap.toMatrix b b H.mulVecLin
  have hcol0 (i : Fin 2 ⊕ ι) : M i (Sum.inl 0) = if i = Sum.inl 0 then x else 0 := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hbv, Matrix.mulVecLin_apply]
    change b.repr (H *ᵥ v) i = _
    rw [hv, ← hbv, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    by_cases hi : i = Sum.inl 0
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  have hcol1 (i : Fin 2 ⊕ ι) :
      M i (Sum.inl 1) = (if i = Sum.inl 0 then 1 else 0) + (if i = Sum.inl 1 then x else 0) := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hbw, Matrix.mulVecLin_apply]
    change b.repr (H *ᵥ w) i = _
    rw [hHw, ← hbv, ← hbw, map_add, map_smul, b.repr_self, b.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h0 : i = Sum.inl 0
    · subst h0; simp
    · by_cases h1 : i = Sum.inl 1
      · subst h1; simp
      · simp [h0, Ne.symm h0, h1, Ne.symm h1]
  have hM21 : M.toBlocks₂₁ = 0 := by
    ext i j
    fin_cases j
    · simp [Matrix.toBlocks₂₁, hcol0]
    · simp [Matrix.toBlocks₂₁, hcol1]
  have hM11_tri : M.toBlocks₁₁.IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    fin_cases i <;> fin_cases j <;>
      first
      | (dsimp at hij'; omega)
      | (change M (Sum.inl 1) (Sum.inl 0) = 0; simp [hcol0])
  have hM11_diag (i : Fin 2) : M.toBlocks₁₁ i i = x := by
    fin_cases i
    · change M (Sum.inl 0) (Sum.inl 0) = x; simp [hcol0]
    · change M (Sum.inl 1) (Sum.inl 1) = x; simp [hcol1]
  have hM11_char : M.toBlocks₁₁.charpoly = (X - C x) ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular M.toBlocks₁₁ hM11_tri]
    simp_rw [hM11_diag]
    simp [sq]
  have hchar_dvd : (X - C x) ^ 2 ∣ typeIIMOP μ (steplineIndex r N) := by
    rw [← bandedHessenberg_charpoly hr N hn, ← Matrix.charpoly_mulVecLin,
      ← LinearMap.charpoly_toMatrix H.mulVecLin b]
    change (X - C x) ^ 2 ∣ M.charpoly
    conv_rhs => rw [← M.fromBlocks_toBlocks, hM21]
    rw [Matrix.charpoly_fromBlocks_zero₂₁, hM11_char]
    exact dvd_mul_right _ _
  obtain ⟨Q, hQ⟩ := hchar_dvd
  have hderiv : (typeIIMOP μ (steplineIndex r N)).derivative =
      C 2 * (X - C x) * Q + (X - C x) ^ 2 * Q.derivative := by
    rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  exact hx' (by rw [hderiv]; simp)

end Polynomial
