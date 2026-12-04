/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.VandermondeStencil

/-!
# Symmetric Uniform Staggered-Grid Finite-Difference Weights

This module develops the reduced odd-square Vandermonde system for symmetric uniform staggered-grid
first-derivative stencils of arbitrary order `2L`, proves equivalence with the full `2L`-node
shifted Vandermonde weight matrix, and derives closed-form benchmark weights for `L = 1, 2, 3`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumericalAnalysis.oddSqNode`: odd-square nodes `(2i + 1)^2` for `i : Fin L`.
* `PaperLib.NumericalAnalysis.staggeredUniformWeights`: reduced weight vector `b : Fin L → K`
  solving `(Matrix.vandermonde (oddSqNode L))ᵀ *ᵥ b = Pi.single ⟨0, hL⟩ 1`.
* `PaperLib.NumericalAnalysis.uniformStaggeredNodes`: symmetric `2L`-node uniform staggered grid
  `±(i + 1 / 2) Δx` centered at `0`.

## Main results

* `PaperLib.NumericalAnalysis.oddSqNode_injective`,
  `PaperLib.NumericalAnalysis.isUnit_oddSqVandermondeTranspose`: injectivity of odd-square nodes
  and invertibility of the reduced `L × L` transposed Vandermonde system in characteristic zero.
* `PaperLib.NumericalAnalysis.sum_staggeredUniformWeights_mul_pow`,
  `PaperLib.NumericalAnalysis.staggeredUniformWeights_eq_of_moments`,
  `PaperLib.NumericalAnalysis.staggeredUniformWeights_eq_iff`,
  `PaperLib.NumericalAnalysis.sum_staggeredUniformWeights`: odd-square moment equations,
  uniqueness characterization, and unit weight sum.
* `PaperLib.NumericalAnalysis.uniformStaggeredNodes_pos`,
  `PaperLib.NumericalAnalysis.uniformStaggeredNodes_neg`,
  `PaperLib.NumericalAnalysis.uniformStaggeredNodes_rev`,
  `PaperLib.NumericalAnalysis.uniformStaggeredNodes_injective`: half-stencil evaluation,
  antisymmetry under index reversal, and injectivity for `Δx ≠ 0`.
* `PaperLib.NumericalAnalysis.vandermondeWeights_uniformStaggered_eq`: equivalence between the
  first-derivative row of the full `2L`-node Vandermonde weight matrix and the reduced odd-square
  weights `±b_i / ((2i + 1) Δx)`.
* `PaperLib.NumericalAnalysis.staggeredUniformWeights_one`,
  `PaperLib.NumericalAnalysis.staggeredUniformWeights_two`,
  `PaperLib.NumericalAnalysis.staggeredUniformWeights_three`: closed-form weights for `L = 1`
  (`1`), `L = 2` (`9/8, -1/8`), and `L = 3` (`75/64, -25/128, 3/128`).

## References

* B. Fornberg, *High-Order Finite Differences and the Pseudospectral Method on Staggered Grids*,
  SIAM J. Numer. Anal. (1990), `doi:10.1137/0727052`.
* B. Fornberg, *A Practical Guide to Pseudospectral Methods*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511626357`.
-/

public section

open scoped Matrix

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis

/-! ### Symmetric Uniform Staggered-Grid Reduced Vandermonde System -/

section StaggeredUniform

variable {K : Type*} [Field K]

/-- The `i`-th odd-square node `(2i + 1) ^ 2` entering the reduced `L × L` Vandermonde system for
symmetric uniform staggered-grid first-derivative stencils. -/
@[expose]
def oddSqNode (L : ℕ) (i : Fin L) : K :=
  ((2 * (i : ℕ) + 1 : ℕ) : K) ^ 2

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.oddSqNode`. -/
theorem oddSqNode_apply (L : ℕ) (i : Fin L) :
    oddSqNode (K := K) L i = ((2 * (i : ℕ) + 1 : ℕ) : K) ^ 2 :=
  rfl

/-- Over a characteristic-zero field `K`, the odd-square nodes `i ↦ (2i + 1)^2` are injective on
`Fin L`. -/
theorem oddSqNode_injective [CharZero K] (L : ℕ) :
    Function.Injective (oddSqNode (K := K) L) := by
  intro i j hij
  have hij' : (((2 * i.val + 1) ^ 2 : ℕ) : K) = (((2 * j.val + 1) ^ 2 : ℕ) : K) := by
    simpa [oddSqNode_apply, Nat.cast_pow] using hij
  have hnat : (2 * i.val + 1) ^ 2 = (2 * j.val + 1) ^ 2 := Nat.cast_injective hij'
  have heq : 2 * i.val + 1 = 2 * j.val + 1 := by nlinarith
  exact Fin.ext (by omega)

/-- Over a characteristic-zero field `K`, the transposed Vandermonde matrix on the odd-square nodes
`(2i + 1)^2` is invertible. -/
theorem isUnit_oddSqVandermondeTranspose [CharZero K] (L : ℕ) :
    IsUnit ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]
  exact oddSqNode_injective L

/-- The reduced staggered-grid weight vector `b : Fin L → K` defined as the solution to
`(Matrix.vandermonde (oddSqNode L))ᵀ *ᵥ b = Pi.single ⟨0, hL⟩ 1`. -/
@[expose]
noncomputable def staggeredUniformWeights (L : ℕ) (hL : 0 < L) : Fin L → K :=
  ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ)⁻¹ *ᵥ Pi.single ⟨0, hL⟩ 1

private lemma pi_single_zero_apply_eq_ite {L : ℕ} (hL : 0 < L) (m : Fin L) :
    (Pi.single ⟨0, hL⟩ (1 : K) : Fin L → K) m = if m.val = 0 then 1 else 0 := by
  by_cases hm0 : m.val = 0
  · have hmeq : m = ⟨0, hL⟩ := Fin.ext hm0
    subst hmeq
    simp
  · have hmne : m ≠ ⟨0, hL⟩ := fun h ↦ hm0 (congrArg Fin.val h)
    simp [hm0, Pi.single_eq_of_ne hmne]

private lemma oddSqVandermondeTranspose_mulVec_apply (L : ℕ) (v : Fin L → K) (m : Fin L) :
    ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ *ᵥ v) m =
      ∑ i : Fin L, (oddSqNode (K := K) L i) ^ m.val * v i := by
  simp [Matrix.mulVec, dotProduct]

/-- **Odd-square moment equations**: over a characteristic-zero field `K`, the weights
`staggeredUniformWeights L hL` satisfy `∑ i, (2i + 1)^{2m} b_i = δ_{m, 0}` for all `m : Fin L`. -/
theorem sum_staggeredUniformWeights_mul_pow [CharZero K] (L : ℕ) (hL : 0 < L) (m : Fin L) :
    ∑ i : Fin L, (oddSqNode (K := K) L i) ^ m.val * staggeredUniformWeights L hL i =
      if m.val = 0 then 1 else 0 := by
  have hunit : IsUnit ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oddSqVandermondeTranspose L)
  have hmul :
      ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ) *ᵥ staggeredUniformWeights (K := K) L hL =
        Pi.single ⟨0, hL⟩ 1 := by
    rw [staggeredUniformWeights, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  have hm := congrFun hmul m
  rw [oddSqVandermondeTranspose_mulVec_apply] at hm
  rw [hm, pi_single_zero_apply_eq_ite]

/-- **Uniqueness from odd-square moments**: over a characteristic-zero field `K`, any vector
`v : Fin L → K` satisfying the odd-square moment equations equals
`staggeredUniformWeights L hL`. -/
theorem staggeredUniformWeights_eq_of_moments [CharZero K] {L : ℕ} (hL : 0 < L)
    (v : Fin L → K)
    (hv : ∀ m : Fin L, ∑ i : Fin L, (oddSqNode (K := K) L i) ^ m.val * v i =
      if m.val = 0 then 1 else 0) :
    staggeredUniformWeights (K := K) L hL = v := by
  have hunit : IsUnit ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oddSqVandermondeTranspose L)
  have hmv : ((Matrix.vandermonde (oddSqNode (K := K) L))ᵀ) *ᵥ v = Pi.single ⟨0, hL⟩ 1 := by
    ext m
    rw [oddSqVandermondeTranspose_mulVec_apply, hv m, pi_single_zero_apply_eq_ite]
  rw [staggeredUniformWeights, ← hmv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- **Moment characterization of reduced staggered weights**: over a characteristic-zero field `K`,
`v = staggeredUniformWeights L hL` if and only if `v` satisfies the odd-square moment equations
for all `m : Fin L`. -/
theorem staggeredUniformWeights_eq_iff [CharZero K] {L : ℕ} (hL : 0 < L)
    (v : Fin L → K) :
    staggeredUniformWeights (K := K) L hL = v ↔
      ∀ m : Fin L, ∑ i : Fin L, (oddSqNode (K := K) L i) ^ m.val * v i =
        if m.val = 0 then 1 else 0 := by
  constructor
  · rintro rfl m
    exact sum_staggeredUniformWeights_mul_pow L hL m
  · exact staggeredUniformWeights_eq_of_moments hL v

/-- The reduced staggered-grid weights sum to `1`. -/
@[simp]
theorem sum_staggeredUniformWeights [CharZero K] (L : ℕ) (hL : 0 < L) :
    ∑ i : Fin L, staggeredUniformWeights (K := K) L hL i = 1 := by
  simpa using sum_staggeredUniformWeights_mul_pow (K := K) L hL ⟨0, hL⟩

/-- The symmetric `2L`-node uniform staggered grid centered at `0` with spacing `Δx`:
`-(L - 1/2)Δx, ..., -(1/2)Δx, +(1/2)Δx, ..., +(L - 1/2)Δx`. -/
@[expose]
def uniformStaggeredNodes (L : ℕ) (Δx : K) : Fin (2 * L) → K :=
  fun j ↦
    if j.val < L then -(((2 * (L - 1 - j.val) + 1 : ℕ) : K) / 2) * Δx
    else (((2 * (j.val - L) + 1 : ℕ) : K) / 2) * Δx

/-- Pointwise evaluation of `PaperLib.NumericalAnalysis.uniformStaggeredNodes`. -/
theorem uniformStaggeredNodes_apply (L : ℕ) (Δx : K) (j : Fin (2 * L)) :
    uniformStaggeredNodes L Δx j =
      if j.val < L then -(((2 * (L - 1 - j.val) + 1 : ℕ) : K) / 2) * Δx
      else (((2 * (j.val - L) + 1 : ℕ) : K) / 2) * Δx :=
  rfl

/-- Positive half-stencil evaluation of `uniformStaggeredNodes`. -/
theorem uniformStaggeredNodes_pos (L : ℕ) (Δx : K) (i : Fin L) :
    uniformStaggeredNodes L Δx ⟨L + i.val, by omega⟩ =
      (((2 * i.val + 1 : ℕ) : K) / 2) * Δx := by
  have hnot : ¬ (L + i.val < L) := by omega
  simp [uniformStaggeredNodes_apply, hnot]

/-- Negative half-stencil evaluation of `uniformStaggeredNodes`. -/
theorem uniformStaggeredNodes_neg (L : ℕ) (Δx : K) (i : Fin L) :
    uniformStaggeredNodes L Δx ⟨L - 1 - i.val, by omega⟩ =
      -(((2 * i.val + 1 : ℕ) : K) / 2) * Δx := by
  have hlt : L - 1 - i.val < L := by omega
  have hsub : L - 1 - (L - 1 - i.val) = i.val := by omega
  simp [uniformStaggeredNodes_apply, hlt, hsub]

/-- Antisymmetry of `uniformStaggeredNodes` under `Fin.rev`. -/
@[simp]
theorem uniformStaggeredNodes_rev (L : ℕ) (Δx : K) (j : Fin (2 * L)) :
    uniformStaggeredNodes L Δx (Fin.rev j) = -uniformStaggeredNodes L Δx j := by
  simp only [uniformStaggeredNodes_apply, Fin.val_rev]
  by_cases hj : j.val < L
  · have hnot : ¬ (2 * L - (j.val + 1) < L) := by omega
    have heq : 2 * L - (j.val + 1) - L = L - 1 - j.val := by omega
    simp [hj, hnot, heq]
  · have hlt : 2 * L - (j.val + 1) < L := by omega
    have heq : L - 1 - (2 * L - (j.val + 1)) = j.val - L := by omega
    simp [hj, hlt, heq]

private lemma neg_odd_half_mul_ne_pos_odd_half_mul [CharZero K] {a b : ℕ} {Δx : K}
    (hΔx : Δx ≠ 0) :
    -(((2 * a + 1 : ℕ) : K) / 2) * Δx ≠ (((2 * b + 1 : ℕ) : K) / 2) * Δx := by
  intro hij
  have hclear := congrArg (fun t : K ↦ t * 2) (mul_right_cancel₀ hΔx hij)
  simp only [neg_mul, div_mul_cancel₀ _ (two_ne_zero (α := K))] at hclear
  have hsum : (((2 * a + 1) + (2 * b + 1) : ℕ) : K) = 0 := by
    rw [Nat.cast_add]
    linear_combination -hclear
  have hnat := Nat.cast_eq_zero.mp hsum
  omega

/-- Over a characteristic-zero field `K`, `uniformStaggeredNodes L Δx` is injective whenever
`Δx ≠ 0`. -/
theorem uniformStaggeredNodes_injective [CharZero K] (L : ℕ) {Δx : K} (hΔx : Δx ≠ 0) :
    Function.Injective (uniformStaggeredNodes L Δx) := by
  intro j₁ j₂ hij
  have htwo_ne : (2 : K) ≠ 0 := two_ne_zero
  simp only [uniformStaggeredNodes_apply] at hij
  split_ifs at hij with h1 h2 h2
  · have hnat : 2 * (L - 1 - j₁.val) + 1 = 2 * (L - 1 - j₂.val) + 1 :=
      Nat.cast_injective ((div_left_inj₀ htwo_ne).mp (neg_inj.mp (mul_right_cancel₀ hΔx hij)))
    exact Fin.ext (by omega)
  · exact absurd hij (neg_odd_half_mul_ne_pos_odd_half_mul hΔx)
  · exact absurd hij.symm (neg_odd_half_mul_ne_pos_odd_half_mul hΔx)
  · have hnat : 2 * (j₁.val - L) + 1 = 2 * (j₂.val - L) + 1 :=
      Nat.cast_injective ((div_left_inj₀ htwo_ne).mp (mul_right_cancel₀ hΔx hij))
    exact Fin.ext (by omega)

private theorem sum_fin_two_mul_pair {M : Type*} [AddCommMonoid M] (L : ℕ)
    (g : Fin (2 * L) → M) :
    (∑ j : Fin (2 * L), g j) =
      ∑ r : Fin L, (g ⟨L - 1 - r.val, by omega⟩ + g ⟨L + r.val, by omega⟩) := by
  let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
    { toFun := Sum.elim (fun r ↦ ⟨L - 1 - r.val, by omega⟩) (fun r ↦ ⟨L + r.val, by omega⟩)
      invFun := fun j ↦
        if h : j.val < L then Sum.inl ⟨L - 1 - j.val, by omega⟩
        else Sum.inr ⟨j.val - L, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl r =>
            have hlt : L - 1 - r.val < L := by omega
            simp only [Sum.elim_inl, hlt, ↓reduceDIte]
            congr 1
            apply Fin.ext
            dsimp
            omega
        | inr r =>
            have hnot : ¬ (L + r.val < L) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte]
            congr 1
            apply Fin.ext
            dsimp
            omega
      right_inv := fun j ↦ by
        by_cases hj : j.val < L
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          apply Fin.ext
          dsimp
          omega
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]
          apply Fin.ext
          dsimp
          omega }
  rw [← Fintype.sum_equiv e (fun s ↦ g (e s)) g (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

private noncomputable def staggeredFullWeights (L : ℕ) (hL : 0 < L) (Δx : K) :
    Fin (2 * L) → K :=
  fun j ↦
    if j.val < L then
      -staggeredUniformWeights L hL ⟨L - 1 - j.val, by omega⟩ /
        (((2 * (L - 1 - j.val) + 1 : ℕ) : K) * Δx)
    else
      staggeredUniformWeights L hL ⟨j.val - L, by omega⟩ /
        (((2 * (j.val - L) + 1 : ℕ) : K) * Δx)

private lemma staggeredFullWeights_rev (L : ℕ) (hL : 0 < L) (Δx : K) (j : Fin (2 * L)) :
    staggeredFullWeights L hL Δx (Fin.rev j) = -staggeredFullWeights L hL Δx j := by
  simp only [staggeredFullWeights, Fin.val_rev]
  by_cases hj : j.val < L
  · have hnot : ¬ (2 * L - (j.val + 1) < L) := by omega
    have heq : 2 * L - (j.val + 1) - L = L - 1 - j.val := by omega
    simp [hj, hnot, heq, neg_div]
  · have hlt : 2 * L - (j.val + 1) < L := by omega
    have heq : L - 1 - (2 * L - (j.val + 1)) = j.val - L := by omega
    simp [hj, hlt, heq, neg_div]

private lemma sum_staggeredFullWeights_mul_pow [CharZero K] (L : ℕ) (hL : 0 < L)
    {Δx : K} (hΔx : Δx ≠ 0) (m : Fin (2 * L)) :
    (∑ j : Fin (2 * L),
        staggeredFullWeights L hL Δx j * uniformStaggeredNodes L Δx j ^ m.val) =
      if (⟨1, by omega⟩ : Fin (2 * L)) = m then 1 else 0 := by
  rcases Nat.even_or_odd m.val with heven | hodd
  · -- Step 1: Even moments cancel identically by antisymmetry of weights and symmetry of `x^(2q)`.
    have hne : (⟨1, by omega⟩ : Fin (2 * L)) ≠ m := by
      intro h
      have hv : 1 = m.val := congrArg Fin.val h
      rcases heven with ⟨q, hq⟩
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sum_fin_two_mul_pair]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hrev_idx :
        Fin.rev (⟨L + r.val, by omega⟩ : Fin (2 * L)) = ⟨L - 1 - r.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hrev_x :
        uniformStaggeredNodes L Δx (Fin.rev ⟨L + r.val, by omega⟩) =
          -uniformStaggeredNodes L Δx ⟨L + r.val, by omega⟩ :=
      uniformStaggeredNodes_rev L Δx ⟨L + r.val, by omega⟩
    rw [← hrev_idx, staggeredFullWeights_rev, hrev_x, heven.neg_pow]
    ring
  · -- Step 2: Odd moments `2q + 1` pair symmetric nodes into the reduced odd-square moments.
    rcases hodd with ⟨q, hq⟩
    have hq_lt : q < L := by omega
    have hpair :
        (∑ j : Fin (2 * L),
            staggeredFullWeights L hL Δx j * uniformStaggeredNodes L Δx j ^ m.val) =
          (Δx / 2) ^ (2 * q) *
            ∑ r : Fin L, (oddSqNode (K := K) L r) ^ q * staggeredUniformWeights L hL r := by
      rw [sum_fin_two_mul_pair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hlt : L - 1 - r.val < L := by omega
      have hsub : L - 1 - (L - 1 - r.val) = r.val := by omega
      have hnot : ¬ (L + r.val < L) := by omega
      have hodd_ne : ((2 * r.val + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpos_w : staggeredFullWeights L hL Δx ⟨L + r.val, by omega⟩ =
          staggeredUniformWeights L hL r / (((2 * r.val + 1 : ℕ) : K) * Δx) := by
        simp only [staggeredFullWeights, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Fin.eta]
      have hneg_w : staggeredFullWeights L hL Δx ⟨L - 1 - r.val, by omega⟩ =
          -staggeredUniformWeights L hL r / (((2 * r.val + 1 : ℕ) : K) * Δx) := by
        simp only [staggeredFullWeights, hlt, ↓reduceIte, hsub, Fin.eta]
      rw [uniformStaggeredNodes_pos, uniformStaggeredNodes_neg, hpos_w, hneg_w, hq,
        oddSqNode_apply]
      have hodd_q : Odd (2 * q + 1) := ⟨q, rfl⟩
      have hpow_neg : (-(((2 * r.val + 1 : ℕ) : K) / 2) * Δx) ^ (2 * q + 1) =
          -((((2 * r.val + 1 : ℕ) : K) / 2) * Δx) ^ (2 * q + 1) := by
        rw [neg_mul, hodd_q.neg_pow]
      rw [hpow_neg, pow_succ, pow_mul, pow_mul, mul_pow, div_pow, div_pow]
      have htwo_ne : (2 : K) ≠ 0 := two_ne_zero
      field_simp [hodd_ne, hΔx, htwo_ne]
      ring
    rw [hpair, sum_staggeredUniformWeights_mul_pow L hL ⟨q, hq_lt⟩]
    by_cases hq0 : q = 0
    · subst hq0
      have hm1 : (⟨1, by omega⟩ : Fin (2 * L)) = m := by apply Fin.ext; dsimp; omega
      simp [hm1]
    · have hmne : (⟨1, by omega⟩ : Fin (2 * L)) ≠ m := by
        intro h
        have hv : 1 = m.val := congrArg Fin.val h
        omega
      simp [hq0, hmne]

/-- **Equivalence between the full `2L`-node Vandermonde first-derivative weights and the reduced
`L`-node odd-square staggered weights**: for `0 < L` and `Δx ≠ 0` over a characteristic-zero
field `K`, the first-derivative row of `vandermondeWeights (uniformStaggeredNodes L Δx) 0` is
given explicitly in terms of `staggeredUniformWeights L hL` on both positive and negative
half-stencils. -/
theorem vandermondeWeights_uniformStaggered_eq [CharZero K] (L : ℕ) (hL : 0 < L)
    {Δx : K} (hΔx : Δx ≠ 0) (i : Fin L) :
    vandermondeWeights (uniformStaggeredNodes L Δx) 0 ⟨1, by omega⟩ ⟨L + i.val, by omega⟩ =
        staggeredUniformWeights L hL i / (((2 * i.val + 1 : ℕ) : K) * Δx) ∧
      vandermondeWeights (uniformStaggeredNodes L Δx) 0 ⟨1, by omega⟩
          ⟨L - 1 - i.val, by omega⟩ =
        -staggeredUniformWeights L hL i / (((2 * i.val + 1 : ℕ) : K) * Δx) := by
  let x : Fin (2 * L) → K := uniformStaggeredNodes L Δx
  let w : Fin (2 * L) → K := staggeredFullWeights L hL Δx
  -- Step 1: Identify `w ᵥ* shiftedVandermonde x 0` with the `k = 1` row of `vandermondeWeights`.
  have hvecMul : w ᵥ* shiftedVandermonde x 0 =
      (vandermondeWeights x 0 ⟨1, by omega⟩) ᵥ* shiftedVandermonde x 0 := by
    ext m
    rw [Matrix.vecMul, dotProduct, Matrix.vecMul, dotProduct]
    have hlhs : (∑ j : Fin (2 * L), w j * shiftedVandermonde x 0 j m) =
        if (⟨1, by omega⟩ : Fin (2 * L)) = m then 1 else 0 := by
      simp only [shiftedVandermonde_apply, sub_zero]
      exact sum_staggeredFullWeights_mul_pow L hL hΔx m
    have hrhs :
        (∑ j : Fin (2 * L), vandermondeWeights x 0 ⟨1, by omega⟩ j *
            shiftedVandermonde x 0 j m) =
          if (⟨1, by omega⟩ : Fin (2 * L)) = m then 1 else 0 := by
      simpa [Matrix.mulVec, dotProduct, shiftedVandermonde_apply, sub_zero, x] using
        vandermondeWeights_mulVec_sub_pow (uniformStaggeredNodes_injective L hΔx) 0
          ⟨1, by omega⟩ m
    rw [hlhs, hrhs]
  -- Step 2: Right-multiply by `vandermondeWeights x 0` to recover `vandermondeWeights x 0 ⟨1, _⟩`.
  have hw_eq : vandermondeWeights x 0 ⟨1, by omega⟩ = w := by
    have hmul := congrArg (fun v ↦ v ᵥ* vandermondeWeights x 0) hvecMul
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      shiftedVandermonde_mul_vandermondeWeights (uniformStaggeredNodes_injective L hΔx) 0,
      Matrix.vecMul_one, Matrix.vecMul_one] at hmul
    exact hmul.symm
  -- Step 3: Specialize `hw_eq` to the positive and negative half-stencil indices.
  constructor
  · have hnot : ¬ (L + i.val < L) := by omega
    simpa [w, staggeredFullWeights, x, hnot] using congrFun hw_eq ⟨L + i.val, by omega⟩
  · have hlt : L - 1 - i.val < L := by omega
    have hsub : L - 1 - (L - 1 - i.val) = i.val := by omega
    simpa [w, staggeredFullWeights, x, hlt, hsub] using congrFun hw_eq ⟨L - 1 - i.val, by omega⟩

/-! ### Explicit Benchmark Weights (`L = 1, 2, 3`) -/

/-- Explicit benchmark for `L = 1`: `staggeredUniformWeights 1 _ 0 = 1`. -/
@[simp]
theorem staggeredUniformWeights_one [CharZero K] :
    staggeredUniformWeights (K := K) 1 (by decide) 0 = 1 :=
  congrFun (staggeredUniformWeights_eq_of_moments (K := K) (L := 1) (by decide) (fun _ ↦ 1)
    fun m ↦ by fin_cases m; simp) 0

/-- Explicit benchmark for `L = 2`: `b₀ = 9 / 8` and `b₁ = -1 / 8`. -/
theorem staggeredUniformWeights_two [CharZero K] :
    staggeredUniformWeights (K := K) 2 (by decide) 0 = 9 / 8 ∧
      staggeredUniformWeights (K := K) 2 (by decide) 1 = -1 / 8 := by
  let v : Fin 2 → K := ![9 / 8, -1 / 8]
  have h := staggeredUniformWeights_eq_of_moments (K := K) (L := 2) (by decide) v fun m ↦ by
    fin_cases m <;> norm_num [v, oddSqNode_apply, Fin.sum_univ_two]
  exact ⟨by simpa [v] using congrFun h 0, by simpa [v] using congrFun h 1⟩

/-- Explicit benchmark for `L = 3`: `b₀ = 75 / 64`, `b₁ = -25 / 128`, and `b₂ = 3 / 128`. -/
theorem staggeredUniformWeights_three [CharZero K] :
    staggeredUniformWeights (K := K) 3 (by decide) 0 = 75 / 64 ∧
      staggeredUniformWeights (K := K) 3 (by decide) 1 = -25 / 128 ∧
      staggeredUniformWeights (K := K) 3 (by decide) 2 = 3 / 128 := by
  let v : Fin 3 → K := ![75 / 64, -25 / 128, 3 / 128]
  have h := staggeredUniformWeights_eq_of_moments (K := K) (L := 3) (by decide) v fun m ↦ by
    fin_cases m <;> norm_num [v, oddSqNode_apply, Fin.sum_univ_three]
  exact ⟨by simpa [v] using congrFun h 0, by simpa [v] using congrFun h 1,
    by simpa [v] using congrFun h 2⟩

end StaggeredUniform

end PaperLib.NumericalAnalysis
