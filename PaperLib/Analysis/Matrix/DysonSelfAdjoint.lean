/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.LinearAlgebra.Quaternion.QuaternionicMap
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Dyson Self-Adjoint Matrix Spaces, Quaternionic Eigenvalues, and Schatten Unit Balls

This module develops the real Hilbert–Schmidt geometry, spectral decomposition, Schatten `p`-norms,
and radial Laplace–Gamma ball-to-exponential identities for `N × N` self-adjoint matrices over the
three associative finite-dimensional real division algebras `ℝ` (`β = 1`), `ℂ` (`β = 2`), and `ℍ`
(`β = 4`), proved under standard Lean axioms:

1. **Dyson division algebras and Hilbert–Schmidt Euclidean structure**: `Matrix.DysonField F`
   packages the Dyson index `dysonBeta F ∈ {1, 2, 4}`, symplectic complex block rank
   `dysonEmbedRank F ∈ {1, 2}`, real-part functional `reLm`, Euclidean coordinate isometry, and
   `ℝ`-linear `⋆`-algebra block embedding into complex matrices, with canonical instances for `ℝ`,
   `ℂ`, and `ℍ`. On `Matrix.SelfAdjointMatrix F N`, the real Hilbert–Schmidt inner product
   `⟪X, Y⟫_ℝ = reLm (X.mat * Y.mat).trace` induces an isometric equivalence `dysonCoordEquiv` to
   `EuclideanSpace ℝ (dysonCoordIndex F N)` (scaling strictly upper-triangular entries by `√2`),
   canonical Borel/Haar `volume`, and exact real dimension
   `Module.finrank ℝ (SelfAdjointMatrix F N) = dysonBeta F * N * (N - 1) / 2 + N`.
2. **Symplectic Kramers pairing, real eigenvalues, and Schatten unit balls**: via the `⋆`-algebra
   embedding `dysonComplexMatrix` and
   `PaperLib.LinearMap.IsQuaternionicMap.even_finrank_maxGenEigenspace_ofReal`,
   every self-adjoint matrix over `ℝ`, `ℂ`, or `ℍ` carries sorted real eigenvalues
   `dysonEigenvalues M : Fin N → ℝ`, singular values `dysonSingularValues M`, Schatten norm
   `dysonSchattenNorm p M`, and unit ball `dysonSchattenBall F N p`. We prove continuity of sorted
   eigenvalues, `dysonSchattenNorm p M = (dysonEmbedRank F : ℝ)^(-1/p) * schattenNorm p (Φ_N M)`,
   Minkowski subadditivity for `p ≥ 1`, `dysonSchattenNorm 2 M = ‖M‖`, even power-trace identities,
   compactness, convexity, symmetry, and `0 < volume (dysonSchattenBall F N p) < ⊤`.
3. **Radial Laplace–Gamma reduction and rank-one Weyl integration**: on any finite-dimensional real
   inner product space `E`, we prove the exact ball-to-exponential Laplace–Gamma identity for
   positively `k`-homogeneous observables and specialize at `N = 1` over `ℝ, ℂ, ℍ` (`d_1 = 1`) to
   establish the rank-one self-adjoint eigenvalue Weyl integration formula.

## Main declarations

* `Matrix.DysonField`, `Matrix.dysonBeta`, `Matrix.dysonRealDim`, `Matrix.SelfAdjointMatrix`,
  `Matrix.dysonCoordEquiv`, `Matrix.finrank_selfAdjointMatrix`, `Matrix.dysonOneEquiv`.
* `Matrix.dysonComplexMatrix`, `Matrix.dysonEigenvalues`, `Matrix.dysonSingularValues`,
  `Matrix.dysonSchattenNorm`, `Matrix.dysonSchattenBall`, `Matrix.dysonSchattenNorm_two_eq_norm`,
  `Matrix.convex_dysonSchattenBall`, `Matrix.isCompact_dysonSchattenBall`,
  `Matrix.volume_dysonSchattenBall_pos`.
* `MeasureTheory.integral_homog_exp_neg_mul_rpow_eq`,
  `Matrix.integral_dysonSchattenBall_one_eigenvalue`.

## References

* F. J. Dyson, *The threefold way. Algebraic structure of symmetry groups and ensembles in quantum
  mechanics*, J. Math. Phys. 3 (1962), 1199–1215.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier, 2004.
* J. Saint-Raymond, *Le volume des idéaux d'opérateurs classiques*, Studia Math. 80 (1984), 63–75.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal Quaternion
open scoped RealInnerProductSpace Topology

namespace Matrix

/-! ### 1. Dyson Division Algebras (`ℝ`, `ℂ`, `ℍ`) and Complex Block Embeddings -/

/-- Lift a `⋆`-algebra map `φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ` blockwise to `N × N` matrices. -/
def blockEmbedMatrix {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (M : Matrix (Fin N) (Fin N) F) :
    Matrix (Fin N × Fin r) (Fin N × Fin r) ℂ :=
  Matrix.of fun ia jb ↦ φ (M ia.1 jb.1) ia.2 jb.2

@[simp]
theorem blockEmbedMatrix_apply {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (M : Matrix (Fin N) (Fin N) F)
    (ia jb : Fin N × Fin r) :
    blockEmbedMatrix φ M ia jb = φ (M ia.1 jb.1) ia.2 jb.2 := rfl

theorem blockEmbedMatrix_add {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (A B : Matrix (Fin N) (Fin N) F) :
    blockEmbedMatrix φ (A + B) = blockEmbedMatrix φ A + blockEmbedMatrix φ B := by
  ext ia jb; simp [map_add]

theorem blockEmbedMatrix_smul {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) F) :
    blockEmbedMatrix φ (c • A) = c • blockEmbedMatrix φ A := by
  ext ia jb; simp [map_smul]

theorem blockEmbedMatrix_mul {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (A B : Matrix (Fin N) (Fin N) F) :
    blockEmbedMatrix φ (A * B) = blockEmbedMatrix φ A * blockEmbedMatrix φ B := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [blockEmbedMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [map_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Matrix.mul_apply]

theorem blockEmbedMatrix_conjTranspose {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} (A : Matrix (Fin N) (Fin N) F) :
    blockEmbedMatrix φ Aᴴ = (blockEmbedMatrix φ A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change φ (star (A j i)) a b = star (φ (A j i) b a)
  rw [map_star]; rfl

theorem isHermitian_blockEmbedMatrix {F : Type*} [Ring F] [StarRing F] [Algebra ℝ F] {r : ℕ}
    (φ : F →⋆ₐ[ℝ] Matrix (Fin r) (Fin r) ℂ) {N : ℕ} {A : Matrix (Fin N) (Fin N) F}
    (hA : A.IsHermitian) : (blockEmbedMatrix φ A).IsHermitian := by
  rw [Matrix.IsHermitian, ← blockEmbedMatrix_conjTranspose, hA]

/-- Typeclass unifying the three associative real division algebras `ℝ` (`β = 1`), `ℂ` (`β = 2`),
and `ℍ` (`β = 4`) of Dyson's threefold way. -/
class DysonField (F : Type*) extends
    NormedDivisionRing F, StarRing F, NormedAlgebra ℝ F, StarModule ℝ F where
  /-- Dyson symmetry index `β = dim_ℝ F ∈ {1, 2, 4}`. -/
  beta : ℕ
  /-- Block size `r ∈ {1, 2}` of the complex matrix embedding (`1` for `ℝ, ℂ`, `2` for `ℍ`). -/
  embedRank : ℕ
  embedRank_pos : 0 < embedRank
  beta_pos : 0 < beta
  /-- Canonical `ℝ`-linear real-part functional `Re : F →ₗ[ℝ] ℝ`. -/
  reLm : F →ₗ[ℝ] ℝ
  reLm_one : reLm 1 = 1
  reLm_star : ∀ x : F, reLm (star x) = reLm x
  reLm_mul_comm : ∀ x y : F, reLm (x * y) = reLm (y * x)
  reLm_star_mul_self : ∀ x : F, reLm (star x * x) = ‖x‖ ^ 2
  star_eq_self_iff_mem_real : ∀ x : F, star x = x ↔ reLm x • (1 : F) = x
  /-- Isometric Euclidean coordinate chart `F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin beta)`. -/
  coordEquiv : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin beta)
  /-- `ℝ`-linear `⋆`-algebra block embedding into `embedRank × embedRank` complex matrices. -/
  toComplexBlock : F →⋆ₐ[ℝ] Matrix (Fin embedRank) (Fin embedRank) ℂ
  re_trace_toComplexBlock : ∀ x : F,
    Complex.re (toComplexBlock x).trace = (embedRank : ℝ) * reLm x
  /-- Multiplicity constancy on each `embedRank`-tuple of sorted eigenvalues of the complex lift. -/
  eigenvalues₀_block_const : ∀ {N : ℕ} {M : Matrix (Fin N) (Fin N) F} (hM : M.IsHermitian)
    (k : Fin N) (a : Fin embedRank),
    (isHermitian_blockEmbedMatrix toComplexBlock hM).eigenvalues₀
      ⟨embedRank * k.val + a.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [k.isLt, a.isLt]⟩ =
    (isHermitian_blockEmbedMatrix toComplexBlock hM).eigenvalues₀
      ⟨embedRank * k.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [k.isLt, embedRank_pos]⟩

@[simp]
theorem DysonField.reLm_one_eq {F : Type*} [DysonField F] :
    DysonField.reLm (1 : F) = 1 := DysonField.reLm_one

theorem DysonField.reLm_smul_one {F : Type*} [DysonField F] (r : ℝ) :
    DysonField.reLm (r • (1 : F)) = r := by
  rw [map_smul, DysonField.reLm_one, smul_eq_mul, mul_one]

/-- Dyson index `β(F) ∈ {1, 2, 4}`. -/
abbrev dysonBeta (F : Type*) [DysonField F] : ℕ := DysonField.beta F

/-- Definitional expansion of `Matrix.dysonBeta`. -/
theorem dysonBeta_def (F : Type*) [DysonField F] : dysonBeta F = DysonField.beta F := rfl

/-- Complex block embedding rank `r(F) ∈ {1, 2}`. -/
abbrev dysonEmbedRank (F : Type*) [DysonField F] : ℕ := DysonField.embedRank F

/-- Definitional expansion of `Matrix.dysonEmbedRank`. -/
theorem dysonEmbedRank_def (F : Type*) [DysonField F] :
    dysonEmbedRank F = DysonField.embedRank F := rfl

/-- Real dimension formula `d_N(F) = β * N * (N - 1) / 2 + N` of `SelfAdjointMatrix F N`. -/
def dysonRealDim (F : Type*) [DysonField F] (N : ℕ) : ℕ :=
  dysonBeta F * N * (N - 1) / 2 + N

/-- Definitional expansion of `Matrix.dysonRealDim`. -/
theorem dysonRealDim_def (F : Type*) [DysonField F] (N : ℕ) :
    dysonRealDim F N = dysonBeta F * N * (N - 1) / 2 + N := rfl

/-- Dyson `β = 1` instance for `ℝ`. -/
instance instDysonFieldReal : DysonField ℝ where
  beta := 1
  embedRank := 1
  embedRank_pos := Nat.one_pos
  beta_pos := Nat.one_pos
  reLm := LinearMap.id
  reLm_one := rfl
  reLm_star _ := by simp
  reLm_mul_comm x y := by simp [mul_comm]
  reLm_star_mul_self x := by simp [Real.norm_eq_abs, sq]
  star_eq_self_iff_mem_real _ := by simp
  coordEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x
      invFun := fun v ↦ v 0
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      norm_map' := fun x ↦ by simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  toComplexBlock :=
    { toFun := fun x ↦ Matrix.of fun _ _ ↦ (x : ℂ)
      map_one' := by ext i j; fin_cases i; fin_cases j; simp
      map_mul' := fun x y ↦ by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; fin_cases i; fin_cases j; simp
      map_add' := fun x y ↦ by ext i j; fin_cases i; fin_cases j; simp
      commutes' := fun r ↦ by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.algebraMap_eq_diagonal]
      map_star' := fun x ↦ by ext i j; fin_cases i; fin_cases j; simp }
  re_trace_toComplexBlock x := by simp [Matrix.trace]
  eigenvalues₀_block_const _ _ a := by fin_cases a; simp

/-- Dyson `β = 2` instance for `ℂ`. -/
instance instDysonFieldComplex : DysonField ℂ where
  beta := 2
  embedRank := 1
  embedRank_pos := Nat.one_pos
  beta_pos := by norm_num
  reLm := Complex.reLm
  reLm_one := by simp
  reLm_star _ := by simp
  reLm_mul_comm x y := by simp [mul_comm]
  reLm_star_mul_self z := by
    change ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  star_eq_self_iff_mem_real z := by
    change starRingEnd ℂ z = z ↔ z.re • (1 : ℂ) = z
    rw [Complex.conj_eq_iff_re, Complex.real_smul, mul_one, eq_comm]
  coordEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.re, z.im]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp
      left_inv := fun z ↦ Complex.ext (by simp) (by simp)
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun z ↦ by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, Complex.norm_def, Complex.normSq_apply, sq] }
  toComplexBlock :=
    { toFun := fun z ↦ Matrix.of fun _ _ ↦ z
      map_one' := by ext i j; fin_cases i; fin_cases j; simp
      map_mul' := fun z w ↦ by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; fin_cases i; fin_cases j; simp
      map_add' := fun z w ↦ by ext i j; fin_cases i; fin_cases j; simp
      commutes' := fun r ↦ by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.algebraMap_eq_diagonal]
      map_star' := fun z ↦ by ext i j; fin_cases i; fin_cases j; simp }
  re_trace_toComplexBlock z := by simp [Matrix.trace]
  eigenvalues₀_block_const _ _ a := by fin_cases a; simp

/-- Symplectic `2 × 2` complex matrix representation of a quaternion `q ∈ ℍ`. -/
def quatToComplex2 : ℍ →⋆ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![(⟨q.re, q.imI⟩ : ℂ), ⟨q.imJ, q.imK⟩; -star ⟨q.imJ, q.imK⟩, star ⟨q.re, q.imI⟩]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.algebraMap_eq_diagonal]
  map_star' q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

lemma prod_X_sub_C_ne_zero_aux {ι : Type*} (s : Finset ι) (μ : ι → ℝ) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (μ m : ℂ))) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) ih

lemma rootMultiplicity_prod_X_sub_C_aux {ι : Type*} [Fintype ι] (μ : ι → ℝ) (r : ℝ) :
    (∏ m : ι, (Polynomial.X - Polynomial.C (μ m : ℂ))).rootMultiplicity (r : ℂ) =
      (Finset.univ.filter fun m : ι ↦ μ m = r).card := by
  classical
  suffices ∀ s : Finset ι,
      (∏ m ∈ s, (Polynomial.X - Polynomial.C (μ m : ℂ))).rootMultiplicity (r : ℂ) =
        (s.filter fun m ↦ μ m = r).card from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (prod_X_sub_C_ne_zero_aux t μ)),
      Polynomial.rootMultiplicity_X_sub_C, ih, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.card_insert_of_notMem (by simp [ha]), add_comm]
    · exfalso; exact h2 (Complex.ofReal_inj.mp h1.symm)
    · exfalso; exact h1 (congrArg Complex.ofReal h2.symm)
    · simp

lemma antitone_pair_eq_of_even_fiber_aux {N : ℕ} {μ : Fin (2 * N) → ℝ} (hanti : Antitone μ)
    (heven : ∀ r : ℝ, Even (Finset.univ.filter fun m : Fin (2 * N) ↦ μ m = r).card)
    (k : Fin N) :
    μ ⟨2 * k.val + 1, by omega⟩ = μ ⟨2 * k.val, by omega⟩ := by
  classical
  let i0 : Fin (2 * N) := ⟨2 * k.val, by omega⟩
  let i1 : Fin (2 * N) := ⟨2 * k.val + 1, by omega⟩
  have hi1_val : i1.val = 2 * k.val + 1 := rfl
  have hle : μ i1 ≤ μ i0 := hanti (Fin.le_def.mpr (by simp [i0, i1]))
  by_contra hne
  have hlt : μ i1 < μ i0 := lt_of_le_of_ne hle hne
  let S : Finset (Fin (2 * N)) := Finset.univ.filter fun m ↦ μ i0 ≤ μ m
  have hS_eq : S = Finset.univ.filter fun m : Fin (2 * N) ↦ m.val ≤ 2 * k.val := by
    ext m; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hm ↦ ?_, fun hm ↦ hanti (Fin.le_def.mpr hm)⟩
    by_contra hgt
    have hi1_le : i1 ≤ m := Fin.le_def.mpr (by rw [hi1_val]; omega)
    linarith [hanti hi1_le]
  have hcard_odd : S.card = 2 * k.val + 1 := by
    rw [hS_eq]
    have hbij : (Finset.univ.filter fun m : Fin (2 * N) ↦ m.val ≤ 2 * k.val).card =
        (Finset.range (2 * k.val + 1)).card :=
      Finset.card_bij (fun m _ ↦ m.val)
        (fun m hm ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show j ≤ 2 * k.val by have := Finset.mem_range.mp hj; omega⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hS_biUnion : S = (S.image μ).biUnion
      (fun r ↦ Finset.univ.filter fun m : Fin (2 * N) ↦ μ m = r) := by
    ext m; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hm ↦ ⟨μ m, ⟨m, hm, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨r, ⟨m', hm', rfl⟩, hμ⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
    linarith
  have hcard_even : Even S.card := by
    rw [hS_biUnion, Finset.card_biUnion fun r₁ _ r₂ _ h12 ↦
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦
        h12 ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)]
    exact Finset.even_sum _ fun r _ ↦ heven r
  rw [hcard_odd] at hcard_even
  rcases hcard_even with ⟨q, hq⟩; omega

lemma quat_eigenvalues₀_block_const_aux {N : ℕ} {M : Matrix (Fin N) (Fin N) ℍ}
    (hM : M.IsHermitian) (k : Fin N) (a : Fin 2) :
    (isHermitian_blockEmbedMatrix quatToComplex2 hM).eigenvalues₀
      ⟨2 * k.val + a.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [k.isLt, a.isLt]⟩ =
    (isHermitian_blockEmbedMatrix quatToComplex2 hM).eigenvalues₀
      ⟨2 * k.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [k.isLt]⟩ := by
  fin_cases a
  · simp
  · dsimp only
    set A := blockEmbedMatrix quatToComplex2 M
    have hA : A.IsHermitian := isHermitian_blockEmbedMatrix quatToComplex2 hM
    let jMap : ((Fin N × Fin 2) → ℂ) →ₛₗ[starRingEnd ℂ] ((Fin N × Fin 2) → ℂ) :=
      { toFun := fun v ia ↦
          if ia.2 = 0 then -starRingEnd ℂ (v (ia.1, 1)) else starRingEnd ℂ (v (ia.1, 0))
        map_add' := fun v w ↦ by ext ⟨i, b⟩; fin_cases b <;> simp; ring
        map_smul' := fun c v ↦ by ext ⟨i, b⟩; fin_cases b <;> simp }
    have hj : PaperLib.LinearMap.IsQuaternionicMap jMap := fun v ↦ by
      ext ⟨i, b⟩; fin_cases b <;> simp [jMap]
    have hcomm : ∀ v : (Fin N × Fin 2) → ℂ, A.mulVecLin (jMap v) = jMap (A.mulVecLin v) :=
      fun v ↦ by
        ext ⟨i, b⟩
        simp only [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, blockEmbedMatrix_apply, jMap, LinearMap.coe_mk, AddHom.coe_mk]
        fin_cases b <;> simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
          quatToComplex2, StarAlgHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sum, map_add,
          map_mul, map_neg]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          apply Complex.ext <;> simp
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          apply Complex.ext <;> simp <;> ring
    have hchar_lin : A.mulVecLin.charpoly = A.charpoly := by
      rw [← LinearMap.charpoly_toMatrix A.mulVecLin (Pi.basisFun ℂ (Fin N × Fin 2))]
      congr 1; ext ia jb; simp
    have heven_mult : ∀ r : ℝ,
        Even (Finset.univ.filter fun m : Fin (Fintype.card (Fin N × Fin 2)) ↦
          hA.eigenvalues₀ m = r).card := fun r ↦ by
      have h1 : Even (A.charpoly.rootMultiplicity (r : ℂ)) := by
        rw [← hchar_lin, ← LinearMap.finrank_maxGenEigenspace_eq]
        exact hj.even_finrank_maxGenEigenspace_ofReal hcomm r
      rw [hA.charpoly_eq] at h1
      simp only [RCLike.ofReal_eq_complex_ofReal] at h1
      have hprod_eq :
          (∏ ia : Fin N × Fin 2, (Polynomial.X - Polynomial.C (hA.eigenvalues ia : ℂ))) =
          ∏ m : Fin (Fintype.card (Fin N × Fin 2)),
            (Polynomial.X - Polynomial.C (hA.eigenvalues₀ m : ℂ)) :=
        Fintype.prod_equiv
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N × Fin 2)))).symm _ _
          fun _ ↦ by simp [Matrix.IsHermitian.eigenvalues]
      rwa [hprod_eq, rootMultiplicity_prod_X_sub_C_aux] at h1
    have hcard : Fintype.card (Fin N × Fin 2) = 2 * N := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    let e : Fin (2 * N) ≃o Fin (Fintype.card (Fin N × Fin 2)) := Fin.castOrderIso hcard.symm
    let μ : Fin (2 * N) → ℝ := fun m ↦ hA.eigenvalues₀ (e m)
    have hanti : Antitone μ := fun m₁ m₂ hm ↦ hA.eigenvalues₀_antitone (e.monotone hm)
    have heven_μ : ∀ r : ℝ, Even (Finset.univ.filter fun m : Fin (2 * N) ↦ μ m = r).card :=
      fun r ↦ by
        have hc : (Finset.univ.filter fun m : Fin (2 * N) ↦ μ m = r).card =
            (Finset.univ.filter fun m : Fin (Fintype.card (Fin N × Fin 2)) ↦
              hA.eigenvalues₀ m = r).card :=
          Finset.card_bij (fun m _ ↦ e m)
            (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
            (fun _ _ _ _ h ↦ e.injective h)
            (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp [μ, (Finset.mem_filter.mp hq).2]⟩, e.apply_symm_apply q⟩)
        rw [hc]; exact heven_mult r
    exact antitone_pair_eq_of_even_fiber_aux hanti heven_μ k

/-- Dyson `β = 4` instance for `ℍ` (`Quaternion ℝ`). -/
instance instDysonFieldQuaternion : DysonField ℍ where
  star_smul r q := by rw [Quaternion.star_smul, show star r = r from rfl]
  beta := 4
  embedRank := 2
  embedRank_pos := by norm_num
  beta_pos := by norm_num
  reLm :=
    { toFun := fun q ↦ q.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }
  reLm_one := rfl
  reLm_star _ := by simp
  reLm_mul_comm p q := by
    change (p * q).re = (q * p).re
    simp only [Quaternion.re_mul]; ring
  reLm_star_mul_self q := by
    change (star q * q).re = ‖q‖ ^ 2
    rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
  star_eq_self_iff_mem_real q := by
    change star q = q ↔ q.re • (1 : ℍ) = q
    rw [Quaternion.star_eq_self, Algebra.smul_def, mul_one, Quaternion.algebraMap_def, eq_comm]
  coordEquiv := Quaternion.linearIsometryEquivTuple
  toComplexBlock := quatToComplex2
  re_trace_toComplexBlock q := by simp [quatToComplex2, Matrix.trace, Fin.sum_univ_two]; ring
  eigenvalues₀_block_const hM k a := quat_eigenvalues₀_block_const_aux hM k a

@[simp] theorem dysonBeta_real : dysonBeta ℝ = 1 := rfl

@[simp] theorem dysonBeta_complex : dysonBeta ℂ = 2 := rfl

@[simp] theorem dysonBeta_quaternion : dysonBeta ℍ = 4 := rfl

/-! ### 2. Self-Adjoint Matrix Space, Hilbert–Schmidt Inner Product, and Dimension -/

/-- The real vector space `M_N(F)_{s.a.}` of `N × N` self-adjoint (`Mᴴ = M`) matrices over `F`,
wrapped as a structure so its canonical norm and `volume` are the Hilbert–Schmidt ones. -/
@[ext]
structure SelfAdjointMatrix (F : Type*) [AddCommGroup F] [StarAddMonoid F] (N : ℕ) where
  /-- Underlying `N × N` matrix over `F`. -/
  mat : Matrix (Fin N) (Fin N) F
  /-- Self-adjointness (`matᴴ = mat`). -/
  isHermitian : mat.IsHermitian

namespace SelfAdjointMatrix

section Algebraic

variable {F : Type*} [DysonField F] {N : ℕ}

instance : Zero (SelfAdjointMatrix F N) := ⟨⟨0, isHermitian_zero⟩⟩

instance : Add (SelfAdjointMatrix F N) :=
  ⟨fun X Y ↦ ⟨X.mat + Y.mat, X.isHermitian.add Y.isHermitian⟩⟩

instance : Neg (SelfAdjointMatrix F N) := ⟨fun X ↦ ⟨-X.mat, X.isHermitian.neg⟩⟩

instance : Sub (SelfAdjointMatrix F N) :=
  ⟨fun X Y ↦ ⟨X.mat - Y.mat, X.isHermitian.sub Y.isHermitian⟩⟩

@[simp] theorem zero_mat : (0 : SelfAdjointMatrix F N).mat = 0 := rfl

@[simp] theorem add_mat (X Y : SelfAdjointMatrix F N) : (X + Y).mat = X.mat + Y.mat := rfl

@[simp] theorem neg_mat (X : SelfAdjointMatrix F N) : (-X).mat = -X.mat := rfl

@[simp] theorem sub_mat (X Y : SelfAdjointMatrix F N) : (X - Y).mat = X.mat - Y.mat := rfl

instance : AddCommGroup (SelfAdjointMatrix F N) where
  add_assoc _ _ _ := SelfAdjointMatrix.ext (add_assoc _ _ _)
  zero_add _ := SelfAdjointMatrix.ext (zero_add _)
  add_zero _ := SelfAdjointMatrix.ext (add_zero _)
  neg_add_cancel _ := SelfAdjointMatrix.ext (neg_add_cancel _)
  add_comm _ _ := SelfAdjointMatrix.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SelfAdjointMatrix.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul ℝ (SelfAdjointMatrix F N) where
  smul c X := ⟨c • X.mat, by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    X.isHermitian]⟩

@[simp] theorem smul_mat (c : ℝ) (X : SelfAdjointMatrix F N) : (c • X).mat = c • X.mat := rfl

instance : Module ℝ (SelfAdjointMatrix F N) where
  one_smul X := SelfAdjointMatrix.ext (one_smul ℝ X.mat)
  mul_smul a b X := SelfAdjointMatrix.ext (mul_smul a b X.mat)
  smul_zero a := SelfAdjointMatrix.ext (smul_zero a)
  smul_add a X Y := SelfAdjointMatrix.ext (smul_add a X.mat Y.mat)
  add_smul a b X := SelfAdjointMatrix.ext (add_smul a b X.mat)
  zero_smul X := SelfAdjointMatrix.ext (zero_smul ℝ X.mat)

end Algebraic

end SelfAdjointMatrix

/-- Index type of orthonormal real coordinates on `SelfAdjointMatrix F N`. -/
abbrev dysonCoordIndex (F : Type*) [DysonField F] (N : ℕ) : Type :=
  Fin N ⊕ ({ij : Fin N × Fin N // ij.1 < ij.2} × Fin (dysonBeta F))

/-- Explicit `ℝ`-linear equivalence from `SelfAdjointMatrix F N` to
`EuclideanSpace ℝ (dysonCoordIndex F N)` scaling strictly upper-triangular entries by `√2`. -/
def dysonCoordLinearEquiv (F : Type*) [DysonField F] (N : ℕ) :
    SelfAdjointMatrix F N ≃ₗ[ℝ] EuclideanSpace ℝ (dysonCoordIndex F N) where
  toFun X := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl i => DysonField.reLm (X.mat i i)
    | Sum.inr (ij, b) => Real.sqrt 2 * DysonField.coordEquiv (X.mat ij.1.1 ij.1.2) b
  map_add' X Y := by
    ext idx; cases idx with
    | inl i => simp
    | inr p =>
      simp only [PiLp.add_apply, SelfAdjointMatrix.add_mat, Matrix.add_apply, map_add]; ring
  map_smul' c X := by
    ext idx; cases idx with
    | inl i => simp
    | inr p => simp only [PiLp.smul_apply, SelfAdjointMatrix.smul_mat, Matrix.smul_apply, map_smul,
        RingHom.id_apply, smul_eq_mul]; ring
  invFun v :=
    { mat := Matrix.of fun i j ↦
        if h1 : i = j then v (Sum.inl i) • (1 : F)
        else if h2 : i < j then
          (Real.sqrt 2)⁻¹ •
            DysonField.coordEquiv.symm (WithLp.toLp 2 fun b ↦ v (Sum.inr (⟨(i, j), h2⟩, b)))
        else
          star ((Real.sqrt 2)⁻¹ •
            DysonField.coordEquiv.symm (WithLp.toLp 2 fun b ↦
              v (Sum.inr (⟨(j, i), lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)⟩, b))))
      isHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij.ne, hij, hij.ne', not_lt_of_gt hij, star_star]
        · simp [star_smul]
        · simp [hji.ne', not_lt_of_gt hji, hji.ne, hji] }
  left_inv X := by
    have hsq : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij, ↓reduceDIte]
      have hvec : (WithLp.toLp 2 fun b ↦
          Real.sqrt 2 * DysonField.coordEquiv (X.mat i j) b) =
          Real.sqrt 2 • DysonField.coordEquiv (X.mat i j) := by ext b; simp
      rw [hvec, map_smul, smul_smul, hsq, one_smul, LinearIsometryEquiv.symm_apply_apply]
    · simp only [↓reduceDIte]
      exact (DysonField.star_eq_self_iff_mem_real (X.mat i i)).mp
        (congrFun (congrFun X.isHermitian i) i)
    · simp only [hji.ne', not_lt_of_gt hji, ↓reduceDIte]
      have hvec : (WithLp.toLp 2 fun b ↦
          Real.sqrt 2 * DysonField.coordEquiv (X.mat j i) b) =
          Real.sqrt 2 • DysonField.coordEquiv (X.mat j i) := by ext b; simp
      rw [hvec, map_smul, smul_smul, hsq, one_smul, LinearIsometryEquiv.symm_apply_apply]
      exact congrFun (congrFun X.isHermitian i) j
  right_inv v := by
    have hsq : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext idx; cases idx with
    | inl i => simp
    | inr p =>
      rcases p with ⟨⟨⟨i, j⟩, hij⟩, b⟩
      have hne : i ≠ j := hij.ne
      simp only [Matrix.of_apply, hne, hij, ↓reduceDIte, map_smul,
        LinearIsometryEquiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, hsq, one_mul]

private lemma dyson_inner_eq_coord_inner {F : Type*} [DysonField F] {N : ℕ}
    (X Y : SelfAdjointMatrix F N) :
    DysonField.reLm (X.mat * Y.mat).trace =
      ⟪dysonCoordLinearEquiv F N X, dysonCoordLinearEquiv F N Y⟫ := by
  have hcoord_inner : ∀ a b : F,
      DysonField.reLm (star a * b) = ⟪DysonField.coordEquiv a, DysonField.coordEquiv b⟫ := by
    intro a b
    have hsym : DysonField.reLm (star b * a) = DysonField.reLm (star a * b) := by
      rw [← DysonField.reLm_star (star b * a), star_mul, star_star]
    have hpol1 : DysonField.reLm (star (a + b) * (a + b)) =
        DysonField.reLm (star a * a) + DysonField.reLm (star b * b) +
          2 * DysonField.reLm (star a * b) := by
      rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hsym]; ring
    have hpol2 : ‖DysonField.coordEquiv a + DysonField.coordEquiv b‖ ^ 2 =
        ‖DysonField.coordEquiv a‖ ^ 2 + ‖DysonField.coordEquiv b‖ ^ 2 +
          2 * ⟪DysonField.coordEquiv a, DysonField.coordEquiv b⟫ := by
      rw [norm_add_sq_real]; ring
    rw [← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at hpol2
    rw [DysonField.reLm_star_mul_self, DysonField.reLm_star_mul_self,
      DysonField.reLm_star_mul_self] at hpol1
    linarith
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum]
  have hterm : ∀ i j : Fin N,
      DysonField.reLm (X.mat i j * Y.mat j i) =
        ⟪DysonField.coordEquiv (X.mat i j), DysonField.coordEquiv (Y.mat i j)⟫ := fun i j ↦ by
    have hY : Y.mat j i = star (Y.mat i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun Y.isHermitian j) i).symm
    rw [hY, DysonField.reLm_mul_comm, ← DysonField.reLm_star, star_mul, star_star, hcoord_inner]
  simp_rw [hterm]
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [dysonCoordLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hdiag : ∀ i : Fin N,
      ⟪DysonField.coordEquiv (X.mat i i), DysonField.coordEquiv (Y.mat i i)⟫ =
        DysonField.reLm (Y.mat i i) * DysonField.reLm (X.mat i i) := fun i ↦ by
    have hXi := (DysonField.star_eq_self_iff_mem_real (X.mat i i)).mp
      (congrFun (congrFun X.isHermitian i) i)
    have hYi := (DysonField.star_eq_self_iff_mem_real (Y.mat i i)).mp
      (congrFun (congrFun Y.isHermitian i) i)
    conv_lhs => rw [← hcoord_inner, ← hXi, ← hYi]
    rw [star_smul, star_trivial, star_one, smul_mul_smul_comm, mul_one, DysonField.reLm_smul_one,
      mul_comm]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpair : ∀ ij : {p : Fin N × Fin N // p.1 < p.2},
      ∑ b : Fin (dysonBeta F),
          (Real.sqrt 2 * DysonField.coordEquiv (Y.mat ij.1.1 ij.1.2) b) *
            (Real.sqrt 2 * DysonField.coordEquiv (X.mat ij.1.1 ij.1.2) b) =
        2 * ⟪DysonField.coordEquiv (X.mat ij.1.1 ij.1.2),
          DysonField.coordEquiv (Y.mat ij.1.1 ij.1.2)⟫ := fun ij ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination (DysonField.coordEquiv (Y.mat ij.1.1 ij.1.2) b *
      DysonField.coordEquiv (X.mat ij.1.1 ij.1.2) b) * h2
  simp_rw [hpair, ← hdiag]
  let g : Fin N × Fin N → ℝ := fun p ↦
    ⟪DysonField.coordEquiv (X.mat p.1 p.2), DysonField.coordEquiv (Y.mat p.1 p.2)⟫
  have hg_symm : ∀ i j : Fin N, g (j, i) = g (i, j) := fun i j ↦ by
    dsimp [g]; rw [← hcoord_inner, ← hcoord_inner]
    have hX : X.mat j i = star (X.mat i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun X.isHermitian j) i).symm
    have hY : Y.mat j i = star (Y.mat i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun Y.isHermitian j) i).symm
    rw [hX, hY, star_star, DysonField.reLm_mul_comm, ← DysonField.reLm_star, star_mul, star_star]
  change (∑ i : Fin N, ∑ j : Fin N, g (i, j)) =
    (∑ i : Fin N, g (i, i)) + ∑ ij : {p : Fin N × Fin N // p.1 < p.2}, 2 * g ij.1
  rw [← Fintype.sum_prod_type']
  have hpart : ∑ p : Fin N × Fin N, g p =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), g p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), g p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), g p) := by
    have hd1 : Disjoint (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2)
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2
    have hd2 : Disjoint
        ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2))
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) :=
      Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h3).2.ne' (Finset.mem_filter.mp h1).2
        · exact lt_asymm (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2
    have hun : ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)) ∪
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
    conv_lhs => rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1]
  have hd_eq : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), g p) =
      ∑ i : Fin N, g (i, i) :=
    Finset.sum_nbij (fun p ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext h
        ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp ↦ by rcases p with ⟨i, j⟩; simp only [Finset.mem_filter] at hp; rw [hp.2])
  have hup_eq : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), g p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), g p :=
    Finset.sum_nbij Prod.swap
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
        Prod.swap_swap p⟩)
      (fun p _ ↦ hg_symm p.2 p.1)
  have hsub : (∑ ij : {p : Fin N × Fin N // p.1 < p.2}, 2 * g ij.1) =
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), g p := by
    rw [← Finset.mul_sum]; congr 1
    exact (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  rw [hpart, hd_eq, hup_eq, hsub]; ring

namespace SelfAdjointMatrix

variable {F : Type*} [DysonField F] {N : ℕ}

instance : Inner ℝ (SelfAdjointMatrix F N) :=
  ⟨fun X Y ↦ DysonField.reLm (X.mat * Y.mat).trace⟩

theorem inner_def (X Y : SelfAdjointMatrix F N) :
    ⟪X, Y⟫ = DysonField.reLm (X.mat * Y.mat).trace := rfl

instance : NormedAddCommGroup (SelfAdjointMatrix F N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SelfAdjointMatrix F N) _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun X Y ↦ by
        simp only [conj_trivial, inner_def, dyson_inner_eq_coord_inner, real_inner_comm]
      re_inner_nonneg := fun X ↦ by
        simp only [RCLike.re_to_real, inner_def, dyson_inner_eq_coord_inner]
        exact real_inner_self_nonneg
      definite := fun X h0 ↦ by
        rw [inner_def, dyson_inner_eq_coord_inner, inner_self_eq_zero] at h0
        exact (dysonCoordLinearEquiv F N).injective (by simpa using h0)
      add_left := fun X Y Z ↦ by
        simp only [inner_def, dyson_inner_eq_coord_inner, map_add, inner_add_left]
      smul_left := fun X Y c ↦ by
        simp only [conj_trivial, inner_def, dyson_inner_eq_coord_inner, map_smul,
          real_inner_smul_left] }

instance : InnerProductSpace ℝ (SelfAdjointMatrix F N) := InnerProductSpace.ofCore _

theorem norm_sq_eq_re_trace_sq (X : SelfAdjointMatrix F N) :
    ‖X‖ ^ 2 = DysonField.reLm (X.mat ^ 2).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_def, sq]

end SelfAdjointMatrix

/-- Canonical real Hilbert–Schmidt linear isometry between `SelfAdjointMatrix F N` and
`EuclideanSpace ℝ (dysonCoordIndex F N)`. -/
def dysonCoordEquiv (F : Type*) [DysonField F] (N : ℕ) :
    SelfAdjointMatrix F N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (dysonCoordIndex F N) :=
  { dysonCoordLinearEquiv F N with
    norm_map' := fun X ↦ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, SelfAdjointMatrix.inner_def,
        dyson_inner_eq_coord_inner] }

namespace SelfAdjointMatrix

variable {F : Type*} [DysonField F] {N : ℕ}

instance : FiniteDimensional ℝ (SelfAdjointMatrix F N) :=
  FiniteDimensional.of_injective (dysonCoordEquiv F N).toLinearMap (dysonCoordEquiv F N).injective

instance : MeasurableSpace (SelfAdjointMatrix F N) := borel (SelfAdjointMatrix F N)

instance : BorelSpace (SelfAdjointMatrix F N) := ⟨rfl⟩

end SelfAdjointMatrix

/-- Exact real dimension `dim_ℝ M_N(F)_{s.a.} = β N (N - 1) / 2 + N`. -/
theorem finrank_selfAdjointMatrix (F : Type*) [DysonField F] (N : ℕ) :
    Module.finrank ℝ (SelfAdjointMatrix F N) = dysonRealDim F N := by
  rw [LinearEquiv.finrank_eq (dysonCoordEquiv F N).toLinearEquiv, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, dysonRealDim_def]
  have htri : Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} = N * (N - 1) / 2 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun ij : Fin N × Fin N ↦ ij.1 < ij.2).card =
        ((Finset.range N).powersetCard 2).card :=
      Finset.card_bij (fun ij _ ↦ {ij.1.val, ij.2.val})
        (fun ij hij ↦ by
          have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp hij).2
          rw [Finset.mem_powersetCard]
          refine ⟨fun m hm ↦ ?_, Finset.card_pair hlt.ne⟩
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact Finset.mem_range.mpr ij.1.isLt
          · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_range.mpr ij.2.isLt)
        (fun a ha b hb h ↦ by
          have ha' : a.1.val < a.2.val := (Finset.mem_filter.mp ha).2
          have hb' : b.1.val < b.2.val := (Finset.mem_filter.mp hb).2
          have h1 : a.1.val ∈ ({b.1.val, b.2.val} : Finset ℕ) := h ▸ by simp
          have h2 : a.2.val ∈ ({b.1.val, b.2.val} : Finset ℕ) := h ▸ by simp
          have h3 : b.1.val ∈ ({a.1.val, a.2.val} : Finset ℕ) := h.symm ▸ by simp
          have h4 : b.2.val ∈ ({a.1.val, a.2.val} : Finset ℕ) := h.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun s hs ↦ by
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨(⟨x, Finset.mem_range.mp (hs.1 (by simp))⟩,
                ⟨y, Finset.mem_range.mp (hs.1 (by simp))⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(⟨y, Finset.mem_range.mp (hs.1 (by simp))⟩,
                ⟨x, Finset.mem_range.mp (hs.1 (by simp))⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_range, Nat.choose_two_right]
  rw [htri, Fintype.card_fin]
  have h2dvd : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | m
      · simp
      · exact ⟨(m + 1) * (2 * m + 1), by
          rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega]; ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
  obtain ⟨m, hm⟩ := h2dvd
  rw [hm, Nat.mul_div_cancel_left m (by norm_num),
    show dysonBeta F * N * (N - 1) = 2 * (m * dysonBeta F) by nlinarith [hm],
    Nat.mul_div_cancel_left _ (by norm_num)]
  omega

/-- Canonical rank-one real Hilbert–Schmidt isometry `SelfAdjointMatrix F 1 ≃ₗᵢ[ℝ] ℝ`. -/
def dysonOneEquiv (F : Type*) [DysonField F] : SelfAdjointMatrix F 1 ≃ₗᵢ[ℝ] ℝ where
  toFun X := DysonField.reLm (X.mat 0 0)
  invFun t :=
    { mat := Matrix.of fun _ _ ↦ t • (1 : F)
      isHermitian := by ext i j; fin_cases i; fin_cases j; simp [star_smul] }
  map_add' _ _ := by simp
  map_smul' c X := by simp
  left_inv X := by
    ext i j; fin_cases i; fin_cases j
    exact (DysonField.star_eq_self_iff_mem_real (X.mat 0 0)).mp
      (congrFun (congrFun X.isHermitian 0) 0)
  right_inv t := by simp
  norm_map' X := by
    have hempty : IsEmpty ({ij : Fin 1 × Fin 1 // ij.1 < ij.2} × Fin (dysonBeta F)) :=
      ⟨fun ⟨⟨⟨i, j⟩, hij⟩, _⟩ ↦ by fin_cases i; fin_cases j; exact lt_irrefl _ hij⟩
    rw [← (dysonCoordEquiv F 1).norm_map X, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]
    simp [dysonCoordEquiv, dysonCoordLinearEquiv, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-! ### 3. Symplectic Lift, Sorted Real Eigenvalues, and Self-Adjoint Schatten Balls -/

/-- Canonical complex `⋆`-algebra lift `M_N(F) → M_{N × r}(ℂ)`. -/
def dysonComplexMatrix {F : Type*} [DysonField F] {N : ℕ} (M : Matrix (Fin N) (Fin N) F) :
    Matrix (Fin N × Fin (dysonEmbedRank F)) (Fin N × Fin (dysonEmbedRank F)) ℂ :=
  blockEmbedMatrix DysonField.toComplexBlock M

theorem dysonComplexMatrix_isHermitian {F : Type*} [DysonField F] {N : ℕ}
    (X : SelfAdjointMatrix F N) : (dysonComplexMatrix X.mat).IsHermitian :=
  isHermitian_blockEmbedMatrix DysonField.toComplexBlock X.isHermitian

/-- Canonical decreasingly ordered real eigenvalues `λ_0(X) ≥ ⋯ ≥ λ_{N-1}(X)`. -/
def dysonEigenvalues {F : Type*} [DysonField F] {N : ℕ} (X : SelfAdjointMatrix F N) :
    Fin N → ℝ :=
  fun k ↦ (dysonComplexMatrix_isHermitian X).eigenvalues₀
    ⟨dysonEmbedRank F * k.val, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [k.isLt, DysonField.embedRank_pos (F := F)]⟩

/-- Definitional expansion of `Matrix.dysonEigenvalues`. -/
theorem dysonEigenvalues_def {F : Type*} [DysonField F] {N : ℕ} (X : SelfAdjointMatrix F N)
    (k : Fin N) :
    dysonEigenvalues X k = (dysonComplexMatrix_isHermitian X).eigenvalues₀
      ⟨dysonEmbedRank F * k.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [k.isLt, DysonField.embedRank_pos (F := F)]⟩ := rfl

/-- Singular values `s_k(X) = |λ_k(X)|` of `X : SelfAdjointMatrix F N`. -/
def dysonSingularValues {F : Type*} [DysonField F] {N : ℕ} (X : SelfAdjointMatrix F N) :
    Fin N → ℝ :=
  fun k ↦ |dysonEigenvalues X k|

/-- Definitional expansion of `Matrix.dysonSingularValues`. -/
theorem dysonSingularValues_def {F : Type*} [DysonField F] {N : ℕ} (X : SelfAdjointMatrix F N)
    (k : Fin N) : dysonSingularValues X k = |dysonEigenvalues X k| := rfl

/-- Sum over complex-lifted eigenvalues equals `dysonEmbedRank F` times sum over
`dysonEigenvalues X`. -/
theorem sum_eigenvalues₀_dysonComplexMatrix {F : Type*} [DysonField F] {N : ℕ}
    (X : SelfAdjointMatrix F N) (g : ℝ → ℝ) :
    (∑ m : Fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))),
        g ((dysonComplexMatrix_isHermitian X).eigenvalues₀ m)) =
      (dysonEmbedRank F : ℝ) * ∑ k : Fin N, g (dysonEigenvalues X k) := by
  have hr_pos : 0 < dysonEmbedRank F := DysonField.embedRank_pos (F := F)
  let e : Fin N × Fin (dysonEmbedRank F) ≃ Fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))) :=
    { toFun := fun ka ↦ ⟨dysonEmbedRank F * ka.1.val + ka.2.val, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        nlinarith [ka.1.isLt, ka.2.isLt]⟩
      invFun := fun m ↦
        (⟨m.val / dysonEmbedRank F, by
            have hm : m.val < N * dysonEmbedRank F := by
              simpa [Fintype.card_prod, Fintype.card_fin] using m.isLt
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
         ⟨m.val % dysonEmbedRank F, Nat.mod_lt m.val hr_pos⟩)
      left_inv := fun ⟨k, a⟩ ↦ by
        ext
        · simp [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt a.isLt]
        · simp [Nat.mod_eq_of_lt a.isLt]
      right_inv := fun m ↦ Fin.ext (Nat.div_add_mod m.val (dysonEmbedRank F)) }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hconst : ∀ (k : Fin N) (a : Fin (dysonEmbedRank F)),
      g ((dysonComplexMatrix_isHermitian X).eigenvalues₀ (e (k, a))) =
        g (dysonEigenvalues X k) := fun k a ↦
    congrArg g (DysonField.eigenvalues₀_block_const X.isHermitian k a)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- Continuity of each sorted eigenvalue `X ↦ dysonEigenvalues X k` on `SelfAdjointMatrix F N`. -/
@[fun_prop]
theorem continuous_dysonEigenvalues {F : Type*} [DysonField F] {N : ℕ} (k : Fin N) :
    Continuous (fun X : SelfAdjointMatrix F N ↦ dysonEigenvalues X k) := by
  let Idx := Fin N × Fin (dysonEmbedRank F)
  have hentry_cont : ∀ ia jb : Idx,
      Continuous (fun X : SelfAdjointMatrix F N ↦ dysonComplexMatrix X.mat ia jb) := fun ia jb ↦ by
    let L : SelfAdjointMatrix F N →ₗ[ℝ] ℂ :=
      { toFun := fun X ↦ DysonField.toComplexBlock (X.mat ia.1 jb.1) ia.2 jb.2
        map_add' := fun X Y ↦ by simp [map_add]
        map_smul' := fun c X ↦ by
          simp only [SelfAdjointMatrix.smul_mat, Matrix.smul_apply, map_smul, RingHom.id_apply] }
    exact L.continuous_of_finiteDimensional
  have hpi_cont : Continuous (fun (X : SelfAdjointMatrix F N) (p : Idx × Idx) ↦
      dysonComplexMatrix X.mat p.1 p.2) :=
    continuous_pi fun p ↦ hentry_cont p.1 p.2
  rw [continuous_iff_continuousAt]
  intro X
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Mcard : ℝ := Fintype.card Idx
  have hMpos : 0 < Mcard + 1 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hpi_cont.continuousAt
    (ε / (2 * (Mcard + 1))) (by positivity)
  refine ⟨δ, hδ, fun Y hYX ↦ ?_⟩
  have hentry : ∀ ia jb : Idx,
      ‖dysonComplexMatrix Y.mat ia jb - dysonComplexMatrix X.mat ia jb‖ ≤
        ε / (2 * (Mcard + 1)) := fun ia jb ↦ by
    have hdist := (dist_pi_lt_iff (by positivity)).mp (hball hYX) (ia, jb)
    rw [dist_eq_norm] at hdist
    exact hdist.le
  have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le
    (dysonComplexMatrix_isHermitian Y) (dysonComplexMatrix_isHermitian X) hentry
    ⟨dysonEmbedRank F * k.val, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [k.isLt, DysonField.embedRank_pos (F := F)]⟩
  rw [Real.dist_eq]
  have h1 : Mcard / (Mcard + 1) ≤ 1 := (div_le_one hMpos).mpr (by linarith)
  have hbound : Mcard * (ε / (2 * (Mcard + 1))) < ε := by
    calc Mcard * (ε / (2 * (Mcard + 1))) = (ε / 2) * (Mcard / (Mcard + 1)) := by field_simp
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < ε := by linarith
  exact lt_of_le_of_lt hweyl hbound

/-- Self-adjoint `p`-Schatten norm `σ_p(X) = (∑_{k=1}^N |λ_k(X)|^p)^{1/p}`. -/
def dysonSchattenNorm {F : Type*} [DysonField F] {N : ℕ} (p : ℝ)
    (X : SelfAdjointMatrix F N) : ℝ :=
  (∑ k : Fin N, (dysonSingularValues X k) ^ p) ^ (1 / p)

/-- Definitional expansion of `Matrix.dysonSchattenNorm`. -/
theorem dysonSchattenNorm_def {F : Type*} [DysonField F] {N : ℕ} (p : ℝ)
    (X : SelfAdjointMatrix F N) :
    dysonSchattenNorm p X = (∑ k : Fin N, (dysonSingularValues X k) ^ p) ^ (1 / p) := rfl

/-- Self-adjoint `p`-Schatten unit ball `B_E(S_p^N) = {X : SelfAdjointMatrix F N | σ_p(X) ≤ 1}`. -/
def dysonSchattenBall (F : Type*) [DysonField F] (N : ℕ) (p : ℝ) : Set (SelfAdjointMatrix F N) :=
  {X | dysonSchattenNorm p X ≤ 1}

/-- Definitional expansion of `Matrix.dysonSchattenBall`. -/
theorem dysonSchattenBall_def (F : Type*) [DysonField F] (N : ℕ) (p : ℝ) :
    dysonSchattenBall F N p = {X | dysonSchattenNorm p X ≤ 1} := rfl

@[simp]
theorem mem_dysonSchattenBall_iff {F : Type*} [DysonField F] {N : ℕ} {p : ℝ}
    {X : SelfAdjointMatrix F N} :
    X ∈ dysonSchattenBall F N p ↔ dysonSchattenNorm p X ≤ 1 := Iff.rfl

/-- Exact bridge between `dysonSchattenNorm p X` and `Matrix.schattenNorm p` of the complex lift. -/
theorem dysonSchattenNorm_eq_mul_schattenNorm_complex {F : Type*} [DysonField F] {N : ℕ}
    {p : ℝ} (hp : 0 < p) (X : SelfAdjointMatrix F N) :
    dysonSchattenNorm p X =
      ((dysonEmbedRank F : ℝ) ^ (-(1 / p))) * schattenNorm p (dysonComplexMatrix X.mat) := by
  let A := dysonComplexMatrix X.mat
  have hA : A.IsHermitian := dysonComplexMatrix_isHermitian X
  have hr_pos : (0 : ℝ) < dysonEmbedRank F := Nat.cast_pos.mpr (DysonField.embedRank_pos (F := F))
  have htr : schattenNorm p A =
      (∑ m : Fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))),
        |hA.eigenvalues₀ m| ^ p) ^ (1 / p) := by
    rw [schattenNorm_eq_re_trace_rpow]; congr 1
    have habs : CFC.abs A = cfc (fun t : ℝ ↦ |t|) A := by rw [CFC.abs_eq_cfc_norm A]; rfl
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg A), habs,
      ← cfc_comp' (fun u : ℝ ↦ u ^ p) (fun t : ℝ ↦ |t|) A, hA.trace_cfc, map_sum]
    exact Fintype.sum_equiv
      (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))))).symm
      _ _ fun _ ↦ by simp [Matrix.IsHermitian.eigenvalues]
  rw [htr, sum_eigenvalues₀_dysonComplexMatrix X (fun t ↦ |t| ^ p), dysonSchattenNorm_def]
  have hsum_nn : 0 ≤ ∑ k : Fin N, |dysonEigenvalues X k| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.mul_rpow hr_pos.le hsum_nn, ← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel,
    Real.rpow_zero, one_mul]; rfl

theorem dysonSchattenNorm_nonneg {F : Type*} [DysonField F] {N : ℕ} (p : ℝ)
    (X : SelfAdjointMatrix F N) : 0 ≤ dysonSchattenNorm p X :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem dysonSchattenNorm_smul {F : Type*} [DysonField F] {N : ℕ} {p : ℝ} (hp : 0 < p)
    (c : ℝ) (X : SelfAdjointMatrix F N) :
    dysonSchattenNorm p (c • X) = |c| * dysonSchattenNorm p X := by
  rw [dysonSchattenNorm_eq_mul_schattenNorm_complex hp,
    dysonSchattenNorm_eq_mul_schattenNorm_complex hp]
  have hsmul : dysonComplexMatrix (c • X).mat = (c : ℂ) • dysonComplexMatrix X.mat := by
    ext ia jb; simp [dysonComplexMatrix, Complex.real_smul]
  rw [hsmul, schattenNorm_smul hp]; simp only [Complex.norm_real, Real.norm_eq_abs]; ring

theorem dysonSchattenNorm_add_le {F : Type*} [DysonField F] {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (X Y : SelfAdjointMatrix F N) :
    dysonSchattenNorm p (X + Y) ≤ dysonSchattenNorm p X + dysonSchattenNorm p Y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [dysonSchattenNorm_eq_mul_schattenNorm_complex hp0,
    dysonSchattenNorm_eq_mul_schattenNorm_complex hp0,
    dysonSchattenNorm_eq_mul_schattenNorm_complex hp0, ← mul_add,
    show dysonComplexMatrix (X + Y).mat = dysonComplexMatrix X.mat + dysonComplexMatrix Y.mat from
      blockEmbedMatrix_add DysonField.toComplexBlock X.mat Y.mat]
  exact mul_le_mul_of_nonneg_left (schattenNorm_add_le hp _ _) (by positivity)

lemma re_trace_dysonComplexMatrix {F : Type*} [DysonField F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) :
    Complex.re (dysonComplexMatrix M).trace =
      (dysonEmbedRank F : ℝ) * DysonField.reLm M.trace := by
  rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum, Matrix.trace, map_sum, Finset.mul_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq := DysonField.re_trace_toComplexBlock (M i i)
  rw [Matrix.trace, Complex.re_sum] at hq
  exact hq

/-- Sum of squared eigenvalues equals the squared Hilbert–Schmidt norm `‖X‖^2`. -/
theorem sum_dysonEigenvalues_sq {F : Type*} [DysonField F] {N : ℕ} (X : SelfAdjointMatrix F N) :
    ∑ k : Fin N, (dysonEigenvalues X k) ^ 2 = ‖X‖ ^ 2 := by
  have h2 := dysonSchattenNorm_eq_mul_schattenNorm_complex (p := 2) (by norm_num) X
  have hlhs : dysonSchattenNorm 2 X ^ 2 = ∑ k : Fin N, (dysonEigenvalues X k) ^ 2 := by
    rw [dysonSchattenNorm_def]; simp_rw [dysonSingularValues_def]
    rw [← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]; norm_num
  have hr_pos : (0 : ℝ) < dysonEmbedRank F := Nat.cast_pos.mpr (DysonField.embedRank_pos (F := F))
  have hrhs : (((dysonEmbedRank F : ℝ) ^ (-(1 / (2 : ℝ)))) *
      schattenNorm 2 (dysonComplexMatrix X.mat)) ^ 2 = ‖X‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((dysonEmbedRank F : ℝ) ^ _) 2,
      ← Real.rpow_mul hr_pos.le, show -(1 / (2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      (dysonComplexMatrix_isHermitian X).eq]
    dsimp only [dysonComplexMatrix]
    rw [← blockEmbedMatrix_mul DysonField.toComplexBlock X.mat X.mat]
    change (dysonEmbedRank F : ℝ)⁻¹ *
        Complex.re (dysonComplexMatrix (X.mat * X.mat)).trace = ‖X‖ ^ 2
    rw [re_trace_dysonComplexMatrix (X.mat * X.mat), inv_mul_cancel_left₀ hr_pos.ne', ← sq,
      ← SelfAdjointMatrix.norm_sq_eq_re_trace_sq]
  rw [← hlhs, h2, hrhs]

/-- At `p = 2`, `dysonSchattenNorm 2 X` equals the Hilbert–Schmidt Euclidean norm `‖X‖`. -/
@[simp]
theorem dysonSchattenNorm_two_eq_norm {F : Type*} [DysonField F] {N : ℕ}
    (X : SelfAdjointMatrix F N) : dysonSchattenNorm 2 X = ‖X‖ := by
  have hsq : dysonSchattenNorm 2 X ^ 2 = ‖X‖ ^ 2 := by
    rw [← sum_dysonEigenvalues_sq, dysonSchattenNorm_def]; simp_rw [dysonSingularValues_def]
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]; norm_num
  nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq, dysonSchattenNorm_nonneg 2 X, norm_nonneg X]

/-- Power-trace formula for even exponents `2 * m`:
`∑ k, (dysonEigenvalues X k)^(2m) = reLm (X.mat^(2m)).trace`. -/
theorem sum_dysonEigenvalues_even_pow {F : Type*} [DysonField F] {N : ℕ}
    (X : SelfAdjointMatrix F N) (m : ℕ) :
    ∑ k : Fin N, (dysonEigenvalues X k) ^ (2 * m) = DysonField.reLm (X.mat ^ (2 * m)).trace := by
  let A := dysonComplexMatrix X.mat
  have hA : A.IsHermitian := dysonComplexMatrix_isHermitian X
  have hr_pos : (0 : ℝ) < dysonEmbedRank F := Nat.cast_pos.mpr (DysonField.embedRank_pos (F := F))
  have hpow_emb : ∀ l : ℕ, dysonComplexMatrix (X.mat ^ l) = A ^ l := by
    intro l; induction l with
    | zero =>
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hij : i = j <;> simp [A, dysonComplexMatrix, hij, Matrix.one_apply]
    | succ l ih =>
      rw [pow_succ, pow_succ, dysonComplexMatrix, blockEmbedMatrix_mul]
      change dysonComplexMatrix (X.mat ^ l) * A = A ^ l * A
      rw [ih]
  have htr_re : Complex.re (A ^ (2 * m)).trace =
      (dysonEmbedRank F : ℝ) * DysonField.reLm (X.mat ^ (2 * m)).trace := by
    rw [← hpow_emb (2 * m), re_trace_dysonComplexMatrix (X.mat ^ (2 * m))]
  have htr_eig : Complex.re (A ^ (2 * m)).trace =
      ∑ idx : Fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))),
        (hA.eigenvalues₀ idx) ^ (2 * m) := by
    rw [(cfc_pow_id (R := ℝ) A (2 * m) hA.isSelfAdjoint).symm, hA.trace_cfc, Complex.re_sum]
    exact Fintype.sum_equiv
      (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin N × Fin (dysonEmbedRank F))))).symm
      _ _ fun _ ↦ by simp [Matrix.IsHermitian.eigenvalues, -Complex.ofReal_pow]
  rw [htr_eig, sum_eigenvalues₀_dysonComplexMatrix X (fun t ↦ t ^ (2 * m))] at htr_re
  exact mul_left_cancel₀ hr_pos.ne' htr_re

@[fun_prop]
theorem continuous_dysonSchattenNorm {F : Type*} [DysonField F] {N : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (dysonSchattenNorm p : SelfAdjointMatrix F N → ℝ) := by
  rw [show (dysonSchattenNorm p : SelfAdjointMatrix F N → ℝ) = fun X ↦
      (∑ k : Fin N, |dysonEigenvalues X k| ^ p) ^ (1 / p) from funext (dysonSchattenNorm_def p)]
  refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp))
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_dysonEigenvalues k).abs).rpow_const fun _ ↦ Or.inr hp

theorem dysonSchattenNorm_eq_zero_iff {F : Type*} [DysonField F] {N : ℕ} {p : ℝ} (hp : 0 < p)
    (X : SelfAdjointMatrix F N) : dysonSchattenNorm p X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hsum : ∑ k : Fin N, |dysonEigenvalues X k| ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ k : Fin N, |dysonEigenvalues X k| ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' h0
    have hall : ∀ k : Fin N, dysonEigenvalues X k = 0 := fun k ↦ by
      have hk0 : |dysonEigenvalues X k| ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p).mp hsum k
          (Finset.mem_univ k)
      by_contra hkne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hkne) p).ne' hk0
    have hnorm : ‖X‖ ^ 2 = 0 := by rw [← sum_dysonEigenvalues_sq]; simp [hall]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · rintro rfl; simpa using dysonSchattenNorm_smul hp 0 (0 : SelfAdjointMatrix F N)

theorem convex_dysonSchattenBall (F : Type*) [DysonField F] (N : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ (dysonSchattenBall F N p) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_dysonSchattenBall_iff] at hX hY ⊢
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  calc dysonSchattenNorm p (a • X + b • Y)
      ≤ dysonSchattenNorm p (a • X) + dysonSchattenNorm p (b • Y) :=
        dysonSchattenNorm_add_le hp _ _
    _ = a * dysonSchattenNorm p X + b * dysonSchattenNorm p Y := by
        rw [dysonSchattenNorm_smul hp0, dysonSchattenNorm_smul hp0, abs_of_nonneg ha,
          abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hX ha)
        (mul_le_mul_of_nonneg_left hY hb)
    _ = 1 := by linarith

theorem neg_mem_dysonSchattenBall {F : Type*} [DysonField F] {N : ℕ} {p : ℝ} (hp : 0 < p)
    {X : SelfAdjointMatrix F N} (hX : X ∈ dysonSchattenBall F N p) :
    -X ∈ dysonSchattenBall F N p := by
  rw [mem_dysonSchattenBall_iff, show -X = (-1 : ℝ) • X by ext; simp, dysonSchattenNorm_smul hp]
  simpa using hX

theorem isCompact_dysonSchattenBall (F : Type*) [DysonField F] (N : ℕ) {p : ℝ} (hp : 0 < p) :
    IsCompact (dysonSchattenBall F N p) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_dysonSchattenNorm hp.le) continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(N : ℝ) ^ (1 / 2 : ℝ), fun X hX ↦ ?_⟩
  rw [mem_dysonSchattenBall_iff, dysonSchattenNorm_def] at hX
  simp_rw [dysonSingularValues_def] at hX
  have hk_le : ∀ k : Fin N, |dysonEigenvalues X k| ≤ 1 := fun k ↦ by
    by_contra hgt; push Not at hgt
    have hsum_gt : 1 < ∑ i : Fin N, |dysonEigenvalues X i| ^ p :=
      lt_of_lt_of_le (Real.one_lt_rpow hgt hp)
        (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ k))
    linarith [Real.one_lt_rpow hsum_gt (one_div_pos.mpr hp)]
  have hsq : ‖X‖ ^ 2 ≤ N := by
    rw [← sum_dysonEigenvalues_sq]
    calc ∑ k : Fin N, (dysonEigenvalues X k) ^ 2
        ≤ ∑ _k : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]; nlinarith [hk_le k, abs_nonneg (dysonEigenvalues X k)]
      _ = N := by simp
  calc ‖X‖ = Real.sqrt (‖X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg X)).symm
    _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hsq
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N

theorem volume_dysonSchattenBall_pos (F : Type*) [DysonField F] (N : ℕ) {p : ℝ} (hp : 0 < p) :
    0 < volume (dysonSchattenBall F N p) := by
  have h0 : dysonSchattenNorm p (0 : SelfAdjointMatrix F N) = 0 :=
    (dysonSchattenNorm_eq_zero_iff hp 0).mpr rfl
  have hopen : IsOpen {X : SelfAdjointMatrix F N | dysonSchattenNorm p X < 1} :=
    isOpen_lt (continuous_dysonSchattenNorm hp.le) continuous_const
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, by simp [h0]⟩)
    (measure_mono fun _ hX ↦ mem_dysonSchattenBall_iff.mpr (le_of_lt hX))

theorem volume_dysonSchattenBall_lt_top (F : Type*) [DysonField F] (N : ℕ) {p : ℝ} (hp : 0 < p) :
    volume (dysonSchattenBall F N p) < ⊤ :=
  (isCompact_dysonSchattenBall F N hp).measure_lt_top

end Matrix

/-! ### 4. Radial Laplace–Gamma Identity and Rank-One Weyl Integration Formula -/

namespace MeasureTheory

/-- **Radial Laplace–Gamma Ball-to-Exponential Identity** on any finite-dimensional real inner
product space `E`. -/
theorem integral_homog_exp_neg_mul_rpow_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν G : E → ℝ} {p a k : ℝ}
    (hν_cont : Continuous ν) (hν_nn : ∀ x, 0 ≤ ν x)
    (hν_homog : ∀ (r : ℝ), 0 < r → ∀ x : E, ν (r • x) = r * ν x)
    (hB_compact : IsCompact {x : E | ν x ≤ 1})
    (hG_cont : Continuous G) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_homog : ∀ (r : ℝ), 0 < r → ∀ x : E, G (r • x) = r ^ k * G x)
    (hp : 0 < p) (ha : 0 < a) (hk : 0 ≤ k) :
    (∫ x : E, G x * Real.exp (-a * ν x ^ p)) =
      a ^ (-((Module.finrank ℝ E : ℝ) + k) / p) *
        Real.Gamma (1 + ((Module.finrank ℝ E : ℝ) + k) / p) *
        ∫ x in {x : E | ν x ≤ 1}, G x := by
  set d : ℕ := Module.finrank ℝ E
  set B : Set E := {x : E | ν x ≤ 1}
  have hB_meas : MeasurableSet B := (isClosed_le hν_cont continuous_const).measurableSet
  let D : Set (E × ℝ) := {xr | 0 < xr.2 ∧ ν xr.1 ≤ xr.2}
  have hD_meas : MeasurableSet D :=
    (isOpen_Ioi.preimage continuous_snd).measurableSet.inter
      (isClosed_le (hν_cont.comp continuous_fst) continuous_snd).measurableSet
  let F : E × ℝ → ℝ≥0∞ := D.indicator fun xr ↦
    ENNReal.ofReal (G xr.1 * (a * p * xr.2 ^ (p - 1) * Real.exp (-a * xr.2 ^ p)))
  have hF_meas : Measurable F :=
    Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp <|
      (hG_cont.measurable.comp measurable_fst).mul
        ((measurable_const.mul (measurable_snd.pow_const (p - 1))).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_snd.pow_const p))))) hD_meas
  have h_r_slice : ∀ x : E,
      (∫⁻ r : ℝ, F (x, r)) = ENNReal.ofReal (G x * Real.exp (-a * ν x ^ p)) := fun x ↦ by
    have hvx : 0 ≤ ν x := hν_nn x
    let Sx : Set ℝ := {r : ℝ | 0 < r ∧ ν x ≤ r}
    have hSx_meas : MeasurableSet Sx :=
      measurableSet_Ioi.inter (isClosed_le continuous_const continuous_id).measurableSet
    have h1 : (fun r : ℝ ↦ F (x, r)) = Sx.indicator fun r ↦
        ENNReal.ofReal (G x * (a * p * r ^ (p - 1) * Real.exp (-a * r ^ p))) := by
      ext r; dsimp only [F]; by_cases hr : r ∈ Sx
      · have hm : (x, r) ∈ D := hr
        rw [indicator_of_mem hm, indicator_of_mem hr]
      · have hm : (x, r) ∉ D := hr
        rw [indicator_of_notMem hm, indicator_of_notMem hr]
    have hres : volume.restrict Sx = volume.restrict (Ioi (ν x)) := by
      rcases eq_or_lt_of_le hvx with h0 | hpos
      · have hEq0 : Sx = Ioi (ν x) := by
          ext r; change (0 < r ∧ ν x ≤ r) ↔ ν x < r; rw [← h0]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
        rw [hEq0]
      · have hEq : Sx = Ici (ν x) := by
          ext r; change (0 < r ∧ ν x ≤ r) ↔ ν x ≤ r
          exact ⟨fun h ↦ h.2, fun hle ↦ ⟨lt_of_lt_of_le hpos hle, hle⟩⟩
        rw [hEq, restrict_Ioi_eq_restrict_Ici.symm]
    rw [h1, lintegral_indicator hSx_meas, hres]
    simp_rw [ENNReal.ofReal_mul (hG_nn x)]
    have hmr :
        Measurable (fun r : ℝ ↦ ENNReal.ofReal (a * p * r ^ (p - 1) * Real.exp (-a * r ^ p))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_id.pow_const (p - 1))).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const p))))
    rw [lintegral_const_mul _ hmr]
    have hrpow_val : (∫ r in Ioi (ν x), (p * r ^ (p - 1)) • (a * Real.exp (-a * r ^ p))) =
        Real.exp (-a * ν x ^ p) := by
      have hsub := integral_comp_rpow_Ioi_of_pos'
        (g := fun y : ℝ ↦ a * Real.exp (-a * y)) hp (Real.rpow_nonneg hvx p)
      rw [show ((ν x ^ p) ^ p⁻¹ : ℝ) = ν x by
        rw [← Real.rpow_mul hvx, mul_inv_cancel₀ hp.ne', Real.rpow_one]] at hsub
      rw [hsub]
      simp_rw [integral_const_mul, show ∀ y : ℝ, -a * y = -(a * y) from fun _ ↦ by ring]
      rw [integral_comp_mul_left_Ioi (fun u ↦ Real.exp (-u)) (ν x ^ p) ha, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, integral_exp_neg_Ioi]
    simp_rw [show ∀ r : ℝ, (p * r ^ (p - 1)) • (a * Real.exp (-a * r ^ p)) =
        a * p * r ^ (p - 1) * Real.exp (-a * r ^ p) from fun _ ↦ by simp [smul_eq_mul]; ring]
      at hrpow_val
    have hint_r : IntegrableOn (fun r : ℝ ↦ a * p * r ^ (p - 1) * Real.exp (-a * r ^ p))
        (Ioi (ν x)) volume := by
      by_contra hnot; rw [integral_undef hnot] at hrpow_val
      exact (Real.exp_pos _).ne' hrpow_val.symm
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioi (ν x))]
        fun r : ℝ ↦ a * p * r ^ (p - 1) * Real.exp (-a * r ^ p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hp.le) (Real.rpow_nonneg (hvx.trans hr.le) _))
        (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r hnn_r, hrpow_val,
      ← ENNReal.ofReal_mul (hG_nn x)]
  have h_x_slice : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ x : E, F (x, r)) =
        ENNReal.ofReal (a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p)) *
          ∫⁻ y in B, ENNReal.ofReal (G y) := fun r hr ↦ by
    have hr0 : 0 < r := hr
    have h1 : (fun x : E ↦ F (x, r)) = {x : E | ν x ≤ r}.indicator fun x ↦
        ENNReal.ofReal ((a * p * r ^ (p - 1) * Real.exp (-a * r ^ p)) * G x) := by
      ext x; dsimp only [F]; by_cases hx : x ∈ {x : E | ν x ≤ r}
      · have hm : (x, r) ∈ D := ⟨hr0, hx⟩
        rw [indicator_of_mem hm, indicator_of_mem hx]; congr 1; ring
      · have hm : (x, r) ∉ D := fun h ↦ hx h.2
        rw [indicator_of_notMem hm, indicator_of_notMem hx]
    have hc_nn : 0 ≤ a * p * r ^ (p - 1) * Real.exp (-a * r ^ p) :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hp.le) (Real.rpow_nonneg hr0.le _))
        (Real.exp_nonneg _)
    rw [h1, lintegral_indicator (isClosed_le hν_cont continuous_const).measurableSet]
    simp_rw [ENNReal.ofReal_mul hc_nn]
    have hmG : Measurable (fun x : E ↦ ENNReal.ofReal (G x)) :=
      ENNReal.continuous_ofReal.measurable.comp hG_cont.measurable
    rw [lintegral_const_mul _ hmG]
    let gB : E → ℝ≥0∞ := {x : E | ν x ≤ r}.indicator fun x ↦ ENNReal.ofReal (G x)
    have hhom : (∫⁻ x in {x : E | ν x ≤ r}, ENNReal.ofReal (G x)) =
        ENNReal.ofReal (r ^ (d : ℝ) * r ^ k) * ∫⁻ y in B, ENNReal.ofReal (G y) := by
      rw [← lintegral_indicator (isClosed_le hν_cont continuous_const).measurableSet]
      have hmap_vol : Measure.map (fun x : E ↦ r⁻¹ • x) (volume : Measure E) =
          ENNReal.ofReal (r ^ d) • (volume : Measure E) := by
        rw [Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hr0.ne')]
        congr 2; rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr0 d)]
      have hcoe : ⇑(Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne') : E ≃ₜ E) =
          fun x : E ↦ r⁻¹ • x := funext fun _ ↦ rfl
      have hemb : MeasurableEmbedding (fun x : E ↦ r⁻¹ • x) :=
        hcoe ▸ (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne') : E ≃ₜ E).measurableEmbedding
      have hl : (∫⁻ x : E, gB x) =
          ENNReal.ofReal (r ^ d) * ∫⁻ z : E, gB (r • z) := by
        have hlm := (hemb.lintegral_map (μ := volume) (f := fun z : E ↦ gB (r • z))).symm
        rw [hmap_vol, lintegral_smul_measure, smul_eq_mul] at hlm
        refine (lintegral_congr fun x ↦ ?_).trans hlm
        simp [smul_smul, mul_inv_cancel₀ hr0.ne']
      have hl_rhs : (∫⁻ y : E, gB (r • y)) =
          ENNReal.ofReal (r ^ k) * ∫⁻ y in B, ENNReal.ofReal (G y) := by
        have hpoint : (fun y : E ↦ gB (r • y)) =
            B.indicator fun y ↦ ENNReal.ofReal (r ^ k) * ENNReal.ofReal (G y) := by
          ext y
          have hiff : r • y ∈ {x : E | ν x ≤ r} ↔ y ∈ B := by
            change ν (r • y) ≤ r ↔ ν y ≤ 1
            rw [hν_homog r hr0, mul_le_iff_le_one_right hr0]
          by_cases hy : y ∈ B
          · rw [show gB (r • y) = ENNReal.ofReal (G (r • y)) from indicator_of_mem (hiff.mpr hy) _,
              indicator_of_mem hy, hG_homog r hr0 y, ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le k)]
          · rw [show gB (r • y) = 0 from indicator_of_notMem (hiff.not.mpr hy) _,
              indicator_of_notMem hy]
        rw [hpoint, lintegral_indicator hB_meas, lintegral_const_mul _ hmG]
      rw [hl, hl_rhs, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le d), Real.rpow_natCast]
    rw [hhom, ← mul_assoc, ← ENNReal.ofReal_mul hc_nn]; congr 2
    have hr_comb : r ^ (p - 1) * (r ^ (d : ℝ) * r ^ k) = r ^ ((d : ℝ) + k + p - 1) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
    calc a * p * r ^ (p - 1) * Real.exp (-a * r ^ p) * (r ^ (d : ℝ) * r ^ k)
        = a * p * (r ^ (p - 1) * (r ^ (d : ℝ) * r ^ k)) * Real.exp (-a * r ^ p) := by ring
      _ = a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p) := by rw [hr_comb]
  have htonelli : (∫⁻ x : E, ∫⁻ r : ℝ, F (x, r)) = ∫⁻ r : ℝ, ∫⁻ x : E, F (x, r) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  simp_rw [h_r_slice] at htonelli
  have hrhs_supp : (fun r : ℝ ↦ ∫⁻ x : E, F (x, r)) =
      (Ioi (0 : ℝ)).indicator fun r ↦
        ENNReal.ofReal (a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p)) *
          ∫⁻ y in B, ENNReal.ofReal (G y) := by
    ext r; by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr, h_x_slice r hr]
    · rw [indicator_of_notMem hr]
      have hzero : ∀ x : E, F (x, r) = 0 := fun x ↦ by
        have hm : (x, r) ∉ D := fun h ↦ hr h.1; simp [F, hm]
      simp_rw [hzero]; simp
  have hint_B : IntegrableOn G B volume := hG_cont.continuousOn.integrableOn_compact hB_compact
  have hl_B : (∫⁻ y in B, ENNReal.ofReal (G y)) = ENNReal.ofReal (∫ y in B, G y) :=
    (ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae (ae_of_all _ hG_nn))).symm
  have hm_rad : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const p))))
  rw [hrhs_supp, lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ hm_rad, hl_B]
    at htonelli
  have hq_gt : -1 < (d : ℝ) + k + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow hp hq_gt ha
  have hrad_val : (∫ r in Ioi (0 : ℝ),
      a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p)) =
      a ^ (-((d : ℝ) + k) / p) * Real.Gamma (1 + ((d : ℝ) + k) / p) := by
    rw [show (fun r : ℝ ↦ a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p)) =
        fun r : ℝ ↦ (a * p) * (r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p)) by ext; ring,
      integral_const_mul, hgam,
      show ((d : ℝ) + k + p - 1 + 1) / p = 1 + ((d : ℝ) + k) / p by field_simp [hp.ne']; ring]
    have ha_pow : a * a ^ (-((d : ℝ) + k + p - 1 + 1) / p) = a ^ (-((d : ℝ) + k) / p) := by
      nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha]; congr 1; field_simp [hp.ne']; ring
    calc (a * p) * (a ^ (-((d : ℝ) + k + p - 1 + 1) / p) * (1 / p) *
            Real.Gamma (1 + ((d : ℝ) + k) / p))
        = (a * a ^ (-((d : ℝ) + k + p - 1 + 1) / p)) * (p * (1 / p)) *
            Real.Gamma (1 + ((d : ℝ) + k) / p) := by ring
      _ = a ^ (-((d : ℝ) + k) / p) * Real.Gamma (1 + ((d : ℝ) + k) / p) := by
          rw [ha_pow, mul_one_div_cancel hp.ne', mul_one]
  have harg : 0 < 1 + ((d : ℝ) + k) / p := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; positivity
  have hint_rad : IntegrableOn
      (fun r : ℝ ↦ a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p))
      (Ioi (0 : ℝ)) volume := by
    by_contra hnot; rw [integral_undef hnot] at hrad_val
    exact (mul_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos harg)).ne' hrad_val.symm
  have hnn_rad : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ ↦ a * p * r ^ ((d : ℝ) + k + p - 1) * Real.exp (-a * r ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hp.le) (Real.rpow_nonneg hr.le _))
      (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rad hnn_rad, hrad_val,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha.le _)
      (Real.Gamma_pos_of_pos harg).le)] at htonelli
  have hint_lhs : Integrable (fun x : E ↦ G x * Real.exp (-a * ν x ^ p)) volume := by
    refine ⟨(hG_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (hν_cont.rpow_const fun _ ↦ Or.inr hp.le)))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_en : (fun x : E ↦ ‖G x * Real.exp (-a * ν x ^ p)‖ₑ) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (G x * Real.exp (-a * ν x ^ p)) := by
      filter_upwards with x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hG_nn x) (Real.exp_nonneg _))]
    rw [lintegral_congr_ae hae_en, htonelli]; exact ENNReal.ofReal_lt_top
  have hnn_lhs : 0 ≤ᵐ[volume] fun x : E ↦ G x * Real.exp (-a * ν x ^ p) :=
    ae_of_all _ fun x ↦ mul_nonneg (hG_nn x) (Real.exp_nonneg _)
  have hof := (ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs).trans htonelli
  have hrhs_nn : 0 ≤ a ^ (-((d : ℝ) + k) / p) * Real.Gamma (1 + ((d : ℝ) + k) / p) *
      ∫ y in B, G y :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.Gamma_pos_of_pos harg).le)
      (setIntegral_nonneg hB_meas fun y _ ↦ hG_nn y)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_lhs) hrhs_nn).mp hof

end MeasureTheory

namespace Matrix

/-- Evaluation of `dysonEigenvalues X 0` at `N = 1` gives `dysonOneEquiv F X`. -/
@[simp]
theorem dysonEigenvalues_one_zero {F : Type*} [DysonField F] (X : SelfAdjointMatrix F 1) :
    dysonEigenvalues X 0 = dysonOneEquiv F X := by
  let c : ℝ := dysonOneEquiv F X
  have hX_mat : X.mat = Matrix.of fun _ _ ↦ c • (1 : F) :=
    congrArg SelfAdjointMatrix.mat ((dysonOneEquiv F).symm_apply_apply X).symm
  have hA : dysonComplexMatrix X.mat = c • (1 : Matrix (Fin 1 × Fin (dysonEmbedRank F))
      (Fin 1 × Fin (dysonEmbedRank F)) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j
    simp only [dysonComplexMatrix, hX_mat, blockEmbedMatrix_apply, Matrix.of_apply, map_smul,
      map_one, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, true_and, Complex.real_smul]
  have hsum := sum_eigenvalues₀_dysonComplexMatrix X id
  simp only [id_eq, Fin.sum_univ_one] at hsum
  have htr1 : Complex.re (dysonComplexMatrix X.mat).trace = (dysonEmbedRank F : ℝ) * c := by
    rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, one_mul, Complex.real_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have htr2 : Complex.re (dysonComplexMatrix X.mat).trace =
      ∑ m : Fin (Fintype.card (Fin 1 × Fin (dysonEmbedRank F))),
        (dysonComplexMatrix_isHermitian X).eigenvalues₀ m := by
    classical
    rw [(dysonComplexMatrix_isHermitian X).trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Fintype.sum_equiv
      (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin 1 × Fin (dysonEmbedRank F))))).symm
      _ _ fun _ ↦ by simp [Matrix.IsHermitian.eigenvalues]
  have hr_pos : (0 : ℝ) < dysonEmbedRank F := Nat.cast_pos.mpr (DysonField.embedRank_pos (F := F))
  rw [htr1, hsum] at htr2
  exact mul_left_cancel₀ hr_pos.ne' htr2.symm

/-- **Rank-One Self-Adjoint Weyl Integration Formula** over `F ∈ {ℝ, ℂ, ℍ}`. -/
theorem integral_dysonSchattenBall_one_eigenvalue (F : Type*) [DysonField F]
    {p a k : ℝ} {g : ℝ → ℝ} (hp : 0 < p) (ha : 0 < a) (hk : 0 ≤ k)
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t)
    (hg_homog : ∀ r : ℝ, 0 < r → ∀ t : ℝ, g (r * t) = r ^ k * g t) :
    (∫ X in dysonSchattenBall F 1 p, g (dysonEigenvalues X 0)) =
      (a ^ ((1 + k) / p) / Real.Gamma (1 + (1 + k) / p)) *
        ∫ t : ℝ, g t * Real.exp (-a * |t| ^ p) := by
  have hnorm1 : ∀ X : SelfAdjointMatrix F 1, dysonSchattenNorm p X = |dysonOneEquiv F X| :=
    fun X ↦ by
      rw [dysonSchattenNorm_def, Fin.sum_univ_one, dysonSingularValues_def,
        dysonEigenvalues_one_zero, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne',
        Real.rpow_one]
  have hdim1 : Module.finrank ℝ (SelfAdjointMatrix F 1) = 1 := by
    rw [finrank_selfAdjointMatrix, dysonRealDim_def]; simp
  have hlap := MeasureTheory.integral_homog_exp_neg_mul_rpow_eq
    (E := SelfAdjointMatrix F 1) (ν := dysonSchattenNorm p)
    (G := fun X ↦ g (dysonEigenvalues X 0))
    (continuous_dysonSchattenNorm hp.le) (dysonSchattenNorm_nonneg p)
    (fun r hr X ↦ by rw [dysonSchattenNorm_smul hp, abs_of_pos hr])
    (isCompact_dysonSchattenBall F 1 hp)
    (hg_cont.comp (continuous_dysonEigenvalues 0)) (fun _ ↦ hg_nn _)
    (fun r hr X ↦ by simp only [dysonEigenvalues_one_zero, map_smul, smul_eq_mul, hg_homog r hr])
    hp ha hk
  rw [hdim1, Nat.cast_one] at hlap
  have hiso : (∫ X : SelfAdjointMatrix F 1,
      g (dysonEigenvalues X 0) * Real.exp (-a * dysonSchattenNorm p X ^ p)) =
      ∫ t : ℝ, g t * Real.exp (-a * |t| ^ p) := by
    simp_rw [dysonEigenvalues_one_zero, hnorm1]
    exact (dysonOneEquiv F).measurePreserving.integral_comp
      (dysonOneEquiv F).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun t : ℝ ↦ g t * Real.exp (-a * |t| ^ p))
  rw [hiso, ← dysonSchattenBall_def] at hlap
  have hg_pos : 0 < Real.Gamma (1 + (1 + k) / p) := Real.Gamma_pos_of_pos (by positivity)
  have ha_inv : (a ^ (-(1 + k) / p))⁻¹ = a ^ ((1 + k) / p) := by
    rw [← Real.rpow_neg ha.le]; congr 1; ring
  have ha_ne : a ^ (-(1 + k) / p) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  calc (∫ X in dysonSchattenBall F 1 p, g (dysonEigenvalues X 0))
      = (a ^ (-(1 + k) / p) * Real.Gamma (1 + (1 + k) / p))⁻¹ *
          (a ^ (-(1 + k) / p) * Real.Gamma (1 + (1 + k) / p) *
            ∫ X in dysonSchattenBall F 1 p, g (dysonEigenvalues X 0)) := by
        field_simp [ha_ne, hg_pos.ne']
    _ = (a ^ (-(1 + k) / p) * Real.Gamma (1 + (1 + k) / p))⁻¹ *
          ∫ t : ℝ, g t * Real.exp (-a * |t| ^ p) := by rw [← hlap]
    _ = (a ^ ((1 + k) / p) / Real.Gamma (1 + (1 + k) / p)) *
          ∫ t : ℝ, g t * Real.exp (-a * |t| ^ p) := by rw [mul_inv, ha_inv]; ring

end Matrix
