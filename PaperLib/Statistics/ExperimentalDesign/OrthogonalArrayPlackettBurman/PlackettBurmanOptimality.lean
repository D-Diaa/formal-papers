/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Combinatorics.OrthogonalArray.Strength
public import PaperLib.Statistics.OptimalDesign.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.PosDef
import PaperLib.Combinatorics.OrthogonalArray.Hadamard
import PaperLib.Combinatorics.OrthogonalArray.RaoBound

/-!
# Cheng–Kiefer Universal Optimality of Plackett–Burman Designs

Exact Cheng–Kiefer universal optimality for two-level orthogonal main-effects and saturated
Plackett–Burman designs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
bridged to strength-`2` orthogonal arrays (`OrthogonalArray.IsStrengthOA`), approximate discrete
designs (`ProbabilityTheory.DiscreteDesign`), and Paley / small-order Hadamard constructions.

All declarations live in `PaperLib.Statistics.ExperimentalDesign`.

## Main definitions

* `twoLevelCodedMatrix`: real `{-1, +1}` coding of a binary array `A : R → C → Fin 2`.
* `twoLevelInterceptDesignMatrix`: intercept-augmented main-effects design matrix with leading
  all-ones column `none`.
* `IsOrthogonalMainEffectsDesign`: predicate that a `{-1, +1}` matrix satisfies `Xᵀ * X = |R| • 1`.
* `HypercubeDesignSpace`, `empiricalHypercubeDesign`: continuous hypercube design region
  `[-1, 1]^C` and empirical approximate design induced by matrix rows.

## Main results

* `isOrthogonalMainEffectsDesign_twoLevelInterceptDesignMatrix`: strength-`2` binary orthogonal
  arrays yield orthogonal main-effects designs.
* `orthogonalMainEffects_universalPhiOpt`, `orthogonalMainEffects_det_ge`,
  `orthogonalMainEffects_trace_inv_le`, `orthogonalMainEffects_minEigenvalue_ge`,
  `orthogonalMainEffects_spectralCond_le`: Cheng–Kiefer universal `Φ`-optimality and Kiefer `D`-,
  `A`-, `E`-, and `K`-optimality over all `[-1, 1]`-bounded competing designs.
* `orthogonalMainEffects_discreteDesign_opt`: approximate-design `D`- and `A`-optimality on
  `HypercubeDesignSpace C`.
* `exists_plackettBurman_paley_saturated`, `exists_plackettBurman_saturated_of_le_five`,
  `plackettBurman_saturatedDesign_universalDOpt`: Paley and small-order `4m` constructions and
  saturated universal optimality.

## References

* R. L. Plackett and J. P. Burman, *The Design of Optimum Multifactorial Experiments*,
  Biometrika 33 (1946), no. 4, 305–325, doi:10.1093/biomet/33.4.305.
* C.-S. Cheng, *Optimality of Some Weighing and $2^n$ Fractional Factorial Designs*,
  Ann. Statist. 8 (1980), no. 2, 436–446, doi:10.1214/aos/1176344963.
* J. Kiefer, *Construction and Optimality of Generalized Youden Designs*,
  in *A Survey of Statistical Design and Linear Models* (1975), 333–353,
  doi:10.1007/978-1-4615-6660-1_20.
* W. de Launey and D. L. Flannery, *Algebraic Design Theory*,
  Mathematical Surveys and Monographs, Vol. 175, AMS, 2011, doi:10.1090/surv/175.

## Tags

experimental design, Plackett-Burman, orthogonal array, Cheng-Kiefer optimality, Hadamard matrix
-/

public section

namespace PaperLib.Statistics.ExperimentalDesign

open Matrix OrthogonalArray ProbabilityTheory

section PlackettBurmanUniversalOptimality

/-- Real `{-1, +1}` coding of a two-level array `A : R → C → Fin 2` (`0 ↦ 1`, `1 ↦ -1`). -/
def twoLevelCodedMatrix {R C : Type*} (A : R → C → Fin 2) : Matrix R C ℝ :=
  Matrix.of fun r c ↦ if A r c = 0 then (1 : ℝ) else -1

/-- Definitional equation for `twoLevelCodedMatrix`. -/
theorem twoLevelCodedMatrix_def {R C : Type*} (A : R → C → Fin 2) :
    twoLevelCodedMatrix A = Matrix.of fun r c ↦ if A r c = 0 then (1 : ℝ) else -1 := by rfl

/-- Entrywise evaluation of `twoLevelCodedMatrix`. -/
@[grind =] theorem twoLevelCodedMatrix_apply {R C : Type*} (A : R → C → Fin 2)
    (r : R) (c : C) :
    twoLevelCodedMatrix A r c = if A r c = 0 then (1 : ℝ) else -1 := by rfl

/-- Two-level main-effects design matrix with leading all-ones intercept column `none` and coded
factor columns `some c`. -/
def twoLevelInterceptDesignMatrix {R C : Type*} (A : R → C → Fin 2) :
    Matrix R (Option C) ℝ :=
  Matrix.of fun r c ↦ match c with
    | none => 1
    | some j => twoLevelCodedMatrix A r j

/-- Definitional equation for `twoLevelInterceptDesignMatrix`. -/
theorem twoLevelInterceptDesignMatrix_def {R C : Type*} (A : R → C → Fin 2) :
    twoLevelInterceptDesignMatrix A =
      Matrix.of fun r c ↦
        match c with | none => 1 | some j => twoLevelCodedMatrix A r j := by rfl

/-- Evaluation of `twoLevelInterceptDesignMatrix` on the intercept column `none`. -/
@[simp, grind =] theorem twoLevelInterceptDesignMatrix_none {R C : Type*} (A : R → C → Fin 2)
    (r : R) : twoLevelInterceptDesignMatrix A r none = 1 := by rfl

/-- Evaluation of `twoLevelInterceptDesignMatrix` on a factor column `some c`. -/
@[simp, grind =] theorem twoLevelInterceptDesignMatrix_some {R C : Type*} (A : R → C → Fin 2)
    (r : R) (c : C) :
    twoLevelInterceptDesignMatrix A r (some c) = twoLevelCodedMatrix A r c := by rfl

/-- A two-level `{-1, +1}` design matrix `X : Matrix R C ℝ` is an orthogonal main-effects design
if every entry lies in `{1, -1}` and `Xᵀ * X = |R| • 1`. -/
def IsOrthogonalMainEffectsDesign {R C : Type*} [Fintype R] [DecidableEq C]
    (X : Matrix R C ℝ) : Prop :=
  (∀ r c, X r c = 1 ∨ X r c = -1) ∧ Xᵀ * X = (Fintype.card R : ℝ) • 1

/-- Definitional equality for `IsOrthogonalMainEffectsDesign`. -/
theorem isOrthogonalMainEffectsDesign_def {R C : Type*} [Fintype R] [DecidableEq C]
    (X : Matrix R C ℝ) :
    IsOrthogonalMainEffectsDesign X =
      ((∀ r c, X r c = 1 ∨ X r c = -1) ∧ Xᵀ * X = (Fintype.card R : ℝ) • 1) := by rfl

/-- Equivalence characterization of `IsOrthogonalMainEffectsDesign`. -/
theorem isOrthogonalMainEffectsDesign_iff {R C : Type*} [Fintype R]
    [DecidableEq C] {X : Matrix R C ℝ} :
    IsOrthogonalMainEffectsDesign X ↔
      (∀ r c, X r c = 1 ∨ X r c = -1) ∧ Xᵀ * X = (Fintype.card R : ℝ) • 1 := by rfl

/-- Constructor for `IsOrthogonalMainEffectsDesign`. -/
theorem IsOrthogonalMainEffectsDesign.mk {R C : Type*} [Fintype R] [DecidableEq C]
    {X : Matrix R C ℝ} (h_entries : ∀ r c, X r c = 1 ∨ X r c = -1)
    (h_gram : Xᵀ * X = (Fintype.card R : ℝ) • 1) :
    IsOrthogonalMainEffectsDesign X :=
  ⟨h_entries, h_gram⟩

/-- Every entry of an orthogonal main-effects design is `1` or `-1`. -/
theorem IsOrthogonalMainEffectsDesign.entry_eq_one_or_neg_one {R C : Type*} [Fintype R]
    [DecidableEq C] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) (r : R) (c : C) :
    X r c = 1 ∨ X r c = -1 :=
  hX.1 r c

/-- The Gram matrix of an orthogonal main-effects design equals `|R| • 1`. -/
theorem IsOrthogonalMainEffectsDesign.transpose_mul_self {R C : Type*} [Fintype R]
    [DecidableEq C] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) :
    Xᵀ * X = (Fintype.card R : ℝ) • 1 :=
  hX.2

/-- Every entry of an orthogonal main-effects design has absolute value at most `1`. -/
theorem IsOrthogonalMainEffectsDesign.abs_le_one {R C : Type*} [Fintype R] [DecidableEq C]
    {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) (r : R) (c : C) : |X r c| ≤ 1 := by
  rcases hX.entry_eq_one_or_neg_one r c with h | h <;> simp [h]

/-- Appending an all-ones intercept column to any two-level strength-`2` orthogonal array yields
an orthogonal main-effects design (`Xᵀ * X = |R| • 1`). -/
theorem isOrthogonalMainEffectsDesign_twoLevelInterceptDesignMatrix
    {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    {A : R → C → Fin 2} (hA : OrthogonalArray.IsStrengthOA 2 A) :
    IsOrthogonalMainEffectsDesign (twoLevelInterceptDesignMatrix A) := by
  have hOA1 : OrthogonalArray.IsStrengthOA 1 A := hA.mono (by decide)
  have hchar : ∀ c r, twoLevelCodedMatrix A r c =
      OrthogonalArray.binaryChar ℝ (Equiv.refl (Fin 2)) A c r := fun _ _ ↦ rfl
  refine ⟨fun r c ↦ ?_, ?_⟩
  · cases c with
    | none => exact Or.inl rfl
    | some j => simp only [twoLevelInterceptDesignMatrix_some, twoLevelCodedMatrix_apply]
                split_ifs <;> simp
  · ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases c₁ with
    | none =>
      cases c₂ with
      | none => simp
      | some j₂ =>
        simp only [Matrix.transpose_apply, twoLevelInterceptDesignMatrix_none,
          twoLevelInterceptDesignMatrix_some, one_mul, reduceCtorEq, ↓reduceIte, mul_zero]
        simp_rw [hchar]; exact hOA1.sum_binaryChar_eq_zero (K := ℝ) (Equiv.refl (Fin 2)) j₂
    | some j₁ =>
      cases c₂ with
      | none =>
        simp only [Matrix.transpose_apply, twoLevelInterceptDesignMatrix_none,
          twoLevelInterceptDesignMatrix_some, mul_one, reduceCtorEq, ↓reduceIte, mul_zero]
        simp_rw [hchar]; exact hOA1.sum_binaryChar_eq_zero (K := ℝ) (Equiv.refl (Fin 2)) j₁
      | some j₂ =>
        simp only [Matrix.transpose_apply, twoLevelInterceptDesignMatrix_some, Option.some.injEq]
        by_cases h12 : j₁ = j₂
        · subst h12
          have hsq : ∀ r : R, twoLevelCodedMatrix A r j₁ * twoLevelCodedMatrix A r j₁ = 1 :=
            fun r ↦ by simp only [twoLevelCodedMatrix_apply]; split_ifs <;> norm_num
          simp_rw [hsq]; simp
        · simp only [h12, ↓reduceIte, mul_zero]
          simp_rw [hchar]; exact hA.sum_binaryChar_mul_eq_zero (K := ℝ) (Equiv.refl (Fin 2)) h12

private lemma isOrthogonalMainEffectsDesign_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} (hH : H.IsHadamard) :
    IsOrthogonalMainEffectsDesign (H.map (Int.cast : ℤ → ℝ)) := by
  have htr := Matrix.isHadamard_iff_transpose_mul.mp hH
  refine ⟨fun r c ↦ by rcases htr.1 r c with h | h <;> simp [h], ?_⟩
  ext i j
  have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun htr.2 i) j)
  simpa [Matrix.mul_apply, Matrix.one_apply, smul_eq_mul] using hij

/-- The Gram matrix `Zᵀ * Z` of any real design matrix is Hermitian. -/
theorem isHermitian_transpose_mul_self {R C : Type*} [Fintype R] (Z : Matrix R C ℝ) :
    (Zᵀ * Z).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self Z).isHermitian

private lemma posSemidef_transpose_mul_self {R C : Type*} [Fintype R] (Z : Matrix R C ℝ) :
    (Zᵀ * Z).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self Z

/-- The Gram matrix `Xᵀ * X` of a nonempty orthogonal main-effects design is positive definite. -/
theorem IsOrthogonalMainEffectsDesign.posDef {R C : Type*} [Fintype R] [Finite C] [DecidableEq C]
    [Nonempty R] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) : (Xᵀ * X).PosDef := by
  let _ := Fintype.ofFinite C
  rw [hX.2]; exact Matrix.PosDef.one.smul (Nat.cast_pos.mpr Fintype.card_pos)

/-- Determinant of the information matrix: `det(Xᵀ X) = N^k`. -/
theorem IsOrthogonalMainEffectsDesign.det_eq {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) :
    (Xᵀ * X).det = (Fintype.card R : ℝ) ^ Fintype.card C := by
  rw [hX.2, Matrix.det_smul, Matrix.det_one, mul_one]

/-- Trace of the inverse information matrix: `tr((Xᵀ X)⁻¹) = k / N`. -/
theorem IsOrthogonalMainEffectsDesign.trace_inv_eq {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] [Nonempty R] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) :
    (Xᵀ * X)⁻¹.trace = (Fintype.card C : ℝ) / (Fintype.card R : ℝ) := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : ((Fintype.card R : ℝ) • (1 : Matrix C C ℝ))⁻¹ =
      (Fintype.card R : ℝ)⁻¹ • (1 : Matrix C C ℝ) :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      mul_inv_cancel₀ hR, one_smul])
  rw [hX.2, hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, div_eq_inv_mul]

/-- Every eigenvalue of `Xᵀ * X` for an orthogonal main-effects design equals `|R|`. -/
theorem IsOrthogonalMainEffectsDesign.eigenvalues_eq {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X)
    (hH : (Xᵀ * X).IsHermitian) (j : C) : hH.eigenvalues j = (Fintype.card R : ℝ) := by
  let U : Matrix C C ℝ := (hH.eigenvectorUnitary : Matrix C C ℝ)
  have hspec : Xᵀ * X = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U] using hH.spectral_theorem
  have hU1 : star U * U = 1 := by simp [U]
  have hdiag : Matrix.diagonal hH.eigenvalues = (Fintype.card R : ℝ) • (1 : Matrix C C ℝ) := by
    calc Matrix.diagonal hH.eigenvalues
        = (star U * U) * Matrix.diagonal hH.eigenvalues * (star U * U) := by
            rw [hU1, one_mul, mul_one]
      _ = star U * (U * Matrix.diagonal hH.eigenvalues * star U) * U := by simp [Matrix.mul_assoc]
      _ = star U * ((Fintype.card R : ℝ) • 1) * U := by rw [← hspec, hX.2]
      _ = (Fintype.card R : ℝ) • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hU1]
  simpa using congrFun (congrFun hdiag j) j

/-- Fundamental trace upper bound for any bounded competing design `|Z_{rc}| ≤ 1`:
`tr(Zᵀ Z) ≤ |C| * |R|`. -/
theorem trace_transpose_mul_le_of_abs_le_one {R C : Type*} [Fintype R] [Fintype C]
    {Z : Matrix R C ℝ} (hZ : ∀ r c, |Z r c| ≤ 1) :
    (Zᵀ * Z).trace ≤ (Fintype.card C : ℝ) * (Fintype.card R : ℝ) := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ c : C, ∑ r : R, Z r c * Z r c
      ≤ ∑ _c : C, ∑ _r : R, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun r _ ↦ by
        have hsq : Z r c ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hZ r c)
        simpa [sq] using hsq
    _ = (Fintype.card C : ℝ) * (Fintype.card R : ℝ) := by simp

private lemma trace_inv_eq_sum_inv_eigenvalues {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix C C ℝ} (hM : M.PosDef) :
    M⁻¹.trace = ∑ j : C, (hM.isHermitian.eigenvalues j)⁻¹ := by
  let U : Matrix C C ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix C C ℝ)
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * star U := by
    simpa [U] using hM.isHermitian.spectral_theorem
  have hU1 : star U * U = 1 := by simp [U]
  have hU2 : U * star U = 1 := by simp [U]
  have hinv : M⁻¹ = U * Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    have hM_mul :
        M * (U * Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹) * star U) =
          (U * Matrix.diagonal hM.isHermitian.eigenvalues * star U) *
            (U * Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹) * star U) :=
      congrArg (· * _) hspec
    calc M * (U * Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹) * star U)
        = (U * Matrix.diagonal hM.isHermitian.eigenvalues * star U) *
            (U * Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹) * star U) := hM_mul
      _ = U * (Matrix.diagonal hM.isHermitian.eigenvalues * (star U * U) *
            Matrix.diagonal (fun j ↦ (hM.isHermitian.eigenvalues j)⁻¹)) * star U := by
          simp [Matrix.mul_assoc]
      _ = U * (1 : Matrix C C ℝ) * star U := by
          rw [hU1, mul_one]; congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hM.eigenvalues_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [mul_one, hU2]
  rw [hinv, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]

private lemma det_le_pow_of_posSemidef_trace_le {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix C C ℝ} (hM : M.PosSemidef) {N : ℝ}
    (htr : M.trace ≤ (Fintype.card C : ℝ) * N) : M.det ≤ N ^ Fintype.card C := by
  rcases isEmpty_or_nonempty C with _ | _
  · simp
  · have hk_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk_ne : (Fintype.card C : ℝ) ≠ 0 := hk_pos.ne'
    let lam := hM.isHermitian.eigenvalues
    have hlam_nn : ∀ j : C, 0 ≤ lam j := fun j ↦ hM.eigenvalues_nonneg j
    have hdet : M.det = ∏ j : C, lam j := by
      simpa [lam] using hM.isHermitian.det_eq_prod_eigenvalues
    have hsum : ∑ j : C, lam j ≤ (Fintype.card C : ℝ) * N := by
      have htr_eq : M.trace = ∑ j : C, lam j := by
        simpa [lam] using hM.isHermitian.trace_eq_sum_eigenvalues
      linarith
    have hamgm : ∏ j : C, lam j ^ ((Fintype.card C : ℝ)⁻¹) ≤
        ∑ j : C, (Fintype.card C : ℝ)⁻¹ * lam j :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (Fintype.card C : ℝ)⁻¹) lam
        (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) (by simp [hk_ne]) (fun j _ ↦ hlam_nn j)
    have hrhs : ∑ j : C, (Fintype.card C : ℝ)⁻¹ * lam j ≤ N := by
      rw [← Finset.mul_sum]
      calc (Fintype.card C : ℝ)⁻¹ * ∑ j : C, lam j
          ≤ (Fintype.card C : ℝ)⁻¹ * ((Fintype.card C : ℝ) * N) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)
        _ = N := by field_simp [hk_ne]
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hlam_nn j) _)
      (le_trans hamgm hrhs) (Fintype.card C)
    have hlhs : (∏ j : C, lam j ^ ((Fintype.card C : ℝ)⁻¹)) ^ Fintype.card C = ∏ j : C, lam j := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn j), inv_mul_cancel₀ hk_ne, Real.rpow_one]
    rw [hdet, ← hlhs]; exact hpow

private lemma sum_phi_le_of_posDef_trace_le {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix C C ℝ} (hM : M.PosDef) {N : ℝ} (hN : 0 < N)
    (htr : M.trace ≤ (Fintype.card C : ℝ) * N)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hanti : AntitoneOn φ (Set.Ioi 0)) :
    ∑ _j : C, φ N ≤ ∑ j : C, φ (hM.isHermitian.eigenvalues j) := by
  have hk_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (Fintype.card C : ℝ) ≠ 0 := hk_pos.ne'
  let lam := hM.isHermitian.eigenvalues
  have hlam_pos : ∀ j : C, 0 < lam j := fun j ↦ hM.eigenvalues_pos j
  have hsum_eq : ∑ j : C, lam j = M.trace := by
    simpa [lam] using hM.isHermitian.trace_eq_sum_eigenvalues.symm
  let μ : ℝ := (Fintype.card C : ℝ)⁻¹ * ∑ j : C, lam j
  have hμ_pos : 0 < μ := mul_pos (inv_pos.mpr hk_pos)
    (Finset.sum_pos (fun j _ ↦ hlam_pos j) Finset.univ_nonempty)
  have hμ_le : μ ≤ N := by
    dsimp only [μ]
    calc (Fintype.card C : ℝ)⁻¹ * ∑ j : C, lam j
        ≤ (Fintype.card C : ℝ)⁻¹ * ((Fintype.card C : ℝ) * N) :=
          mul_le_mul_of_nonneg_left (hsum_eq.le.trans htr) (inv_nonneg.mpr hk_pos.le)
      _ = N := by field_simp [hk_ne]
  have hjensen : φ μ ≤ (Fintype.card C : ℝ)⁻¹ * ∑ j : C, φ (lam j) := by
    have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ ↦ (Fintype.card C : ℝ)⁻¹)
      (p := lam) (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) (by simp [hk_ne]) (fun j _ ↦ hlam_pos j)
    simpa [μ, smul_eq_mul, ← Finset.mul_sum] using hj
  have hmul := mul_le_mul_of_nonneg_left (le_trans (hanti hμ_pos hN hμ_le) hjensen) hk_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul] at hmul
  simpa [Finset.sum_const, nsmul_eq_mul] using hmul

private lemma inf'_eigenvalues_eq_card {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    [Nonempty C] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X)
    (hH : (Xᵀ * X).IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues = (Fintype.card R : ℝ) := by
  obtain ⟨j₀⟩ := ‹Nonempty C›
  exact le_antisymm
    (le_trans (Finset.inf'_le _ (Finset.mem_univ j₀)) (hX.eigenvalues_eq hH j₀).le)
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ (hX.eigenvalues_eq hH j).ge)

private lemma sup'_eigenvalues_eq_card {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    [Nonempty C] {X : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X)
    (hH : (Xᵀ * X).IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues = (Fintype.card R : ℝ) := by
  obtain ⟨j₀⟩ := ‹Nonempty C›
  exact le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (hX.eigenvalues_eq hH j).le)
    (le_trans (hX.eigenvalues_eq hH j₀).ge (Finset.le_sup' _ (Finset.mem_univ j₀)))

/-- **Cheng-Kiefer Universal `Φ`-Optimality**: every orthogonal main-effects design minimizes
`∑ j, φ (λ_j (Zᵀ Z))` for every convex antitone criterion `φ` on `(0, ∞)`. -/
theorem orthogonalMainEffects_universalPhiOpt {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] [Nonempty R] [Nonempty C]
    {X Z : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X)
    (hZ : ∀ r c, |Z r c| ≤ 1) (hZ_pd : (Zᵀ * Z).PosDef)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ) (hanti : AntitoneOn φ (Set.Ioi 0)) :
    ∑ j : C, φ (hX.posDef.isHermitian.eigenvalues j) ≤
      ∑ j : C, φ (hZ_pd.isHermitian.eigenvalues j) := by
  simp_rw [fun j ↦ hX.eigenvalues_eq hX.posDef.isHermitian j]
  exact sum_phi_le_of_posDef_trace_le hZ_pd (Nat.cast_pos.mpr Fintype.card_pos)
    (trace_transpose_mul_le_of_abs_le_one hZ) hconv hanti

/-- **Kiefer `D`-Optimality**: every orthogonal main-effects design maximizes `det(Zᵀ Z)` among
all bounded competing designs `|Z_{rc}| ≤ 1`. -/
theorem orthogonalMainEffects_det_ge {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    {X Z : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X) (hZ : ∀ r c, |Z r c| ≤ 1) :
    (Zᵀ * Z).det ≤ (Xᵀ * X).det := by
  rw [hX.det_eq]
  exact det_le_pow_of_posSemidef_trace_le (posSemidef_transpose_mul_self Z)
    (trace_transpose_mul_le_of_abs_le_one hZ)

/-- **Kiefer `A`-Optimality**: every orthogonal main-effects design minimizes `tr((Zᵀ Z)⁻¹)`
among all nonsingular bounded competing designs `|Z_{rc}| ≤ 1`. -/
theorem orthogonalMainEffects_trace_inv_le {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    [Nonempty R] [Nonempty C] {X Z : Matrix R C ℝ} (hX : IsOrthogonalMainEffectsDesign X)
    (hZ : ∀ r c, |Z r c| ≤ 1) (hZ_pd : (Zᵀ * Z).PosDef) :
    (Xᵀ * X)⁻¹.trace ≤ (Zᵀ * Z)⁻¹.trace := by
  rw [trace_inv_eq_sum_inv_eigenvalues hZ_pd, trace_inv_eq_sum_inv_eigenvalues hX.posDef]
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
    simpa [_root_.zpow_neg_one] using convexOn_zpow (𝕜 := ℝ) (-1)
  exact orthogonalMainEffects_universalPhiOpt hX hZ hZ_pd hconv
    (fun _ ha _ _ hab ↦ inv_anti₀ ha hab)

/-- **Kiefer `E`-Optimality**: every orthogonal main-effects design maximizes the minimum
eigenvalue of `Zᵀ Z` among all bounded competing designs `|Z_{rc}| ≤ 1`. -/
theorem orthogonalMainEffects_minEigenvalue_ge {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] [Nonempty C] {X Z : Matrix R C ℝ}
    (hX : IsOrthogonalMainEffectsDesign X) (hZ : ∀ r c, |Z r c| ≤ 1) :
    Finset.univ.inf' Finset.univ_nonempty (isHermitian_transpose_mul_self Z).eigenvalues ≤
      Finset.univ.inf' Finset.univ_nonempty (isHermitian_transpose_mul_self X).eigenvalues := by
  rw [inf'_eigenvalues_eq_card hX (isHermitian_transpose_mul_self X)]
  by_contra hgt; push Not at hgt
  have hsum_gt : (Fintype.card C : ℝ) * (Fintype.card R : ℝ) <
      ∑ j : C, (isHermitian_transpose_mul_self Z).eigenvalues j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ ↦ lt_of_lt_of_le hgt (Finset.inf'_le _ (Finset.mem_univ j)))
  have htr_eq : (Zᵀ * Z).trace = ∑ j : C, (isHermitian_transpose_mul_self Z).eigenvalues j := by
    simpa using (isHermitian_transpose_mul_self Z).trace_eq_sum_eigenvalues
  linarith [htr_eq, trace_transpose_mul_le_of_abs_le_one hZ]

/-- **Spectral Condition-Number (`K`-) Optimality**: every orthogonal main-effects design achieves
optimal spectral condition number `λ_max / λ_min = 1 ≤ λ_max(Zᵀ Z) / λ_min(Zᵀ Z)`. -/
theorem orthogonalMainEffects_spectralCond_le {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq C] [Nonempty R] [Nonempty C] {X Z : Matrix R C ℝ}
    (hX : IsOrthogonalMainEffectsDesign X) (hZ_pd : (Zᵀ * Z).PosDef) :
    let hXH := hX.posDef.isHermitian
    let hZH := hZ_pd.isHermitian
    Finset.univ.sup' Finset.univ_nonempty hXH.eigenvalues /
        Finset.univ.inf' Finset.univ_nonempty hXH.eigenvalues = 1 ∧
      (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty hZH.eigenvalues /
        Finset.univ.inf' Finset.univ_nonempty hZH.eigenvalues := by
  intro hXH hZH
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by positivity
  obtain ⟨j₀⟩ := ‹Nonempty C›
  have hZinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hZH.eigenvalues :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hZ_pd.eigenvalues_pos j
  have hZle : Finset.univ.inf' Finset.univ_nonempty hZH.eigenvalues ≤
      Finset.univ.sup' Finset.univ_nonempty hZH.eigenvalues :=
    le_trans (Finset.inf'_le _ (Finset.mem_univ j₀)) (Finset.le_sup' _ (Finset.mem_univ j₀))
  exact ⟨by rw [sup'_eigenvalues_eq_card hX hXH, inf'_eigenvalues_eq_card hX hXH,
    div_self hR_pos.ne'], (one_le_div hZinf_pos).mpr hZle⟩

/-- The closed hypercube `[-1, 1]^C` as a continuous design space for approximate designs. -/
abbrev HypercubeDesignSpace (C : Type*) := {v : C → ℝ // ∀ c : C, |v c| ≤ 1}

/-- Empirical approximate design induced by the rows of `X : Matrix (Fin N) C ℝ`. -/
noncomputable def empiricalHypercubeDesign {N : ℕ} {C : Type*} (hN : 0 < N)
    (X : Matrix (Fin N) C ℝ) (hX : ∀ r c, |X r c| ≤ 1) :
    DiscreteDesign (HypercubeDesignSpace C) :=
  DiscreteDesign.empiricalFin hN (fun r ↦ ⟨X r, hX r⟩)

/-- Definitional equation for `empiricalHypercubeDesign`. -/
theorem empiricalHypercubeDesign_def {N : ℕ} {C : Type*} (hN : 0 < N)
    (X : Matrix (Fin N) C ℝ) (hX : ∀ r c, |X r c| ≤ 1) :
    empiricalHypercubeDesign hN X hX =
      DiscreteDesign.empiricalFin hN (fun r ↦ ⟨X r, hX r⟩) := by rfl

/-- Evaluation formula for `empiricalHypercubeDesign`. -/
@[grind =] theorem empiricalHypercubeDesign_apply {N : ℕ} {C : Type*} (hN : 0 < N)
    (X : Matrix (Fin N) C ℝ) (hX : ∀ r c, |X r c| ≤ 1) (v : HypercubeDesignSpace C) :
    empiricalHypercubeDesign hN X hX v =
      (N : ℝ)⁻¹ * ∑ r : Fin N, DiscreteDesign.dirac ⟨X r, hX r⟩ v := by
  rw [empiricalHypercubeDesign_def, DiscreteDesign.empiricalFin_apply]

/-- The normalized Fisher information matrix of `empiricalHypercubeDesign` is `N⁻¹ • (Xᵀ * X)`. -/
theorem infoMatrix_empiricalHypercubeDesign {N : ℕ} {C : Type*} (hN : 0 < N)
    (X : Matrix (Fin N) C ℝ) (hX : ∀ r c, |X r c| ≤ 1) :
    infoMatrix Subtype.val (empiricalHypercubeDesign hN X hX) = (N : ℝ)⁻¹ • (Xᵀ * X) := by
  rw [empiricalHypercubeDesign_def, infoMatrix_empiricalFin]
  ext c₁ c₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, elemInfoMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- Trace upper bound `tr(M(ξ)) ≤ |C|` for every approximate design `ξ` on `[-1, 1]^C`. -/
theorem trace_infoMatrix_hypercube_le {C : Type*} [Fintype C]
    (ξ : DiscreteDesign (HypercubeDesignSpace C)) :
    (infoMatrix Subtype.val ξ).trace ≤ (Fintype.card C : ℝ) := by
  rw [infoMatrix_def, Matrix.trace_sum]
  calc ∑ x ∈ ξ.support, (ξ x • elemInfoMatrix x.1).trace
      ≤ ∑ x ∈ ξ.support, ξ x * (Fintype.card C : ℝ) := Finset.sum_le_sum fun x _ ↦ by
        rw [Matrix.trace_smul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (ξ.apply_nonneg x)
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, elemInfoMatrix_apply]
        calc ∑ c : C, x.1 c * x.1 c
            ≤ ∑ _c : C, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ by
              have hsq : x.1 c ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using x.2 c)
              simpa [sq] using hsq
          _ = (Fintype.card C : ℝ) := by simp
    _ = (Fintype.card C : ℝ) := by rw [← Finset.sum_mul, ξ.sum_support_eq_one, one_mul]

/-- Approximate-design bridge: the empirical `DiscreteDesign` of an orthogonal main-effects design
has identity information matrix `M(ξ_X) = I_k` and is simultaneously `D`- and `A`-optimal over all
`DiscreteDesign (HypercubeDesignSpace C)`. -/
theorem orthogonalMainEffects_discreteDesign_opt {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (hN : 0 < N) {X : Matrix (Fin N) C ℝ} (hX : IsOrthogonalMainEffectsDesign X) :
    let hXb : ∀ r c, |X r c| ≤ 1 := hX.abs_le_one
    let ξX := empiricalHypercubeDesign hN X hXb
    infoMatrix Subtype.val ξX = 1 ∧
      (∀ ξ : DiscreteDesign (HypercubeDesignSpace C),
        (infoMatrix Subtype.val ξ).det ≤ (infoMatrix Subtype.val ξX).det) ∧
      (∀ ξ : DiscreteDesign (HypercubeDesignSpace C), (infoMatrix Subtype.val ξ).PosDef →
        (infoMatrix Subtype.val ξX)⁻¹.trace ≤ (infoMatrix Subtype.val ξ)⁻¹.trace) := by
  intro hXb ξX
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM1 : infoMatrix Subtype.val ξX = 1 := by
    rw [infoMatrix_empiricalHypercubeDesign, hX.2, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hN0, one_smul]
  refine ⟨hM1, fun ξ ↦ ?_, fun ξ hξ_pd ↦ ?_⟩
  · rw [hM1, Matrix.det_one]
    simpa using det_le_pow_of_posSemidef_trace_le (N := 1)
      (infoMatrix_posSemidef Subtype.val ξ) (by simpa using trace_infoMatrix_hypercube_le ξ)
  · have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
      simpa [_root_.zpow_neg_one] using convexOn_zpow (𝕜 := ℝ) (-1)
    have hphi := sum_phi_le_of_posDef_trace_le hξ_pd zero_lt_one
      (by simpa using trace_infoMatrix_hypercube_le ξ) hconv
      (fun _ ha _ _ hab ↦ inv_anti₀ ha hab)
    have h1inv : (1 : Matrix C C ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
    rw [hM1, h1inv, Matrix.trace_one, trace_inv_eq_sum_inv_eigenvalues hξ_pd]
    simpa using hphi

/-- Paley / Plackett-Burman saturated design construction for every prime power `q ≡ 3 (mod 4)`:
yields a `(q + 1) × (q + 1)` orthogonal main-effects design with all-ones intercept column. -/
theorem exists_plackettBurman_paley_saturated (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 3) :
    ∃ X : Matrix (Option F) (Option F) ℝ,
      IsOrthogonalMainEffectsDesign X ∧ ∀ r : Option F, X r none = 1 := by
  let H := Matrix.paleyMatrix F
  refine ⟨H.map (Int.cast : ℤ → ℝ),
    isOrthogonalMainEffectsDesign_of_isHadamard (Matrix.isHadamard_paleyMatrix hF), fun r ↦ ?_⟩
  cases r with
  | none => rw [Matrix.map_apply]; dsimp only [H]; rw [Matrix.paleyMatrix_none_left]; norm_num
  | some a => rw [Matrix.map_apply]; dsimp only [H]; rw [Matrix.paleyMatrix_some_none]; norm_num

/-- Normalized Plackett-Burman saturated designs exist for all orders `N = 4 * m` with
`1 ≤ m ≤ 5` (`N = 4, 8, 12, 16, 20`), with leading all-ones intercept column. -/
theorem exists_plackettBurman_saturated_of_le_five {m : ℕ} (hm₁ : 1 ≤ m) (hm₅ : m ≤ 5) :
    ∃ X : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ,
      IsOrthogonalMainEffectsDesign X ∧ ∀ r : Fin (4 * m), X r ⟨0, by omega⟩ = 1 := by
  obtain ⟨H, hH⟩ := Matrix.existsHadamardMatrix_four_mul_of_le_five hm₁ hm₅
  let c₀ : Fin (4 * m) := ⟨0, by omega⟩
  let s : Fin (4 * m) → ℤ := fun r ↦ H r c₀
  have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ (Matrix.isHadamard_iff_mul_transpose.mp hH).1 r c₀
  let H' : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ := Matrix.of fun r c ↦ s r * H r c
  refine ⟨H'.map (Int.cast : ℤ → ℝ),
    isOrthogonalMainEffectsDesign_of_isHadamard (hH.mul_row_sign hs), fun r ↦ ?_⟩
  change ((s r * s r : ℤ) : ℝ) = 1
  rcases hs r with hr | hr <;> simp [hr]

/-- **Plackett-Burman Saturated Design Universal Optimality**: any saturated two-level orthogonal
main-effects design `X : Matrix (Fin N) (Fin N) ℝ` (`0 < N`, `Xᵀ X = N I_N`) achieves exact
positive definiteness, `det(Xᵀ X) = N^N`, `tr((Xᵀ X)⁻¹) = 1`, Cheng-Kiefer universal `Φ`-, `D`-,
`A`-, and `E`-optimality over all bounded competing designs `|Z_{rc}| ≤ 1`, and exact `D`- and
`A`-optimality of its empirical `DiscreteDesign` on the hypercube `[-1, 1]^N`. -/
theorem plackettBurman_saturatedDesign_universalDOpt {N : ℕ} (hN : 0 < N)
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : IsOrthogonalMainEffectsDesign X) :
    let hXb : ∀ r c, |X r c| ≤ 1 := hX.abs_le_one
    let ξX := empiricalHypercubeDesign hN X hXb
    (Xᵀ * X).PosDef ∧
      (Xᵀ * X).det = (N : ℝ) ^ N ∧
      (Xᵀ * X)⁻¹.trace = 1 ∧
      (∀ Z : Matrix (Fin N) (Fin N) ℝ, (∀ r c, |Z r c| ≤ 1) →
        (Zᵀ * Z).det ≤ (Xᵀ * X).det) ∧
      (∀ Z : Matrix (Fin N) (Fin N) ℝ, (∀ r c, |Z r c| ≤ 1) → (Zᵀ * Z).PosDef →
        (Xᵀ * X)⁻¹.trace ≤ (Zᵀ * Z)⁻¹.trace) ∧
      (∀ Z : Matrix (Fin N) (Fin N) ℝ, (∀ r c, |Z r c| ≤ 1) →
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
            (isHermitian_transpose_mul_self Z).eigenvalues ≤
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
            (isHermitian_transpose_mul_self X).eigenvalues) ∧
      (∀ (Z : Matrix (Fin N) (Fin N) ℝ) (_hZ : ∀ r c, |Z r c| ≤ 1)
          (hZ_pd : (Zᵀ * Z).PosDef) (φ : ℝ → ℝ),
          ConvexOn ℝ (Set.Ioi 0) φ → AntitoneOn φ (Set.Ioi 0) →
          ∑ _j : Fin N, φ (N : ℝ) ≤
            ∑ j : Fin N, φ (hZ_pd.isHermitian.eigenvalues j)) ∧
      (infoMatrix Subtype.val ξX = 1 ∧
        (∀ ξ : DiscreteDesign (HypercubeDesignSpace (Fin N)),
          (infoMatrix Subtype.val ξ).det ≤ (infoMatrix Subtype.val ξX).det) ∧
        (∀ ξ : DiscreteDesign (HypercubeDesignSpace (Fin N)),
          (infoMatrix Subtype.val ξ).PosDef →
          (infoMatrix Subtype.val ξX)⁻¹.trace ≤ (infoMatrix Subtype.val ξ)⁻¹.trace)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro hXb ξX
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨hX.posDef, by simpa using hX.det_eq, by simpa [div_self hN0] using hX.trace_inv_eq,
    fun Z hZ ↦ orthogonalMainEffects_det_ge hX hZ,
    fun Z hZ hZ_pd ↦ orthogonalMainEffects_trace_inv_le hX hZ hZ_pd,
    fun Z hZ ↦ orthogonalMainEffects_minEigenvalue_ge hX hZ,
    fun Z hZ hZ_pd φ hconv hanti ↦ by
      have hphi := orthogonalMainEffects_universalPhiOpt hX hZ hZ_pd hconv hanti
      simpa [fun j ↦ hX.eigenvalues_eq hX.posDef.isHermitian j] using hphi,
    orthogonalMainEffects_discreteDesign_opt hN hX⟩

private theorem exists_plackettBurman_twelve_witness :
    ∃ X : Matrix (Fin 12) (Fin 12) ℝ,
      IsOrthogonalMainEffectsDesign X ∧
      (∀ r : Fin 12, X r 0 = 1) ∧
      (Xᵀ * X).det = (12 : ℝ) ^ 12 := by
  obtain ⟨X, hX, h0⟩ := exists_plackettBurman_saturated_of_le_five (m := 3) (by decide) (by decide)
  exact ⟨X, hX, h0, by simpa using hX.det_eq⟩

private theorem exists_strictlySuboptimal_fourRun_witness :
    ∃ Z : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ r c, Z r c = 1 ∨ Z r c = -1) ∧
      (Zᵀ * Z).PosDef ∧
      (Zᵀ * Z).det < (4 : ℝ) ^ 4 ∧
      (1 : ℝ) < (Zᵀ * Z)⁻¹.trace := by
  let Z : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c ↦
    if r = 0 ∨ c = 0 ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 1) then 1 else -1
  have hZ_pm : ∀ r c, Z r c = 1 ∨ Z r c = -1 := fun r c ↦ by
    dsimp only [Z, Matrix.of_apply]; split_ifs <;> simp
  let mEntry (i j : Fin 4) : ℝ :=
    if i = j then 4
    else if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then -2
    else if i = 3 ∨ j = 3 then 2
    else 0
  have hM : Zᵀ * Z = Matrix.of mEntry := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, mEntry, Function.swap, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hpd : (Zᵀ * Z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_transpose_mul_self Z, fun v hv ↦ ?_⟩
    have hq : star v ⬝ᵥ (Zᵀ * Z) *ᵥ v =
        (2 * v 0 - v 3) ^ 2 + (2 * v 1 + v 3) ^ 2 + (2 * v 2 + v 3) ^ 2 + v 3 ^ 2 := by
      rw [hM]; simp [dotProduct, Matrix.mulVec, mEntry, Fin.sum_univ_four]; ring
    rw [hq]; by_contra hle; push Not at hle
    have h0 : 2 * v 0 - v 3 = 0 ∧ 2 * v 1 + v 3 = 0 ∧ 2 * v 2 + v 3 = 0 ∧ v 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * v 0 - v 3),
        sq_nonneg (2 * v 1 + v 3), sq_nonneg (2 * v 2 + v 3), sq_nonneg (v 3)]
    have hv3 : v 3 = 0 := h0.2.2.2
    have hv0 : v 0 = 0 := by linarith [h0.1]
    have hv1 : v 1 = 0 := by linarith [h0.2.1]
    have hv2 : v 2 = 0 := by linarith [h0.2.2.1]
    apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  have hdet : (Zᵀ * Z).det = 64 := by
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, mEntry]
    norm_num
  let invEntry (i j : Fin 4) : ℝ :=
    if i = 3 ∧ j = 3 then 1
    else if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 / 2
    else if i = 3 ∨ j = 3 then -1 / 2
    else if i = j then 1 / 2
    else if i = 0 ∨ j = 0 then -1 / 4
    else 1 / 4
  let Minv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of invEntry
  have hinv_eq : (Zᵀ * Z)⁻¹ = Minv := Matrix.inv_eq_right_inv <| by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Minv, invEntry, mEntry, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htr : (Zᵀ * Z)⁻¹.trace = 5 / 2 := by
    rw [hinv_eq]; simp [Minv, invEntry, Matrix.trace, Fin.sum_univ_four]; norm_num
  exact ⟨Z, hZ_pm, hpd, by rw [hdet]; norm_num, by rw [htr]; norm_num⟩

end PlackettBurmanUniversalOptimality

end PaperLib.Statistics.ExperimentalDesign
