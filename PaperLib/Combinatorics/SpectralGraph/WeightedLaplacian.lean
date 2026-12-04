/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Edge-Weighted Graph Laplacian Spectra, Rayleigh Sandwich, and Loewner Monotonicity

This module develops the real spectral and Rayleigh-quotient theory for edge-weighted combinatorial
graph Laplacians `SimpleGraph.weightedLapMatrix` (`PaperLib.Combinatorics.MatrixTree.Laplacian`)
on finite simple graphs `G : SimpleGraph V`, together with bridges to the unweighted spectral theory
in `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh` and
`PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff`:

1. **Matrix-vector action, mean-centering, and quadratic form identities**:
   coordinatewise action `((G.weightedLapMatrix w) *ᵥ x) i`, annihilation of constants, vanishing
   coordinate sum, Dirichlet bilinear and quadratic form identities
   `y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)` and `x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)`, Hermitian
   symmetry, positive semidefiniteness for nonnegative edge weights, and mean-subtraction
   invariance.
2. **Weighted Laplacian eigenvalues and algebraic connectivity**:
   `SimpleGraph.weightedMaxLapEigenvalue`, `SimpleGraph.weightedAscLapEigenvalue`
   ($0 = \lambda_1 \le \dots \le \lambda_n$), and `SimpleGraph.weightedAlgConnectivity`
   ($\lambda_2$, guarded by `0` on subsingleton vertex types), defined via symmetrized weights
   so they are total for arbitrary real weight functions `w : V → V → ℝ`.
3. **Rayleigh sandwich, strict positivity on connected graphs, and spectral norm bounds**:
   mean-zero Rayleigh sandwich `weightedAlgConnectivity G w * (y ⬝ᵥ y) ≤ y ⬝ᵥ (L_w y) ≤ ...`,
   dispersion Rayleigh sandwich for arbitrary `x : V → ℝ` relative to its vertex mean, strict
   positivity `0 < G.weightedAlgConnectivity w` for connected graphs with strictly positive edge
   weights, and spectral norm bounds `‖L_w y‖₂² ≤ λ_max(L_w) * y ⬝ᵥ (L_w y)` and
   `‖L_w y‖₂² ≤ λ_max(L_w)² * ‖y - ȳ‖₂²`.
4. **Loewner monotonicity, eigenvalue monotonicity, unweighted bridge, and witnesses**:
   positive semidefiniteness of weighted Laplacian differences `L_{G₂, w₂} - L_{G₁, w₁}` for
   `G₁ ≤ G₂` and pointwise nondecreasing weights, Weyl Loewner monotonicity of
   `weightedMaxLapEigenvalue` and `weightedAlgConnectivity`, identification with `maxLapEigenvalue`
   and `algebraicConnectivity` at unit weights `w = fun _ _ ↦ 1`, and concrete witnesses on
   weighted `K₂` (`Fin 2`) and unequally weighted `P₃` (`Fin 3`).

## Main declarations

- **Action & quadratic forms**: `SimpleGraph.weightedLapMatrix_mulVec_apply`,
  `SimpleGraph.weightedLapMatrix_mulVec_const`, `SimpleGraph.sum_weightedLapMatrix_mulVec_eq_zero`,
  `SimpleGraph.weightedLapMatrix_toLinearMap₂'`, `SimpleGraph.dotProduct_weightedLapMatrix_mulVec`,
  `SimpleGraph.weightedLapMatrix_dotProduct_mulVec`, `SimpleGraph.isHermitian_weightedLapMatrix`,
  `SimpleGraph.posSemidef_weightedLapMatrix`,
  `SimpleGraph.weightedLapMatrix_dotProduct_mulVec_sub_mean`.
- **Weighted spectrum**: `SimpleGraph.weightedMaxLapEigenvalue`,
  `SimpleGraph.weightedMaxLapEigenvalue_def`, `SimpleGraph.weightedMaxLapEigenvalue_isEmpty`,
  `SimpleGraph.weightedMaxLapEigenvalue_nonneg`, `SimpleGraph.weightedAscLapEigenvalue`,
  `SimpleGraph.weightedAscLapEigenvalue_def`, `SimpleGraph.weightedAscLapEigenvalue_apply`,
  `SimpleGraph.weightedAscLapEigenvalue_mono`, `SimpleGraph.weightedAscLapEigenvalue_nonneg`,
  `SimpleGraph.weightedAscLapEigenvalue_zero`,
  `SimpleGraph.weightedAscLapEigenvalue_last_eq_weightedMaxLapEigenvalue`,
  `SimpleGraph.weightedAlgConnectivity`, `SimpleGraph.weightedAlgConnectivity_def`,
  `SimpleGraph.weightedAlgConnectivity_of_subsingleton`,
  `SimpleGraph.weightedAlgConnectivity_nonneg`,
  `SimpleGraph.weightedAlgConnectivity_le_weightedMaxLapEigenvalue`,
  `SimpleGraph.weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one`.
- **Rayleigh & norm bounds**: `SimpleGraph.weightedLapMatrix_rayleigh_sandwich`,
  `SimpleGraph.weightedLapMatrix_dispersion_rayleigh_sandwich`,
  `SimpleGraph.weightedAlgConnectivity_pos_of_connected`,
  `SimpleGraph.sum_sq_weightedLapMatrix_mulVec_le_mul_dotProduct`,
  `SimpleGraph.sum_sq_weightedLapMatrix_mulVec_le`.
- **Loewner monotonicity & unweighted bridge**: `SimpleGraph.posSemidef_weightedLapMatrix_sub`,
  `SimpleGraph.weightedMaxLapEigenvalue_mono`, `SimpleGraph.weightedAlgConnectivity_mono`,
  `SimpleGraph.weightedMaxLapEigenvalue_one_eq`, `SimpleGraph.weightedAlgConnectivity_one_eq`.
- **Witnesses**: `SimpleGraph.weightedAlgConnectivity_top_fin_two_three`,
  `SimpleGraph.weightedMaxLapEigenvalue_top_fin_two_three`,
  `SimpleGraph.weightedLapMatrix_path_fin_three_witness`.
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Matrix-Vector Action, Centering, and Quadratic Forms -/

section WeightedLapForms

private noncomputable def symmWeight {V : Type*} (w : V → V → ℝ) (i j : V) : ℝ :=
  (w i j + w j i) / 2

private lemma symmWeight_symm {V : Type*} (w : V → V → ℝ) (i j : V) :
    symmWeight w i j = symmWeight w j i := by
  dsimp [symmWeight]
  ring

private lemma symmWeight_eq_self {V : Type*} {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (i j : V) :
    symmWeight w i j = w i j := by
  dsimp [symmWeight]
  rw [← hw i j]
  ring

private lemma weightedLapMatrix_symmWeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    G.weightedLapMatrix (symmWeight w) = G.weightedLapMatrix w := by
  have hfun : symmWeight w = w := funext fun i ↦ funext fun j ↦ symmWeight_eq_self hw i j
  rw [hfun]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coordinatewise action of the weighted Laplacian `G.weightedLapMatrix w` on a vector
`x : V → ℝ` when `w` is symmetric. -/
theorem weightedLapMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (x : V → ℝ) (i : V) :
    ((G.weightedLapMatrix w) *ᵥ x) i =
      ∑ j : V, if G.Adj i j then w i j * (x i - x j) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hdiag : (G.weightedLapMatrix w i i) * x i =
      ∑ j : V, if G.Adj i j then w i j * x i else 0 := by
    rw [weightedLapMatrix_apply_same, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hadj : G.Adj i j
      · simp [hadj, hadj.symm, hw j i]
      · simp [hadj, show ¬ G.Adj j i from fun h ↦ hadj h.symm]
  have hoff : (∑ j ∈ Finset.univ.erase i, G.weightedLapMatrix w i j * x j) =
      ∑ j ∈ Finset.univ.erase i, if G.Adj i j then -(w i j * x j) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [weightedLapMatrix_apply_of_ne G w hij]
    split_ifs <;> ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff]
  have hoff_univ : (∑ j ∈ Finset.univ.erase i, if G.Adj i j then -(w i j * x j) else 0) =
      ∑ j : V, if G.Adj i j then -(w i j * x j) else 0 := by
    rw [← Finset.add_sum_erase _ (fun j ↦ if G.Adj i j then -(w i j * x j) else 0)
      (Finset.mem_univ i)]
    simp
  rw [hdiag, hoff_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The weighted Laplacian `G.weightedLapMatrix w` annihilates every constant vector when `w` is
symmetric. -/
theorem weightedLapMatrix_mulVec_const (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (c : ℝ) :
    G.weightedLapMatrix w *ᵥ (fun _ ↦ c) = 0 := by
  classical
  ext i
  rw [weightedLapMatrix_mulVec_apply G hw]
  simp

/-- The coordinates of `G.weightedLapMatrix w *ᵥ x` sum to zero when `w` is symmetric. -/
theorem sum_weightedLapMatrix_mulVec_eq_zero (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (x : V → ℝ) :
    ∑ i : V, (G.weightedLapMatrix w *ᵥ x) i = 0 := by
  classical
  simp_rw [weightedLapMatrix_mulVec_apply G hw]
  have hsplit : ∀ i j : V,
      (if G.Adj i j then w i j * (x i - x j) else 0) =
        (if G.Adj i j then w i j * x i else 0) - (if G.Adj i j then w i j * x j else 0) :=
    fun i j ↦ by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hsymm :
      (∑ i : V, ∑ j : V, if G.Adj i j then w i j * x j else 0) =
        ∑ i : V, ∑ j : V, if G.Adj i j then w i j * x i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj j i
    · simp [hadj, hadj.symm, hw j i]
    · simp [hadj, show ¬ G.Adj i j from fun h ↦ hadj h.symm]
  rw [hsymm, sub_self]

/-- Bilinear Dirichlet identity for the weighted Laplacian:
`y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)` equals half of
`∑ i, ∑ j, if G.Adj i j then w i j * (y i - y j) * (x i - x j) else 0`. -/
theorem dotProduct_weightedLapMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (y x : V → ℝ) :
    y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then w i j * (y i - y j) * (x i - x j) else 0) / 2 := by
  have h1 : y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then w i j * y i * (x i - x j) else 0 := by
    simp only [dotProduct, weightedLapMatrix_mulVec_apply G hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 : y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then -(w i j * y j * (x i - x j)) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj j i
    · simp [hadj, hadj.symm, hw j i]; ring
    · simp [hadj, show ¬ G.Adj i j from fun h ↦ hadj h.symm]
  have hsum : 2 * (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)) =
      ∑ i : V, ∑ j : V, if G.Adj i j then w i j * (y i - y j) * (x i - x j) else 0 := by
    calc 2 * (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x))
          = (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)) + (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)) := by ring
      _ = (∑ i : V, ∑ j : V, if G.Adj i j then w i j * y i * (x i - x j) else 0) +
            (∑ i : V, ∑ j : V, if G.Adj i j then -(w i j * y j * (x i - x j)) else 0) :=
            congrArg₂ (· + ·) h1 h2
      _ = ∑ i : V, ∑ j : V, if G.Adj i j then w i j * (y i - y j) * (x i - x j) else 0 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
  linarith

/-- Quadratic Dirichlet identity for the weighted Laplacian in bilinear-form notation
`Matrix.toLinearMap₂'`. -/
theorem weightedLapMatrix_toLinearMap₂' (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (x : V → ℝ) :
    Matrix.toLinearMap₂' ℝ (G.weightedLapMatrix w) x x =
      (∑ i : V, ∑ j : V, if G.Adj i j then w i j * (x i - x j) ^ 2 else 0) / 2 := by
  rw [Matrix.toLinearMap₂'_apply', dotProduct_weightedLapMatrix_mulVec G hw x x]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs <;> ring

/-- Quadratic Dirichlet identity for the weighted Laplacian: `x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)`
equals half of `∑ i, ∑ j, if G.Adj i j then w i j * (x i - x j) ^ 2 else 0`. -/
theorem weightedLapMatrix_dotProduct_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (x : V → ℝ) :
    x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then w i j * (x i - x j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', weightedLapMatrix_toLinearMap₂' G hw x]

/-- Whenever `w` is symmetric, `G.weightedLapMatrix w` is real Hermitian. -/
theorem isHermitian_weightedLapMatrix (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    (G.weightedLapMatrix w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedLapMatrix hw)

/-- Whenever `w` is symmetric and nonnegative on edges of `G`, `G.weightedLapMatrix w` is
positive semidefinite. -/
theorem posSemidef_weightedLapMatrix (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    (G.weightedLapMatrix w).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_weightedLapMatrix G hw) fun x ↦ ?_
  rw [star_trivial, weightedLapMatrix_dotProduct_mulVec G hw x]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) zero_le_two
  split_ifs with hadj
  · exact mul_nonneg (hnn i j hadj) (sq_nonneg _)
  · exact le_rfl

/-- Mean-centering invariance of the weighted Laplacian bilinear form: subtracting vertex averages
from `y` and `x` leaves `y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x)` unchanged. -/
theorem weightedLapMatrix_dotProduct_mulVec_sub_mean (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (y x : V → ℝ) :
    let mean : (V → ℝ) → ℝ := fun z ↦ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, z v
    y ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
      (fun v ↦ y v - mean y) ⬝ᵥ (G.weightedLapMatrix w *ᵥ fun v ↦ x v - mean x) := by
  intro mean
  have hx : G.weightedLapMatrix w *ᵥ (fun v ↦ x v - mean x) = G.weightedLapMatrix w *ᵥ x := by
    have hfun : (fun v ↦ x v - mean x) = x - fun _ ↦ mean x := rfl
    rw [hfun, Matrix.mulVec_sub, weightedLapMatrix_mulVec_const G hw, sub_zero]
  rw [hx]
  have hy : (fun v ↦ y v - mean y) = y - fun _ ↦ mean y := rfl
  rw [hy, sub_dotProduct]
  have hconst : (fun _ : V ↦ mean y) ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) = 0 := by
    simp only [dotProduct, ← Finset.mul_sum, sum_weightedLapMatrix_mulVec_eq_zero G hw, mul_zero]
  rw [hconst, sub_zero]

end WeightedLapForms

/-! ### 2. Weighted Laplacian Spectrum and Algebraic Connectivity -/

section WeightedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isHermitian_weightedLapMatrix_symmWeight (G : SimpleGraph V) (w : V → V → ℝ) :
    (G.weightedLapMatrix (symmWeight w)).IsHermitian :=
  isHermitian_weightedLapMatrix G (symmWeight_symm w)

/-- The maximum eigenvalue of the symmetrized edge-weighted Laplacian
`G.weightedLapMatrix (fun i j ↦ (w i j + w j i) / 2)` on a finite vertex type `V` (evaluating to
`0` when `V` is empty). For symmetric weights `w i j = w j i`, this coincides with the largest
eigenvalue of `G.weightedLapMatrix w`. -/
noncomputable def weightedMaxLapEigenvalue (G : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  if h : 0 < Fintype.card V then
    (isHermitian_weightedLapMatrix_symmWeight G w).eigenvalues₀ ⟨0, h⟩
  else 0

/-- Definitional unfolding of `SimpleGraph.weightedMaxLapEigenvalue` for symmetric weights `w`. -/
theorem weightedMaxLapEigenvalue_def (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    G.weightedMaxLapEigenvalue w =
      if h : 0 < Fintype.card V then
        (isHermitian_weightedLapMatrix G hw).eigenvalues₀ ⟨0, h⟩
      else 0 := by
  dsimp [weightedMaxLapEigenvalue]
  split_ifs with h
  · have hmat : G.weightedLapMatrix (symmWeight w) = G.weightedLapMatrix w :=
      weightedLapMatrix_symmWeight_eq G hw
    congr 2
  · rfl

/-- On an empty vertex type, `SimpleGraph.weightedMaxLapEigenvalue` equals `0`. -/
theorem weightedMaxLapEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) (w : V → V → ℝ) :
    G.weightedMaxLapEigenvalue w = 0 := by
  dsimp [weightedMaxLapEigenvalue]
  simp [Fintype.card_eq_zero]

/-- For symmetric nonnegative edge weights, `G.weightedMaxLapEigenvalue w` is nonnegative. -/
theorem weightedMaxLapEigenvalue_nonneg (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    0 ≤ G.weightedMaxLapEigenvalue w := by
  rw [weightedMaxLapEigenvalue_def G hw]
  split_ifs with h
  · exact (posSemidef_weightedLapMatrix G hw hnn).eigenvalues₀_nonneg ⟨0, h⟩
  · exact le_rfl

/-- The ascending eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of the
symmetrized edge-weighted Laplacian `G.weightedLapMatrix (fun i j ↦ (w i j + w j i) / 2)`, indexed
by `Fin (Fintype.card V)`. -/
noncomputable def weightedAscLapEigenvalue (G : SimpleGraph V) (w : V → V → ℝ) :
    Fin (Fintype.card V) → ℝ :=
  fun i ↦ (isHermitian_weightedLapMatrix_symmWeight G w).eigenvalues₀ i.rev

/-- Definitional unfolding of `SimpleGraph.weightedAscLapEigenvalue` for symmetric weights `w`. -/
theorem weightedAscLapEigenvalue_def (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    G.weightedAscLapEigenvalue w =
      fun i ↦ (isHermitian_weightedLapMatrix G hw).eigenvalues₀ i.rev := by
  ext i
  dsimp [weightedAscLapEigenvalue]
  have hmat : G.weightedLapMatrix (symmWeight w) = G.weightedLapMatrix w :=
    weightedLapMatrix_symmWeight_eq G hw
  congr 2

/-- Pointwise evaluation of `SimpleGraph.weightedAscLapEigenvalue` for symmetric weights `w`. -/
@[simp, grind =]
theorem weightedAscLapEigenvalue_apply (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (i : Fin (Fintype.card V)) :
    G.weightedAscLapEigenvalue w i = (isHermitian_weightedLapMatrix G hw).eigenvalues₀ i.rev :=
  congr_fun (weightedAscLapEigenvalue_def G hw) i

/-- The ascending eigenvalues `SimpleGraph.weightedAscLapEigenvalue` are monotone nondecreasing. -/
theorem weightedAscLapEigenvalue_mono (G : SimpleGraph V) (w : V → V → ℝ) :
    Monotone (G.weightedAscLapEigenvalue w) := by
  intro i j hij
  dsimp [weightedAscLapEigenvalue]
  exact (isHermitian_weightedLapMatrix_symmWeight G w).eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of a symmetric nonnegative-weight Laplacian is nonnegative. -/
theorem weightedAscLapEigenvalue_nonneg (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j)
    (i : Fin (Fintype.card V)) :
    0 ≤ G.weightedAscLapEigenvalue w i := by
  rw [weightedAscLapEigenvalue_apply G hw]
  exact (posSemidef_weightedLapMatrix G hw hnn).eigenvalues₀_nonneg i.rev

/-- On any nonempty finite vertex set, for symmetric nonnegative edge weights, the smallest
ascending weighted Laplacian eigenvalue is `0`. -/
theorem weightedAscLapEigenvalue_zero [Nonempty V] (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    G.weightedAscLapEigenvalue w ⟨0, Fintype.card_pos⟩ = 0 := by
  have hH := isHermitian_weightedLapMatrix G hw
  have hge := weightedAscLapEigenvalue_nonneg G hw hnn ⟨0, Fintype.card_pos⟩
  have h1_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have hv₀ := congr_fun h0 v₀
    simp at hv₀
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ (G.weightedLapMatrix w) := by
    rw [← Matrix.spectrum_toLpLin 2]
    apply Module.End.HasEigenvalue.mem_spectrum
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 (1 : V → ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_genEigenspace_one]
      apply PiLp.ext
      intro v
      simpa [Matrix.toLpLin_apply, Pi.one_def] using
        congr_fun (weightedLapMatrix_mulVec_const G hw (1 : ℝ)) v
    · intro h0
      exact h1_ne (congrArg WithLp.ofLp h0)
  rw [hH.spectrum_real_eq_range_eigenvalues] at h0_mem
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hj : hH.eigenvalues₀ j = 0 := hv
  have hle : G.weightedAscLapEigenvalue w ⟨0, Fintype.card_pos⟩ ≤ hH.eigenvalues₀ j := by
    rw [weightedAscLapEigenvalue_apply G hw]
    exact hH.eigenvalues₀_antitone (by simp only [Fin.le_def, Fin.val_rev]; omega)
  linarith

/-- On any nonempty finite vertex set, the largest ascending weighted Laplacian eigenvalue equals
`SimpleGraph.weightedMaxLapEigenvalue`. -/
theorem weightedAscLapEigenvalue_last_eq_weightedMaxLapEigenvalue [Nonempty V] (G : SimpleGraph V)
    (w : V → V → ℝ) :
    G.weightedAscLapEigenvalue w ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      G.weightedMaxLapEigenvalue w := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  dsimp [weightedAscLapEigenvalue, weightedMaxLapEigenvalue]
  simp only [hpos]
  congr 1
  ext
  simp
  omega

/-- The weighted algebraic connectivity (second ascending eigenvalue) of `G` with edge weights
`w : V → V → ℝ`, defined as `G.weightedAscLapEigenvalue w ⟨1, Fintype.one_lt_card⟩` when
`1 < Fintype.card V` and `0` on subsingleton vertex sets. -/
noncomputable def weightedAlgConnectivity (G : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  if h : 1 < Fintype.card V then G.weightedAscLapEigenvalue w ⟨1, h⟩ else 0

/-- Definitional unfolding of `SimpleGraph.weightedAlgConnectivity`. -/
theorem weightedAlgConnectivity_def (G : SimpleGraph V) (w : V → V → ℝ) :
    G.weightedAlgConnectivity w =
      if h : 1 < Fintype.card V then G.weightedAscLapEigenvalue w ⟨1, h⟩ else 0 := by
  dsimp [weightedAlgConnectivity]

/-- On any subsingleton vertex set, `SimpleGraph.weightedAlgConnectivity` equals `0`. -/
theorem weightedAlgConnectivity_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (w : V → V → ℝ) :
    G.weightedAlgConnectivity w = 0 := by
  rw [weightedAlgConnectivity_def]
  have hle : ¬ 1 < Fintype.card V :=
    Nat.not_lt.mpr (Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton V›)
  simp [hle]

/-- On any nontrivial finite vertex set, `G.weightedAlgConnectivity w` equals the second ascending
weighted Laplacian eigenvalue `G.weightedAscLapEigenvalue w ⟨1, Fintype.one_lt_card⟩`. -/
@[simp]
theorem weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one [Nontrivial V] (G : SimpleGraph V)
    (w : V → V → ℝ) :
    G.weightedAlgConnectivity w = G.weightedAscLapEigenvalue w ⟨1, Fintype.one_lt_card⟩ := by
  rw [weightedAlgConnectivity_def]
  simp [Fintype.one_lt_card]

/-- For symmetric nonnegative edge weights, `G.weightedAlgConnectivity w` is nonnegative. -/
theorem weightedAlgConnectivity_nonneg (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    0 ≤ G.weightedAlgConnectivity w := by
  rw [weightedAlgConnectivity_def]
  split_ifs with h
  · exact weightedAscLapEigenvalue_nonneg G hw hnn ⟨1, h⟩
  · exact le_rfl

/-- For symmetric nonnegative edge weights, `G.weightedAlgConnectivity w` is at most
`G.weightedMaxLapEigenvalue w`. -/
theorem weightedAlgConnectivity_le_weightedMaxLapEigenvalue (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    G.weightedAlgConnectivity w ≤ G.weightedMaxLapEigenvalue w := by
  by_cases hsub : Subsingleton V
  · rw [weightedAlgConnectivity_of_subsingleton]
    exact weightedMaxLapEigenvalue_nonneg G hw hnn
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one,
      ← weightedAscLapEigenvalue_last_eq_weightedMaxLapEigenvalue G w]
    apply weightedAscLapEigenvalue_mono G w
    simp only [Fin.le_def]
    have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega

end WeightedSpectrum

/-! ### 3. Rayleigh Sandwich, Positivity on Connected Graphs, and Spectral Norm Bounds -/

section RayleighAndPositivity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext
      intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma spectral_weightedLapMatrix_expansion (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (y : V → ℝ) :
    let hH := isHermitian_weightedLapMatrix G hw
    let q := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ i : V, (q.repr x i) ^ 2) ∧
      (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2) ∧
      (∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 =
        ∑ i : V, hH.eigenvalues i ^ 2 * (q.repr x i) ^ 2) := by
  intro hH q x
  have hnorm_x : y ⬝ᵥ y = ∑ i : V, (q.repr x i) ^ 2 := by
    have hsq : y ⬝ᵥ y = ∑ v : V, y v ^ 2 := by simp [dotProduct, sq]
    rw [hsq]
    calc ∑ v : V, y v ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq_abs]
      _ = ‖q.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : V, (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrepr_L : ∀ i : V,
      q.repr (WithLp.toLp 2 (G.weightedLapMatrix w *ᵥ y)) i = hH.eigenvalues i * q.repr x i :=
    fun i ↦ by
      rw [q.repr_apply_apply, q.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← (G.isSymm_weightedLapMatrix hw).dotProduct_mulVec_comm,
        hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) =
      ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
    calc y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y)
          = ⟪x, WithLp.toLp 2 (G.weightedLapMatrix w *ᵥ y)⟫_ℝ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪q.repr x, q.repr (WithLp.toLp 2 (G.weightedLapMatrix w *ᵥ y))⟫_ℝ :=
            (q.repr.inner_map_map _ _).symm
      _ = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_L]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_L : ∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 =
      ∑ i : V, hH.eigenvalues i ^ 2 * (q.repr x i) ^ 2 := by
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 (G.weightedLapMatrix w *ᵥ y)
    have hz_sq : ∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [z, Real.norm_eq_abs, sq_abs]
    rw [hz_sq, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, z, hrepr_L]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm_x, hquad, hnorm_L⟩

private lemma eigenvalues_weightedLapMatrix_mem_Icc (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (i : V) :
    0 ≤ (isHermitian_weightedLapMatrix G hw).eigenvalues i ∧
      (isHermitian_weightedLapMatrix G hw).eigenvalues i ≤ G.weightedMaxLapEigenvalue w := by
  let hH := isHermitian_weightedLapMatrix G hw
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have h0 : 0 ≤ hH.eigenvalues i := (posSemidef_weightedLapMatrix G hw hnn).eigenvalues_nonneg i
  have hmax : hH.eigenvalues i ≤ G.weightedMaxLapEigenvalue w := by
    rw [weightedMaxLapEigenvalue_def G hw]
    simp only [hpos, ↓reduceDIte]
    exact hH.eigenvalues₀_antitone (Nat.zero_le _)
  exact ⟨h0, hmax⟩

private lemma weightedLapMatrix_rayleigh_upper (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (y : V → ℝ) :
    y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) ≤ G.weightedMaxLapEigenvalue w * (y ⬝ᵥ y) := by
  have ⟨hnorm, hquad, _⟩ := spectral_weightedLapMatrix_expansion G hw y
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_weightedLapMatrix_mem_Icc G hw hnn i).2 (sq_nonneg _)

private lemma exists_orth_eigenbasis_weightedLapMatrix [Nontrivial V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    ∃ (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
        (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ)
      (lamW : Fin (Fintype.card V - 1) → ℝ),
      Antitone lamW ∧
      (∀ j, G.weightedLapMatrix w *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
        lamW j • ⇑(bW j : EuclideanSpace ℝ V)) ∧
      G.weightedAlgConnectivity w =
        lamW ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ ∧
      (∀ (y : V → ℝ) (hy : ∑ v : V, y v = 0),
        let yVec : EuclideanSpace ℝ V := WithLp.toLp 2 y
        have hyW : yVec ∈ (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
          simpa [yVec, RCLike.inner_apply, conj_trivial] using hy
        y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) =
          ∑ j : Fin (Fintype.card V - 1), lamW j * ⟪bW j, (⟨yVec, hyW⟩ :
            (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ)⟫_ℝ ^ 2 ∧
        y ⬝ᵥ y =
          ∑ j : Fin (Fintype.card V - 1), ⟪bW j, (⟨yVec, hyW⟩ :
            (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ)⟫_ℝ ^ 2) := by
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    Matrix.toEuclideanLin (G.weightedLapMatrix w)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedLapMatrix G hw)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones] using
      congr_fun (weightedLapMatrix_mulVec_const G hw (1 : ℝ)) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
    simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, G.weightedLapMatrix w *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := (posSemidef_weightedLapMatrix G hw hnn).dotProduct_mulVec_nonneg u
    have heig : G.weightedLapMatrix w *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone hm (by exact hij)
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : (isHermitian_weightedLapMatrix G hw).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (isHermitian_weightedLapMatrix G hw)
      B lam hlam_anti hBeig
  let i₁ : Fin (n - 1) := ⟨n - 2, by omega⟩
  have ha : G.weightedAlgConnectivity w = lamW i₁ := by
    rw [weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one,
      weightedAscLapEigenvalue_apply G hw, heig0]
    have hlt : (⟨1, Fintype.one_lt_card⟩ : Fin n).rev.val < n - 1 := by simp [n]; omega
    simp only [lam, hlt, ↓reduceDIte]
    congr 1
  refine ⟨bW, lamW, hLW_symm.eigenvalues_antitone hm, fun j ↦ ?_, ha, fun y hy ↦ ?_⟩
  · exact congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
  · intro yVec hyW
    let yW : W := ⟨yVec, hyW⟩
    have hy_norm : y ⬝ᵥ y = ∑ j : Fin (n - 1), ⟪bW j, yW⟫_ℝ ^ 2 := by
      have hparseval := bW.sum_sq_norm_inner_right yW
      simp only [Real.norm_eq_abs, sq_abs] at hparseval
      have hsq : y ⬝ᵥ y = ‖yVec‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [yVec, dotProduct, sq, Real.norm_eq_abs]
      rw [hsq]
      exact hparseval.symm
    have hy_quad : y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) =
        ∑ j : Fin (n - 1), lamW j * ⟪bW j, yW⟫_ℝ ^ 2 := by
      have hrepr : yW = ∑ j : Fin (n - 1), ⟪bW j, yW⟫_ℝ • bW j := (bW.sum_repr' yW).symm
      have hLWy : LW yW = ∑ j : Fin (n - 1), (⟪bW j, yW⟫_ℝ * lamW j) • bW j := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heig_j : LW (bW j) = lamW j • bW j := hLW_symm.apply_eigenvectorBasis hm j
        rw [map_smul, heig_j, smul_smul, mul_comm]
      calc y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y)
            = ⟪yVec, L yVec⟫_ℝ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
        _ = ⟪yW, LW yW⟫_ℝ := rfl
        _ = ⟪yW, ∑ j : Fin (n - 1), (⟪bW j, yW⟫_ℝ * lamW j) • bW j⟫_ℝ := by rw [hLWy]
        _ = ∑ j : Fin (n - 1), (⟪bW j, yW⟫_ℝ * lamW j) * ⟪yW, bW j⟫_ℝ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
        _ = ∑ j : Fin (n - 1), lamW j * ⟪bW j, yW⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_comm yW (bW j)]
              ring
    exact ⟨hy_quad, hy_norm⟩

/-- **Mean-zero weighted Laplacian Rayleigh sandwich**: for symmetric nonnegative edge weights `w`
and any mean-zero vector `y : V → ℝ` (`∑ v, y v = 0`),
`G.weightedAlgConnectivity w * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y)` and
`y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) ≤ G.weightedMaxLapEigenvalue w * (y ⬝ᵥ y)`. -/
theorem weightedLapMatrix_rayleigh_sandwich (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) {y : V → ℝ}
    (hy : ∑ v : V, y v = 0) :
    G.weightedAlgConnectivity w * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) ∧
      y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y) ≤ G.weightedMaxLapEigenvalue w * (y ⬝ᵥ y) := by
  refine ⟨?_, weightedLapMatrix_rayleigh_upper G hw hnn y⟩
  by_cases hsub : Subsingleton V
  · rw [weightedAlgConnectivity_of_subsingleton, zero_mul]
    simpa [star_trivial] using (posSemidef_weightedLapMatrix G hw hnn).dotProduct_mulVec_nonneg y
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨bW, lamW, hanti, _, ha, hexp⟩ := exists_orth_eigenbasis_weightedLapMatrix G hw hnn
    obtain ⟨hquad, hnorm⟩ := hexp y hy
    rw [ha, hnorm, hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (hanti (by simp only [Fin.le_def]; omega)) (sq_nonneg _)

/-- **Dispersion Rayleigh sandwich** for arbitrary `x : V → ℝ`: writing
`xbar v := x v - (Fintype.card V : ℝ)⁻¹ * ∑ u, x u` for the mean-centered vector,
`x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) = xbar ⬝ᵥ (G.weightedLapMatrix w *ᵥ xbar)` and
`G.weightedAlgConnectivity w * (xbar ⬝ᵥ xbar) ≤ x ⬝ᵥ (L_w *ᵥ x)` as well as
`x ⬝ᵥ (L_w *ᵥ x) ≤ G.weightedMaxLapEigenvalue w * (xbar ⬝ᵥ xbar)`. -/
theorem weightedLapMatrix_dispersion_rayleigh_sandwich (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (x : V → ℝ) :
    let xbar : V → ℝ := fun v ↦ x v - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, x u
    x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) = xbar ⬝ᵥ (G.weightedLapMatrix w *ᵥ xbar) ∧
      G.weightedAlgConnectivity w * (xbar ⬝ᵥ xbar) ≤ x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) ∧
      x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) ≤ G.weightedMaxLapEigenvalue w * (xbar ⬝ᵥ xbar) := by
  intro xbar
  have hid : x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) = xbar ⬝ᵥ (G.weightedLapMatrix w *ᵥ xbar) :=
    weightedLapMatrix_dotProduct_mulVec_sub_mean G hw x x
  have hmean : ∑ v : V, xbar v = 0 := by
    by_cases hne : Nonempty V
    · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [xbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hc]
      ring
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp
  have hsand := weightedLapMatrix_rayleigh_sandwich G hw hnn hmean
  rw [← hid] at hsand
  exact ⟨hid, hsand.1, hsand.2⟩

/-- **Positivity of weighted algebraic connectivity**: on a nontrivial finite vertex set, if `G` is
connected, `w` is symmetric, and every edge weight `w i j` (`G.Adj i j`) is strictly positive, then
`0 < G.weightedAlgConnectivity w`. -/
theorem weightedAlgConnectivity_pos_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (hpos : ∀ i j, G.Adj i j → 0 < w i j) :
    0 < G.weightedAlgConnectivity w := by
  classical
  have hnn : ∀ i j, G.Adj i j → 0 ≤ w i j := fun i j hadj ↦ (hpos i j hadj).le
  obtain ⟨bW, lamW, _, heig, ha, _⟩ := exists_orth_eigenbasis_weightedLapMatrix G hw hnn
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlamW_pos : ∀ j : Fin (Fintype.card V - 1), 0 < lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := (posSemidef_weightedLapMatrix G hw hnn).dotProduct_mulVec_nonneg u
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ)‖ ^ 2 = 1
        rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hnn_j : 0 ≤ lamW j := by
      have h1 : lamW j = u ⬝ᵥ (G.weightedLapMatrix w *ᵥ u) := by
        rw [heig j, dotProduct_smul, smul_eq_mul, hu1, mul_one]
      rw [h1]
      simpa only [star_trivial] using hpsd
    refine lt_of_le_of_ne hnn_j (fun h0 ↦ ?_)
    have hquad0 : u ⬝ᵥ (G.weightedLapMatrix w *ᵥ u) = 0 := by
      rw [heig j, ← h0, zero_smul, dotProduct_zero]
    rw [weightedLapMatrix_dotProduct_mulVec G hw u] at hquad0
    have hsum0 : (∑ a : V, ∑ b : V, if G.Adj a b then w a b * (u a - u b) ^ 2 else 0) = 0 := by
      linarith
    have hterm_nn : ∀ a b : V,
        0 ≤ if G.Adj a b then w a b * (u a - u b) ^ 2 else 0 := fun a b ↦ by
      split_ifs with hadj
      · exact mul_nonneg (hnn a b hadj) (sq_nonneg _)
      · exact le_rfl
    have hconst_adj : ∀ a b : V, G.Adj a b → u a = u b := fun a b hadj ↦ by
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ hterm_nn x y).mp hsum0 a (Finset.mem_univ a)
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn a y).mp ha0
        b (Finset.mem_univ b)
      simp only [hadj, ↓reduceIte, mul_eq_zero] at hb0
      rcases hb0 with hw0 | hdiff0
      · exact absurd hw0 (hpos a b hadj).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
    have hconst_reach : ∀ a b : V, G.Reachable a b → u a = u b := by
      intro a b ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hconst_adj _ _ hadj).trans ih
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hall : ∀ a : V, u a = u v₀ := fun a ↦ hconst_reach a v₀ (hG a v₀)
    have hsum_u : ∑ a : V, u a = 0 := by
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW j).2
      rw [PiLp.inner_apply] at horth
      simpa [u, RCLike.inner_apply, conj_trivial] using horth
    have hcard_u : (Fintype.card V : ℝ) * u v₀ = 0 := by simpa [hall] using hsum_u
    have huv₀ : u v₀ = 0 := (mul_eq_zero.mp hcard_u).resolve_left hcard.ne'
    have hu0 : ∀ a : V, u a = 0 := fun a ↦ (hall a).trans huv₀
    simp [dotProduct, hu0] at hu1
  rw [ha]
  exact hlamW_pos _

/-- Spectral quadratic norm bound for the weighted Laplacian: for symmetric nonnegative edge
weights `w`, `∑ v, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2` is at most
`G.weightedMaxLapEigenvalue w * (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y))`. -/
theorem sum_sq_weightedLapMatrix_mulVec_le_mul_dotProduct (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (y : V → ℝ) :
    ∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 ≤
      G.weightedMaxLapEigenvalue w * (y ⬝ᵥ (G.weightedLapMatrix w *ᵥ y)) := by
  have ⟨_, hquad, hnorm_L⟩ := spectral_weightedLapMatrix_expansion G hw y
  rw [hnorm_L, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨h0, hmax⟩ := eigenvalues_weightedLapMatrix_mem_Icc G hw hnn i
  have hsq : (isHermitian_weightedLapMatrix G hw).eigenvalues i ^ 2 ≤
      G.weightedMaxLapEigenvalue w * (isHermitian_weightedLapMatrix G hw).eigenvalues i := by
    nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Spectral operator-norm bound for the weighted Laplacian (including centering dispersion form):
for symmetric nonnegative edge weights `w`, letting
`ybar v := y v - (Fintype.card V : ℝ)⁻¹ * ∑ u, y u`,
`∑ v, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 ≤ G.weightedMaxLapEigenvalue w ^ 2 * ∑ v, y v ^ 2`
and also
`∑ v, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 ≤ G.weightedMaxLapEigenvalue w ^ 2 * (ybar ⬝ᵥ ybar)`.
-/
theorem sum_sq_weightedLapMatrix_mulVec_le (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (y : V → ℝ) :
    let ybar : V → ℝ := fun v ↦ y v - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, y u
    ∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 ≤
        G.weightedMaxLapEigenvalue w ^ 2 * ∑ v : V, y v ^ 2 ∧
      ∑ v : V, ((G.weightedLapMatrix w *ᵥ y) v) ^ 2 ≤
        G.weightedMaxLapEigenvalue w ^ 2 * (ybar ⬝ᵥ ybar) := by
  intro ybar
  have h1 := sum_sq_weightedLapMatrix_mulVec_le_mul_dotProduct G hw hnn y
  have hdisp := (weightedLapMatrix_dispersion_rayleigh_sandwich G hw hnn y).2.2
  have h2 := weightedLapMatrix_rayleigh_upper G hw hnn y
  have hsq : y ⬝ᵥ y = ∑ v : V, y v ^ 2 := by simp [dotProduct, sq]
  rw [hsq] at h2
  have hnn_max : 0 ≤ G.weightedMaxLapEigenvalue w := weightedMaxLapEigenvalue_nonneg G hw hnn
  exact ⟨by nlinarith, by nlinarith⟩

end RayleighAndPositivity

/-! ### 4. Loewner Monotonicity, Unweighted Bridge, and Concrete Witnesses -/

section LoewnerAndBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Loewner monotonicity of weighted graph Laplacians**: if `G₁ ≤ G₂`, `w₁` and `w₂` are
symmetric, `w₁ i j ≤ w₂ i j` on all edges of `G₁`, and `0 ≤ w₂ i j` on all new edges of `G₂`,
then `G₂.weightedLapMatrix w₂ - G₁.weightedLapMatrix w₁` is positive semidefinite. -/
theorem posSemidef_weightedLapMatrix_sub {G₁ G₂ : SimpleGraph V} (hleG : G₁ ≤ G₂)
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hleW : ∀ i j, G₁.Adj i j → w₁ i j ≤ w₂ i j)
    (hnn₂ : ∀ i j, G₂.Adj i j → ¬ G₁.Adj i j → 0 ≤ w₂ i j) :
    (G₂.weightedLapMatrix w₂ - G₁.weightedLapMatrix w₁).PosSemidef := by
  classical
  have hH : (G₂.weightedLapMatrix w₂ - G₁.weightedLapMatrix w₁).IsHermitian :=
    (isHermitian_weightedLapMatrix G₂ hw₂).sub (isHermitian_weightedLapMatrix G₁ hw₁)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    weightedLapMatrix_dotProduct_mulVec G₂ hw₂ x, weightedLapMatrix_dotProduct_mulVec G₁ hw₁ x,
    ← sub_div]
  refine div_nonneg ?_ zero_le_two
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases ha₁ : G₁.Adj i j
  · have ha₂ : G₂.Adj i j := hleG ha₁
    simp only [ha₁, ha₂, ↓reduceIte]
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hleW i j ha₁)) (sq_nonneg _)
  · by_cases ha₂ : G₂.Adj i j
    · simp only [ha₁, ha₂, ↓reduceIte, sub_zero]
      exact mul_nonneg (hnn₂ i j ha₂ ha₁) (sq_nonneg _)
    · simp [ha₁, ha₂]

private lemma weightedLapMatrix_eigenvalues₀_mono {G₁ G₂ : SimpleGraph V} (hleG : G₁ ≤ G₂)
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hleW : ∀ i j, G₁.Adj i j → w₁ i j ≤ w₂ i j)
    (hnn₂ : ∀ i j, G₂.Adj i j → ¬ G₁.Adj i j → 0 ≤ w₂ i j)
    (k : Fin (Fintype.card V)) :
    (isHermitian_weightedLapMatrix G₁ hw₁).eigenvalues₀ k ≤
      (isHermitian_weightedLapMatrix G₂ hw₂).eigenvalues₀ k := by
  have hA := isHermitian_weightedLapMatrix G₁ hw₁
  have hB := isHermitian_weightedLapMatrix G₂ hw₂
  have hdiff := posSemidef_weightedLapMatrix_sub hleG hw₁ hw₂ hleW hnn₂
  have hC := hdiff.isHermitian
  let lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt k.pos Nat.one_pos⟩
  have hle_sum : (k : ℕ) + Fintype.card V ≤ (k : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp [lastIdx]; omega
  have hweyl := hA.le_eigenvalues₀_add hC hle_sum
  have hnn : 0 ≤ hC.eigenvalues₀ lastIdx := hdiff.eigenvalues₀_nonneg lastIdx
  have heq : (hA.add hC).eigenvalues₀ k = hB.eigenvalues₀ k := by
    congr 2
    exact add_sub_cancel (G₁.weightedLapMatrix w₁) (G₂.weightedLapMatrix w₂)
  linarith

/-- **Edge-addition and weight monotonicity for the maximum weighted Laplacian eigenvalue**. -/
theorem weightedMaxLapEigenvalue_mono {G₁ G₂ : SimpleGraph V} (hleG : G₁ ≤ G₂)
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hleW : ∀ i j, G₁.Adj i j → w₁ i j ≤ w₂ i j)
    (hnn₂ : ∀ i j, G₂.Adj i j → ¬ G₁.Adj i j → 0 ≤ w₂ i j) :
    G₁.weightedMaxLapEigenvalue w₁ ≤ G₂.weightedMaxLapEigenvalue w₂ := by
  rw [weightedMaxLapEigenvalue_def G₁ hw₁, weightedMaxLapEigenvalue_def G₂ hw₂]
  split_ifs with h
  · exact weightedLapMatrix_eigenvalues₀_mono hleG hw₁ hw₂ hleW hnn₂ ⟨0, h⟩
  · exact le_rfl

/-- **Edge-addition and weight monotonicity for the weighted algebraic connectivity**. -/
theorem weightedAlgConnectivity_mono {G₁ G₂ : SimpleGraph V} (hleG : G₁ ≤ G₂)
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw₂ : ∀ i j, w₂ i j = w₂ j i)
    (hleW : ∀ i j, G₁.Adj i j → w₁ i j ≤ w₂ i j)
    (hnn₂ : ∀ i j, G₂.Adj i j → ¬ G₁.Adj i j → 0 ≤ w₂ i j) :
    G₁.weightedAlgConnectivity w₁ ≤ G₂.weightedAlgConnectivity w₂ := by
  rw [weightedAlgConnectivity_def, weightedAlgConnectivity_def]
  split_ifs with h
  · rw [weightedAscLapEigenvalue_apply G₁ hw₁, weightedAscLapEigenvalue_apply G₂ hw₂]
    exact weightedLapMatrix_eigenvalues₀_mono hleG hw₁ hw₂ hleW hnn₂
      (⟨1, h⟩ : Fin (Fintype.card V)).rev
  · exact le_rfl

/-- At unit edge weights `w = fun _ _ ↦ 1`, `SimpleGraph.weightedMaxLapEigenvalue` coincides with
`SimpleGraph.maxLapEigenvalue`. -/
theorem weightedMaxLapEigenvalue_one_eq (G : SimpleGraph V) :
    G.weightedMaxLapEigenvalue (fun _ _ ↦ (1 : ℝ)) = G.maxLapEigenvalue := by
  classical
  have hw : ∀ i j : V, (1 : ℝ) = (1 : ℝ) := fun _ _ ↦ rfl
  rw [weightedMaxLapEigenvalue_def G hw, maxLapEigenvalue_def]
  split_ifs with h
  · have hmat : G.weightedLapMatrix (fun _ _ ↦ (1 : ℝ)) = G.lapMatrix ℝ :=
      G.weightedLapMatrix_one_eq_lapMatrix
    congr 2
  · rfl

/-- At unit edge weights `w = fun _ _ ↦ 1`, `SimpleGraph.weightedAlgConnectivity` coincides with
`SimpleGraph.algebraicConnectivity`. -/
theorem weightedAlgConnectivity_one_eq (G : SimpleGraph V) :
    G.weightedAlgConnectivity (fun _ _ ↦ (1 : ℝ)) = G.algebraicConnectivity := by
  classical
  by_cases hsub : Subsingleton V
  · rw [weightedAlgConnectivity_of_subsingleton, algebraicConnectivity_of_subsingleton]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hw : ∀ i j : V, (1 : ℝ) = (1 : ℝ) := fun _ _ ↦ rfl
    have hmat : G.weightedLapMatrix (fun _ _ ↦ (1 : ℝ)) = G.lapMatrix ℝ :=
      G.weightedLapMatrix_one_eq_lapMatrix
    rw [weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one,
      weightedAscLapEigenvalue_apply G hw, ← ascLapEigenvalue_one_eq_algebraicConnectivity,
      ascLapEigenvalue_apply]
    congr 2

end LoewnerAndBridge

/-! ### 5. Concrete Weighted Laplacian Witnesses -/

section Witnesses

private lemma weightedLapMatrix_top_fin_two_mulVec (a : ℝ) (u : Fin 2 → ℝ) :
    (⊤ : SimpleGraph (Fin 2)).weightedLapMatrix (fun _ _ ↦ a) *ᵥ u =
      ![a * (u 0 - u 1), a * (u 1 - u 0)] := by
  ext i
  have hw : ∀ x y : Fin 2, a = a := fun _ _ ↦ rfl
  rw [weightedLapMatrix_mulVec_apply (⊤ : SimpleGraph (Fin 2)) hw u i, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma eigenvalues₀_top_fin_two_three :
    (isHermitian_weightedLapMatrix (⊤ : SimpleGraph (Fin 2))
      (fun _ _ : Fin 2 ↦ (rfl : (3 : ℝ) = 3))).eigenvalues₀ = ![6, 0] := by
  let b₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  let b₁ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let Bvec : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b₀, b₁]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Bvec, b₀, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        one_div]
      norm_num; field_simp; simp [hsq2]; ring
    · simp only [Bvec, b₀, b₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, one_div]
      norm_num
    · simp only [Bvec, b₀, b₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, one_div]
      norm_num
    · simp only [Bvec, b₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        one_div]
      norm_num; field_simp; simp [hsq2]; ring
  let B : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k : Fin 2, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  let lam : Fin 2 → ℝ := ![6, 0]
  have hBeig : ∀ k : Fin 2,
      (⊤ : SimpleGraph (Fin 2)).weightedLapMatrix (fun _ _ ↦ (3 : ℝ)) *ᵥ ⇑(B k) =
        lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    fin_cases k
    · ext x
      simp only [Bvec, b₀, lam, Pi.smul_apply, smul_eq_mul]
      rw [weightedLapMatrix_top_fin_two_mulVec]
      fin_cases x <;> simp <;> ring
    · ext x
      simp only [Bvec, b₁, lam, Pi.smul_apply, smul_eq_mul]
      rw [weightedLapMatrix_top_fin_two_mulVec]
      fin_cases x <;> simp
  have hlam : Antitone lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hw : ∀ i j : Fin 2, (3 : ℝ) = (3 : ℝ) := fun _ _ ↦ rfl
  exact eigenvalues₀_eq_of_orthonormalBasis_antitone
    (isHermitian_weightedLapMatrix (⊤ : SimpleGraph (Fin 2)) hw) B lam hlam hBeig

/-- Concrete `Fin 2` weighted `K₂` witness (`w ≡ 3`): `weightedAlgConnectivity` equals `6`. -/
theorem weightedAlgConnectivity_top_fin_two_three :
    (⊤ : SimpleGraph (Fin 2)).weightedAlgConnectivity (fun _ _ ↦ (3 : ℝ)) = 6 := by
  have hw : ∀ i j : Fin 2, (3 : ℝ) = (3 : ℝ) := fun _ _ ↦ rfl
  rw [weightedAlgConnectivity_eq_weightedAscLapEigenvalue_one,
    weightedAscLapEigenvalue_apply _ hw, eigenvalues₀_top_fin_two_three]
  rfl

/-- Concrete `Fin 2` weighted `K₂` witness (`w ≡ 3`): `weightedMaxLapEigenvalue` equals `6`. -/
theorem weightedMaxLapEigenvalue_top_fin_two_three :
    (⊤ : SimpleGraph (Fin 2)).weightedMaxLapEigenvalue (fun _ _ ↦ (3 : ℝ)) = 6 := by
  have hw : ∀ i j : Fin 2, (3 : ℝ) = (3 : ℝ) := fun _ _ ↦ rfl
  rw [weightedMaxLapEigenvalue_def _ hw]
  simp only [Fintype.card_fin, Nat.ofNat_pos, ↓reduceDIte, eigenvalues₀_top_fin_two_three]
  rfl

/-- Concrete `Fin 3` unequally weighted path $P_3$ (`0 — 1 — 2` with edge weights `2` and `5`):
`weightedLapMatrix`, quadratic form, and strict positivity of weighted algebraic connectivity. -/
theorem weightedLapMatrix_path_fin_three_witness :
    let P3 : SimpleGraph (Fin 3) := pathGraph 3
    let w : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 5 else 0
    (P3.weightedLapMatrix w = Matrix.of ![![2, -2, 0], ![-2, 7, -5], ![0, -5, 5]]) ∧
      (∀ x : Fin 3 → ℝ,
        x ⬝ᵥ (P3.weightedLapMatrix w *ᵥ x) = 2 * (x 0 - x 1) ^ 2 + 5 * (x 1 - x 2) ^ 2) ∧
      0 < P3.weightedAlgConnectivity w := by
  intro P3 w
  have hw : ∀ i j, w i j = w j i := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w]
  have hpos : ∀ i j, P3.Adj i j → 0 < w i j := fun i j hadj ↦ by
    fin_cases i <;> fin_cases j <;> simp [P3, pathGraph_adj, w] at hadj ⊢
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P3, pathGraph_adj, w, weightedLapMatrix_def, Fin.sum_univ_three]
    norm_num
  · rw [weightedLapMatrix_dotProduct_mulVec P3 hw x]
    simp [P3, pathGraph_adj, w, Fin.sum_univ_three]
    ring
  · have hconn : P3.Connected := by
      rw [show P3 = pathGraph 3 from rfl]
      exact (isTree_pathGraph_of_one_le (by norm_num)).connected
    exact weightedAlgConnectivity_pos_of_connected hconn hw hpos

end Witnesses

end SimpleGraph
