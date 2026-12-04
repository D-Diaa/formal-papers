module

public import PaperLib.NumericalAnalysis.CompactFiniteDifference.PadeCompact.Basic
public import PaperLib.NumericalAnalysis.CompactFiniteDifference.PadeCompact.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Padé Stability, Error Transfer, and Sharpness Witnesses

This module establishes $\ell^\infty$ stability, nonsingularity, and $\mathcal{O}(h^4)$ error
transfer for the fourth-order Padé tridiagonal systems defined in `PadeCompact.Basic` using the
Peano-Cauchy bounds from `PadeCompact.Taylor`, together with explicit positive and sharpness
witnesses:

1. **Tridiagonal Padé matrix invertibility, $\ell^\infty$ stability, and error transfer**:
   - `norm_inf_le_three_mul_padeTridiagMatrix_mulVec` and `isUnit_padeTridiagMatrix`.
   - `padeTridiagMatrix_solve_error_le`, `padeGradientRHS`, `padeGradient_grid_residual_eq`,
     `padeGradient_grid_error_le`, `padeGradient_grid_error_le_of_ne_zero`, and
     `padeGradient_grid_isBigO`.
   - `compactSecondDeriv_perturbed_error_le` and `compactSecondDeriv_order4_of_order5_grad`.
   - `norm_inf_le_three_halves_mul_padeSecondDerivMatrix_mulVec` and
     `isUnit_padeSecondDerivMatrix`.
2. **Positive and sharpness witnesses**: exact formula on `Real.exp` (`padeCompactOp_exp_witness`),
   sharp leading-error witnesses on $t^5$, $t^6$, $s^3 t^3$, $t^4$, $t^5$ (one-sided), and $N = 3$
   tridiagonal action (`padeTridiagMatrix_fin3_witness`).

## Main declarations

* `NumericalAnalysis.norm_inf_le_three_mul_padeTridiagMatrix_mulVec`,
  `NumericalAnalysis.isUnit_padeTridiagMatrix`,
  `NumericalAnalysis.padeTridiagMatrix_solve_error_le`, `NumericalAnalysis.padeGradientRHS`,
  `NumericalAnalysis.padeGradientRHS_def`, `NumericalAnalysis.padeGradientRHS_apply`,
  `NumericalAnalysis.padeGradient_grid_residual_eq`, `NumericalAnalysis.padeGradient_grid_error_le`,
  `NumericalAnalysis.padeGradient_grid_error_le_of_ne_zero`,
  `NumericalAnalysis.padeGradient_grid_isBigO`,
  `NumericalAnalysis.compactSecondDeriv_perturbed_error_le`,
  `NumericalAnalysis.compactSecondDeriv_order4_of_order5_grad`,
  `NumericalAnalysis.norm_inf_le_three_halves_mul_padeSecondDerivMatrix_mulVec`,
  `NumericalAnalysis.isUnit_padeSecondDerivMatrix`.
* `NumericalAnalysis.padeCompactOp_exp_witness`, `NumericalAnalysis.padeCompactOp_pow5_witness`,
  `NumericalAnalysis.compactSecondDeriv_pow6_witness`,
  `NumericalAnalysis.compactMixedDeriv_pow3_witness`,
  `NumericalAnalysis.oneSidedFirstDeriv3_pow4_witness`,
  `NumericalAnalysis.oneSidedSecondDeriv3_pow5_witness`,
  `NumericalAnalysis.padeTridiagMatrix_fin3_witness`.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Matrix Topology

namespace NumericalAnalysis

/-! ### 1. Tridiagonal Padé Matrix Invertibility, Stability, and Error Transfer -/

section TridiagonalStability

private lemma pow_four_eq_abs_pow_four' (h : ℝ) : h ^ 4 = |h| ^ 4 := by
  calc h ^ 4 = (h ^ 2) ^ 2 := by ring
    _ = (|h| ^ 2) ^ 2 := by rw [sq_abs]
    _ = |h| ^ 4 := by ring

private lemma tridiag_diag_dom_aux {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d e : ℝ)
    (hdiag : ∀ i, A i i = d)
    (hoff : ∀ i j, i ≠ j → A i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then e else 0)
    (hd : 2 * |e| < d) (v : Fin N → ℝ) (i : Fin N) :
    (d - 2 * |e|) * |v i| ≤ ⨆ j : Fin N, |(A *ᵥ v) j| := by
  have hne : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ |v j|)
    ⟨i, Finset.mem_univ i⟩
  have hvi : |v i| ≤ |v i₀| := hi₀ i (Finset.mem_univ i)
  have hmul : (A *ᵥ v) i₀ = d * v i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hdiag i₀]
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ i₀.1 + 1 = j.1 ∨ j.1 + 1 = i₀.1)
  have hcard : S.card ≤ 2 := by
    let a : Fin N := ⟨min (i₀.1 + 1) (N - 1), by omega⟩
    let b : Fin N := ⟨i₀.1 - 1, by omega⟩
    have hsub : S ⊆ insert a {b} := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      omega
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le a {b}).trans (by simp))
  have hoff_sum : ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| ≤ 2 * |e| := by
    have hle_filter : ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| ≤ ∑ _ ∈ S, |e| := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀)
        (fun j : Fin N ↦ i₀.1 + 1 = j.1 ∨ j.1 + 1 = i₀.1)]
      have hzero : ∑ j ∈ (Finset.univ.erase i₀).filter
          (fun j : Fin N ↦ ¬(i₀.1 + 1 = j.1 ∨ j.1 + 1 = i₀.1)), |A i₀ j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        rw [hoff i₀ j hj.1.1.symm, ite_eq_right hj.2, abs_zero]
      rw [hzero, add_zero]
      have hcongr : ∑ j ∈ (Finset.univ.erase i₀).filter
          (fun j : Fin N ↦ i₀.1 + 1 = j.1 ∨ j.1 + 1 = i₀.1), |A i₀ j| =
          ∑ _ ∈ (Finset.univ.erase i₀).filter
            (fun j : Fin N ↦ i₀.1 + 1 = j.1 ∨ j.1 + 1 = i₀.1), |e| := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        rw [hoff i₀ j hj.1.1.symm, ite_eq_left hj.2]
      rw [hcongr]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ abs_nonneg e)
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2⟩
    calc ∑ j ∈ Finset.univ.erase i₀, |A i₀ j|
        ≤ ∑ _ ∈ S, |e| := hle_filter
      _ = (S.card : ℝ) * |e| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * |e| := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (abs_nonneg e)
  have hrem_bound : |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| ≤ 2 * |e| * |v i₀| := by
    calc |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |v i₀| := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * |e| * |v i₀| := mul_le_mul_of_nonneg_right hoff_sum (abs_nonneg _)
  have hd_pos : 0 < d := by linarith [abs_nonneg e]
  have hi₀_bound : (d - 2 * |e|) * |v i₀| ≤ |(A *ᵥ v) i₀| := by
    rw [hmul]
    have htri : |d * v i₀| - |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| ≤
        |d * v i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| := by
      have h1 := abs_add_le (d * v i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j)
        (-(∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j))
      simp only [add_neg_cancel_right, abs_neg] at h1
      linarith
    rw [abs_mul, abs_of_pos hd_pos] at htri
    linarith
  have hsup : |(A *ᵥ v) i₀| ≤ ⨆ j : Fin N, |(A *ᵥ v) j| :=
    le_ciSup (f := fun j : Fin N ↦ |(A *ᵥ v) j|) (Set.Finite.bddAbove (Set.finite_range _)) i₀
  have hcoeff_pos : 0 ≤ d - 2 * |e| := by linarith
  calc (d - 2 * |e|) * |v i|
      ≤ (d - 2 * |e|) * |v i₀| := mul_le_mul_of_nonneg_left hvi hcoeff_pos
    _ ≤ |(A *ᵥ v) i₀| := hi₀_bound
    _ ≤ ⨆ j : Fin N, |(A *ᵥ v) j| := hsup

private lemma isUnit_of_mulVec_injective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hinj : Function.Injective (Matrix.toLin' A)) : IsUnit A := by
  have hbij : Function.Bijective (Matrix.toLin' A) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' A) hbij
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.toLin'.symm e.symm.toLinearMap
  have hAB : A * B = 1 := by
    ext i j
    have hv : (A * B) *ᵥ Pi.single j 1 = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      change Matrix.toLin' A (Matrix.toLin' B (Pi.single j 1)) = Pi.single j 1
      rw [Matrix.toLin'.apply_symm_apply]
      exact e.apply_symm_apply (Pi.single j 1)
    simpa [Matrix.mulVec_single] using congrFun hv i
  have hBA : B * A = 1 := by
    ext i j
    have hv : (B * A) *ᵥ Pi.single j 1 = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      change Matrix.toLin' B (Matrix.toLin' A (Pi.single j 1)) = Pi.single j 1
      rw [Matrix.toLin'.apply_symm_apply]
      exact e.symm_apply_apply (Pi.single j 1)
    simpa [Matrix.mulVec_single] using congrFun hv i
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- Strict diagonal dominance and $\ell^\infty$ stability of `padeTridiagMatrix N`:
for every `v : Fin N → ℝ` and `i : Fin N`,
`|v i| ≤ 3 * ⨆ j : Fin N, |(padeTridiagMatrix N *ᵥ v) j|`. -/
theorem norm_inf_le_three_mul_padeTridiagMatrix_mulVec (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    |v i| ≤ 3 * ⨆ j : Fin N, |(padeTridiagMatrix N *ᵥ v) j| := by
  have haux := tridiag_diag_dom_aux (padeTridiagMatrix N) (2 / 3) (1 / 6)
    (fun j ↦ by simp)
    (fun j k hjk ↦ by simp [padeTridiagMatrix_apply, hjk])
    (by norm_num) v i
  rw [show (2 / 3 : ℝ) - 2 * |(1 / 6 : ℝ)| = 1 / 3 by norm_num] at haux
  linarith

/-- Nonsingularity of `padeTridiagMatrix N` for every `N : ℕ`. -/
theorem isUnit_padeTridiagMatrix (N : ℕ) : IsUnit (padeTridiagMatrix N) := by
  refine isUnit_of_mulVec_injective (padeTridiagMatrix N) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext i
  have hne : Nonempty (Fin N) := ⟨i⟩
  rw [Matrix.toLin'_apply] at hv
  have hsup : ⨆ j : Fin N, |(padeTridiagMatrix N *ᵥ v) j| = 0 := by
    refine le_antisymm (ciSup_le fun j ↦ by simp [hv]) ?_
    exact le_ciSup_of_le (f := fun j : Fin N ↦ |(padeTridiagMatrix N *ᵥ v) j|)
      (Set.Finite.bddAbove (Set.finite_range _)) i (by simp [hv])
  have hle := norm_inf_le_three_mul_padeTridiagMatrix_mulVec N v i
  rw [hsup, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- $\ell^\infty$ error transfer for linear systems governed by `padeTridiagMatrix N`:
if `padeTridiagMatrix N *ᵥ w = rhs` and `|(padeTridiagMatrix N *ᵥ wExact) j - rhs j| ≤ ε` for
all `j`, then `|w i - wExact i| ≤ 3 * ε` for all `i`. -/
theorem padeTridiagMatrix_solve_error_le {N : ℕ} {w wExact rhs : Fin N → ℝ} {ε : ℝ}
    (hw : padeTridiagMatrix N *ᵥ w = rhs)
    (hres : ∀ j : Fin N, |(padeTridiagMatrix N *ᵥ wExact) j - rhs j| ≤ ε) (i : Fin N) :
    |w i - wExact i| ≤ 3 * ε := by
  have hne : Nonempty (Fin N) := ⟨i⟩
  have hmul : padeTridiagMatrix N *ᵥ (w - wExact) = rhs - padeTridiagMatrix N *ᵥ wExact := by
    rw [Matrix.mulVec_sub, hw]
  have hle := norm_inf_le_three_mul_padeTridiagMatrix_mulVec N (w - wExact) i
  have hsup : ⨆ j : Fin N, |(padeTridiagMatrix N *ᵥ (w - wExact)) j| ≤ ε := by
    refine ciSup_le fun j ↦ ?_
    rw [hmul, Pi.sub_apply, abs_sub_comm]
    exact hres j
  calc |w i - wExact i|
      = |(w - wExact) i| := rfl
    _ ≤ 3 * ⨆ j : Fin N, |(padeTridiagMatrix N *ᵥ (w - wExact)) j| := hle
    _ ≤ 3 * ε := mul_le_mul_of_nonneg_left hsup (by norm_num)

/-- Right-hand side vector for the fourth-order Padé first-derivative tridiagonal system on a
uniform grid `x_i = x₀ + i * h` (`i : Fin N`) with boundary derivative closures at `x₀ - h` and
`x₀ + N * h`. -/
noncomputable def padeGradientRHS (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i ↦ centeredDiff1D h u (x₀ + (i : ℝ) * h) -
    (if i.1 = 0 then (1 / 6 : ℝ) * deriv u (x₀ - h) else 0) -
    (if i.1 + 1 = N then (1 / 6 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0)

theorem padeGradientRHS_def (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) :
    padeGradientRHS h u x₀ N =
      fun i : Fin N ↦ centeredDiff1D h u (x₀ + (i : ℝ) * h) -
        (if i.1 = 0 then (1 / 6 : ℝ) * deriv u (x₀ - h) else 0) -
        (if i.1 + 1 = N then (1 / 6 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0) := rfl

@[simp, grind =]
theorem padeGradientRHS_apply (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (i : Fin N) :
    padeGradientRHS h u x₀ N i =
      centeredDiff1D h u (x₀ + (i : ℝ) * h) -
        (if i.1 = 0 then (1 / 6 : ℝ) * deriv u (x₀ - h) else 0) -
        (if i.1 + 1 = N then (1 / 6 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0) := rfl

/-- Exact nodewise residual identity for `padeGradientRHS`: at every grid node `i : Fin N`,
`(padeTridiagMatrix N *ᵥ (fun j ↦ deriv u (x₀ + j * h))) i - padeGradientRHS h u x₀ N i` equals
`padeCompactOp h (deriv u) (x₀ + i * h) - centeredDiff1D h u (x₀ + i * h)`. -/
theorem padeGradient_grid_residual_eq {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) (x₀ : ℝ) (N : ℕ)
    (i : Fin N) :
    (padeTridiagMatrix N *ᵥ (fun j : Fin N ↦ deriv u (x₀ + (j : ℝ) * h))) i -
        padeGradientRHS h u x₀ N i =
      padeCompactOp h (deriv u) (x₀ + (i : ℝ) * h) - centeredDiff1D h u (x₀ + (i : ℝ) * h) := by
  let x : Fin N → ℝ := fun j ↦ x₀ + (j : ℝ) * h
  let w : Fin N → ℝ := fun j ↦ deriv u (x j)
  have hmul : (padeTridiagMatrix N *ᵥ w) i =
      (if hi0 : 0 < i.1 then (1 / 6 : ℝ) * w ⟨i.1 - 1, by omega⟩ else 0) +
      (2 / 3 : ℝ) * w i +
      (if hiN : i.1 + 1 < N then (1 / 6 : ℝ) * w ⟨i.1 + 1, hiN⟩ else 0) := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : padeTridiagMatrix N i i * w i = (2 / 3 : ℝ) * w i := by simp
    have hoff : ∑ j ∈ Finset.univ.erase i, padeTridiagMatrix N i j * w j =
        (if hi0 : 0 < i.1 then (1 / 6 : ℝ) * w ⟨i.1 - 1, by omega⟩ else 0) +
        (if hiN : i.1 + 1 < N then (1 / 6 : ℝ) * w ⟨i.1 + 1, hiN⟩ else 0) := by
      have hsplit : ∀ j ∈ Finset.univ.erase i, padeTridiagMatrix N i j * w j =
          (if j.1 + 1 = i.1 then (1 / 6 : ℝ) * w j else 0) +
          (if i.1 + 1 = j.1 then (1 / 6 : ℝ) * w j else 0) := fun j hj ↦ by
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [padeTridiagMatrix_apply, ite_eq_right hji]
        by_cases hL : j.1 + 1 = i.1 <;> by_cases hR : i.1 + 1 = j.1
        · omega
        · simp [hL, hR]
        · simp [hL, hR]
        · simp [hL, hR]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      · by_cases hi0 : 0 < i.1
        · rw [dite_eq_left hi0]
          let iL : Fin N := ⟨i.1 - 1, by omega⟩
          have hiL_mem : iL ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [iL]; omega), Finset.mem_univ _⟩
          have hzeroL : ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin N ↦ j ≠ iL),
              (if j.1 + 1 = i.1 then (1 / 6 : ℝ) * w j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              exact ite_eq_right fun h1 ↦ hj.2 (Fin.ext (by dsimp [iL]; omega))
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
            (fun j : Fin N ↦ j ≠ iL), hzeroL, zero_add]
          have hfiltL : (Finset.univ.erase i).filter (fun j : Fin N ↦ ¬(j ≠ iL)) = {iL} := by
            ext j
            simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hiL_mem, h⟩⟩
          rw [hfiltL, Finset.sum_singleton]
          exact ite_eq_left (by dsimp [iL]; omega)
        · rw [dite_eq_right hi0]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      · by_cases hiN : i.1 + 1 < N
        · rw [dite_eq_left hiN]
          let iR : Fin N := ⟨i.1 + 1, hiN⟩
          have hiR_mem : iR ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [iR]; omega), Finset.mem_univ _⟩
          have hzeroR : ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin N ↦ j ≠ iR),
              (if i.1 + 1 = j.1 then (1 / 6 : ℝ) * w j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              exact ite_eq_right fun h1 ↦ hj.2 (Fin.ext (by dsimp [iR]; omega))
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
            (fun j : Fin N ↦ j ≠ iR), hzeroR, zero_add]
          have hfiltR : (Finset.univ.erase i).filter (fun j : Fin N ↦ ¬(j ≠ iR)) = {iR} := by
            ext j
            simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hiR_mem, h⟩⟩
          rw [hfiltR, Finset.sum_singleton]
          exact ite_eq_left rfl
        · rw [dite_eq_right hiN]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    rw [hdiag, hoff]
    ring
  have hleft : (if hi0 : 0 < i.1 then (1 / 6 : ℝ) * w ⟨i.1 - 1, by omega⟩ else 0) +
      (if i.1 = 0 then (1 / 6 : ℝ) * deriv u (x₀ - h) else 0) =
      (1 / 6 : ℝ) * deriv u (x i - h) := by
    by_cases hi0 : 0 < i.1
    · rw [dite_eq_left hi0, ite_eq_right (by omega : i.1 ≠ 0), add_zero]
      dsimp [w, x]
      congr 2
      rw [Nat.cast_pred hi0]
      ring
    · have hi0' : i.1 = 0 := by omega
      rw [dite_eq_right hi0, ite_eq_left hi0', zero_add]
      dsimp [x]
      congr 2
      rw [hi0']
      ring
  have hright : (if hiN : i.1 + 1 < N then (1 / 6 : ℝ) * w ⟨i.1 + 1, hiN⟩ else 0) +
      (if i.1 + 1 = N then (1 / 6 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0) =
      (1 / 6 : ℝ) * deriv u (x i + h) := by
    by_cases hiN : i.1 + 1 < N
    · rw [dite_eq_left hiN, ite_eq_right (by omega : i.1 + 1 ≠ N), add_zero]
      dsimp [w, x]
      congr 2
      push_cast
      ring
    · have hiN' : i.1 + 1 = N := by omega
      rw [dite_eq_right hiN, ite_eq_left hiN', zero_add]
      dsimp [x]
      congr 2
      have hcast : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hiN'
      rw [← hcast]
      ring
  change (padeTridiagMatrix N *ᵥ w) i - padeGradientRHS h u x₀ N i =
    padeCompactOp h (deriv u) (x i) - centeredDiff1D h u (x i)
  rw [hmul, padeCompactOp_eq_stencil hh (deriv u) (x i), padeGradientRHS_apply]
  change (if hi0 : 0 < i.1 then (1 / 6 : ℝ) * w ⟨i.1 - 1, by omega⟩ else 0) +
      (2 / 3 : ℝ) * w i +
      (if hiN : i.1 + 1 < N then (1 / 6 : ℝ) * w ⟨i.1 + 1, hiN⟩ else 0) -
      (centeredDiff1D h u (x i) -
        (if i.1 = 0 then (1 / 6 : ℝ) * deriv u (x₀ - h) else 0) -
        (if i.1 + 1 = N then (1 / 6 : ℝ) * deriv u (x₀ + (N : ℝ) * h) else 0)) =
    (1 / 6 : ℝ) * deriv u (x i - h) + (2 / 3 : ℝ) * deriv u (x i) +
      (1 / 6 : ℝ) * deriv u (x i + h) - centeredDiff1D h u (x i)
  have hmid : w i = deriv u (x i) := rfl
  linarith [hleft, hright, hmid]

/-- Quantitative `O(h^4)` error bound for the solved Padé gradient on a uniform grid with `0 < h`:
if `padeTridiagMatrix N *ᵥ w = padeGradientRHS h u x₀ N` and `|u^(5)| ≤ M₅` on
`[x₀ - h, x₀ + N * h]`, then `|w i - deriv u (x₀ + i * h)| ≤ (M₅ / 60) * h ^ 4`. -/
theorem padeGradient_grid_error_le {h : ℝ} (hh : 0 < h) {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u)
    {x₀ M₅ : ℝ} (N : ℕ)
    (hM : ∀ t ∈ Set.Icc (x₀ - h) (x₀ + (N : ℝ) * h), |iteratedDeriv 5 u t| ≤ M₅)
    {w : Fin N → ℝ} (hw : padeTridiagMatrix N *ᵥ w = padeGradientRHS h u x₀ N) (i : Fin N) :
    |w i - deriv u (x₀ + (i : ℝ) * h)| ≤ (M₅ / 60) * h ^ 4 := by
  have hres : ∀ j : Fin N,
      |(padeTridiagMatrix N *ᵥ (fun k : Fin N ↦ deriv u (x₀ + (k : ℝ) * h))) j -
        padeGradientRHS h u x₀ N j| ≤ (M₅ / 180) * h ^ 4 := by
    intro j
    rw [padeGradient_grid_residual_eq hh.ne']
    have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
    have hjh : 0 ≤ (j : ℝ) * h := mul_nonneg hj_nonneg hh.le
    have hNjh : ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh.le
    have habs : |h| = h := abs_of_pos hh
    have hsub : Set.Icc ((x₀ + (j : ℝ) * h) - |h|) ((x₀ + (j : ℝ) * h) + |h|) ⊆
        Set.Icc (x₀ - h) (x₀ + (N : ℝ) * h) := by
      rw [habs]
      exact Set.Icc_subset_Icc (by linarith) (by linarith)
    exact abs_padeCompactOp_sub_centeredDiff1D_le hu hh.ne' fun t ht ↦ hM t (hsub ht)
  have hsolve := padeTridiagMatrix_solve_error_le (ε := (M₅ / 180) * h ^ 4) hw hres i
  have heq : 3 * ((M₅ / 180) * h ^ 4) = (M₅ / 60) * h ^ 4 := by ring
  rwa [heq] at hsolve

/-- Quantitative `O(h^4)` error bound for the solved Padé gradient on a uniform grid for any
nonzero step `h ≠ 0`: if `padeTridiagMatrix N *ᵥ w = padeGradientRHS h u x₀ N` and `|u^(5)| ≤ M₅`
on `[x₀ - (N + 1) * |h|, x₀ + (N + 1) * |h|]`, then
`|w i - deriv u (x₀ + i * h)| ≤ (M₅ / 60) * h ^ 4`. -/
theorem padeGradient_grid_error_le_of_ne_zero {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 5 u) {x₀ M₅ : ℝ} (N : ℕ)
    (hM : ∀ t ∈ Set.Icc (x₀ - ((N : ℝ) + 1) * |h|) (x₀ + ((N : ℝ) + 1) * |h|),
      |iteratedDeriv 5 u t| ≤ M₅)
    {w : Fin N → ℝ} (hw : padeTridiagMatrix N *ᵥ w = padeGradientRHS h u x₀ N) (i : Fin N) :
    |w i - deriv u (x₀ + (i : ℝ) * h)| ≤ (M₅ / 60) * h ^ 4 := by
  have hres : ∀ j : Fin N,
      |(padeTridiagMatrix N *ᵥ (fun k : Fin N ↦ deriv u (x₀ + (k : ℝ) * h))) j -
        padeGradientRHS h u x₀ N j| ≤ (M₅ / 180) * h ^ 4 := by
    intro j
    rw [padeGradient_grid_residual_eq hh]
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
    have hjm : -(j : ℝ) * |h| ≤ (j : ℝ) * h := by
      calc -(j : ℝ) * |h| = (j : ℝ) * (-|h|) := by ring
        _ ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_left (neg_abs_le h) (Nat.cast_nonneg j.1)
    have hjp : (j : ℝ) * h ≤ (j : ℝ) * |h| :=
      mul_le_mul_of_nonneg_left (le_abs_self h) (Nat.cast_nonneg j.1)
    have hjN : (j : ℝ) * |h| ≤ (N : ℝ) * |h| :=
      mul_le_mul_of_nonneg_right hj_le (abs_nonneg h)
    have hsub : Set.Icc ((x₀ + (j : ℝ) * h) - |h|) ((x₀ + (j : ℝ) * h) + |h|) ⊆
        Set.Icc (x₀ - ((N : ℝ) + 1) * |h|) (x₀ + ((N : ℝ) + 1) * |h|) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    exact abs_padeCompactOp_sub_centeredDiff1D_le hu hh fun t ht ↦ hM t (hsub ht)
  have hsolve := padeTridiagMatrix_solve_error_le (ε := (M₅ / 180) * h ^ 4) hw hres i
  have heq : 3 * ((M₅ / 180) * h ^ 4) = (M₅ / 60) * h ^ 4 := by ring
  rwa [heq] at hsolve

/-- Asymptotic `O(h^4)` convergence of the solved Padé gradient on a uniform grid for
`ContDiff ℝ 5 u`. -/
theorem padeGradient_grid_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x₀ : ℝ) (N : ℕ)
    (i : Fin N) :
    (fun h : ℝ ↦ ((padeTridiagMatrix N)⁻¹ *ᵥ padeGradientRHS h u x₀ N) i -
        deriv u (x₀ + (i : ℝ) * h))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hcont : ContinuousOn (fun t ↦ |iteratedDeriv 5 u t|)
      (Set.Icc (x₀ - ((N : ℝ) + 1)) (x₀ + ((N : ℝ) + 1))) :=
    (continuous_abs.comp (hu.continuous_iteratedDeriv 5 (by norm_num))).continuousOn
  obtain ⟨M₅, hM₅⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (M₅ / 60) ?_
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hmem (hh : h ≠ 0)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hmul : ((N : ℝ) + 1) * |h| ≤ (N : ℝ) + 1 := by
    simpa using mul_le_mul_of_nonneg_left hmem.le hN1
  have hsub : Set.Icc (x₀ - ((N : ℝ) + 1) * |h|) (x₀ + ((N : ℝ) + 1) * |h|) ⊆
      Set.Icc (x₀ - ((N : ℝ) + 1)) (x₀ + ((N : ℝ) + 1)) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hbound : ∀ t ∈ Set.Icc (x₀ - ((N : ℝ) + 1) * |h|) (x₀ + ((N : ℝ) + 1) * |h|),
      |iteratedDeriv 5 u t| ≤ M₅ :=
    fun t ht ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hM₅ t (hsub ht)
  have hw : padeTridiagMatrix N *ᵥ ((padeTridiagMatrix N)⁻¹ *ᵥ padeGradientRHS h u x₀ N) =
      padeGradientRHS h u x₀ N := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((isUnit_padeTridiagMatrix N).map Matrix.detMonoidHom),
      Matrix.one_mulVec]
  have hle := padeGradient_grid_error_le_of_ne_zero hh hu N hbound hw i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← pow_four_eq_abs_pow_four' h]
  exact hle

/-- Error transfer for `compactSecondDeriv` when the first derivative `u'` is replaced by a
numerical approximation `w`:
`|compactSecondDeriv h u w x - iteratedDeriv 2 u x|` is bounded by
`|compactSecondDeriv h u u' x - iteratedDeriv 2 u x|` plus
`max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| / |h|`. -/
theorem compactSecondDeriv_perturbed_error_le {h : ℝ} (hh : h ≠ 0) (u u' w : ℝ → ℝ) (x : ℝ) :
    |compactSecondDeriv h u w x - iteratedDeriv 2 u x| ≤
      |compactSecondDeriv h u u' x - iteratedDeriv 2 u x| +
        max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| / |h| := by
  have hsplit : compactSecondDeriv h u w x - iteratedDeriv 2 u x =
      (compactSecondDeriv h u u' x - iteratedDeriv 2 u x) -
        ((w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))) / (2 * h) := by
    simp only [compactSecondDeriv_apply]
    ring
  have habs_h : 0 < |h| := abs_pos.mpr hh
  have hpert : |((w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))) / (2 * h)| ≤
      max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| / |h| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : |(w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))| ≤
        2 * max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| := by
      calc |(w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))|
          ≤ |w (x + h) - u' (x + h)| + |w (x - h) - u' (x - h)| := abs_sub _ _
        _ ≤ max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| +
            max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| := by ring
    calc |(w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))| / (2 * |h|)
        ≤ (2 * max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)|) / (2 * |h|) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = max |w (x + h) - u' (x + h)| |w (x - h) - u' (x - h)| / |h| := by
          field_simp [habs_h.ne']
  rw [hsplit]
  have habs_tri := abs_sub (compactSecondDeriv h u u' x - iteratedDeriv 2 u x)
    (((w (x + h) - u' (x + h)) - (w (x - h) - u' (x - h))) / (2 * h))
  linarith

/-- When `w` approximates `deriv u` to order `O(h^5)` (or `w = deriv u`), `compactSecondDeriv`
achieves full `O(h^4)` accuracy `≤ (M₆ / 360 + C₁) * h ^ 4`. -/
theorem compactSecondDeriv_order4_of_order5_grad {h : ℝ} (hh : h ≠ 0) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) {x M₆ C₁ : ℝ}
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 u t| ≤ M₆)
    (hp : |w (x + h) - deriv u (x + h)| ≤ C₁ * |h| ^ 5)
    (hm : |w (x - h) - deriv u (x - h)| ≤ C₁ * |h| ^ 5) :
    |compactSecondDeriv h u w x - iteratedDeriv 2 u x| ≤ (M₆ / 360 + C₁) * h ^ 4 := by
  have h1 := compactSecondDeriv_perturbed_error_le hh u (deriv u) w x
  have h2 := abs_compactSecondDeriv_sub_iteratedDeriv2_le hu hh hM
  have hmax : max |w (x + h) - deriv u (x + h)| |w (x - h) - deriv u (x - h)| ≤ C₁ * |h| ^ 5 :=
    max_le hp hm
  have hdiv : max |w (x + h) - deriv u (x + h)| |w (x - h) - deriv u (x - h)| / |h| ≤
      C₁ * h ^ 4 := by
    have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
    have hdiv_eq : C₁ * |h| ^ 5 / |h| = C₁ * |h| ^ 4 := by field_simp [habs]
    calc max |w (x + h) - deriv u (x + h)| |w (x - h) - deriv u (x - h)| / |h|
        ≤ (C₁ * |h| ^ 5) / |h| := div_le_div_of_nonneg_right hmax (abs_nonneg h)
      _ = C₁ * h ^ 4 := by rw [hdiv_eq, ← pow_four_eq_abs_pow_four' h]
  linarith

/-- Strict diagonal dominance and $\ell^\infty$ stability of `padeSecondDerivMatrix N`:
`|v i| ≤ (3 / 2) * ⨆ j : Fin N, |(padeSecondDerivMatrix N *ᵥ v) j|`. -/
theorem norm_inf_le_three_halves_mul_padeSecondDerivMatrix_mulVec (N : ℕ) (v : Fin N → ℝ)
    (i : Fin N) :
    |v i| ≤ (3 / 2 : ℝ) * ⨆ j : Fin N, |(padeSecondDerivMatrix N *ᵥ v) j| := by
  have haux := tridiag_diag_dom_aux (padeSecondDerivMatrix N) (5 / 6) (1 / 12)
    (fun j ↦ by simp)
    (fun j k hjk ↦ by simp [padeSecondDerivMatrix_apply, hjk])
    (by norm_num) v i
  rw [show (5 / 6 : ℝ) - 2 * |(1 / 12 : ℝ)| = 2 / 3 by norm_num] at haux
  linarith

/-- Nonsingularity of `padeSecondDerivMatrix N` for every `N : ℕ`. -/
theorem isUnit_padeSecondDerivMatrix (N : ℕ) : IsUnit (padeSecondDerivMatrix N) := by
  refine isUnit_of_mulVec_injective (padeSecondDerivMatrix N) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext i
  have hne : Nonempty (Fin N) := ⟨i⟩
  rw [Matrix.toLin'_apply] at hv
  have hsup : ⨆ j : Fin N, |(padeSecondDerivMatrix N *ᵥ v) j| = 0 := by
    refine le_antisymm (ciSup_le fun j ↦ by simp [hv]) ?_
    exact le_ciSup_of_le (f := fun j : Fin N ↦ |(padeSecondDerivMatrix N *ᵥ v) j|)
      (Set.Finite.bddAbove (Set.finite_range _)) i (by simp [hv])
  have hle := norm_inf_le_three_halves_mul_padeSecondDerivMatrix_mulVec N v i
  rw [hsup, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

end TridiagonalStability

/-! ### 2. Positive and Sharpness Witnesses -/

section Witnesses

private theorem deriv_monomial_eq' (d : ℕ) :
    deriv (fun t : ℝ ↦ t ^ d) = fun t : ℝ ↦ (d : ℝ) * t ^ (d - 1) := by
  ext t
  exact (hasDerivAt_pow d t).deriv

private theorem iteratedDeriv_two_monomial_eq' (d : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) x = (d : ℝ) * ((d : ℝ) - 1) * x ^ (d - 2) := by
  rw [iteratedDeriv_pow]
  rcases d with _ | _ | d
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial]
    push_cast
    ring

/-- Exact `padeCompactOp` stencil formula on `Real.exp`:
`padeCompactOp h (deriv Real.exp) x - centeredDiff1D h Real.exp x` equals
`Real.exp x * ((Real.cosh h + 2) / 3 - Real.sinh h / h)` for `h ≠ 0`. -/
theorem padeCompactOp_exp_witness {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    padeCompactOp h (deriv Real.exp) x - centeredDiff1D h Real.exp x =
      Real.exp x * ((Real.cosh h + 2) / 3 - Real.sinh h / h) := by
  rw [Real.deriv_exp, padeCompactOp_eq_stencil hh Real.exp x, centeredDiff1D_apply,
    Real.exp_add, Real.exp_sub, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp [hh, Real.exp_ne_zero h]
  ring

/-- Sharpness witness for `padeCompactOp` on `u(t) = t ^ 5` at `x = 0`:
attains the exact Peano-Cauchy constant `(120 / 180) * h ^ 4 = (2 / 3) * h ^ 4 ≠ 0`. -/
theorem padeCompactOp_pow5_witness {h : ℝ} (hh : h ≠ 0) :
    padeCompactOp h (deriv (fun t : ℝ ↦ t ^ 5)) 0 -
        centeredDiff1D h (fun t : ℝ ↦ t ^ 5) 0 = (2 / 3 : ℝ) * h ^ 4 ∧
      (2 / 3 : ℝ) * h ^ 4 ≠ 0 := by
  rw [deriv_monomial_eq']
  simp only [padeCompactOp_apply, centeredDiff1D_apply]
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)⟩
  field_simp [hh]
  ring

/-- Sharpness witness for `compactSecondDeriv` on `u(t) = t ^ 6` at `x = 0`:
attains the exact Peano-Cauchy constant `-(720 / 360) * h ^ 4 = -2 * h ^ 4 ≠ 0`. -/
theorem compactSecondDeriv_pow6_witness {h : ℝ} (hh : h ≠ 0) :
    compactSecondDeriv h (fun t : ℝ ↦ t ^ 6) (deriv (fun t : ℝ ↦ t ^ 6)) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) 0 = -2 * h ^ 4 ∧
      -2 * h ^ 4 ≠ 0 := by
  rw [deriv_monomial_eq', iteratedDeriv_two_monomial_eq']
  simp only [compactSecondDeriv_apply]
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)⟩
  field_simp [hh]
  ring

/-- Sharpness witness for `compactMixedDeriv` on `u(s, t) = s ^ 3 * t ^ 3` at `(0, 0)`:
attains the exact Peano-Cauchy constant `-(36 / 36) * hx ^ 2 * hy ^ 2 = -hx ^ 2 * hy ^ 2 ≠ 0`. -/
theorem compactMixedDeriv_pow3_witness {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    compactMixedDeriv hx hy (fun s t : ℝ ↦ s ^ 3 * t ^ 3)
        (fun s t ↦ 3 * s ^ 2 * t ^ 3) (fun s t ↦ 3 * s ^ 3 * t ^ 2) 0 0 =
      -(hx ^ 2 * hy ^ 2) ∧
      -(hx ^ 2 * hy ^ 2) ≠ 0 := by
  simp only [compactMixedDeriv_apply]
  refine ⟨?_, neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hhx) (pow_ne_zero 2 hhy))⟩
  field_simp [hhx, hhy]
  ring

/-- Sharpness witness for `oneSidedFirstDeriv3` on `u(t) = t ^ 4` at `x = 0`, showing nonzero
`O(h^3)` leading truncation error `6 * h ^ 3`. -/
theorem oneSidedFirstDeriv3_pow4_witness {h : ℝ} (hh : h ≠ 0) :
    oneSidedFirstDeriv3 h (fun t : ℝ ↦ t ^ 4) 0 -
        deriv (fun t : ℝ ↦ t ^ 4) 0 = 6 * h ^ 3 ∧
      6 * h ^ 3 ≠ 0 := by
  rw [deriv_monomial_eq']
  simp only [oneSidedFirstDeriv3_apply]
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 3 hh)⟩
  field_simp [hh]
  ring

/-- Sharpness witness for `oneSidedSecondDeriv3` on `u(t) = t ^ 5` at `x = 0`, showing nonzero
`O(h^3)` leading truncation error `100 * h ^ 3`. -/
theorem oneSidedSecondDeriv3_pow5_witness {h : ℝ} (hh : h ≠ 0) :
    oneSidedSecondDeriv3 h (fun t : ℝ ↦ t ^ 5) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 5) 0 = 100 * h ^ 3 ∧
      100 * h ^ 3 ≠ 0 := by
  rw [iteratedDeriv_two_monomial_eq']
  simp only [oneSidedSecondDeriv3_apply]
  refine ⟨?_, mul_ne_zero (by norm_num) (pow_ne_zero 3 hh)⟩
  field_simp [hh]
  ring

/-- Concrete `N = 3` Padé tridiagonal matrix witness verifying nonsingularity and explicit action on
`![1, 2, 1]`. -/
theorem padeTridiagMatrix_fin3_witness :
    IsUnit (padeTridiagMatrix 3) ∧
      padeTridiagMatrix 3 *ᵥ ![1, 2, 1] = ![1, 5 / 3, 1] := by
  refine ⟨isUnit_padeTridiagMatrix 3, ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end Witnesses

end NumericalAnalysis
