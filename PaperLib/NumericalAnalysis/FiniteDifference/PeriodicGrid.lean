/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Multidimensional Periodic Finite-Difference Grid Operators

Multidimensional periodic finite-difference operators on `(Fin d → ZMod M) → ℝ` (`[NeZero M]`)
embedded in `EuclideanSpace ℝ (Fin d)` with step `h`, proved unconditionally under standard Lean
axioms: grid coordinates and periodic sampling, discrete `L²`/`L∞` norms, summation by parts,
Backward Euler and Crank–Nicolson energy laws, 1D/2D matrix bridges, discrete maximum principle,
unique solvability of `shiftedGridLaplacianLM`, quantitative `O(h²)` Taylor consistency against
`Laplacian.laplacian`, and `ZMod 2`/`ZMod 3` sharpness witnesses.

## Main definitions

* `NumericalAnalysis.PeriodicGrid.gridPoint`, `NumericalAnalysis.PeriodicGrid.sampleGrid`:
  Euclidean grid coordinates and nodal sampling on `(Fin d → ZMod M) → ℝ`.
* `NumericalAnalysis.PeriodicGrid.gridInner`, `NumericalAnalysis.PeriodicGrid.gridL2Norm`,
  `NumericalAnalysis.PeriodicGrid.gridSupNorm`: volume-weighted discrete `L²` inner product,
  `L²` norm, and `L∞` supremum norm.
* `NumericalAnalysis.PeriodicGrid.gridFwdDiff`, `NumericalAnalysis.PeriodicGrid.gridBwdDiff`,
  `NumericalAnalysis.PeriodicGrid.gridLaplacian`: directional forward/backward finite differences
  and the centered `2d`-point periodic discrete Laplacian.
* `NumericalAnalysis.PeriodicGrid.shiftedGridLaplacianLM`: spatially weighted implicit periodic
  elliptic linear map `u ↦ fun i ↦ a i * u i - c i * gridLaplacian h u i`.

## Main results

* `NumericalAnalysis.PeriodicGrid.sampleGrid_add_single`,
  `NumericalAnalysis.PeriodicGrid.sampleGrid_sub_single`: forward and backward `L`-periodic
  sampling shift identities along axis `r`.
* `NumericalAnalysis.PeriodicGrid.abs_gridInner_le`,
  `NumericalAnalysis.PeriodicGrid.gridL2Norm_add_le`,
  `NumericalAnalysis.PeriodicGrid.gridL2Norm_smul`,
  `NumericalAnalysis.PeriodicGrid.gridL2Norm_le_mul_gridSupNorm`,
  `NumericalAnalysis.PeriodicGrid.gridInner_weighted_nonneg`,
  `NumericalAnalysis.PeriodicGrid.gridInner_weighted_le`,
  `NumericalAnalysis.PeriodicGrid.gridSupNorm_le_iff`: discrete Cauchy–Schwarz, `L²`/`L∞` norm
  inequalities, and weighted pairing bounds.
* `NumericalAnalysis.PeriodicGrid.gridLaplacian_eq_sum_bwd_fwd`,
  `NumericalAnalysis.PeriodicGrid.sum_gridLaplacian`,
  `NumericalAnalysis.PeriodicGrid.gridInner_gridLaplacian_eq`,
  `NumericalAnalysis.PeriodicGrid.gridInner_gridLaplacian_comm`,
  `NumericalAnalysis.PeriodicGrid.gridInner_gridLaplacian_self_nonpos`,
  `NumericalAnalysis.PeriodicGrid.backwardEuler_gridLaplacian_energy_le`,
  `NumericalAnalysis.PeriodicGrid.crankNicolson_gridLaplacian_energy_eq`,
  `NumericalAnalysis.PeriodicGrid.gridLaplacian_one_eq_neg_periodicLaplacian_mulVec`,
  `NumericalAnalysis.PeriodicGrid.gridLaplacian_two_eq_neg_periodicLaplacian2D_mulVec`:
  factorization, conservation, summation by parts, energy laws, and 1D/2D matrix bridges.
* `NumericalAnalysis.PeriodicGrid.exists_isMax_grid`,
  `NumericalAnalysis.PeriodicGrid.exists_isMin_grid`,
  `NumericalAnalysis.PeriodicGrid.gridLaplacian_le_zero_of_isMax`,
  `NumericalAnalysis.PeriodicGrid.zero_le_gridLaplacian_of_isMin`,
  `NumericalAnalysis.PeriodicGrid.neighbor_bound_le_gridLaplacian`,
  `NumericalAnalysis.PeriodicGrid.gridLaplacian_le_neighbor_bound`,
  `NumericalAnalysis.PeriodicGrid.shiftedGridLaplacianLM_injective`,
  `NumericalAnalysis.PeriodicGrid.existsUnique_shiftedGridLaplacian`:
  discrete maximum principles, two-sided neighbor bounds, and unique solvability.
* `NumericalAnalysis.PeriodicGrid.abs_centeredSecondDiff_sub_iteratedDeriv_two_le`,
  `NumericalAnalysis.PeriodicGrid.abs_gridLaplacian_sampleGrid_sub_laplacian_le`:
  quantitative `O(h²)` Taylor consistency against `Laplacian.laplacian`.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, doi:10.1137/1.9780898717839.
* K. W. Morton and D. F. Mayers, *Numerical Solution of Partial Differential Equations*, 2nd ed.,
  Cambridge University Press, 2005, doi:10.1017/CBO9780511812248.
* J. Crank and P. Nicolson, *A practical method for numerical evaluation of solutions of partial
  differential equations of the heat-conduction type*, Math. Proc. Cambridge Philos. Soc. **43**
  (1947), 50–67, doi:10.1017/S0305004100023197.
-/

public section

open scoped BigOperators Matrix NNReal

namespace NumericalAnalysis.PeriodicGrid

/-! ### 1. Grid Coordinates and Periodic Sampling -/

section GridCoordinates
variable {d M : ℕ}

/-- Euclidean coordinate point `fun r ↦ h * (i r).val` for periodic grid index `i`. -/
@[expose] def gridPoint (h : ℝ) (i : Fin d → ZMod M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ h * ((i r).val : ℝ))

theorem gridPoint_def (h : ℝ) (i : Fin d → ZMod M) :
    gridPoint h i = WithLp.toLp 2 (fun r ↦ h * ((i r).val : ℝ)) := rfl

@[simp, grind =] theorem gridPoint_apply (h : ℝ) (i : Fin d → ZMod M) (r : Fin d) :
    gridPoint h i r = h * ((i r).val : ℝ) := rfl

@[simp] theorem gridPoint_zero (h : ℝ) : gridPoint h (0 : Fin d → ZMod M) = 0 := by
  ext r; simp [ZMod.val_zero]

/-- Nodal sampling of `u : EuclideanSpace ℝ (Fin d) → ℝ` on the periodic grid of step `h`. -/
@[expose] def sampleGrid (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d → ZMod M) : ℝ :=
  u (gridPoint h i)

theorem sampleGrid_def (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    sampleGrid (M := M) h u = fun i ↦ u (gridPoint h i) := rfl

@[simp, grind =] theorem sampleGrid_apply (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d → ZMod M) : sampleGrid h u i = u (gridPoint h i) := rfl

theorem sampleGrid_const (h c : ℝ) :
    sampleGrid (d := d) (M := M) h (fun _ ↦ c) = fun _ ↦ c := rfl

theorem sampleGrid_add (h : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    sampleGrid (M := M) h (u + v) = sampleGrid h u + sampleGrid h v := rfl

theorem sampleGrid_sub (h : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    sampleGrid (M := M) h (u - v) = sampleGrid h u - sampleGrid h v := rfl

theorem sampleGrid_smul (h c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    sampleGrid (M := M) h (c • u) = c • sampleGrid h u := rfl

private lemma zmod_val_one_of_lt {M : ℕ} (hM : 1 < M) : (1 : ZMod M).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hM]

private lemma mul_step_eq_period [NeZero M] {L h : ℝ} (hh : h = L / (M : ℝ)) :
    (M : ℝ) * h = L := by
  rw [hh, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

private lemma gridPoint_shift_single_eq {d M : ℕ} (h c : ℝ) (i j : Fin d → ZMod M) (r : Fin d)
    (hother : ∀ s ≠ r, j s = i s)
    (hr : h * ((j r).val : ℝ) = h * ((i r).val : ℝ) + c) :
    gridPoint h j = gridPoint h i + c • EuclideanSpace.single r 1 := by
  ext s
  by_cases hsr : s = r
  · subst hsr; simpa using hr
  · simp [hother s hsr, hsr]

/-- Forward periodicity shift identity along axis `r`: for `L`-periodic `u`, `[NeZero M]`, and
`h = L / M`, `sampleGrid h u (i + Pi.single r 1) = u (gridPoint h i + h • single r 1)`. -/
theorem sampleGrid_add_single [NeZero M] {L h : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x (r : Fin d), u (x + L • EuclideanSpace.single r 1) = u x)
    (hh : h = L / (M : ℝ)) (i : Fin d → ZMod M) (r : Fin d) :
    sampleGrid h u (i + Pi.single r 1) = u (gridPoint h i + h • EuclideanSpace.single r 1) := by
  have hMh := mul_step_eq_period (M := M) hh
  rcases eq_or_ne M 1 with rfl | hM1
  · rw [sampleGrid_apply, show i + Pi.single r (1 : ZMod 1) = i from funext fun _ ↦
      Subsingleton.elim _ _, show h = L by simpa using hh, hu]
  · have h1val := zmod_val_one_of_lt (Nat.lt_of_le_of_ne (NeZero.pos M) hM1.symm)
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt (i r))) with hlt | heq
    · have hadd : (i r + 1).val = (i r).val + 1 := by
        rw [ZMod.val_add_of_lt (by rw [h1val]; exact hlt), h1val]
      have hpt : gridPoint h (i + Pi.single r 1) =
          gridPoint h i + h • EuclideanSpace.single r 1 :=
        gridPoint_shift_single_eq h h i (i + Pi.single r 1) r
          (fun s hs ↦ by simp [hs]) (by simp [hadd]; ring)
      rw [sampleGrid_apply, hpt]
    · have hadd : (i r + 1).val = 0 := by
        rw [ZMod.val_add_of_le (by rw [h1val]; omega), h1val]; omega
      have hval_eq : ((i r).val : ℝ) = (M : ℝ) - 1 := by
        have := congrArg (fun n : ℕ ↦ (n : ℝ)) heq; push_cast at this; linarith
      have hpt : gridPoint h i + h • EuclideanSpace.single r 1 =
          gridPoint h (i + Pi.single r 1) + L • EuclideanSpace.single r 1 := by
        have hstep := gridPoint_shift_single_eq h (L - h) (i + Pi.single r 1) i r
          (fun s hs ↦ by simp [hs]) (by simp [hadd, hval_eq, ← hMh]; ring)
        rw [hstep, sub_smul]; abel
      rw [sampleGrid_apply, hpt, hu]

/-- Backward periodicity shift identity along axis `r`: for `L`-periodic `u`, `[NeZero M]`, and
`h = L / M`, `sampleGrid h u (i - Pi.single r 1) = u (gridPoint h i - h • single r 1)`. -/
theorem sampleGrid_sub_single [NeZero M] {L h : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x (r : Fin d), u (x + L • EuclideanSpace.single r 1) = u x)
    (hh : h = L / (M : ℝ)) (i : Fin d → ZMod M) (r : Fin d) :
    sampleGrid h u (i - Pi.single r 1) = u (gridPoint h i - h • EuclideanSpace.single r 1) := by
  have hMh := mul_step_eq_period (M := M) hh
  rcases eq_or_ne M 1 with rfl | hM1
  · rw [sampleGrid_apply, show i - Pi.single r (1 : ZMod 1) = i from funext fun _ ↦
      Subsingleton.elim _ _, show h = L by simpa using hh]
    exact (congrArg u (sub_add_cancel (gridPoint L i) (L • EuclideanSpace.single r 1)).symm).trans
      (hu (gridPoint L i - L • EuclideanSpace.single r 1) r)
  · have h1val := zmod_val_one_of_lt (Nat.lt_of_le_of_ne (NeZero.pos M) hM1.symm)
    by_cases hir : i r = 0
    · have h1ne : (1 : ZMod M) ≠ 0 := fun h0 ↦ by
        have := congrArg ZMod.val h0; rw [h1val, ZMod.val_zero] at this; omega
      have hsub : ((-1 : ZMod M)).val = M - 1 := by rw [ZMod.neg_val, ite_eq_right h1ne, h1val]
      have hpt : gridPoint h (i - Pi.single r 1) =
          gridPoint h i + (L - h) • EuclideanSpace.single r 1 :=
        gridPoint_shift_single_eq h (L - h) i (i - Pi.single r 1) r
          (fun s hs ↦ by simp [hs])
          (by simp [hir, ZMod.val_zero, hsub, Nat.cast_sub (NeZero.pos M), ← hMh]; ring)
      have hpt' : gridPoint h (i - Pi.single r 1) =
          (gridPoint h i - h • EuclideanSpace.single r 1) + L • EuclideanSpace.single r 1 := by
        rw [hpt, sub_smul]; abel
      rw [sampleGrid_apply, hpt', hu]
    · have hpos : (1 : ZMod M).val ≤ (i r).val := by rw [h1val]; exact ZMod.val_pos.mpr hir
      have hsub : (i r - 1).val = (i r).val - 1 := by rw [ZMod.val_sub hpos, h1val]
      have hpt : gridPoint h (i - Pi.single r 1) =
          gridPoint h i + (-h) • EuclideanSpace.single r 1 :=
        gridPoint_shift_single_eq h (-h) i (i - Pi.single r 1) r
          (fun s hs ↦ by simp [hs])
          (by simp [hsub, Nat.cast_sub (by rw [← h1val]; exact hpos : 1 ≤ (i r).val)]; ring)
      rw [sampleGrid_apply, hpt, neg_smul, ← sub_eq_add_neg]

end GridCoordinates

/-! ### 2. Discrete `L²` Inner Product, `L²` Norm, and `L∞` Norm -/

section GridNorms
variable {d M : ℕ} [NeZero M]

/-- Discrete `L²` inner product `h ^ d * ∑ i, v i * w i` on `(Fin d → ZMod M) → ℝ`. -/
@[expose] def gridInner (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) : ℝ :=
  h ^ d * ∑ i : Fin d → ZMod M, v i * w i

theorem gridInner_def (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h v w = h ^ d * ∑ i : Fin d → ZMod M, v i * w i := rfl

@[simp, grind =] theorem gridInner_apply (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h v w = h ^ d * ∑ i : Fin d → ZMod M, v i * w i := rfl

theorem gridInner_comm (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h v w = gridInner h w v := by
  simp only [gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem gridInner_self_nonneg {h : ℝ} (hh : 0 ≤ h) (v : (Fin d → ZMod M) → ℝ) :
    0 ≤ gridInner h v v :=
  mul_nonneg (pow_nonneg hh d) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

theorem gridInner_zero_left (h : ℝ) (w : (Fin d → ZMod M) → ℝ) : gridInner h 0 w = 0 := by simp

theorem gridInner_zero_right (h : ℝ) (v : (Fin d → ZMod M) → ℝ) : gridInner h v 0 = 0 := by simp

theorem gridInner_add_left (h : ℝ) (v₁ v₂ w : (Fin d → ZMod M) → ℝ) :
    gridInner h (v₁ + v₂) w = gridInner h v₁ w + gridInner h v₂ w := by
  simp only [gridInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem gridInner_add_right (h : ℝ) (v w₁ w₂ : (Fin d → ZMod M) → ℝ) :
    gridInner h v (w₁ + w₂) = gridInner h v w₁ + gridInner h v w₂ := by
  simp only [gridInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem gridInner_neg_left (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h (-v) w = -gridInner h v w := by simp [gridInner_apply]

theorem gridInner_neg_right (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h v (-w) = -gridInner h v w := by simp [gridInner_apply]

theorem gridInner_sub_left (h : ℝ) (v₁ v₂ w : (Fin d → ZMod M) → ℝ) :
    gridInner h (v₁ - v₂) w = gridInner h v₁ w - gridInner h v₂ w := by
  simp only [sub_eq_add_neg, gridInner_add_left, gridInner_neg_left]

theorem gridInner_sub_right (h : ℝ) (v w₁ w₂ : (Fin d → ZMod M) → ℝ) :
    gridInner h v (w₁ - w₂) = gridInner h v w₁ - gridInner h v w₂ := by
  simp only [sub_eq_add_neg, gridInner_add_right, gridInner_neg_right]

theorem gridInner_smul_left (h c : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h (c • v) w = c * gridInner h v w := by
  simp only [gridInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem gridInner_smul_right (h c : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h v (c • w) = c * gridInner h v w := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

/-- Nonnegativity of a nonnegative-coefficient weighted discrete `L²` pairing. -/
theorem gridInner_weighted_nonneg {h : ℝ} {c v : (Fin d → ZMod M) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : 0 ≤ h) : 0 ≤ gridInner h (fun i ↦ c i * v i) v := by
  rw [gridInner_apply]; exact mul_nonneg (pow_nonneg hh d)
    (Finset.sum_nonneg fun i _ ↦ by rw [mul_assoc]; exact mul_nonneg (hc i) (mul_self_nonneg _))

/-- Upper bound for a bounded-coefficient weighted discrete `L²` pairing. -/
theorem gridInner_weighted_le {h K : ℝ} {c v : (Fin d → ZMod M) → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ K) (hh : 0 ≤ h) :
    gridInner h (fun i ↦ c i * v i) v ≤ K * gridInner h v v := by
  rw [gridInner_apply, gridInner_apply, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh d)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hc i).2 (mul_self_nonneg _)

/-- Discrete `L²` norm `√(gridInner h v v)` on `(Fin d → ZMod M) → ℝ`. -/
@[expose] noncomputable def gridL2Norm (h : ℝ) (v : (Fin d → ZMod M) → ℝ) : ℝ :=
  Real.sqrt (gridInner h v v)

theorem gridL2Norm_def (h : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h v = Real.sqrt (gridInner h v v) := rfl

@[simp, grind =] theorem gridL2Norm_apply (h : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h v = Real.sqrt (gridInner h v v) := rfl

theorem gridL2Norm_nonneg (h : ℝ) (v : (Fin d → ZMod M) → ℝ) : 0 ≤ gridL2Norm h v :=
  Real.sqrt_nonneg _

theorem gridL2Norm_zero (h : ℝ) : gridL2Norm (d := d) (M := M) h 0 = 0 := by simp

theorem gridL2Norm_sq {h : ℝ} (hh : 0 ≤ h) (v : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h v ^ 2 = gridInner h v v := Real.sq_sqrt (gridInner_self_nonneg hh v)

/-- Discrete Cauchy–Schwarz inequality for `gridInner` and `gridL2Norm`. -/
theorem abs_gridInner_le {h : ℝ} (hh : 0 ≤ h) (v w : (Fin d → ZMod M) → ℝ) :
    |gridInner h v w| ≤ gridL2Norm h v * gridL2Norm h w := by
  have hsq : gridInner h v w ^ 2 ≤ (gridL2Norm h v * gridL2Norm h w) ^ 2 := by
    rw [mul_pow, gridL2Norm_sq hh, gridL2Norm_sq hh, gridInner_apply, gridInner_apply,
      gridInner_apply, mul_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w)
      (sq_nonneg (h ^ d))).trans_eq (by simp_rw [sq]; ring)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (gridL2Norm_nonneg h v)
    (gridL2Norm_nonneg h w)))

/-- Triangle inequality for `gridL2Norm` when `0 ≤ h`. -/
theorem gridL2Norm_add_le {h : ℝ} (hh : 0 ≤ h) (v w : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h (v + w) ≤ gridL2Norm h v + gridL2Norm h w := by
  have hcross := (le_abs_self _).trans (abs_gridInner_le hh v w)
  have hsq : gridInner h (v + w) (v + w) ≤ (gridL2Norm h v + gridL2Norm h w) ^ 2 := by
    rw [gridInner_add_left, gridInner_add_right, gridInner_add_right, gridInner_comm h w v,
      ← gridL2Norm_sq hh v, ← gridL2Norm_sq hh w, add_sq]; linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (gridL2Norm_nonneg h v) (gridL2Norm_nonneg h w)))

/-- Absolute homogeneity of `gridL2Norm` under scalar multiplication. -/
theorem gridL2Norm_smul (h c : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h (c • v) = |c| * gridL2Norm h v := by
  rw [gridL2Norm_apply, gridInner_smul_left, gridInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, gridL2Norm_apply]

/-- Discrete `L∞` (supremum) norm `sup_i |v i|` on `(Fin d → ZMod M) → ℝ`. -/
@[expose] def gridSupNorm (v : (Fin d → ZMod M) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|)

theorem gridSupNorm_def (v : (Fin d → ZMod M) → ℝ) :
    gridSupNorm v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := rfl

@[simp, grind =] theorem gridSupNorm_apply (v : (Fin d → ZMod M) → ℝ) :
    gridSupNorm v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := rfl

/-- Pointwise domination by `gridSupNorm`: `|v i| ≤ gridSupNorm v` for every node `i`. -/
theorem abs_le_gridSupNorm (v : (Fin d → ZMod M) → ℝ) (i : Fin d → ZMod M) :
    |v i| ≤ gridSupNorm v := Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)

theorem gridSupNorm_nonneg (v : (Fin d → ZMod M) → ℝ) : 0 ≤ gridSupNorm v :=
  (abs_nonneg (v 0)).trans (abs_le_gridSupNorm v 0)

theorem gridSupNorm_zero : gridSupNorm (0 : (Fin d → ZMod M) → ℝ) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (gridSupNorm_nonneg 0)

theorem gridSupNorm_const (c : ℝ) : gridSupNorm (fun _ : Fin d → ZMod M ↦ c) = |c| :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (abs_le_gridSupNorm (fun _ : Fin d → ZMod M ↦ c) 0)

/-- Uniform characterization of `gridSupNorm v ≤ C` as pointwise `∀ i, |v i| ≤ C`. -/
theorem gridSupNorm_le_iff (v : (Fin d → ZMod M) → ℝ) (C : ℝ) :
    gridSupNorm v ≤ C ↔ ∀ i, |v i| ≤ C := by
  simp only [gridSupNorm_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Triangle inequality for `gridSupNorm`. -/
theorem gridSupNorm_add_le (v w : (Fin d → ZMod M) → ℝ) :
    gridSupNorm (v + w) ≤ gridSupNorm v + gridSupNorm w :=
  (gridSupNorm_le_iff _ _).mpr fun i ↦
    (abs_add_le (v i) (w i)).trans (add_le_add (abs_le_gridSupNorm v i) (abs_le_gridSupNorm w i))

/-- Difference triangle inequality for `gridSupNorm`. -/
theorem gridSupNorm_sub_le (v w : (Fin d → ZMod M) → ℝ) :
    gridSupNorm (v - w) ≤ gridSupNorm v + gridSupNorm w :=
  (gridSupNorm_le_iff _ _).mpr fun i ↦
    (abs_sub (v i) (w i)).trans (add_le_add (abs_le_gridSupNorm v i) (abs_le_gridSupNorm w i))

/-- Absolute homogeneity of `gridSupNorm` under scalar multiplication. -/
theorem gridSupNorm_smul (c : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridSupNorm (c • v) = |c| * gridSupNorm v := by
  refine le_antisymm ((gridSupNorm_le_iff _ _).mpr fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]; gcongr; exact abs_le_gridSupNorm v i) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hpos : 0 < |c| := abs_pos.mpr hc
    rw [← le_div_iff₀' hpos, gridSupNorm_le_iff]
    exact fun i ↦ by rw [le_div_iff₀' hpos, ← abs_mul]; exact abs_le_gridSupNorm (c • v) i

/-- Discrete `L²`–`L∞` norm bound: for `0 ≤ h`, `gridL2Norm h v ≤ √((M * h)^d) * gridSupNorm v`. -/
theorem gridL2Norm_le_mul_gridSupNorm {h : ℝ} (hh : 0 ≤ h) (v : (Fin d → ZMod M) → ℝ) :
    gridL2Norm h v ≤ Real.sqrt ((M * h) ^ d) * gridSupNorm v := by
  have hsum : ∑ i : Fin d → ZMod M, v i * v i ≤ (M : ℝ) ^ d * gridSupNorm v ^ 2 := by
    calc ∑ i : Fin d → ZMod M, v i * v i
        ≤ ∑ _i : Fin d → ZMod M, gridSupNorm v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_gridSupNorm v i) 2
      _ = (M : ℝ) ^ d * gridSupNorm v ^ 2 := by simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
  have hinner : gridInner h v v ≤ (M * h) ^ d * gridSupNorm v ^ 2 := by
    rw [gridInner_apply, mul_pow]
    exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hh d)).trans_eq (by ring)
  exact (Real.sqrt_le_sqrt hinner).trans_eq (by
    rw [Real.sqrt_mul (pow_nonneg (mul_nonneg (Nat.cast_nonneg M) hh) d),
      Real.sqrt_sq (gridSupNorm_nonneg v)])

end GridNorms

/-! ### 3. Finite-Difference Operators, Discrete Laplacian, and Matrix Bridges -/

section GridOperators

section Pointwise
variable {d M : ℕ}

/-- Forward finite difference in direction `r`: `(v (i + Pi.single r 1) - v i) / h`. -/
@[expose] noncomputable def gridFwdDiff (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : ℝ := (v (i + Pi.single r 1) - v i) / h

theorem gridFwdDiff_def (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridFwdDiff h r v = fun i ↦ (v (i + Pi.single r 1) - v i) / h := rfl

@[simp, grind =] theorem gridFwdDiff_apply (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : gridFwdDiff h r v i = (v (i + Pi.single r 1) - v i) / h := rfl

/-- Backward finite difference in direction `r`: `(v i - v (i - Pi.single r 1)) / h`. -/
@[expose] noncomputable def gridBwdDiff (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : ℝ := (v i - v (i - Pi.single r 1)) / h

theorem gridBwdDiff_def (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridBwdDiff h r v = fun i ↦ (v i - v (i - Pi.single r 1)) / h := rfl

@[simp, grind =] theorem gridBwdDiff_apply (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : gridBwdDiff h r v i = (v i - v (i - Pi.single r 1)) / h := rfl

/-- Multidimensional centered periodic discrete Laplacian on `(Fin d → ZMod M) → ℝ`. -/
@[expose] noncomputable def gridLaplacian (h : ℝ) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : ℝ :=
  h⁻¹ ^ 2 * ∑ r : Fin d, (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1))

theorem gridLaplacian_def (h : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridLaplacian h v = fun i ↦
      h⁻¹ ^ 2 * ∑ r : Fin d, (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1)) := rfl

@[simp, grind =] theorem gridLaplacian_apply (h : ℝ) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) : gridLaplacian h v i =
      h⁻¹ ^ 2 * ∑ r : Fin d, (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1)) := rfl

theorem gridFwdDiff_add (h : ℝ) (r : Fin d) (v w : (Fin d → ZMod M) → ℝ) :
    gridFwdDiff h r (v + w) = gridFwdDiff h r v + gridFwdDiff h r w := by
  ext i; simp only [gridFwdDiff_apply, Pi.add_apply]; ring

theorem gridFwdDiff_sub (h : ℝ) (r : Fin d) (v w : (Fin d → ZMod M) → ℝ) :
    gridFwdDiff h r (v - w) = gridFwdDiff h r v - gridFwdDiff h r w := by
  ext i; simp only [gridFwdDiff_apply, Pi.sub_apply]; ring

theorem gridFwdDiff_smul (h c : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridFwdDiff h r (c • v) = c • gridFwdDiff h r v := by
  ext i; simp only [gridFwdDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem gridFwdDiff_neg (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridFwdDiff h r (-v) = -gridFwdDiff h r v := by
  ext i; simp only [gridFwdDiff_apply, Pi.neg_apply]; ring

theorem gridFwdDiff_const (h c : ℝ) (r : Fin d) :
    gridFwdDiff (d := d) (M := M) h r (fun _ ↦ c) = 0 := by ext i; simp

theorem gridBwdDiff_add (h : ℝ) (r : Fin d) (v w : (Fin d → ZMod M) → ℝ) :
    gridBwdDiff h r (v + w) = gridBwdDiff h r v + gridBwdDiff h r w := by
  ext i; simp only [gridBwdDiff_apply, Pi.add_apply]; ring

theorem gridBwdDiff_sub (h : ℝ) (r : Fin d) (v w : (Fin d → ZMod M) → ℝ) :
    gridBwdDiff h r (v - w) = gridBwdDiff h r v - gridBwdDiff h r w := by
  ext i; simp only [gridBwdDiff_apply, Pi.sub_apply]; ring

theorem gridBwdDiff_smul (h c : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridBwdDiff h r (c • v) = c • gridBwdDiff h r v := by
  ext i; simp only [gridBwdDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem gridBwdDiff_neg (h : ℝ) (r : Fin d) (v : (Fin d → ZMod M) → ℝ) :
    gridBwdDiff h r (-v) = -gridBwdDiff h r v := by
  ext i; simp only [gridBwdDiff_apply, Pi.neg_apply]; ring

theorem gridBwdDiff_const (h c : ℝ) (r : Fin d) :
    gridBwdDiff (d := d) (M := M) h r (fun _ ↦ c) = 0 := by ext i; simp

theorem gridLaplacian_add (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridLaplacian h (v + w) = gridLaplacian h v + gridLaplacian h w := by
  ext i; simp only [gridLaplacian_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem gridLaplacian_sub (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridLaplacian h (v - w) = gridLaplacian h v - gridLaplacian h w := by
  ext i; simp only [gridLaplacian_apply, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem gridLaplacian_smul (h c : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridLaplacian h (c • v) = c • gridLaplacian h v := by
  ext i; simp only [gridLaplacian_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem gridLaplacian_neg (h : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    gridLaplacian h (-v) = -gridLaplacian h v := by
  simpa only [neg_one_smul] using gridLaplacian_smul h (-1) v

theorem gridLaplacian_const (h c : ℝ) :
    gridLaplacian (d := d) (M := M) h (fun _ ↦ c) = 0 := by
  ext i; simp only [gridLaplacian_apply, Pi.zero_apply]
  rw [Finset.sum_eq_zero (fun _ _ ↦ by ring), mul_zero]

/-- Backward-forward factorization
`gridLaplacian h v i = ∑ r, gridBwdDiff h r (gridFwdDiff h r v) i`. -/
theorem gridLaplacian_eq_sum_bwd_fwd (h : ℝ) (v : (Fin d → ZMod M) → ℝ) (i : Fin d → ZMod M) :
    gridLaplacian h v i = ∑ r : Fin d, gridBwdDiff h r (gridFwdDiff h r v) i := by
  rw [gridLaplacian_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [gridBwdDiff_apply, gridFwdDiff_apply, sub_add_cancel, div_eq_mul_inv]; ring

end Pointwise

section EnergyAndBridges
variable {d M : ℕ} [NeZero M]

/-- Discrete conservation law: the periodic grid Laplacian sums to zero over the torus. -/
theorem sum_gridLaplacian (h : ℝ) (v : (Fin d → ZMod M) → ℝ) :
    ∑ i : Fin d → ZMod M, gridLaplacian h v i = 0 := by
  simp_rw [gridLaplacian_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
  have h1 : ∑ i : Fin d → ZMod M, v (i + Pi.single r 1) = ∑ i : Fin d → ZMod M, v i := by
    simpa using Equiv.sum_comp (Equiv.addRight (Pi.single r (1 : ZMod M))) v
  have h2 : ∑ i : Fin d → ZMod M, v (i - Pi.single r 1) = ∑ i : Fin d → ZMod M, v i := by
    simpa using Equiv.sum_comp (Equiv.subRight (Pi.single r (1 : ZMod M))) v
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring

/-- Discrete summation by parts on the multidimensional periodic torus:
`gridInner h (gridLaplacian h v) w = - ∑ r, gridInner h (gridFwdDiff h r v) (gridFwdDiff h r w)`. -/
theorem gridInner_gridLaplacian_eq {h : ℝ} (hh : h ≠ 0) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h (gridLaplacian h v) w =
      -∑ r : Fin d, gridInner h (gridFwdDiff h r v) (gridFwdDiff h r w) := by
  -- Step 1: Establish 1D periodic summation by parts along each coordinate direction `r`.
  have hsum : ∀ r : Fin d,
      ∑ i : Fin d → ZMod M, (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1)) * w i =
      -∑ i : Fin d → ZMod M, (v (i + Pi.single r 1) - v i) * (w (i + Pi.single r 1) - w i) := by
    intro r
    have h1 : ∑ i : Fin d → ZMod M, v (i - Pi.single r 1) * w i =
        ∑ i : Fin d → ZMod M, v i * w (i + Pi.single r 1) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single r (1 : ZMod M)))
        (fun i ↦ v (i - Pi.single r 1) * w i)).symm.trans (Finset.sum_congr rfl fun i _ ↦ by
          change v (i + Pi.single r 1 - Pi.single r 1) * w (i + Pi.single r 1) = _
          rw [add_sub_cancel_right])
    have hsq1 : ∑ i : Fin d → ZMod M, v (i + Pi.single r 1) * w (i + Pi.single r 1) =
        ∑ i : Fin d → ZMod M, v i * w i := by
      simpa using Equiv.sum_comp (Equiv.addRight (Pi.single r (1 : ZMod M))) (fun i ↦ v i * w i)
    have hA : ∑ i : Fin d → ZMod M,
        (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1)) * w i =
        (∑ i, v (i + Pi.single r 1) * w i) - 2 * (∑ i, v i * w i) +
          (∑ i, v i * w (i + Pi.single r 1)) := by
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, h1]
    have hB : ∑ i : Fin d → ZMod M,
        (v (i + Pi.single r 1) - v i) * (w (i + Pi.single r 1) - w i) =
        2 * (∑ i, v i * w i) - (∑ i, v (i + Pi.single r 1) * w i) -
          (∑ i, v i * w (i + Pi.single r 1)) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, hsq1]; ring
    linarith
  -- Step 2: Sum over directions `r` and rescale by `h ^ d * h⁻¹ ^ 2`.
  calc gridInner h (gridLaplacian h v) w
      = ∑ r : Fin d, h ^ d * (h⁻¹ ^ 2 * ∑ i : Fin d → ZMod M,
          (v (i + Pi.single r 1) - 2 * v i + v (i - Pi.single r 1)) * w i) := by
        simp only [gridInner_apply, gridLaplacian_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -∑ r : Fin d, h ^ d * ∑ i : Fin d → ZMod M,
          h⁻¹ ^ 2 * ((v (i + Pi.single r 1) - v i) * (w (i + Pi.single r 1) - w i)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hsum r, ← Finset.mul_sum]; ring
    _ = -∑ r : Fin d, gridInner h (gridFwdDiff h r v) (gridFwdDiff h r w) := by
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [gridInner_apply, gridFwdDiff_apply, div_eq_mul_inv]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hh]

/-- Symmetry of the discrete Laplacian with respect to `gridInner`. -/
theorem gridInner_gridLaplacian_comm (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    gridInner h (gridLaplacian h v) w = gridInner h v (gridLaplacian h w) := by
  by_cases hh : h = 0
  · subst hh; rcases Nat.eq_zero_or_pos d with rfl | hd
    exacts [by simp, by simp [zero_pow hd.ne']]
  · rw [gridInner_gridLaplacian_eq hh, gridInner_comm, gridInner_gridLaplacian_eq hh]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ gridInner_comm h _ _

/-- Negative semidefiniteness of `gridLaplacian` with respect to `gridInner` for `0 ≤ h`. -/
theorem gridInner_gridLaplacian_self_nonpos {h : ℝ} (hh : 0 ≤ h) (v : (Fin d → ZMod M) → ℝ) :
    gridInner h (gridLaplacian h v) v ≤ 0 := by
  by_cases h0 : h = 0
  · subst h0; rcases Nat.eq_zero_or_pos d with rfl | hd
    exacts [by simp, by simp [zero_pow hd.ne']]
  · rw [gridInner_gridLaplacian_eq h0, neg_nonpos]
    exact Finset.sum_nonneg fun r _ ↦ gridInner_self_nonneg hh _

/-- Backward Euler discrete Dirichlet energy inequality: for `0 ≤ h`,
`-(1 / 2) ⟨Δ_h v, v⟩ + (1 / 2) ⟨Δ_h w, w⟩ ≤ -⟨Δ_h v, v - w⟩`. -/
theorem backwardEuler_gridLaplacian_energy_le {h : ℝ} (hh : 0 ≤ h)
    (v w : (Fin d → ZMod M) → ℝ) :
    -(1 / 2 : ℝ) * gridInner h (gridLaplacian h v) v +
        (1 / 2 : ℝ) * gridInner h (gridLaplacian h w) w ≤
      -gridInner h (gridLaplacian h v) (v - w) := by
  have hdiff := gridInner_gridLaplacian_self_nonpos hh (v - w)
  rw [gridLaplacian_sub, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_gridLaplacian_comm h w v, gridInner_comm h w (gridLaplacian h v)] at hdiff
  rw [gridInner_sub_right]; linarith

/-- Exact Crank–Nicolson discrete Dirichlet energy identity:
`-⟨Δ_h ((v + w) / 2), v - w⟩ = -(1 / 2) ⟨Δ_h v, v⟩ + (1 / 2) ⟨Δ_h w, w⟩`. -/
theorem crankNicolson_gridLaplacian_energy_eq (h : ℝ) (v w : (Fin d → ZMod M) → ℝ) :
    -gridInner h (gridLaplacian h (fun i ↦ (v i + w i) / 2)) (v - w) =
      -(1 / 2 : ℝ) * gridInner h (gridLaplacian h v) v +
        (1 / 2 : ℝ) * gridInner h (gridLaplacian h w) w := by
  have hmid : (fun i ↦ (v i + w i) / 2) = (1 / 2 : ℝ) • (v + w) := funext fun i ↦ by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [hmid, gridLaplacian_smul, gridLaplacian_add, gridInner_smul_left, gridInner_add_left,
    gridInner_sub_right, gridInner_sub_right, gridInner_gridLaplacian_comm h w v,
    gridInner_comm h w (gridLaplacian h v)]; ring

/-- 1D bridge: `gridFwdDiff` equals `h⁻¹ * (Matrix.periodicDiffMatrix M *ᵥ x)`. -/
theorem gridFwdDiff_one_eq_periodicDiffMatrix_mulVec (h : ℝ) (x : ZMod M → ℝ) (k : ZMod M) :
    gridFwdDiff h 0 (fun i : Fin 1 → ZMod M ↦ x (i 0)) (fun _ ↦ k) =
      h⁻¹ * (Matrix.periodicDiffMatrix M *ᵥ x) k := by
  rw [gridFwdDiff_apply, Matrix.periodicDiffMatrix_mulVec]; simp [div_eq_mul_inv, mul_comm]

/-- 1D bridge: `gridLaplacian` equals `-h⁻¹ ^ 2 * (Matrix.periodicLaplacian M *ᵥ x)`. -/
theorem gridLaplacian_one_eq_neg_periodicLaplacian_mulVec (h : ℝ) (x : ZMod M → ℝ) (k : ZMod M) :
    gridLaplacian h (fun i : Fin 1 → ZMod M ↦ x (i 0)) (fun _ ↦ k) =
      -(h⁻¹ ^ 2) * (Matrix.periodicLaplacian M *ᵥ x) k := by
  rw [gridLaplacian_apply, Fin.sum_univ_one, Matrix.periodicLaplacian_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; ring

/-- 1D inner-product bridge: `gridInner` on `Fin 1 → ZMod M` equals `h * dotProduct x y`. -/
theorem gridInner_one_eq_dotProduct (h : ℝ) (x y : ZMod M → ℝ) :
    gridInner h (fun i : Fin 1 → ZMod M ↦ x (i 0)) (fun i : Fin 1 → ZMod M ↦ y (i 0)) =
      h * dotProduct x y := by
  rw [gridInner_apply, pow_one, dotProduct]
  exact congrArg (h * ·) (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod M)) _ _ fun _ ↦ rfl)

/-- 2D bridge in coordinate `0`: `gridFwdDiff h 0` equals `h⁻¹ * (periodicDiffY M *ᵥ u)`. -/
theorem gridFwdDiff_two_zero_eq_periodicDiffY_mulVec (h : ℝ)
    (u : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    gridFwdDiff h 0 (fun p : Fin 2 → ZMod M ↦ u (p 0, p 1)) ![i, j] =
      h⁻¹ * (Matrix.periodicDiffY M *ᵥ u) (i, j) := by
  rw [gridFwdDiff_apply, Matrix.periodicDiffY_mulVec]; simp [div_eq_mul_inv, mul_comm]

/-- 2D bridge in coordinate `1`: `gridFwdDiff h 1` equals `h⁻¹ * (periodicDiffX M *ᵥ u)`. -/
theorem gridFwdDiff_two_one_eq_periodicDiffX_mulVec (h : ℝ)
    (u : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    gridFwdDiff h 1 (fun p : Fin 2 → ZMod M ↦ u (p 0, p 1)) ![i, j] =
      h⁻¹ * (Matrix.periodicDiffX M *ᵥ u) (i, j) := by
  rw [gridFwdDiff_apply, Matrix.periodicDiffX_mulVec]; simp [div_eq_mul_inv, mul_comm]

/-- 2D bridge: `gridLaplacian` equals `-h⁻¹ ^ 2 * (Matrix.periodicLaplacian2D M *ᵥ u)`. -/
theorem gridLaplacian_two_eq_neg_periodicLaplacian2D_mulVec (h : ℝ)
    (u : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    gridLaplacian h (fun p : Fin 2 → ZMod M ↦ u (p 0, p 1)) ![i, j] =
      -(h⁻¹ ^ 2) * (Matrix.periodicLaplacian2D M *ᵥ u) (i, j) := by
  rw [gridLaplacian_apply, Fin.sum_univ_two, Matrix.periodicLaplacian2D_mulVec]
  simp only [Fin.isValue, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, sub_zero]; ring

/-- 2D inner-product bridge: `gridInner` on `Fin 2 → ZMod M` equals `h ^ 2 * dotProduct u w`. -/
theorem gridInner_two_eq_dotProduct (h : ℝ) (u w : ZMod M × ZMod M → ℝ) :
    gridInner h (fun p : Fin 2 → ZMod M ↦ u (p 0, p 1))
        (fun p : Fin 2 → ZMod M ↦ w (p 0, p 1)) = h ^ 2 * dotProduct u w := by
  rw [gridInner_apply, dotProduct]
  exact congrArg (h ^ 2 * ·) (Fintype.sum_equiv (finTwoArrowEquiv (ZMod M)) _ _ fun _ ↦ rfl)

end EnergyAndBridges

end GridOperators

/-! ### 4. Discrete Maximum Principle and Unique Solvability -/

section MaximumPrinciple

section SignPrinciples
variable {d M : ℕ}

/-- Discrete maximum principle: at a global maximizer `i₀` of `v`, `gridLaplacian h v i₀ ≤ 0`. -/
theorem gridLaplacian_le_zero_of_isMax (h : ℝ) {v : (Fin d → ZMod M) → ℝ}
    {i₀ : Fin d → ZMod M} (hi₀ : ∀ i, v i ≤ v i₀) : gridLaplacian h v i₀ ≤ 0 := by
  rw [gridLaplacian_apply]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Finset.sum_nonpos fun r _ ↦ ?_)
  linarith [hi₀ (i₀ + Pi.single r 1), hi₀ (i₀ - Pi.single r 1)]

/-- Discrete minimum principle: at a global minimizer `i₀` of `v`, `0 ≤ gridLaplacian h v i₀`. -/
theorem zero_le_gridLaplacian_of_isMin (h : ℝ) {v : (Fin d → ZMod M) → ℝ}
    {i₀ : Fin d → ZMod M} (hi₀ : ∀ i, v i₀ ≤ v i) : 0 ≤ gridLaplacian h v i₀ := by
  have hmax := gridLaplacian_le_zero_of_isMax h (v := -v) fun i ↦ neg_le_neg (hi₀ i)
  rwa [gridLaplacian_neg, Pi.neg_apply, neg_nonpos] at hmax

/-- Spatially weighted implicit periodic elliptic linear operator
`u ↦ fun i ↦ a i * u i - c i * gridLaplacian h u i`. -/
@[expose] noncomputable def shiftedGridLaplacianLM (h : ℝ) (a c : (Fin d → ZMod M) → ℝ) :
    ((Fin d → ZMod M) → ℝ) →ₗ[ℝ] ((Fin d → ZMod M) → ℝ) where
  toFun u i := a i * u i - c i * gridLaplacian h u i
  map_add' u v := by ext i; simp only [gridLaplacian_add, Pi.add_apply]; ring
  map_smul' r u := by
    ext i; simp only [gridLaplacian_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem shiftedGridLaplacianLM_def (h : ℝ) (a c : (Fin d → ZMod M) → ℝ) :
    (shiftedGridLaplacianLM h a c : ((Fin d → ZMod M) → ℝ) → ((Fin d → ZMod M) → ℝ)) =
      fun u i ↦ a i * u i - c i * gridLaplacian h u i := rfl

@[simp, grind =] theorem shiftedGridLaplacianLM_apply (h : ℝ) (a c u : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) :
    shiftedGridLaplacianLM h a c u i = a i * u i - c i * gridLaplacian h u i := rfl

end SignPrinciples

section FiniteGrid
variable {d M : ℕ} [NeZero M]

/-- Every function on the finite periodic grid attains a global maximum. -/
theorem exists_isMax_grid (v : (Fin d → ZMod M) → ℝ) :
    ∃ i₀ : Fin d → ZMod M, ∀ i : Fin d → ZMod M, v i ≤ v i₀ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- Every function on the finite periodic grid attains a global minimum. -/
theorem exists_isMin_grid (v : (Fin d → ZMod M) → ℝ) :
    ∃ i₀ : Fin d → ZMod M, ∀ i : Fin d → ZMod M, v i₀ ≤ v i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- Lower neighbor bound: `-(2 * d * h⁻¹ ^ 2) * (gridSupNorm v + v i) ≤ gridLaplacian h v i`. -/
theorem neighbor_bound_le_gridLaplacian (h : ℝ) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) :
    -(2 * (d : ℝ) * h⁻¹ ^ 2) * (gridSupNorm v + v i) ≤ gridLaplacian h v i := by
  rw [gridLaplacian_apply, show -(2 * (d : ℝ) * h⁻¹ ^ 2) * (gridSupNorm v + v i) =
    h⁻¹ ^ 2 * ∑ _r : Fin d, (-2 * (gridSupNorm v + v i)) by simp; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (sq_nonneg _)
  linarith [neg_le_of_abs_le (abs_le_gridSupNorm v (i + Pi.single r 1)),
    neg_le_of_abs_le (abs_le_gridSupNorm v (i - Pi.single r 1))]

/-- Upper neighbor bound: `gridLaplacian h v i ≤ (2 * d * h⁻¹ ^ 2) * (gridSupNorm v - v i)`. -/
theorem gridLaplacian_le_neighbor_bound (h : ℝ) (v : (Fin d → ZMod M) → ℝ)
    (i : Fin d → ZMod M) :
    gridLaplacian h v i ≤ (2 * (d : ℝ) * h⁻¹ ^ 2) * (gridSupNorm v - v i) := by
  rw [gridLaplacian_apply, show (2 * (d : ℝ) * h⁻¹ ^ 2) * (gridSupNorm v - v i) =
    h⁻¹ ^ 2 * ∑ _r : Fin d, (2 * (gridSupNorm v - v i)) by simp; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (sq_nonneg _)
  linarith [le_of_abs_le (abs_le_gridSupNorm v (i + Pi.single r 1)),
    le_of_abs_le (abs_le_gridSupNorm v (i - Pi.single r 1))]

/-- Maximum-principle injectivity of `shiftedGridLaplacianLM` when `a > 0` and `c ≥ 0`. -/
theorem shiftedGridLaplacianLM_injective (h : ℝ) {a c : (Fin d → ZMod M) → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) :
    Function.Injective (shiftedGridLaplacianLM h a c) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  obtain ⟨imax, himax⟩ := exists_isMax_grid u
  obtain ⟨imin, himin⟩ := exists_isMin_grid u
  have hmax_le : u imax ≤ 0 := by
    have h0 := congrFun hu imax; rw [shiftedGridLaplacianLM_apply, Pi.zero_apply] at h0
    nlinarith [ha imax,
      mul_nonpos_of_nonneg_of_nonpos (hc imax) (gridLaplacian_le_zero_of_isMax h himax)]
  have hmin_ge : 0 ≤ u imin := by
    have h0 := congrFun hu imin; rw [shiftedGridLaplacianLM_apply, Pi.zero_apply] at h0
    nlinarith [ha imin, mul_nonneg (hc imin) (zero_le_gridLaplacian_of_isMin h himin)]
  ext i; exact le_antisymm ((himax i).trans hmax_le) (hmin_ge.trans (himin i))

/-- Unique solvability of `a i * u i - c i * gridLaplacian h u i = rhs i` for `a > 0, c ≥ 0`. -/
theorem existsUnique_shiftedGridLaplacian (h : ℝ) {a c : (Fin d → ZMod M) → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) (rhs : (Fin d → ZMod M) → ℝ) :
    ∃! u : (Fin d → ZMod M) → ℝ, ∀ i, a i * u i - c i * gridLaplacian h u i = rhs i := by
  have hinj := shiftedGridLaplacianLM_injective h ha hc
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj rhs
  exact ⟨u, fun i ↦ congrFun hu i, fun v hv ↦
    hinj (funext fun i ↦ by rw [shiftedGridLaplacianLM_apply, hv i, hu])⟩

end FiniteGrid

end MaximumPrinciple

/-! ### 5. Quantitative `O(h²)` Taylor Consistency -/

section TaylorConsistency

private lemma integral_zero_one_mul_one_sub_sq :
    ∫ t in (0 : ℝ)..1, t * (1 - t) ^ 2 = (1 / 12 : ℝ) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4) (t * (1 - t) ^ 2) t :=
    fun t _ ↦ ((((hasDerivAt_pow 2 t).div_const 2).sub
      (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (by fun_prop) 0 1)]; norm_num

private lemma iteratedFDeriv_const_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ) (z y : E) :
    iteratedFDeriv ℝ k f z (fun _ ↦ -y) = (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f z (fun _ ↦ y) := by
  simpa [smul_eq_mul, Finset.prod_const, Finset.card_fin] using
    (iteratedFDeriv ℝ k f z).map_smul_univ (fun _ : Fin k ↦ (-1 : ℝ)) (fun _ ↦ y)

private lemma intervalIntegrable_taylor_rem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M₄ : ℝ≥0} (hLip : LipschitzWith M₄ (iteratedFDeriv ℝ 3 f)) (x y : E) (s : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2 •
      iteratedFDeriv ℝ 3 f (x + (s * t) • y) (fun _ ↦ y)) MeasureTheory.volume 0 1 :=
  (((continuous_const.sub continuous_id).pow 2).mul ((hLip.continuous.comp (continuous_const.add
    ((continuous_const.mul continuous_id).smul continuous_const))).eval_const _)).intervalIntegrable
    0 1

private lemma abs_secondDiff_dir_sub_iteratedFDeriv_two_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M₄ : ℝ≥0} (hf : ContDiff ℝ 3 f)
    (hLip : LipschitzWith M₄ (iteratedFDeriv ℝ 3 f)) (x v : E) {h : ℝ} (hh : 0 ≤ h) :
    |f (x + h • v) - 2 * f x + f (x - h • v) - h ^ 2 * iteratedFDeriv ℝ 2 f x ![v, v]| ≤
      ((M₄ : ℝ) / 12) * h ^ 4 * ‖v‖ ^ 4 := by
  let y : E := h • v
  -- Step 1: Apply order-2 Taylor expansion with integral remainder at `x + y` and `x - y`.
  have htp := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := y) (n := 2)
    (fun _ _ ↦ hf.contDiffAt)
  have htm := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := -y) (n := 2)
    (fun _ _ ↦ hf.contDiffAt)
  have hint_pos := intervalIntegrable_taylor_rem hLip x y 1
  have hint_neg := intervalIntegrable_taylor_rem hLip x y (-1)
  simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at hint_pos hint_neg
  have hrem_neg : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (x + t • (-y)) (fun _ ↦ -y)) =
      -(∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y)) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [smul_neg, ← sub_eq_add_neg, iteratedFDeriv_const_neg]
      simp [show (-1 : ℝ) ^ 3 = -1 by norm_num]
  -- Step 2: Combine `f(x + y) - 2 f(x) + f(x - y) - h^2 D^2 f(x)(v, v)` into one integral.
  have h2eq : iteratedFDeriv ℝ 2 f x (fun _ ↦ y) = h ^ 2 * iteratedFDeriv ℝ 2 f x ![v, v] := by
    have hfun : (fun _ : Fin 2 ↦ v) = ![v, v] := by ext q; fin_cases q <;> rfl
    simpa [y, smul_eq_mul, Finset.prod_const, Finset.card_fin, hfun, sq] using
      (iteratedFDeriv ℝ 2 f x).map_smul_univ (fun _ : Fin 2 ↦ h) (fun _ ↦ v)
  have hcomb : f (x + y) - 2 * f x + f (x - y) - h ^ 2 * iteratedFDeriv ℝ 2 f x ![v, v] =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
        (iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y) -
          iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y)) := by
    have hs := intervalIntegral.integral_sub hint_pos hint_neg
    simp only [smul_eq_mul] at hs
    have hrhs : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y)) -
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y) -
          iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y)) :=
      hs.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by ring)
    rw [show x - y = x + (-y) from sub_eq_add_neg x y, htp, htm, hrem_neg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, inv_one, iteratedFDeriv_zero_apply, smul_eq_mul,
      iteratedFDeriv_const_neg, h2eq]
    linear_combination (1 / 2 : ℝ) * hrhs
  -- Step 3: Bound the integrand by `M₄`-Lipschitz continuity and integrate `t * (1 - t)^2`.
  rw [show h • v = y from rfl, hcomb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 * (iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y))‖ ≤
        (2 * (M₄ : ℝ) * ‖y‖ ^ 4) * (t * (1 - t) ^ 2) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1 - t))]
    have hml : |iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y) -
          iteratedFDeriv ℝ 3 f (x - t • y) (fun _ ↦ y)| ≤
        ‖iteratedFDeriv ℝ 3 f (x + t • y) - iteratedFDeriv ℝ 3 f (x - t • y)‖ * ‖y‖ ^ 3 := by
      simpa [sub_apply, Real.norm_eq_abs, Finset.prod_const, Finset.card_fin] using
        (iteratedFDeriv ℝ 3 f (x + t • y) - iteratedFDeriv ℝ 3 f (x - t • y)).le_opNorm (fun _ ↦ y)
    have hdist : dist (x + t • y) (x - t • y) = 2 * t * ‖y‖ := by
      rw [dist_eq_norm, show (x + t • y) - (x - t • y) = (2 * t) • y by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
    have hLip_t := (hLip.dist_le_mul (x + t • y) (x - t • y)).trans_eq (by rw [hdist])
    rw [dist_eq_norm] at hLip_t
    exact (mul_le_mul_of_nonneg_left (hml.trans (mul_le_mul_of_nonneg_right hLip_t
      (by positivity))) (sq_nonneg _)).trans_eq (by ring)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ hbd t ⟨ht.1.le, ht.2⟩)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_zero_one_mul_one_sub_sq] at hint_norm
  exact (mul_le_mul_of_nonneg_left hint_norm (by norm_num)).trans_eq (by
    rw [show ‖y‖ ^ 4 = h ^ 4 * ‖v‖ ^ 4 by
      rw [show y = h • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, mul_pow]]; ring)

/-- Quantitative 1D `O(h⁴)` Taylor remainder for the centered second difference: for
`ContDiff ℝ 3 g`, `LipschitzWith M₄ (iteratedDeriv 3 g)`, and `0 ≤ h`,
`|g (x + h) - 2 * g x + g (x - h) - h ^ 2 * iteratedDeriv 2 g x| ≤ (M₄ / 12) * h ^ 4`. -/
theorem abs_centeredSecondDiff_sub_iteratedDeriv_two_le {g : ℝ → ℝ} {M₄ : ℝ≥0}
    (hg : ContDiff ℝ 3 g) (hLip : LipschitzWith M₄ (iteratedDeriv 3 g))
    (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |g (x + h) - 2 * g x + g (x - h) - h ^ 2 * iteratedDeriv 2 g x| ≤ ((M₄ : ℝ) / 12) * h ^ 4 := by
  have hLipF : LipschitzWith M₄ (iteratedFDeriv ℝ 3 g) := by
    rw [iteratedFDeriv_eq_equiv_comp]
    simpa using (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 3) ℝ).isometry.lipschitzWith.comp hLip
  have h2eq : iteratedFDeriv ℝ 2 g x ![(1 : ℝ), 1] = iteratedDeriv 2 g x := by
    rw [iteratedDeriv_eq_iteratedFDeriv]; congr 1; ext q; fin_cases q <;> rfl
  simpa only [smul_eq_mul, mul_one, h2eq, norm_one, one_pow] using
    abs_secondDiff_dir_sub_iteratedFDeriv_two_le hg hLipF x (1 : ℝ) hh

/-- Evaluation of `gridLaplacian h (sampleGrid h u) i` on an `L`-periodic field `u` at step
`h = L / M` in terms of continuous coordinate shifts around `gridPoint h i`. -/
theorem gridLaplacian_sampleGrid_eq {d M : ℕ} [NeZero M] {L h : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x (r : Fin d), u (x + L • EuclideanSpace.single r 1) = u x)
    (hh : h = L / (M : ℝ)) (i : Fin d → ZMod M) :
    gridLaplacian h (sampleGrid h u) i =
      h⁻¹ ^ 2 * ∑ r : Fin d, (u (gridPoint h i + h • EuclideanSpace.single r 1) -
        2 * u (gridPoint h i) + u (gridPoint h i - h • EuclideanSpace.single r 1)) := by
  rw [gridLaplacian_apply]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [sampleGrid_add_single hu hh i r, sampleGrid_sub_single hu hh i r, sampleGrid_apply]

/-- Quantitative `O(h²)` consistency of `gridLaplacian` against `Laplacian.laplacian`:
for an `L`-periodic `C³` field `u` with `M₄`-Lipschitz third Fréchet derivative, `0 < L`,
`[NeZero M]`, and `h = L / M`,
`|gridLaplacian h (sampleGrid h u) i - Δ u (gridPoint h i)| ≤ (d / 12) * h ^ 2 * M₄`. -/
theorem abs_gridLaplacian_sampleGrid_sub_laplacian_le {d M : ℕ} [NeZero M] {L h : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {M₄ : ℝ≥0}
    (hu_per : ∀ x (r : Fin d), u (x + L • EuclideanSpace.single r 1) = u x)
    (hu_cd : ContDiff ℝ 3 u) (hLip : LipschitzWith M₄ (iteratedFDeriv ℝ 3 u))
    (hL : 0 < L) (hh : h = L / (M : ℝ)) (i : Fin d → ZMod M) :
    |gridLaplacian h (sampleGrid h u) i - Laplacian.laplacian u (gridPoint h i)| ≤
      ((d : ℝ) / 12) * h ^ 2 * (M₄ : ℝ) := by
  -- Step 1: Express `gridLaplacian` and `Laplacian.laplacian` over `EuclideanSpace.single`.
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun r ↦ EuclideanSpace.single r 1
  have hh_pos : 0 < h := by rw [hh]; exact div_pos hL (Nat.cast_pos.mpr (NeZero.pos M))
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hlap : Laplacian.laplacian u (gridPoint h i) =
      ∑ r : Fin d, iteratedFDeriv ℝ 2 u (gridPoint h i) ![e r, e r] := by
    simpa only [e, EuclideanSpace.basisFun_apply] using congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin d) ℝ)) (gridPoint h i)
  -- Step 2: Bound each coordinate difference via `abs_secondDiff_dir_sub_iteratedFDeriv_two_le`.
  rw [gridLaplacian_sampleGrid_eq hu_per hh i, hlap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin d ↦ ((M₄ : ℝ) / 12) * h ^ 2) fun r _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hdir := abs_secondDiff_dir_sub_iteratedFDeriv_two_le hu_cd hLip (gridPoint h i) (e r)
    hh_pos.le
  rw [show ‖e r‖ = 1 by simp [e, PiLp.norm_single], one_pow, mul_one] at hdir
  rw [show h⁻¹ ^ 2 * (u (gridPoint h i + h • e r) - 2 * u (gridPoint h i) +
      u (gridPoint h i - h • e r)) - iteratedFDeriv ℝ 2 u (gridPoint h i) ![e r, e r] =
      h⁻¹ ^ 2 * (u (gridPoint h i + h • e r) - 2 * u (gridPoint h i) +
        u (gridPoint h i - h • e r) -
        h ^ 2 * iteratedFDeriv ℝ 2 u (gridPoint h i) ![e r, e r]) by field_simp [hh_ne],
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hdir (sq_nonneg _)).trans_eq (by field_simp [hh_ne])

end TaylorConsistency

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hk := a.val_lt; interval_cases h : a.val
  exacts [Or.inl ((ZMod.val_eq_zero _).mp h), Or.inr (ZMod.val_injective 2 h)]

private lemma zmod2_arith : (1 : ZMod 2) ≠ 0 ∧ (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 ∧
    (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) - 1 = 0 := by decide

private lemma zmod3_arith : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) + 1 = 1 ∧
    (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 := by decide

private lemma gridLaplacian_one_zmod3_eval (v : (Fin 1 → ZMod 3) → ℝ) (i : Fin 1 → ZMod 3) :
    gridLaplacian 1 v i = v (i + Pi.single 0 1) - 2 * v i + v (i - Pi.single 0 1) := by
  rw [gridLaplacian_apply, Fin.sum_univ_one]; simp

/-- `ZMod 3` witness in `d = 1`: `(2, -1, -1)` attains its global maximum at `0` with
`gridLaplacian 1 v 0 = -6 < 0` (refuting `0 ≤ gridLaplacian`) and its minimum at `fun _ ↦ 1`
with `gridLaplacian 1 v _ = 3 > 0`, matching `-Matrix.periodicLaplacian 3`. -/
theorem zmod3_1d_gridLaplacian_max_min_witness :
    let v : (Fin 1 → ZMod 3) → ℝ := fun i ↦ if i 0 = 0 then 2 else -1
    let iMax : Fin 1 → ZMod 3 := 0
    let iMin : Fin 1 → ZMod 3 := fun _ ↦ 1
    (∀ i, v i ≤ v iMax) ∧ (∀ i, v iMin ≤ v i) ∧
      gridLaplacian 1 v iMax = -6 ∧ ¬ (0 ≤ gridLaplacian 1 v iMax) ∧
      gridLaplacian 1 v iMin = 3 ∧
      gridLaplacian 1 v iMax = -(Matrix.periodicLaplacian 3 *ᵥ (fun k ↦ v (fun _ ↦ k))) 0 := by
  intro v iMax iMin
  obtain ⟨h10, h20, h01, h0m, h11, h1m⟩ := zmod3_arith
  have hlmax : gridLaplacian 1 v iMax = -6 := by
    rw [gridLaplacian_one_zmod3_eval]
    simp only [v, iMax, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, h01, h0m,
      ite_true, h10, h20, ite_false]; norm_num
  refine ⟨fun i ↦ by dsimp only [v, iMax]; simp only [Pi.zero_apply, ite_true]; split_ifs <;>
      norm_num,
    fun i ↦ by dsimp only [v, iMin]; simp only [h10, ite_false]; split_ifs <;> norm_num,
    hlmax, by linarith, ?_, ?_⟩
  · rw [gridLaplacian_one_zmod3_eval]
    simp only [v, iMin, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, h11, h1m, ite_true,
      h10, h20, ite_false]; norm_num
  · have hveq : (fun i : Fin 1 → ZMod 3 ↦ v (fun _ ↦ i 0)) = v :=
      funext fun i ↦ congrArg v (funext fun q ↦ by fin_cases q; rfl)
    have h1 := gridLaplacian_one_eq_neg_periodicLaplacian_mulVec (M := 3) 1 (fun k ↦ v fun _ ↦ k) 0
    rw [hveq] at h1; change gridLaplacian 1 v 0 = _ at h1; simpa [iMax] using h1

/-- `ZMod 2` witness in `d = 2`: the Nyquist mode attains both `neighbor_bound_le_gridLaplacian`
and `gridLaplacian_le_neighbor_bound` with equality (`-8` at `0` and `+8` at `![0, 1]`), and has
negative Dirichlet energy `-32 < 0`. -/
theorem zmod2_2d_gridLaplacian_nyquist_witness :
    let v : (Fin 2 → ZMod 2) → ℝ :=
      fun i ↦ (if i 0 = 0 then 1 else -1) * (if i 1 = 0 then 1 else -1)
    let iMin : Fin 2 → ZMod 2 := ![0, 1]
    gridSupNorm v = 1 ∧
      gridLaplacian 1 v 0 = -(2 * (2 : ℝ) * (1 : ℝ)⁻¹ ^ 2) * (gridSupNorm v + v 0) ∧
      gridLaplacian 1 v iMin = (2 * (2 : ℝ) * (1 : ℝ)⁻¹ ^ 2) * (gridSupNorm v - v iMin) ∧
      gridInner 1 (gridLaplacian 1 v) v = -32 := by
  intro v iMin
  obtain ⟨h10, h0p, h0m, h1p, h1m⟩ := zmod2_arith
  have hv_abs : ∀ i, |v i| = 1 := fun i ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hsup : gridSupNorm v = 1 := le_antisymm ((gridSupNorm_le_iff _ _).mpr fun i ↦ (hv_abs i).le)
    (by simpa [hv_abs 0] using abs_le_gridSupNorm v 0)
  have hlap : ∀ i : Fin 2 → ZMod 2, gridLaplacian 1 v i = -8 * v i := fun i ↦ by
    rw [gridLaplacian_apply, Fin.sum_univ_two]
    rcases zmod2_dichotomy (i 0) with h0 | h0 <;> rcases zmod2_dichotomy (i 1) with h1 | h1 <;>
      simp only [v, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.isValue,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true,
        add_zero, sub_zero, h0, h1, h0p, h0m, h1p, h1m, h10] <;> norm_num
  have hprod : ∀ i, gridLaplacian 1 v i * v i = -8 := fun i ↦ by
    rw [hlap i, mul_assoc, ← sq, ← sq_abs, hv_abs i]; norm_num
  refine ⟨hsup, by rw [hlap 0, hsup]; simp [v]; norm_num,
    by rw [hlap iMin, hsup]; simp [v, iMin, h10]; norm_num, ?_⟩
  rw [gridInner_apply]; simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul]; norm_num

/-- `ZMod 2` witness in `d = 3`: the 3D Nyquist mode `v` has `gridL2Norm (1 / 2) v = 1` and solves
`(I - Δ₁) u = v` uniquely with `u = (1 / 13) • v`. -/
theorem zmod2_3d_shiftedGridLaplacian_witness :
    let v : (Fin 3 → ZMod 2) → ℝ := ∏ r : Fin 3, fun i ↦ if i r = 0 then 1 else -1
    let u : (Fin 3 → ZMod 2) → ℝ := (1 / 13 : ℝ) • v
    gridL2Norm (1 / 2) v = 1 ∧ shiftedGridLaplacianLM 1 (fun _ ↦ 1) (fun _ ↦ 1) u = v ∧
      ∃! w : (Fin 3 → ZMod 2) → ℝ, ∀ i, (1 : ℝ) * w i - (1 : ℝ) * gridLaplacian 1 w i = v i := by
  intro v u
  obtain ⟨h10, h0p, h0m, h1p, _⟩ := zmod2_arith
  have hv_sq : ∀ i, v i * v i = 1 := fun i ↦ by
    simp only [v, Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ ↦ by split_ifs <;> norm_num
  have hflip : ∀ (i : Fin 3 → ZMod 2) (r : Fin 3),
      v (i + Pi.single r 1) = -v i ∧ v (i - Pi.single r 1) = -v i := fun i r ↦ by
    have heq : ∀ (t : Fin 3 → ZMod 2), (∀ k, k ≠ r → t k = i k) →
        (if t r = 0 then (1 : ℝ) else -1) = -(if i r = 0 then 1 else -1) → v t = -v i := by
      intro t hne hr; simp only [v, Finset.prod_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hr,
        Finset.prod_congr (s₁ := Finset.univ.erase r) rfl fun k hk ↦ by
          rw [hne k (Finset.mem_erase.mp hk).1], neg_mul]
    have hstep : ∀ s : ZMod 2, (if s + 1 = 0 then (1 : ℝ) else -1) = -(if s = 0 then 1 else -1) ∧
        (if s - 1 = 0 then (1 : ℝ) else -1) = -(if s = 0 then 1 else -1) := fun s ↦ by
      rcases zmod2_dichotomy s with rfl | rfl <;> simp [h0p, h0m, h1p, h10]
    exact ⟨heq _ (fun k hk ↦ by simp [hk]) (by simpa using (hstep (i r)).1),
      heq _ (fun k hk ↦ by simp [hk]) (by simpa using (hstep (i r)).2)⟩
  have hlap : gridLaplacian 1 v = (-12 : ℝ) • v := by
    ext i; rw [gridLaplacian_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ by rw [(hflip i r).1, (hflip i r).2]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  refine ⟨?_, ?_, existsUnique_shiftedGridLaplacian 1 (fun _ ↦ one_pos) (fun _ ↦ zero_le_one) v⟩
  · rw [gridL2Norm_apply, gridInner_apply]; simp only [hv_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]; norm_num
  · ext i; dsimp only [u]; rw [shiftedGridLaplacianLM_apply, gridLaplacian_smul, hlap]
    simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma gridLaplacian_one_zmod3_planar_eval (i : Fin 3 → ZMod 3) :
    gridLaplacian 1 (fun j : Fin 3 → ZMod 3 ↦ if j 0 = 0 then (1 : ℝ) else 0) i =
      (if i 0 + 1 = 0 then (1 : ℝ) else 0) - 2 * (if i 0 = 0 then 1 else 0) +
        (if i 0 - 1 = 0 then 1 else 0) := by
  rw [gridLaplacian_apply, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), add_zero, sub_zero]
  norm_num; split_ifs <;> ring

/-- `ZMod 3` witness in `d = 3`: the planar sheet indicator `v i = if i 0 = 0 then 1 else 0` has
distinct forward and backward neighbors along axis `0` and strictly negative energy `-18 < 0`. -/
theorem zmod3_3d_gridLaplacian_witness :
    let v : (Fin 3 → ZMod 3) → ℝ := fun i ↦ if i 0 = 0 then 1 else 0
    gridLaplacian 1 v 0 = -2 ∧ gridLaplacian 1 v (Pi.single 0 1) = 1 ∧
      gridInner 1 (gridLaplacian 1 v) v = -18 := by
  intro v
  obtain ⟨h10, h20, h0p, h0m, h1p, h1m⟩ := zmod3_arith
  have heval0 : ∀ i : Fin 3 → ZMod 3, i 0 = 0 → gridLaplacian 1 v i = -2 := fun i hi0 ↦ by
    rw [gridLaplacian_one_zmod3_planar_eval i]; simp only [hi0, h0p, h0m, ite_true, h10, h20,
      ite_false]; norm_num
  have hprod : ∀ i : Fin 3 → ZMod 3, gridLaplacian 1 v i * v i = if i 0 = 0 then -2 else 0 := by
    intro i; by_cases hi0 : i 0 = 0
    · rw [heval0 i hi0]; simp [v, hi0]
    · simp [v, hi0]
  refine ⟨heval0 0 rfl, ?_, ?_⟩
  · rw [gridLaplacian_one_zmod3_planar_eval (Pi.single 0 1)]
    simp only [Pi.single_eq_same, h1p, h1m, ite_true, h10, h20, ite_false]; norm_num
  · rw [gridInner_apply, one_pow, one_mul]; simp_rw [hprod]
    rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ ZMod 3)).sum_comp (fun i ↦ if i 0 = 0 then (-2 : ℝ)
      else 0), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]; norm_num

/-- Exact `M₄ / 12` attainment witness for `abs_centeredSecondDiff_sub_iteratedDeriv_two_le` on
`g x = x ^ 4` (`M₄ = 24`): both sides equal `2 * h ^ 4` for every `x` and `0 ≤ h`. -/
theorem abs_centeredSecondDiff_pow_four_eq (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let g : ℝ → ℝ := fun t ↦ t ^ 4
    ContDiff ℝ 3 g ∧ LipschitzWith 24 (iteratedDeriv 3 g) ∧
      |g (x + h) - 2 * g x + g (x - h) - h ^ 2 * iteratedDeriv 2 g x| =
        (((24 : ℝ≥0) : ℝ) / 12) * h ^ 4 := by
  intro g
  have hd2 : iteratedDeriv 2 g = fun t : ℝ ↦ 12 * t ^ 2 :=
    funext fun t ↦ by rw [show g = fun s : ℝ ↦ s ^ 4 from rfl, iteratedDeriv_pow]; norm_num
  have hd3 : iteratedDeriv 3 g = fun t : ℝ ↦ 24 * t :=
    funext fun t ↦ by rw [show g = fun s : ℝ ↦ s ^ 4 from rfl, iteratedDeriv_pow]; norm_num
  have hLip : LipschitzWith 24 (iteratedDeriv 3 g) := by
    rw [hd3]; refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show 24 * a - 24 * b = 24 * (a - b) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24)]; simp
  refine ⟨contDiff_id.pow 4, hLip, ?_⟩
  rw [hd2, show g (x + h) - 2 * g x + g (x - h) - h ^ 2 * (12 * x ^ 2) = 2 * h ^ 4 by
    dsimp only [g]; ring, abs_of_nonneg (by positivity [hh])]; norm_num

/-- Equality attainment witness for `gridL2Norm_le_mul_gridSupNorm` on constant grid functions. -/
theorem gridL2Norm_const_eq_mul_gridSupNorm {d M : ℕ} [NeZero M] {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    gridL2Norm h (fun _ : Fin d → ZMod M ↦ c) =
      Real.sqrt ((M * h) ^ d) * gridSupNorm (fun _ : Fin d → ZMod M ↦ c) := by
  rw [gridL2Norm_apply, gridInner_apply, gridSupNorm_const]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, show h ^ d * ((M : ℝ) ^ d * (c * c)) = (M * h) ^ d * |c| ^ 2 by
      rw [mul_pow, sq_abs]; ring,
    Real.sqrt_mul (pow_nonneg (mul_nonneg (Nat.cast_nonneg M) hh) d), Real.sqrt_sq (abs_nonneg c)]

end Witnesses

end NumericalAnalysis.PeriodicGrid
