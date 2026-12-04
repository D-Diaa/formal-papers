/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.SparseRecovery.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The $\Delta_q$-Spherical Section Property and $\ell_q$ Sparse Recovery Error Bounds

Development of the $\Delta_q$-spherical section property (`PaperLib.Matrix.HasSphericalSection`,
`PaperLib.Matrix.sphericalSectionConst`) for $q \in (1, \infty)$ and its $\ell_\infty$ counterpart
(`PaperLib.Matrix.HasLinftySphericalSection`, `PaperLib.Matrix.linftySphericalSectionConst`),
together with:

1. Dimension and sparsity bounds $1 \le \Delta_q(A) \le N$ and uniqueness of $\ell_0$-minimization
   when $\|\mathbf{x}\|_0 < 2^{q/(1-q)} \Delta_q(A)$
   (`PaperLib.Matrix.HasSphericalSection.isUniqueL0Min`,
   `PaperLib.Matrix.HasLinftySphericalSection.isUniqueL0Min`).
2. Large-subset $\ell_1/\ell_q$ lower bounds and small-entry $\ell_q$ tail bounds for null-space
   vectors
   (`PaperLib.Matrix.HasSphericalSection.rpow_sub_mul_coordLpNorm_le_coordLpNorm_one_restrict`,
   `PaperLib.Matrix.HasSphericalSection.coordLpNorm_le_of_card_gt_le`).
3. Upper-quantile threshold bounds (`PaperLib.Optimization.upperQuantileOnNonneg`), quantitative
   $\ell_q$ and $\ell_\infty$ recovery error bounds for sublevel-feasible vectors and constrained
   $J$-minimizers (`PaperLib.Optimization.coordLpNorm_sub_le_of_cdfPenalty_le`,
   `PaperLib.Optimization.cdfPenalty_minimizer_le_of_sphericalSection`), and convergence to the
   unique $\ell_0$-minimizer as the upper quantile threshold tends to zero
   (`PaperLib.Optimization.tendsto_coordLpNorm_sub_zero_of_sphericalSection`).

## Main definitions

* `PaperLib.Matrix.sphericalSectionRatio`, `PaperLib.Matrix.sphericalSectionConst`,
  `PaperLib.Matrix.HasSphericalSection`, `PaperLib.Matrix.linftySphericalSectionRatio`,
  `PaperLib.Matrix.linftySphericalSectionConst`, `PaperLib.Matrix.HasLinftySphericalSection`: the
  $\Delta_q$-spherical section constant and predicate for $q \in (1, \infty)$ and $q = \infty$.
* `PaperLib.Optimization.upperQuantileOnNonneg`: right-continuous upper quantile on $[0, \infty)$
  for general scalar generators.

## Main results

* `PaperLib.Matrix.coordLpNorm_le_coordLpNorm_one`,
  `PaperLib.Matrix.coordSupNorm_le_coordLpNorm_one`,
  `PaperLib.Matrix.coordLpNorm_coordRestrict_le`, `PaperLib.Matrix.coordSupNorm_coordRestrict_le`,
  `PaperLib.Matrix.coordLpNorm_one_le_card_rpow_mul_coordLpNorm`,
  `PaperLib.Matrix.coordLpNorm_one_le_card_mul_coordSupNorm`,
  `PaperLib.Matrix.coordLpNorm_one_le_l0Card_rpow_mul_coordLpNorm`,
  `PaperLib.Matrix.coordLpNorm_one_le_l0Card_mul_coordSupNorm`: finite-dimensional $\ell_1$,
  $\ell_q$, and $\ell_\infty$ coordinate norm comparisons.
* `PaperLib.Matrix.HasSphericalSection.isUniqueL0Min`,
  `PaperLib.Matrix.HasLinftySphericalSection.isUniqueL0Min`: uniqueness of $\ell_0$-minimization
  below the spherical-section sparsity threshold.
* `PaperLib.Matrix.HasSphericalSection.coordLpNorm_le_of_card_gt_le`,
  `PaperLib.Matrix.HasLinftySphericalSection.coordSupNorm_le_of_card_gt_le`: $\ell_q$ and
  $\ell_\infty$ norm bounds for null-space vectors with at most $\lceil \Delta_q - 1 \rceil$ large
  coordinates.
* `PaperLib.Optimization.lt_of_upperQuantileOnNonneg_lt`,
  `PaperLib.Optimization.bddAbove_sublevel_nonneg`: exceedance and boundedness properties of the
  right-continuous upper quantile on $[0, \infty)$.
* `PaperLib.Optimization.coordLpNorm_sub_le_of_cdfPenalty_le`,
  `PaperLib.Optimization.cdfPenalty_minimizer_le_of_sphericalSection`,
  `PaperLib.Optimization.tendsto_coordLpNorm_sub_zero_of_sphericalSection`,
  `PaperLib.Optimization.coordSupNorm_sub_le_of_cdfPenalty_le`,
  `PaperLib.Optimization.cdfPenalty_minimizer_le_of_linftySphericalSection`,
  `PaperLib.Optimization.tendsto_coordSupNorm_sub_zero_of_linftySphericalSection`: quantitative
  $\ell_q$ and $\ell_\infty$ recovery error bounds and convergence to the unique $\ell_0$-solution.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  DOI: `10.1007/978-0-8176-4948-7`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: `10.1515/9781400873173`.
* E. J. Candès and T. Tao, *Decoding by Linear Programming*, IEEE Trans. Inform. Theory 51
  (2005), 4203–4215, DOI: `10.1109/tit.2005.858979`.
* R. Chartrand, *Exact Reconstruction of Sparse Signals via Nonconvex Minimization*, IEEE Signal
  Process. Lett. 14 (2007), 707–710, DOI: `10.1109/lsp.2007.898300`.
-/

public section

open Filter Set Finset
open scoped NNReal Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Finite-Dimensional `ℓ_1` / `ℓ_q` / `ℓ_∞` Comparisons -/

section NormComparisons

variable {ι : Type*} [Fintype ι]

/-- Monotonicity of coordinate norms `‖x‖_q ≤ ‖x‖_1` for `1 ≤ q`. -/
theorem coordLpNorm_le_coordLpNorm_one {q : ℝ} (hq : 1 ≤ q) (x : ι → ℝ) :
    coordLpNorm q x ≤ coordLpNorm 1 x := by
  have hq0 : 0 < q := by linarith
  by_cases hx : x = 0
  · subst hx
    simp [coordLpNorm_zero hq0.ne']
  · have h1pos : 0 < coordLpNorm 1 x := (coordLpNorm_pos_iff zero_lt_one).mpr hx
    have hsum_le : ∑ j, |x j| ^ q ≤ coordLpNorm 1 x ^ q := by
      have hdiv : ∑ j, (|x j| / coordLpNorm 1 x) ^ q ≤ 1 := by
        calc ∑ j, (|x j| / coordLpNorm 1 x) ^ q
            ≤ ∑ j, |x j| / coordLpNorm 1 x := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj0 : 0 ≤ |x j| / coordLpNorm 1 x := div_nonneg (abs_nonneg _) h1pos.le
              have hj1 : |x j| / coordLpNorm 1 x ≤ 1 := by
                rw [div_le_one h1pos, coordLpNorm_one_eq_sum_abs]
                exact Finset.single_le_sum (f := fun i ↦ |x i|)
                  (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j)
              exact Real.rpow_le_self_of_le_one hj0 hj1 hq
          _ = (∑ j, |x j|) / coordLpNorm 1 x := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [← coordLpNorm_one_eq_sum_abs, div_self h1pos.ne']
      have hqpos : 0 < coordLpNorm 1 x ^ q := Real.rpow_pos_of_pos h1pos q
      rw [← div_le_one hqpos]
      simpa [Real.div_rpow (abs_nonneg _) h1pos.le, Finset.sum_div] using hdiv
    calc coordLpNorm q x = (∑ j, |x j| ^ q) ^ (1 / q) := coordLpNorm_def q x
      _ ≤ (coordLpNorm 1 x ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hq0.le)
      _ = coordLpNorm 1 x := by
        rw [← Real.rpow_mul h1pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- Sup-norm bound `‖x‖_∞ ≤ ‖x‖_1`. -/
theorem coordSupNorm_le_coordLpNorm_one (x : ι → ℝ) :
    coordSupNorm x ≤ coordLpNorm 1 x := by
  rw [coordSupNorm_le_iff (coordLpNorm_nonneg 1 x), coordLpNorm_one_eq_sum_abs]
  intro j
  exact Finset.single_le_sum (f := fun i ↦ |x i|) (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j)

/-- Support-restricted `ℓ_q` norm is bounded by the full `ℓ_q` norm. -/
theorem coordLpNorm_coordRestrict_le [DecidableEq ι] {q : ℝ} (hq : 0 < q) (S : Finset ι)
    (x : ι → ℝ) :
    coordLpNorm q (coordRestrict S x) ≤ coordLpNorm q x := by
  rw [coordLpNorm_def, coordLpNorm_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.mpr hq.le)
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, Real.zero_rpow hq.ne', Real.rpow_nonneg (abs_nonneg _) q]

/-- Support-restricted `ℓ_∞` norm is bounded by the full `ℓ_∞` norm. -/
theorem coordSupNorm_coordRestrict_le [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    coordSupNorm (coordRestrict S x) ≤ coordSupNorm x := by
  rw [coordSupNorm_le_iff (coordSupNorm_nonneg x)]
  intro j
  by_cases hj : j ∈ S
  · simpa [hj] using abs_le_coordSupNorm x j
  · simp [hj, coordSupNorm_nonneg]

/-- Hölder inequality on a support set `S`:
`‖x_S‖_1 ≤ |S| ^ (1 - 1 / q) * ‖x_S‖_q` for `1 < q`. -/
theorem coordLpNorm_one_le_card_rpow_mul_coordLpNorm [DecidableEq ι] {q : ℝ} (hq : 1 < q)
    (S : Finset ι) (x : ι → ℝ) :
    coordLpNorm 1 (coordRestrict S x) ≤
      (S.card : ℝ) ^ (1 - 1 / q) * coordLpNorm q (coordRestrict S x) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  let p' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [p']
    field_simp [hq0.ne', hqm1.ne']
    ring
  have holder := Real.inner_le_Lp_mul_Lq S (fun j ↦ |x j|) (fun _ ↦ (1 : ℝ)) hconj
  simp only [abs_abs, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at holder
  have hsum1 : ∑ j ∈ S, |x j| = coordLpNorm 1 (coordRestrict S x) := by
    rw [coordLpNorm_one_eq_sum_abs,
      ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hsumq : (∑ j ∈ S, |x j| ^ q) ^ (1 / q) = coordLpNorm q (coordRestrict S x) := by
    rw [coordLpNorm_def]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)
      fun j _ hj ↦ by simp [hj, Real.zero_rpow hq0.ne']]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hexp : 1 / p' = 1 - 1 / q := by
    dsimp only [p']
    field_simp [hq0.ne', hqm1.ne']
  rw [hsum1, hsumq, hexp, mul_comm] at holder
  exact holder

/-- Support-restricted `ℓ_1` / `ℓ_∞` bound `‖x_S‖_1 ≤ |S| * ‖x_S‖_∞`. -/
theorem coordLpNorm_one_le_card_mul_coordSupNorm [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    coordLpNorm 1 (coordRestrict S x) ≤ (S.card : ℝ) * coordSupNorm (coordRestrict S x) := by
  have hsum1 : coordLpNorm 1 (coordRestrict S x) = ∑ j ∈ S, |x j| := by
    rw [coordLpNorm_one_eq_sum_abs,
      ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [hsum1]
  calc ∑ j ∈ S, |x j| ≤ ∑ _j ∈ S, coordSupNorm (coordRestrict S x) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simpa [hj] using abs_le_coordSupNorm (coordRestrict S x) j
    _ = (S.card : ℝ) * coordSupNorm (coordRestrict S x) := by simp

/-- Sparsity Hölder bound `‖x‖_1 ≤ ‖x‖_0 ^ (1 - 1 / q) * ‖x‖_q` for `1 < q`. -/
theorem coordLpNorm_one_le_l0Card_rpow_mul_coordLpNorm {q : ℝ} (hq : 1 < q) (x : ι → ℝ) :
    coordLpNorm 1 x ≤ (l0Card x : ℝ) ^ (1 - 1 / q) * coordLpNorm q x := by
  classical
  let S : Finset ι := Finset.univ.filter fun j ↦ x j ≠ 0
  have hS : coordRestrict S x = x := by
    ext j
    by_cases hj : x j = 0 <;> simp [S, hj]
  simpa [l0Card_def, S, hS] using coordLpNorm_one_le_card_rpow_mul_coordLpNorm hq S x

/-- Sparsity `ℓ_1` / `ℓ_∞` bound `‖x‖_1 ≤ ‖x‖_0 * ‖x‖_∞`. -/
theorem coordLpNorm_one_le_l0Card_mul_coordSupNorm (x : ι → ℝ) :
    coordLpNorm 1 x ≤ (l0Card x : ℝ) * coordSupNorm x := by
  classical
  let S : Finset ι := Finset.univ.filter fun j ↦ x j ≠ 0
  have hS : coordRestrict S x = x := by
    ext j
    by_cases hj : x j = 0 <;> simp [S, hj]
  simpa [l0Card_def, S, hS] using coordLpNorm_one_le_card_mul_coordSupNorm S x

end NormComparisons

/-! ### The `Δ_q`-Spherical Section Property (`1 < q < ∞` and `q = ∞`) -/

section SphericalSection

variable {m n : Type*} [Fintype n]

/-- Vector spherical-section ratio `(‖v‖_1 / ‖v‖_q) ^ (q / (q - 1))` for `1 < q < ∞`. -/
noncomputable def sphericalSectionRatio (q : ℝ) (v : n → ℝ) : ℝ :=
  (coordLpNorm 1 v / coordLpNorm q v) ^ (q / (q - 1))

lemma sphericalSectionRatio_def (q : ℝ) (v : n → ℝ) :
    sphericalSectionRatio q v = (coordLpNorm 1 v / coordLpNorm q v) ^ (q / (q - 1)) := by
  unfold sphericalSectionRatio; rfl

/-- Infimal `Δ_q`-spherical section constant of `A : Matrix m n ℝ` for `1 < q < ∞`. -/
noncomputable def sphericalSectionConst (q : ℝ) (A : Matrix m n ℝ) : ℝ :=
  sInf (sphericalSectionRatio q '' {v : n → ℝ | v ∈ LinearMap.ker A.mulVecLin ∧ v ≠ 0})

lemma sphericalSectionConst_def (q : ℝ) (A : Matrix m n ℝ) :
    sphericalSectionConst q A =
      sInf (sphericalSectionRatio q '' {v : n → ℝ | v ∈ LinearMap.ker A.mulVecLin ∧ v ≠ 0}) := by
  unfold sphericalSectionConst; rfl

/-- `A : Matrix m n ℝ` has the `Δ_q`-spherical section property with constant `Δ` (`1 < q < ∞`) if
`Δ ≤ (‖v‖_1 / ‖v‖_q) ^ (q / (q - 1))` for every nonzero `v ∈ ker A`. -/
def HasSphericalSection (q : ℝ) (A : Matrix m n ℝ) (Δ : ℝ) : Prop :=
  ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ sphericalSectionRatio q v

lemma hasSphericalSection_def (q : ℝ) (A : Matrix m n ℝ) (Δ : ℝ) :
    HasSphericalSection q A Δ ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ sphericalSectionRatio q v :=
  Iff.rfl

@[grind =]
lemma hasSphericalSection_iff {q : ℝ} {A : Matrix m n ℝ} {Δ : ℝ} :
    HasSphericalSection q A Δ ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ sphericalSectionRatio q v :=
  Iff.rfl

/-- Vector `ℓ_∞`-spherical-section ratio `‖v‖_1 / ‖v‖_∞`. -/
noncomputable def linftySphericalSectionRatio (v : n → ℝ) : ℝ :=
  coordLpNorm 1 v / coordSupNorm v

lemma linftySphericalSectionRatio_def (v : n → ℝ) :
    linftySphericalSectionRatio v = coordLpNorm 1 v / coordSupNorm v := by
  unfold linftySphericalSectionRatio; rfl

/-- Infimal `Δ_∞`-spherical section constant of `A : Matrix m n ℝ`. -/
noncomputable def linftySphericalSectionConst (A : Matrix m n ℝ) : ℝ :=
  sInf (linftySphericalSectionRatio '' {v : n → ℝ | v ∈ LinearMap.ker A.mulVecLin ∧ v ≠ 0})

lemma linftySphericalSectionConst_def (A : Matrix m n ℝ) :
    linftySphericalSectionConst A = sInf
      (linftySphericalSectionRatio '' {v : n → ℝ | v ∈ LinearMap.ker A.mulVecLin ∧ v ≠ 0}) := by
  unfold linftySphericalSectionConst; rfl

/-- `A : Matrix m n ℝ` has the `Δ_∞`-spherical section property with constant `Δ` if
`Δ ≤ ‖v‖_1 / ‖v‖_∞` for every nonzero `v ∈ ker A`. -/
def HasLinftySphericalSection (A : Matrix m n ℝ) (Δ : ℝ) : Prop :=
  ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ linftySphericalSectionRatio v

lemma hasLinftySphericalSection_def (A : Matrix m n ℝ) (Δ : ℝ) :
    HasLinftySphericalSection A Δ ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ linftySphericalSectionRatio v :=
  Iff.rfl

@[grind =]
lemma hasLinftySphericalSection_iff {A : Matrix m n ℝ} {Δ : ℝ} :
    HasLinftySphericalSection A Δ ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 → Δ ≤ linftySphericalSectionRatio v :=
  Iff.rfl

/-- Lower and sparsity upper bounds `1 ≤ sphericalSectionRatio q v ≤ l0Card v` for `v ≠ 0`. -/
theorem one_le_sphericalSectionRatio {q : ℝ} (hq : 1 < q) {v : n → ℝ} (hv : v ≠ 0) :
    1 ≤ sphericalSectionRatio q v := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hqpos : 0 < coordLpNorm q v := (coordLpNorm_pos_iff hq0).mpr hv
  have hratio : 1 ≤ coordLpNorm 1 v / coordLpNorm q v := by
    rw [one_le_div hqpos]
    exact coordLpNorm_le_coordLpNorm_one hq.le v
  exact Real.one_le_rpow hratio (div_nonneg hq0.le hqm1.le)

/-- Sparsity upper bound `sphericalSectionRatio q v ≤ l0Card v` for `1 < q` and `v ≠ 0`. -/
theorem sphericalSectionRatio_le_l0Card {q : ℝ} (hq : 1 < q) {v : n → ℝ} (hv : v ≠ 0) :
    sphericalSectionRatio q v ≤ (l0Card v : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hqpos : 0 < coordLpNorm q v := (coordLpNorm_pos_iff hq0).mpr hv
  have hl0pos : (0 : ℝ) < l0Card v := Nat.cast_pos.mpr (l0Card_pos_iff.mpr hv)
  have hdiv : coordLpNorm 1 v / coordLpNorm q v ≤ (l0Card v : ℝ) ^ (1 - 1 / q) := by
    rw [div_le_iff₀ hqpos]
    exact coordLpNorm_one_le_l0Card_rpow_mul_coordLpNorm hq v
  calc sphericalSectionRatio q v
      ≤ ((l0Card v : ℝ) ^ (1 - 1 / q)) ^ (q / (q - 1)) :=
        Real.rpow_le_rpow (div_nonneg (coordLpNorm_nonneg 1 v) hqpos.le) hdiv
          (div_nonneg hq0.le hqm1.le)
    _ = (l0Card v : ℝ) := by
        rw [← Real.rpow_mul hl0pos.le]
        have hexp : (1 - 1 / q) * (q / (q - 1)) = 1 := by
          field_simp [hq0.ne', hqm1.ne']
        rw [hexp, Real.rpow_one]

/-- Lower bound `1 ≤ linftySphericalSectionRatio v` for `v ≠ 0`. -/
theorem one_le_linftySphericalSectionRatio {v : n → ℝ} (hv : v ≠ 0) :
    1 ≤ linftySphericalSectionRatio v := by
  have hspos : 0 < coordSupNorm v := coordSupNorm_pos_iff.mpr hv
  rw [linftySphericalSectionRatio, one_le_div hspos]
  exact coordSupNorm_le_coordLpNorm_one v

/-- Sparsity upper bound `linftySphericalSectionRatio v ≤ l0Card v` for `v ≠ 0`. -/
theorem linftySphericalSectionRatio_le_l0Card {v : n → ℝ} (hv : v ≠ 0) :
    linftySphericalSectionRatio v ≤ (l0Card v : ℝ) := by
  have hspos : 0 < coordSupNorm v := coordSupNorm_pos_iff.mpr hv
  rw [linftySphericalSectionRatio, div_le_iff₀ hspos]
  exact coordLpNorm_one_le_l0Card_mul_coordSupNorm v

/-- `HasSphericalSection q A (sphericalSectionConst q A)` holds for every matrix `A` (`1 < q`). -/
theorem hasSphericalSection_sphericalSectionConst {q : ℝ} (hq : 1 < q) (A : Matrix m n ℝ) :
    HasSphericalSection q A (sphericalSectionConst q A) := by
  intro v hv hne
  refine csInf_le ⟨1, ?_⟩ ⟨v, ⟨hv, hne⟩, rfl⟩
  rintro _ ⟨w, ⟨_, hwne⟩, rfl⟩
  exact one_le_sphericalSectionRatio hq hwne

/-- `HasLinftySphericalSection A (linftySphericalSectionConst A)` holds for every matrix `A`. -/
theorem hasLinftySphericalSection_linftySphericalSectionConst (A : Matrix m n ℝ) :
    HasLinftySphericalSection A (linftySphericalSectionConst A) := by
  intro v hv hne
  refine csInf_le ⟨1, ?_⟩ ⟨v, ⟨hv, hne⟩, rfl⟩
  rintro _ ⟨w, ⟨_, hwne⟩, rfl⟩
  exact one_le_linftySphericalSectionRatio hwne

/-- Uniqueness of `ℓ_0`-minimization when `l0Card x < 2 ^ (q / (1 - q)) * Δ` (`1 < q < ∞`). -/
theorem HasSphericalSection.isUniqueL0Min {q Δ : ℝ} (hq : 1 < q)
    {A : Matrix m n ℝ} (hΔ : HasSphericalSection q A Δ) {x : n → ℝ}
    (hx : (l0Card x : ℝ) < (2 : ℝ) ^ (q / (1 - q)) * Δ) :
    ∀ z : n → ℝ, A.mulVec z = A.mulVec x → z ≠ x → l0Card x < l0Card z := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  intro z hz hne
  let v : n → ℝ := z - x
  have hv_ker : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
    exact hz
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have h1 : Δ ≤ (l0Card v : ℝ) :=
    (hΔ v hv_ker hv_ne).trans (sphericalSectionRatio_le_l0Card hq hv_ne)
  have h2 : (l0Card v : ℝ) ≤ (l0Card z : ℝ) + (l0Card x : ℝ) := by
    exact_mod_cast l0Card_sub_le z x
  have hexp_neg : q / (1 - q) = -(q / (q - 1)) := by
    rw [← neg_sub q 1, div_neg]
  have hpow_pos : 0 < (2 : ℝ) ^ (q / (q - 1)) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow_gt_two : (2 : ℝ) < (2 : ℝ) ^ (q / (q - 1)) := by
    have hgt1 : 1 < q / (q - 1) := by
      rw [one_lt_div hqm1]
      linarith
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgt1
  have hmul : (2 : ℝ) ^ (q / (q - 1)) * (l0Card x : ℝ) < Δ := by
    have hprod := mul_lt_mul_of_pos_left hx hpow_pos
    rw [← mul_assoc, hexp_neg, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
      one_mul] at hprod
    exact hprod
  have hx_nonneg : (0 : ℝ) ≤ l0Card x := Nat.cast_nonneg _
  have htwo_le : 2 * (l0Card x : ℝ) ≤ (2 : ℝ) ^ (q / (q - 1)) * (l0Card x : ℝ) :=
    mul_le_mul_of_nonneg_right hpow_gt_two.le hx_nonneg
  have hlt_real : (l0Card x : ℝ) < (l0Card z : ℝ) := by linarith
  exact_mod_cast hlt_real

/-- Uniqueness of `ℓ_0`-minimization when `l0Card x < (1 / 2) * Δ` (`q = ∞`). -/
theorem HasLinftySphericalSection.isUniqueL0Min {Δ : ℝ}
    {A : Matrix m n ℝ} (hΔ : HasLinftySphericalSection A Δ) {x : n → ℝ}
    (hx : (l0Card x : ℝ) < (1 / 2 : ℝ) * Δ) :
    ∀ z : n → ℝ, A.mulVec z = A.mulVec x → z ≠ x → l0Card x < l0Card z := by
  intro z hz hne
  let v : n → ℝ := z - x
  have hv_ker : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
    exact hz
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have h1 : Δ ≤ (l0Card v : ℝ) :=
    (hΔ v hv_ker hv_ne).trans (linftySphericalSectionRatio_le_l0Card hv_ne)
  have h2 : (l0Card v : ℝ) ≤ (l0Card z : ℝ) + (l0Card x : ℝ) := by
    exact_mod_cast l0Card_sub_le z x
  have hlt_real : (l0Card x : ℝ) < (l0Card z : ℝ) := by linarith
  exact_mod_cast hlt_real

/-- Large-subset `ℓ_1` / `ℓ_q` lower bound for null-space vectors:
`(Δ ^ (1 - 1 / q) - (N - |S|) ^ (1 - 1 / q)) * ‖v‖_q ≤ ‖v_S‖_1`. -/
theorem HasSphericalSection.rpow_sub_mul_coordLpNorm_le_coordLpNorm_one_restrict [DecidableEq n]
    {q Δ : ℝ} (hq : 1 < q) (hΔ_nonneg : 0 ≤ Δ) {A : Matrix m n ℝ}
    (hΔ : HasSphericalSection q A Δ) {v : n → ℝ} (hv_ker : v ∈ LinearMap.ker A.mulVecLin)
    (hv_ne : v ≠ 0) (S : Finset n) :
    (Δ ^ (1 - 1 / q) - ((Fintype.card n - S.card : ℕ) : ℝ) ^ (1 - 1 / q)) * coordLpNorm q v ≤
      coordLpNorm 1 (coordRestrict S v) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hqpos : 0 < coordLpNorm q v := (coordLpNorm_pos_iff hq0).mpr hv_ne
  have hratio := hΔ v hv_ker hv_ne
  have h1 : Δ ^ (1 - 1 / q) ≤ coordLpNorm 1 v / coordLpNorm q v := by
    calc Δ ^ (1 - 1 / q) ≤ (sphericalSectionRatio q v) ^ (1 - 1 / q) :=
          Real.rpow_le_rpow hΔ_nonneg hratio (by
            have : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
            linarith)
      _ = coordLpNorm 1 v / coordLpNorm q v := by
          rw [sphericalSectionRatio,
            ← Real.rpow_mul (div_nonneg (coordLpNorm_nonneg 1 v) hqpos.le)]
          have hexp : (q / (q - 1)) * (1 - 1 / q) = 1 := by
            field_simp [hq0.ne', hqm1.ne']
          rw [hexp, Real.rpow_one]
  have h2 : Δ ^ (1 - 1 / q) * coordLpNorm q v ≤ coordLpNorm 1 v := (le_div_iff₀ hqpos).mp h1
  have hsplit : coordLpNorm 1 v =
      coordLpNorm 1 (coordRestrict S v) + coordLpNorm 1 (coordRestrict Sᶜ v) := by
    simp only [coordLpNorm_one_eq_sum_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [hj]
  have hcompl : coordLpNorm 1 (coordRestrict Sᶜ v) ≤
      ((Fintype.card n - S.card : ℕ) : ℝ) ^ (1 - 1 / q) * coordLpNorm q v := by
    calc coordLpNorm 1 (coordRestrict Sᶜ v)
        ≤ (Sᶜ.card : ℝ) ^ (1 - 1 / q) * coordLpNorm q (coordRestrict Sᶜ v) :=
          coordLpNorm_one_le_card_rpow_mul_coordLpNorm hq Sᶜ v
      _ = ((Fintype.card n - S.card : ℕ) : ℝ) ^ (1 - 1 / q) *
            coordLpNorm q (coordRestrict Sᶜ v) := by
          rw [Finset.card_compl]
      _ ≤ ((Fintype.card n - S.card : ℕ) : ℝ) ^ (1 - 1 / q) * coordLpNorm q v :=
          mul_le_mul_of_nonneg_left (coordLpNorm_coordRestrict_le hq0 Sᶜ v)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sub_mul]
  linarith

/-- Large-subset `ℓ_1` / `ℓ_∞` lower bound for null-space vectors:
`(Δ - (N - |S|)) * ‖v‖_∞ ≤ ‖v_S‖_1`. -/
theorem HasLinftySphericalSection.sub_mul_coordSupNorm_le_coordLpNorm_one_restrict [DecidableEq n]
    {Δ : ℝ} {A : Matrix m n ℝ} (hΔ : HasLinftySphericalSection A Δ) {v : n → ℝ}
    (hv_ker : v ∈ LinearMap.ker A.mulVecLin) (hv_ne : v ≠ 0) (S : Finset n) :
    (Δ - ((Fintype.card n - S.card : ℕ) : ℝ)) * coordSupNorm v ≤
      coordLpNorm 1 (coordRestrict S v) := by
  have hspos : 0 < coordSupNorm v := coordSupNorm_pos_iff.mpr hv_ne
  have h2 : Δ * coordSupNorm v ≤ coordLpNorm 1 v := (le_div_iff₀ hspos).mp (hΔ v hv_ker hv_ne)
  have hsplit : coordLpNorm 1 v =
      coordLpNorm 1 (coordRestrict S v) + coordLpNorm 1 (coordRestrict Sᶜ v) := by
    simp only [coordLpNorm_one_eq_sum_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [hj]
  have hcompl : coordLpNorm 1 (coordRestrict Sᶜ v) ≤
      ((Fintype.card n - S.card : ℕ) : ℝ) * coordSupNorm v := by
    calc coordLpNorm 1 (coordRestrict Sᶜ v)
        ≤ (Sᶜ.card : ℝ) * coordSupNorm (coordRestrict Sᶜ v) :=
          coordLpNorm_one_le_card_mul_coordSupNorm Sᶜ v
      _ = ((Fintype.card n - S.card : ℕ) : ℝ) * coordSupNorm (coordRestrict Sᶜ v) := by
          rw [Finset.card_compl]
      _ ≤ ((Fintype.card n - S.card : ℕ) : ℝ) * coordSupNorm v :=
          mul_le_mul_of_nonneg_left (coordSupNorm_coordRestrict_le Sᶜ v) (Nat.cast_nonneg _)
  rw [sub_mul]
  linarith

/-- Small-entry tail bound for null-space vectors (`1 < q < ∞`): if `1 ≤ Δ` and at most
`⌈Δ - 1⌉₊` entries of `v ∈ ker A` exceed `α ≥ 0` in modulus, then
`‖v‖_q ≤ N * α / (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q))`. -/
theorem HasSphericalSection.coordLpNorm_le_of_card_gt_le {q Δ α : ℝ}
    (hq : 1 < q) (hΔ1 : 1 ≤ Δ) (hα : 0 ≤ α) {A : Matrix m n ℝ}
    (hΔ : HasSphericalSection q A Δ) {v : n → ℝ} (hv_ker : v ∈ LinearMap.ker A.mulVecLin)
    (hcard : (Finset.univ.filter fun j ↦ α < |v j|).card ≤ ⌈Δ - 1⌉₊) :
    coordLpNorm q v ≤
      (Fintype.card n : ℝ) * α /
        (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q)) := by
  classical
  have hq0 : 0 < q := by linarith
  have hexp_pos : 0 < 1 - 1 / q := by
    have : 1 / q < 1 := by rw [div_lt_one hq0]; linarith
    linarith
  have hceil_lt : (⌈Δ - 1⌉₊ : ℝ) < Δ := by
    have hlt := Nat.ceil_lt_add_one (sub_nonneg.mpr hΔ1)
    linarith
  have hdenom_pos : 0 < Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q) :=
    sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg _) hceil_lt hexp_pos)
  by_cases hv : v = 0
  · subst hv
    rw [coordLpNorm_zero hq0.ne']
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα) hdenom_pos.le
  · let T : Finset n := Finset.univ.filter fun j ↦ α < |v j|
    let S : Finset n := Tᶜ
    have hNsubS : Fintype.card n - S.card ≤ ⌈Δ - 1⌉₊ := by
      have : Sᶜ = T := compl_compl T
      rw [← Finset.card_compl, this]
      exact hcard
    have hlow :=
      hΔ.rpow_sub_mul_coordLpNorm_le_coordLpNorm_one_restrict hq (by linarith) hv_ker hv S
    have hmono_pow : ((Fintype.card n - S.card : ℕ) : ℝ) ^ (1 - 1 / q) ≤
        (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hNsubS) hexp_pos.le
    have hlow2 : (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q)) * coordLpNorm q v ≤
        coordLpNorm 1 (coordRestrict S v) := by
      have hqnn : 0 ≤ coordLpNorm q v := coordLpNorm_nonneg q v
      nlinarith
    have hup : coordLpNorm 1 (coordRestrict S v) ≤ (Fintype.card n : ℝ) * α := by
      rw [coordLpNorm_one_eq_sum_abs]
      calc ∑ j, |coordRestrict S v j| ≤ ∑ _j : n, α := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : j ∈ S
            · have hjnot : ¬ α < |v j| := by
                simpa [S, T] using hj
              simpa [hj] using not_lt.mp hjnot
            · simpa [hj] using hα
        _ = (Fintype.card n : ℝ) * α := by simp
    rw [le_div_iff₀ hdenom_pos, mul_comm]
    exact hlow2.trans hup

/-- Small-entry tail bound for null-space vectors (`q = ∞`). -/
theorem HasLinftySphericalSection.coordSupNorm_le_of_card_gt_le {Δ α : ℝ}
    (hΔ1 : 1 ≤ Δ) (hα : 0 ≤ α) {A : Matrix m n ℝ} (hΔ : HasLinftySphericalSection A Δ)
    {v : n → ℝ} (hv_ker : v ∈ LinearMap.ker A.mulVecLin)
    (hcard : (Finset.univ.filter fun j ↦ α < |v j|).card ≤ ⌈Δ - 1⌉₊) :
    coordSupNorm v ≤ (Fintype.card n : ℝ) * α / (Δ - (⌈Δ - 1⌉₊ : ℝ)) := by
  classical
  have hceil_lt : (⌈Δ - 1⌉₊ : ℝ) < Δ := by
    have hlt := Nat.ceil_lt_add_one (sub_nonneg.mpr hΔ1)
    linarith
  have hdenom_pos : 0 < Δ - (⌈Δ - 1⌉₊ : ℝ) := sub_pos.mpr hceil_lt
  by_cases hv : v = 0
  · subst hv
    rw [coordSupNorm_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα) hdenom_pos.le
  · let T : Finset n := Finset.univ.filter fun j ↦ α < |v j|
    let S : Finset n := Tᶜ
    have hNsubS : ((Fintype.card n - S.card : ℕ) : ℝ) ≤ (⌈Δ - 1⌉₊ : ℝ) := by
      have : Sᶜ = T := compl_compl T
      rw [← Finset.card_compl, this]
      exact_mod_cast hcard
    have hlow := hΔ.sub_mul_coordSupNorm_le_coordLpNorm_one_restrict hv_ker hv S
    have hlow2 : (Δ - (⌈Δ - 1⌉₊ : ℝ)) * coordSupNorm v ≤ coordLpNorm 1 (coordRestrict S v) := by
      have hsnn : 0 ≤ coordSupNorm v := coordSupNorm_nonneg v
      nlinarith
    have hup : coordLpNorm 1 (coordRestrict S v) ≤ (Fintype.card n : ℝ) * α := by
      rw [coordLpNorm_one_eq_sum_abs]
      calc ∑ j, |coordRestrict S v j| ≤ ∑ _j : n, α := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : j ∈ S
            · have hjnot : ¬ α < |v j| := by
                simpa [S, T] using hj
              simpa [hj] using not_lt.mp hjnot
            · simpa [hj] using hα
        _ = (Fintype.card n : ℝ) * α := by simp
    rw [le_div_iff₀ hdenom_pos, mul_comm]
    exact hlow2.trans hup

end SphericalSection

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### Upper Quantiles and `Δ_q`-Spherical Section Error Bounds for CDF Penalties -/

section QuantileAndRecovery

/-- Right-continuous upper quantile `F⁻¹(u) = sup {x ≥ 0 | F x ≤ u}` of a function `F : ℝ → ℝ` on
`[0, ∞)`. -/
noncomputable def upperQuantileOnNonneg (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ F x ≤ u}

lemma upperQuantileOnNonneg_def (F : ℝ → ℝ) (u : ℝ) :
    upperQuantileOnNonneg F u = sSup {x : ℝ | 0 ≤ x ∧ F x ≤ u} := by
  unfold upperQuantileOnNonneg; rfl

lemma upperQuantileOnNonneg_nonneg {F : ℝ → ℝ} {u : ℝ} (h0 : F 0 ≤ u)
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ F x ≤ u}) :
    0 ≤ upperQuantileOnNonneg F u :=
  le_csSup hbdd ⟨le_rfl, h0⟩

/-- Strict exceedance above `upperQuantileOnNonneg F u` implies `u < F t`. -/
theorem lt_of_upperQuantileOnNonneg_lt {F : ℝ → ℝ} {u t : ℝ}
    (hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ F x ≤ u}) (ht0 : 0 ≤ t)
    (ht : upperQuantileOnNonneg F u < t) :
    u < F t := by
  by_contra hnot
  have hmem : t ∈ {x : ℝ | 0 ≤ x ∧ F x ≤ u} := ⟨ht0, not_lt.mp hnot⟩
  exact ht.not_ge (le_csSup hbdd hmem)

/-- Boundedness above of `{x ≥ 0 | F x ≤ u}` when `F` is monotone on `[0, ∞)` and exceeds `u` at
some `M ≥ 0`. -/
theorem bddAbove_sublevel_nonneg {F : ℝ → ℝ} (hmono : MonotoneOn F (Set.Ici 0)) {u M : ℝ}
    (hM0 : 0 ≤ M) (hFM : u < F M) :
    BddAbove {x : ℝ | 0 ≤ x ∧ F x ≤ u} := by
  refine ⟨M, fun x hx ↦ ?_⟩
  by_contra hnot
  have hMx : M ≤ x := (lt_of_not_ge hnot).le
  exact hFM.not_ge ((hmono hM0 hx.1 hMx).trans hx.2)

/-- **Quantitative `ℓ_q` error bound (`1 < q < ∞`)**: if `A` has the `Δ_q`-spherical section
property with `1 ≤ Δ`, `l0Card x = s < 2 ^ (q / (1 - q)) * Δ`, and `xhat` satisfies
`A *ᵥ xhat = A *ᵥ x` and `cdfPenalty F xhat ≤ ⌈Δ - 1⌉₊ - s`, then for
`α = upperQuantileOnNonneg F (1 - 1 / N)`,
`‖xhat - x‖_q ≤ N * α / (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q))`. -/
theorem coordLpNorm_sub_le_of_cdfPenalty_le {m n : Type*} [Fintype n]
    {q Δ : ℝ} (hq : 1 < q) (hΔ1 : 1 ≤ Δ) {A : Matrix m n ℝ}
    (hΔ : PaperLib.Matrix.HasSphericalSection q A Δ) {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_mono : MonotoneOn F (Set.Ici 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hFM : 1 - 1 / (Fintype.card n : ℝ) < F M)
    {x xhat : n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (2 : ℝ) ^ (q / (1 - q)) * Δ)
    (hfeas : A.mulVec xhat = A.mulVec x)
    (hpen : cdfPenalty F xhat ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ)) :
    PaperLib.Matrix.coordLpNorm q (xhat - x) ≤
      (Fintype.card n : ℝ) * upperQuantileOnNonneg F (1 - 1 / (Fintype.card n : ℝ)) /
        (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q)) := by
  classical
  have hq0 : 0 < q := by linarith
  have h1mq : 1 - q < 0 := sub_neg.mpr hq
  let N : ℕ := Fintype.card n
  let u : ℝ := 1 - 1 / (N : ℝ)
  let α : ℝ := upperQuantileOnNonneg F u
  have hu0 : F 0 ≤ u := by
    rw [hF0]
    by_cases hN0 : N = 0
    · simp [u, hN0]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN1
      linarith
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ F t ≤ u} := bddAbove_sublevel_nonneg hF_mono hM0 hFM
  have hα0 : 0 ≤ α := upperQuantileOnNonneg_nonneg hu0 hbdd
  have h2pow : (2 : ℝ) ^ (q / (1 - q)) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
    exact div_nonpos_of_nonneg_of_nonpos hq0.le h1mq.le
  have hs_lt_Δ : (s : ℝ) < Δ := by
    have : (2 : ℝ) ^ (q / (1 - q)) * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right h2pow (by linarith)
    linarith
  have hs_le_ceil : s ≤ ⌈Δ - 1⌉₊ := by
    have hlt_add : (s : ℝ) < (⌈Δ - 1⌉₊ : ℝ) + 1 := by
      have : Δ - 1 ≤ (⌈Δ - 1⌉₊ : ℝ) := Nat.le_ceil (Δ - 1)
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_add)
  let T : Finset n := Finset.univ.filter fun j ↦ α < |xhat j|
  have hT_card : T.card ≤ ⌈Δ - 1⌉₊ - s := by
    by_cases hT0 : T = ∅
    · simp [hT0]
    · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      have hTN : T.card ≤ N := Finset.card_le_univ T
      have hsum_gt : (T.card : ℝ) * u < cdfPenalty F xhat := by
        have h1 : ∑ _j ∈ T, u < ∑ j ∈ T, F |xhat j| := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hT0) fun j hj ↦ ?_
          have hgt : α < |xhat j| := (Finset.mem_filter.mp hj).2
          exact lt_of_upperQuantileOnNonneg_lt hbdd (abs_nonneg _) hgt
        have h2 : ∑ j ∈ T, F |xhat j| ≤ cdfPenalty F xhat := by
          rw [cdfPenalty_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            fun j _ _ ↦ hF_nonneg |xhat j| (abs_nonneg _)
        simpa using h1.trans_le h2
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hTpos.trans hTN)
      have hTu : (T.card : ℝ) - 1 ≤ (T.card : ℝ) * u := by
        dsimp only [u]
        have hdiv : (T.card : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hNpos]
          exact_mod_cast hTN
        calc (T.card : ℝ) - 1 ≤ (T.card : ℝ) - (T.card : ℝ) / (N : ℝ) := by linarith
          _ = (T.card : ℝ) * (1 - 1 / (N : ℝ)) := by ring
      have hlt_sub : (T.card : ℝ) - 1 < ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by linarith
      rw [Nat.cast_sub hs_le_ceil] at hlt_sub
      have hlt_nat : T.card < ⌈Δ - 1⌉₊ - s + 1 := by
        have : (T.card : ℝ) < ((⌈Δ - 1⌉₊ - s + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      exact Nat.lt_succ_iff.mp hlt_nat
  have hdiff_card : (Finset.univ.filter fun j ↦ α < |(xhat - x) j|).card ≤ ⌈Δ - 1⌉₊ := by
    let Sx : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
    have hsub : (Finset.univ.filter fun j ↦ α < |(xhat - x) j|) ⊆ T ∪ Sx := by
      intro j hj
      have hgt : α < |xhat j - x j| := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union]
      by_cases hxj : x j = 0
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        simpa [hxj] using hgt
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    calc (Finset.univ.filter fun j ↦ α < |(xhat - x) j|).card
        ≤ (T ∪ Sx).card := Finset.card_le_card hsub
      _ ≤ T.card + Sx.card := Finset.card_union_le T Sx
      _ ≤ (⌈Δ - 1⌉₊ - s) + s :=
          Nat.add_le_add hT_card (by simpa [Sx, PaperLib.Matrix.l0Card_def] using hs_eq.le)
      _ = ⌈Δ - 1⌉₊ := Nat.sub_add_cancel hs_le_ceil
  have hv_ker : xhat - x ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_sub, sub_eq_zero]
    exact hfeas
  exact hΔ.coordLpNorm_le_of_card_gt_le hq hΔ1 hα0 hv_ker hdiff_card

/-- **Sublevel feasibility of constrained `J`-minimizers (`1 < q < ∞`)**: if `xhat` minimizes
`cdfPenalty F` subject to `A *ᵥ z = A *ᵥ x` and `l0Card x = s < 2 ^ (q / (1 - q)) * Δ`, then
`cdfPenalty F xhat ≤ ⌈Δ - 1⌉₊ - s`. -/
theorem cdfPenalty_minimizer_le_of_sphericalSection {n : Type*} [Fintype n]
    {q Δ : ℝ} (hq : 1 < q) {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF_le : ∀ t ≥ 0, F t ≤ 1) {x xhat : n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (2 : ℝ) ^ (q / (1 - q)) * Δ)
    (hmin : cdfPenalty F xhat ≤ cdfPenalty F x) :
    cdfPenalty F xhat ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hexp_neg : q / (1 - q) = -(q / (q - 1)) := by
    rw [← neg_sub q 1, div_neg]
  have hpow_pos : 0 < (2 : ℝ) ^ (q / (q - 1)) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow_gt_two : (2 : ℝ) < (2 : ℝ) ^ (q / (q - 1)) := by
    have hgt1 : 1 < q / (q - 1) := by
      rw [one_lt_div hqm1]
      linarith
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgt1
  have hmul : (2 : ℝ) ^ (q / (q - 1)) * (s : ℝ) < Δ := by
    have hprod := mul_lt_mul_of_pos_left hs_lt hpow_pos
    rw [← mul_assoc, hexp_neg, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
      one_mul] at hprod
    exact hprod
  have h2s_lt_Δ : (2 * s : ℕ) < Δ := by
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h2 : 2 * (s : ℝ) ≤ (2 : ℝ) ^ (q / (q - 1)) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_gt_two.le hs_nn
    push_cast
    linarith
  have h2s_le_ceil : 2 * s ≤ ⌈Δ - 1⌉₊ := by
    have hlt_add : ((2 * s : ℕ) : ℝ) < (⌈Δ - 1⌉₊ : ℝ) + 1 := by
      have : Δ - 1 ≤ (⌈Δ - 1⌉₊ : ℝ) := Nat.le_ceil (Δ - 1)
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_add)
  have hs_le_sub : s ≤ ⌈Δ - 1⌉₊ - s := by omega
  calc cdfPenalty F xhat ≤ cdfPenalty F x := hmin
    _ ≤ (PaperLib.Matrix.l0Card x : ℝ) := cdfPenalty_le_l0Card hF0 hF_le x
    _ = (s : ℝ) := by rw [hs_eq]
    _ ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by exact_mod_cast hs_le_sub

/-- **Asymptotic convergence to the unique `ℓ_0`-minimizer (`1 < q < ∞`)**: along any parameter
family `θ ↦ F θ` whose upper quantiles `α θ = upperQuantileOnNonneg (F θ) (1 - 1 / N)` converge
to `0` along a filter `l`, any constrained `cdfPenalty (F θ)`-minimizers `xhat θ` converge in `ℓ_q`
to the unique `ℓ_0`-minimizer `x`. -/
theorem tendsto_coordLpNorm_sub_zero_of_sphericalSection {ι : Type*} {l : Filter ι}
    {m n : Type*} [Fintype n]
    {q Δ : ℝ} (hq : 1 < q) (hΔ1 : 1 ≤ Δ) {A : Matrix m n ℝ}
    (hΔ : PaperLib.Matrix.HasSphericalSection q A Δ) {F : ι → ℝ → ℝ}
    (hF0 : ∀ θ, F θ 0 = 0) (hF_nonneg : ∀ θ, ∀ t ≥ 0, 0 ≤ F θ t)
    (hF_le : ∀ θ, ∀ t ≥ 0, F θ t ≤ 1) (hF_mono : ∀ θ, MonotoneOn (F θ) (Set.Ici 0))
    (hFM : ∀ θ, ∃ M ≥ 0, 1 - 1 / (Fintype.card n : ℝ) < F θ M)
    {x : n → ℝ} {xhat : ι → n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (2 : ℝ) ^ (q / (1 - q)) * Δ)
    (hfeas : ∀ θ, A.mulVec (xhat θ) = A.mulVec x)
    (hmin : ∀ θ, cdfPenalty (F θ) (xhat θ) ≤ cdfPenalty (F θ) x)
    (hα : Tendsto (fun θ ↦ upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ))) l (𝓝 0)) :
    Tendsto (fun θ ↦ PaperLib.Matrix.coordLpNorm q (xhat θ - x)) l (𝓝 0) := by
  let C : ℝ := (Fintype.card n : ℝ) / (Δ ^ (1 - 1 / q) - (⌈Δ - 1⌉₊ : ℝ) ^ (1 - 1 / q))
  have hbound : ∀ θ, PaperLib.Matrix.coordLpNorm q (xhat θ - x) ≤
      C * upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ)) := by
    intro θ
    obtain ⟨M, hM0, hFMθ⟩ := hFM θ
    have hpen := cdfPenalty_minimizer_le_of_sphericalSection hq (hF0 θ) (hF_le θ)
      hs_eq hs_lt (hmin θ)
    have herr := coordLpNorm_sub_le_of_cdfPenalty_le hq hΔ1 hΔ (hF0 θ) (hF_nonneg θ) (hF_mono θ)
      hM0 hFMθ hs_eq hs_lt (hfeas θ) hpen
    simpa [C, div_mul_eq_mul_div] using herr
  have hlim : Tendsto (fun θ ↦ C * upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ)))
      l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hα
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun θ ↦ PaperLib.Matrix.coordLpNorm_nonneg q (xhat θ - x)) hbound

/-- **Quantitative `ℓ_∞` error bound (`q = ∞`)**: if `A` has the `Δ_∞`-spherical section
property with `1 ≤ Δ`, `l0Card x = s < (1 / 2) * Δ`, and `xhat` satisfies `A *ᵥ xhat = A *ᵥ x` and
`cdfPenalty F xhat ≤ ⌈Δ - 1⌉₊ - s`, then for `α = upperQuantileOnNonneg F (1 - 1 / N)`,
`‖xhat - x‖_∞ ≤ N * α / (Δ - ⌈Δ - 1⌉₊)`. -/
theorem coordSupNorm_sub_le_of_cdfPenalty_le {m n : Type*} [Fintype n]
    {Δ : ℝ} (hΔ1 : 1 ≤ Δ) {A : Matrix m n ℝ}
    (hΔ : PaperLib.Matrix.HasLinftySphericalSection A Δ) {F : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_mono : MonotoneOn F (Set.Ici 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hFM : 1 - 1 / (Fintype.card n : ℝ) < F M)
    {x xhat : n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (1 / 2 : ℝ) * Δ)
    (hfeas : A.mulVec xhat = A.mulVec x)
    (hpen : cdfPenalty F xhat ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ)) :
    PaperLib.Matrix.coordSupNorm (xhat - x) ≤
      (Fintype.card n : ℝ) * upperQuantileOnNonneg F (1 - 1 / (Fintype.card n : ℝ)) /
        (Δ - (⌈Δ - 1⌉₊ : ℝ)) := by
  classical
  let N : ℕ := Fintype.card n
  let u : ℝ := 1 - 1 / (N : ℝ)
  let α : ℝ := upperQuantileOnNonneg F u
  have hu0 : F 0 ≤ u := by
    rw [hF0]
    by_cases hN0 : N = 0
    · simp [u, hN0]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN1
      linarith
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ F t ≤ u} := bddAbove_sublevel_nonneg hF_mono hM0 hFM
  have hα0 : 0 ≤ α := upperQuantileOnNonneg_nonneg hu0 hbdd
  have hs_le_ceil : s ≤ ⌈Δ - 1⌉₊ := by
    have hlt_add : (s : ℝ) < (⌈Δ - 1⌉₊ : ℝ) + 1 := by
      have : Δ - 1 ≤ (⌈Δ - 1⌉₊ : ℝ) := Nat.le_ceil (Δ - 1)
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_add)
  let T : Finset n := Finset.univ.filter fun j ↦ α < |xhat j|
  have hT_card : T.card ≤ ⌈Δ - 1⌉₊ - s := by
    by_cases hT0 : T = ∅
    · simp [hT0]
    · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      have hTN : T.card ≤ N := Finset.card_le_univ T
      have hsum_gt : (T.card : ℝ) * u < cdfPenalty F xhat := by
        have h1 : ∑ _j ∈ T, u < ∑ j ∈ T, F |xhat j| := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hT0) fun j hj ↦ ?_
          have hgt : α < |xhat j| := (Finset.mem_filter.mp hj).2
          exact lt_of_upperQuantileOnNonneg_lt hbdd (abs_nonneg _) hgt
        have h2 : ∑ j ∈ T, F |xhat j| ≤ cdfPenalty F xhat := by
          rw [cdfPenalty_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            fun j _ _ ↦ hF_nonneg |xhat j| (abs_nonneg _)
        simpa using h1.trans_le h2
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hTpos.trans hTN)
      have hTu : (T.card : ℝ) - 1 ≤ (T.card : ℝ) * u := by
        dsimp only [u]
        have hdiv : (T.card : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hNpos]
          exact_mod_cast hTN
        calc (T.card : ℝ) - 1 ≤ (T.card : ℝ) - (T.card : ℝ) / (N : ℝ) := by linarith
          _ = (T.card : ℝ) * (1 - 1 / (N : ℝ)) := by ring
      have hlt_sub : (T.card : ℝ) - 1 < ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by linarith
      rw [Nat.cast_sub hs_le_ceil] at hlt_sub
      have hlt_nat : T.card < ⌈Δ - 1⌉₊ - s + 1 := by
        have : (T.card : ℝ) < ((⌈Δ - 1⌉₊ - s + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      exact Nat.lt_succ_iff.mp hlt_nat
  have hdiff_card : (Finset.univ.filter fun j ↦ α < |(xhat - x) j|).card ≤ ⌈Δ - 1⌉₊ := by
    let Sx : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
    have hsub : (Finset.univ.filter fun j ↦ α < |(xhat - x) j|) ⊆ T ∪ Sx := by
      intro j hj
      have hgt : α < |xhat j - x j| := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union]
      by_cases hxj : x j = 0
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        simpa [hxj] using hgt
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    calc (Finset.univ.filter fun j ↦ α < |(xhat - x) j|).card
        ≤ (T ∪ Sx).card := Finset.card_le_card hsub
      _ ≤ T.card + Sx.card := Finset.card_union_le T Sx
      _ ≤ (⌈Δ - 1⌉₊ - s) + s :=
          Nat.add_le_add hT_card (by simpa [Sx, PaperLib.Matrix.l0Card_def] using hs_eq.le)
      _ = ⌈Δ - 1⌉₊ := Nat.sub_add_cancel hs_le_ceil
  have hv_ker : xhat - x ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_sub, sub_eq_zero]
    exact hfeas
  exact hΔ.coordSupNorm_le_of_card_gt_le hΔ1 hα0 hv_ker hdiff_card

/-- **Sublevel feasibility of constrained `J`-minimizers (`q = ∞`)**. -/
theorem cdfPenalty_minimizer_le_of_linftySphericalSection {n : Type*} [Fintype n]
    {Δ : ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF_le : ∀ t ≥ 0, F t ≤ 1) {x xhat : n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (1 / 2 : ℝ) * Δ)
    (hmin : cdfPenalty F xhat ≤ cdfPenalty F x) :
    cdfPenalty F xhat ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by
  have h2s_le_ceil : 2 * s ≤ ⌈Δ - 1⌉₊ := by
    have hlt_add : ((2 * s : ℕ) : ℝ) < (⌈Δ - 1⌉₊ : ℝ) + 1 := by
      have : Δ - 1 ≤ (⌈Δ - 1⌉₊ : ℝ) := Nat.le_ceil (Δ - 1)
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_add)
  have hs_le_sub : s ≤ ⌈Δ - 1⌉₊ - s := by omega
  calc cdfPenalty F xhat ≤ cdfPenalty F x := hmin
    _ ≤ (PaperLib.Matrix.l0Card x : ℝ) := cdfPenalty_le_l0Card hF0 hF_le x
    _ = (s : ℝ) := by rw [hs_eq]
    _ ≤ ((⌈Δ - 1⌉₊ - s : ℕ) : ℝ) := by exact_mod_cast hs_le_sub

/-- **Asymptotic convergence to the unique `ℓ_0`-minimizer (`q = ∞`)**. -/
theorem tendsto_coordSupNorm_sub_zero_of_linftySphericalSection {ι : Type*} {l : Filter ι}
    {m n : Type*} [Fintype n]
    {Δ : ℝ} (hΔ1 : 1 ≤ Δ) {A : Matrix m n ℝ}
    (hΔ : PaperLib.Matrix.HasLinftySphericalSection A Δ) {F : ι → ℝ → ℝ}
    (hF0 : ∀ θ, F θ 0 = 0) (hF_nonneg : ∀ θ, ∀ t ≥ 0, 0 ≤ F θ t)
    (hF_le : ∀ θ, ∀ t ≥ 0, F θ t ≤ 1) (hF_mono : ∀ θ, MonotoneOn (F θ) (Set.Ici 0))
    (hFM : ∀ θ, ∃ M ≥ 0, 1 - 1 / (Fintype.card n : ℝ) < F θ M)
    {x : n → ℝ} {xhat : ι → n → ℝ} {s : ℕ} (hs_eq : PaperLib.Matrix.l0Card x = s)
    (hs_lt : (s : ℝ) < (1 / 2 : ℝ) * Δ)
    (hfeas : ∀ θ, A.mulVec (xhat θ) = A.mulVec x)
    (hmin : ∀ θ, cdfPenalty (F θ) (xhat θ) ≤ cdfPenalty (F θ) x)
    (hα : Tendsto (fun θ ↦ upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ))) l (𝓝 0)) :
    Tendsto (fun θ ↦ PaperLib.Matrix.coordSupNorm (xhat θ - x)) l (𝓝 0) := by
  let C : ℝ := (Fintype.card n : ℝ) / (Δ - (⌈Δ - 1⌉₊ : ℝ))
  have hbound : ∀ θ, PaperLib.Matrix.coordSupNorm (xhat θ - x) ≤
      C * upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ)) := by
    intro θ
    obtain ⟨M, hM0, hFMθ⟩ := hFM θ
    have hpen := cdfPenalty_minimizer_le_of_linftySphericalSection (hF0 θ) (hF_le θ)
      hs_eq hs_lt (hmin θ)
    have herr := coordSupNorm_sub_le_of_cdfPenalty_le hΔ1 hΔ (hF0 θ) (hF_nonneg θ) (hF_mono θ)
      hM0 hFMθ hs_eq hs_lt (hfeas θ) hpen
    simpa [C, div_mul_eq_mul_div] using herr
  have hlim : Tendsto (fun θ ↦ C * upperQuantileOnNonneg (F θ) (1 - 1 / (Fintype.card n : ℝ)))
      l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hα
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun θ ↦ PaperLib.Matrix.coordSupNorm_nonneg (xhat θ - x)) hbound

end QuantileAndRecovery

end PaperLib.Optimization
