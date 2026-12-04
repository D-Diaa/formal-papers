/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Matrix Log-Series Potential and Gaussian Diagonal Interpolation

Reusable theory (under standard Lean axioms) for the spectral truncated log-series barrier
potential, its functional-calculus trace identity, the Gaussian log-partition interpolation
functional connecting diagonal and full symmetric matrix pencils, and a second-derivative
endpoint lower bound on `[0, 1]`:

1. **Truncated log-series potential and spectral trace**:
   `PaperLib.ProbabilityTheory.truncLogSeriesPotential`,
   `PaperLib.ProbabilityTheory.traceTruncLogSeriesPotential`, summability, nonnegativity,
   `cfc`-trace identity, and vanishing at `0`.
2. **Gaussian diagonal/off-diagonal log-partition interpolation and calculus lower bound**:
   `PaperLib.ProbabilityTheory.gaussianDiagInterpLogIntegral`, unconditional zero-matrix witness
   `PaperLib.ProbabilityTheory.gaussianDiagInterpLogIntegral_zero`, and the general second-order
   interpolation inequality `PaperLib.ProbabilityTheory.sub_half_le_of_second_derivWithin_ge`.

## Main definitions

* `PaperLib.ProbabilityTheory.truncLogSeriesPotential`: truncated log-series barrier potential
  `φ_{q,a,b}(z)` on `(-1, 1)` for `q : ℕ+`, extended by `0` outside `(-1, 1)`.
* `PaperLib.ProbabilityTheory.traceTruncLogSeriesPotential`: spectral trace of
  `truncLogSeriesPotential q a b` on real symmetric matrices.
* `PaperLib.ProbabilityTheory.gaussianDiagInterpLogIntegral`: Gaussian log-partition interpolation
  functional `F(t)` interpolating between diagonal and full matrix entries.

## Main results

* `PaperLib.ProbabilityTheory.truncLogSeriesPotential_zero`,
  `PaperLib.ProbabilityTheory.truncLogSeriesPotential_eq_of_abs_lt_one`,
  `PaperLib.ProbabilityTheory.truncLogSeriesPotential_eq_zero_of_one_le_abs`,
  `PaperLib.ProbabilityTheory.truncLogSeriesPotential_neg`,
  `PaperLib.ProbabilityTheory.truncLogSeriesPotential_summable`,
  `PaperLib.ProbabilityTheory.truncLogSeriesPotential_nonneg`: vanishing at `0`, piecewise
  evaluation, evenness, convergence on `(-1, 1)`, and nonnegativity for `0 ≤ b ≤ a`.
* `PaperLib.ProbabilityTheory.traceTruncLogSeriesPotential_eq_trace_cfc`,
  `PaperLib.ProbabilityTheory.traceTruncLogSeriesPotential_zero`,
  `PaperLib.ProbabilityTheory.traceTruncLogSeriesPotential_nonneg`: functional-calculus equivalence,
  vanishing at `0`, and nonnegativity on symmetric contractions.
* `PaperLib.ProbabilityTheory.gaussianDiagInterpLogIntegral_zero`: zero-matrix evaluation.
* `PaperLib.ProbabilityTheory.sub_half_le_of_second_derivWithin_ge`: second-derivative endpoint
  lower bound `F 0 - M / 2 ≤ F 1` on `[0, 1]`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, Ch. 2 and Ch. 4.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021], 3rd ed., Probability Theory
  and Stochastic Modelling **99**, Springer Nature Switzerland, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Gaussian measure, matrix potential, functional calculus, interpolation
-/

noncomputable section

open Filter InnerProductSpace MeasureTheory _root_.ProbabilityTheory Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma abs_eigenvalue_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) (j : ι) :
    |hH.eigenvalues j| < 1 := by
  have heig : H.toEuclideanLin (hH.eigenvectorBasis j) =
      hH.eigenvalues j • hH.eigenvectorBasis j := by
    ext i
    simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis j) i
  have hunit : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have h1 : |hH.eigenvalues j| =
      ‖H.toEuclideanLin.toContinuousLinearMap (hH.eigenvectorBasis j)‖ := by
    change |hH.eigenvalues j| = ‖H.toEuclideanLin (hH.eigenvectorBasis j)‖
    rw [heig, norm_smul, Real.norm_eq_abs, hunit, mul_one]
  rw [h1]
  have hle := H.toEuclideanLin.toContinuousLinearMap.le_opNorm (hH.eigenvectorBasis j)
  rw [hunit, mul_one] at hle
  exact hle.trans_lt hnorm

private lemma monotoneOn_add_of_deriv_nonneg {g p : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hp : Differentiable ℝ p)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ derivWithin g (Set.Icc 0 1) t + deriv p t) :
    MonotoneOn (fun t ↦ g t + p t) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hg_cont.add hp.continuous.continuousOn)
    ?_ ?_
  · rw [interior_Icc]
    exact hg_diff.add hp.differentiableOn
  · intro t ht
    rw [interior_Icc] at ht
    have hnhds_oo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hnhds_cc : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hgd : DifferentiableAt ℝ g t := (hg_diff t ht).differentiableAt hnhds_oo
    have hda : deriv (fun u ↦ g u + p u) t = deriv g t + deriv p t := deriv_add hgd (hp t)
    rw [hda, ← derivWithin_of_mem_nhds hnhds_cc]
    exact hderiv t ht

end Helpers

/-! ### Truncated Log-Series Potential and Spectral Trace -/

section Potential

/-- Truncated log-series barrier potential
`φ_{q, a, b}(z) = -b log(1 - z^2) + (a - b) ∑_{j=0}^∞ z^{2(j+q)} / (j + q)` for `|z| < 1`
and `q : ℕ+`, extended by `0` outside `(-1, 1)`. -/
public def truncLogSeriesPotential (q : ℕ+) (a b z : ℝ) : ℝ :=
  if |z| < 1 then
    -b * Real.log (1 - z ^ 2) +
      (a - b) * ∑' j : ℕ, z ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ)
  else 0

/-- For `q : ℕ+`, the truncated log-series potential vanishes at `z = 0`. -/
@[simp]
public lemma truncLogSeriesPotential_zero (q : ℕ+) (a b : ℝ) :
    truncLogSeriesPotential q a b 0 = 0 := by
  rw [truncLogSeriesPotential]
  have hz : |(0 : ℝ)| < 1 := by norm_num
  simp only [hz, ↓reduceIte]
  have hterm : ∀ j : ℕ,
      (0 : ℝ) ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ) = 0 := fun j ↦ by
    have hpow : 2 * (j + (q : ℕ)) ≠ 0 := by have := q.pos; omega
    rw [zero_pow hpow, zero_div]
  simp_rw [hterm, tsum_zero]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero, sub_zero, Real.log_one]

/-- Evaluation of `truncLogSeriesPotential q a b z` on the open interval `(-1, 1)`. -/
public lemma truncLogSeriesPotential_eq_of_abs_lt_one (q : ℕ+) (a b : ℝ) {z : ℝ} (hz : |z| < 1) :
    truncLogSeriesPotential q a b z =
      -b * Real.log (1 - z ^ 2) +
        (a - b) * ∑' j : ℕ, z ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ) := by
  simp only [truncLogSeriesPotential, hz, ↓reduceIte]

/-- Outside `(-1, 1)`, `truncLogSeriesPotential q a b z` vanishes. -/
public lemma truncLogSeriesPotential_eq_zero_of_one_le_abs (q : ℕ+) (a b : ℝ) {z : ℝ}
    (hz : 1 ≤ |z|) :
    truncLogSeriesPotential q a b z = 0 := by
  simp only [truncLogSeriesPotential, not_lt.mpr hz, ↓reduceIte]

/-- The truncated log-series potential is even in `z`. -/
@[simp]
public lemma truncLogSeriesPotential_neg (q : ℕ+) (a b z : ℝ) :
    truncLogSeriesPotential q a b (-z) = truncLogSeriesPotential q a b z := by
  simp only [truncLogSeriesPotential, abs_neg, neg_sq, pow_mul]

/-- When `|z| < 1` and `q : ℕ+`, the tail series `∑_{j=0}^∞ z^{2(j+q)} / (j + q)` is
summable. -/
public lemma truncLogSeriesPotential_summable (q : ℕ+) {z : ℝ} (hz : |z| < 1) :
    Summable (fun j : ℕ ↦ z ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ)) := by
  have hz2 : z ^ 2 < 1 := by nlinarith [abs_lt.mp hz]
  have hgeom : Summable (fun j : ℕ ↦ (z ^ 2) ^ (j + (q : ℕ))) :=
    (summable_nat_add_iff (q : ℕ)).mpr (summable_geometric_of_lt_one (sq_nonneg z) hz2)
  refine hgeom.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [pow_mul]
    exact div_nonneg (pow_nonneg (sq_nonneg z) _) (Nat.cast_nonneg _)
  · rw [pow_mul]
    have hge : (1 : ℝ) ≤ ((j + (q : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast le_trans q.pos (Nat.le_add_left (q : ℕ) j)
    exact div_le_self (pow_nonneg (sq_nonneg z) _) hge

/-- For `q : ℕ+`, `0 ≤ b ≤ a`, and `|z| < 1`, the truncated log-series potential is
nonnegative. -/
public lemma truncLogSeriesPotential_nonneg (q : ℕ+) {a b z : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hz : |z| < 1) :
    0 ≤ truncLogSeriesPotential q a b z := by
  rw [truncLogSeriesPotential]
  simp only [hz, ↓reduceIte]
  have hz2_lt : z ^ 2 < 1 := by nlinarith [abs_lt.mp hz]
  have hlog : Real.log (1 - z ^ 2) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [sq_nonneg z])
  have htsum : 0 ≤ ∑' j : ℕ, z ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ) :=
    tsum_nonneg fun j ↦ by
      rw [pow_mul]
      have hden : (0 : ℝ) < ((j + (q : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le q.pos (Nat.le_add_left (q : ℕ) j)
      exact div_nonneg (pow_nonneg (sq_nonneg z) _) hden.le
  have h1 : 0 ≤ -b * Real.log (1 - z ^ 2) := by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg hb (neg_nonneg.mpr hlog)
  have h2 : 0 ≤ (a - b) * ∑' j : ℕ, z ^ (2 * (j + (q : ℕ))) / ((j + (q : ℕ) : ℕ) : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hba) htsum
  linarith

/-- Spectral trace of `truncLogSeriesPotential q a b` on a real symmetric matrix `H` (zero if
`H` is not Hermitian). -/
public def traceTruncLogSeriesPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ+) (a b : ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  if hH : H.IsHermitian then
    ∑ i : ι, truncLogSeriesPotential q a b (hH.eigenvalues i)
  else 0

/-- When `H` is real symmetric, `traceTruncLogSeriesPotential q a b H` agrees with the
functional-calculus trace `(cfc (truncLogSeriesPotential q a b) H).trace`. -/
public theorem traceTruncLogSeriesPotential_eq_trace_cfc {ι : Type*} [Fintype ι]
    [DecidableEq ι] (q : ℕ+) (a b : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    traceTruncLogSeriesPotential q a b H =
      (cfc (truncLogSeriesPotential q a b) H).trace := by
  have hHer : H.IsHermitian := isHermitian_iff_isSymm.mpr hH
  rw [traceTruncLogSeriesPotential]
  simp only [hHer, ↓reduceDIte, hHer.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

/-- For `q : ℕ+`, the spectral trace of `truncLogSeriesPotential` at the zero matrix vanishes. -/
@[simp]
public lemma traceTruncLogSeriesPotential_zero (ι : Type*) [Fintype ι] [DecidableEq ι]
    (q : ℕ+) (a b : ℝ) :
    traceTruncLogSeriesPotential q a b (0 : Matrix ι ι ℝ) = 0 := by
  have hHer : (0 : Matrix ι ι ℝ).IsHermitian := isHermitian_zero
  have heig : hHer.eigenvalues = 0 := hHer.eigenvalues_eq_zero_iff.mpr rfl
  simp [traceTruncLogSeriesPotential, heig]

/-- For `q : ℕ+`, `0 ≤ b ≤ a`, and symmetric contraction `H` with `‖H‖_op < 1`, the spectral trace
`traceTruncLogSeriesPotential q a b H` is nonnegative. -/
public lemma traceTruncLogSeriesPotential_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ+) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    0 ≤ traceTruncLogSeriesPotential q a b H := by
  have hHer : H.IsHermitian := isHermitian_iff_isSymm.mpr hH
  rw [traceTruncLogSeriesPotential]
  simp only [hHer, ↓reduceDIte]
  exact Finset.sum_nonneg fun i _ ↦
    truncLogSeriesPotential_nonneg q hb hba (abs_eigenvalue_lt_one hHer hnorm i)

end Potential

/-! ### Gaussian Diagonal Interpolation and Second-Derivative Lower Bound -/

section Interpolation

/-- Gaussian log-partition interpolation functional
`F(t) = log ∫_{‖B_t(x)‖_op < 1} exp (-tr φ_{q,a,b}(B_t(x))) dγ(x)` for the matrix
interpolation `B_t(x) = diag(H(x)) + t • (H(x) - diag(H(x)))`, where
`H(x) = ∑ i, x_i B_i`. -/
public def gaussianDiagInterpLogIntegral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (q : ℕ+) (a b : ℝ) (B : κ → Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  Real.log
    (∫ x : EuclideanSpace ℝ κ,
      let H := ∑ i, x i • B i
      let M := Matrix.diagonal H.diag + t • (H - Matrix.diagonal H.diag)
      if ‖M.toEuclideanLin.toContinuousLinearMap‖ < 1 then
        Real.exp (-traceTruncLogSeriesPotential q a b M)
      else 0 ∂stdGaussian (EuclideanSpace ℝ κ))

/-- Zero-matrix evaluation of `gaussianDiagInterpLogIntegral`: when `B = 0` and `q : ℕ+`,
`gaussianDiagInterpLogIntegral q a b 0 t = 0` for every `t : ℝ`. -/
@[simp]
public theorem gaussianDiagInterpLogIntegral_zero (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] (q : ℕ+) (a b t : ℝ) :
    gaussianDiagInterpLogIntegral q a b (0 : κ → Matrix ι ι ℝ) t = 0 := by
  rw [gaussianDiagInterpLogIntegral]
  have hM : ∀ x : EuclideanSpace ℝ κ,
      Matrix.diagonal (∑ i, x i • (0 : κ → Matrix ι ι ℝ) i).diag +
        t • ((∑ i, x i • (0 : κ → Matrix ι ι ℝ) i) -
          Matrix.diagonal (∑ i, x i • (0 : κ → Matrix ι ι ℝ) i).diag) = 0 :=
    fun x ↦ by simp
  simp_rw [hM]
  simp

/-- Second-derivative interpolation lower bound on `[0, 1]`: if `F : ℝ → ℝ` is `C^2` on `[0, 1]`
with `derivWithin F (Set.Icc 0 1) 0 = 0` and
`-M ≤ derivWithin (derivWithin F (Set.Icc 0 1)) (Set.Icc 0 1) t` for all `t ∈ [0, 1]`, then
`F 0 - M / 2 ≤ F 1`. -/
public theorem sub_half_le_of_second_derivWithin_ge {F : ℝ → ℝ} {M : ℝ}
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc 0 1))
    (hderiv0 : derivWithin F (Set.Icc 0 1) 0 = 0)
    (hsec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -M ≤ derivWithin (derivWithin F (Set.Icc 0 1)) (Set.Icc 0 1) t) :
    F 0 - M / 2 ≤ F 1 := by
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hF1 : ContDiffOn ℝ 1 (derivWithin F (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hC2.derivWithin hU (by norm_num)
  -- Step 1: Compensate `F'` by `M * t` to deduce `0 ≤ F' t + M * t` on `[0, 1]`.
  have hg_mono : MonotoneOn (fun t ↦ derivWithin F (Set.Icc 0 1) t + M * t) (Set.Icc 0 1) := by
    refine monotoneOn_add_of_deriv_nonneg hF1.continuousOn
      ((hF1.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self)
      ((differentiable_const M).mul differentiable_id) fun t ht ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ M * u) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    rw [hlin.deriv]
    have hbd := hsec t (Set.Ioo_subset_Icc_self ht)
    linarith
  have hderiv_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ derivWithin F (Set.Icc 0 1) t + M * t := by
    intro t ht
    have h0 := hg_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simpa only [hderiv0, mul_zero, add_zero] using h0
  -- Step 2: Compensate `F` by `(M / 2) * t ^ 2` and evaluate monotonicity on `[0, 1]`.
  have hh_mono : MonotoneOn (fun t ↦ F t + (M / 2) * t ^ 2) (Set.Icc 0 1) := by
    refine monotoneOn_add_of_deriv_nonneg hC2.continuousOn
      ((hC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self)
      ((differentiable_const (M / 2)).mul (differentiable_id.pow 2)) fun t ht ↦ ?_
    have hsq : HasDerivAt (fun u : ℝ ↦ (M / 2) * u ^ 2) (M * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (M / 2) using 1
      ring
    rw [hsq.deriv]
    exact hderiv_ge t (Set.Ioo_subset_Icc_self ht)
  have h01 := hh_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    one_pow, mul_one] at h01
  linarith

-- Non-degenerate quadratic witness for `sub_half_le_of_second_derivWithin_ge`: `F(t) = -t^2`,
-- `M = 2`, achieving equality `F(0) - 2 / 2 = -1 = F(1)`.
example : (fun t : ℝ ↦ -t ^ 2) 0 - 2 / 2 ≤ (fun t : ℝ ↦ -t ^ 2) 1 := by
  refine sub_half_le_of_second_derivWithin_ge (F := fun t : ℝ ↦ -t ^ 2) (M := 2) ?_ ?_ ?_
  · exact (contDiff_id.pow 2).neg.contDiffOn
  · have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * 0)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
    rw [hd.hasDerivWithinAt.derivWithin (hU 0 (Set.left_mem_Icc.mpr zero_le_one))]
    norm_num
  · intro t ht
    have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have heq : Set.EqOn (derivWithin (fun u : ℝ ↦ -u ^ 2) (Set.Icc 0 1))
        (fun u : ℝ ↦ -(2 * u)) (Set.Icc 0 1) := fun u hu ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).fun_neg
      exact hd.hasDerivWithinAt.derivWithin (hU u hu)
    rw [derivWithin_congr heq (heq ht)]
    have hd2 : HasDerivAt (fun u : ℝ ↦ -(2 * u)) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).fun_neg
    rw [hd2.hasDerivWithinAt.derivWithin (hU t ht)]

end Interpolation

end PaperLib.ProbabilityTheory
