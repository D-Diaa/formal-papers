module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.BackwardError
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.ScalingSquaring
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unconditional Banach-Algebra Backward-Error Bounds for $\varphi_1$ Algorithms

This module establishes unconditional Banach-algebra backward-error convergence, norm bounds,
analytic continuation across $\mathcal{D}_m$, and step-size equivalences for truncated-Taylor
$\varphi_1$ algorithms:

1. **Banach-algebra backward-error series $\Delta x = \sum_{k=0}^\infty c_{m,k+m+2} x^{k+m+2}$**:
   absolute convergence and bound
   $\|\Delta x\| \le \|x\| \tilde{h}_{m+2}(\alpha_p(x)) \le \|x\| \tilde{h}_{m+2}(\theta)$
   whenever $1 \le p$, $p(p - 1) \le m + 2$, and $\alpha_p(x) \le \theta \in \mathcal{D}_m$;
   identification $\Delta x = h_{m+2}(x)$ when $W_m(\alpha_p(x)) < 1$; and analytic continuation
   proving $\exp(x + \Delta x) = \tilde{T}_m(x)$ across all of $\mathcal{D}_m$.
2. **Algorithmic backward-error corollaries and optimal step characterizations**:
   scaling-and-modified-squaring and scaling-and-sum backward-error bounds and telescoping
   identities, matrix-vector backward error under the matrix $1$-norm, optimal integer step
   equivalences, and a nontrivial `Fin 2` witness.

## Main definitions

- `PaperLib.NumericalAnalysis.phiBackwardErrorSeries`: logarithmic backward-error power series
  $\Delta x = \sum_{k=0}^\infty c_{m, k+m+2} x^{k+m+2}$.

## Main results

- `PaperLib.NumericalAnalysis.phiBackwardErrorSeries_def`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorSeries_zero`,
  `PaperLib.NumericalAnalysis.commute_phiBackwardErrorSeries`,
  `PaperLib.NumericalAnalysis.commute_phiBackwardErrorSeries_self`:
  unfolding, zero evaluation, and commutation preservation.
- `PaperLib.NumericalAnalysis.hasSum_phiBackwardErrorSeries`,
  `PaperLib.NumericalAnalysis.norm_phiBackwardErrorSeries_le`,
  `PaperLib.NumericalAnalysis.norm_phiBackwardErrorSeries_le_majorant`,
  `PaperLib.NumericalAnalysis.phiBackwardErrorSeries_eq_phiBackwardError`,
  `PaperLib.NumericalAnalysis.exp_add_phiBackwardErrorSeries`:
  Banach-algebra convergence, Al-Mohy–Higham norm bounds, identification with
  `PaperLib.NumericalAnalysis.phiBackwardError`, and analytic continuation across $\mathcal{D}_m$.
- `PaperLib.NumericalAnalysis.norm_scalingSquaring_backwardError_le`,
  `PaperLib.NumericalAnalysis.mul_phiScalingSquaring_eq_exp_add_sub_one`,
  `PaperLib.NumericalAnalysis.phiScalingSquaring_mul_eq_exp_add_sub_one`,
  `PaperLib.NumericalAnalysis.scalingSquaring_backwardError_eq_phiBackwardError`,
  `PaperLib.NumericalAnalysis.norm_scalingSum_backwardError_le`,
  `PaperLib.NumericalAnalysis.mul_phiScalingSum_eq_exp_add_sub_one`,
  `PaperLib.NumericalAnalysis.phiScalingSum_mul_eq_exp_add_sub_one`,
  `PaperLib.NumericalAnalysis.scalingSum_backwardError_eq_phiBackwardError`,
  `PaperLib.NumericalAnalysis.matrix_mulVec_phiScalingSumVec_backwardError`:
  scaling-and-modified-squaring and scaling-and-sum backward-error bounds, exact exponential
  identities, and matrix $1$-norm vector-action backward error.
- `PaperLib.NumericalAnalysis.two_pow_inv_mul_le_iff`,
  `PaperLib.NumericalAnalysis.two_pow_inv_mul_le_threshold_iff`,
  `PaperLib.NumericalAnalysis.nat_inv_mul_le_iff`,
  `PaperLib.NumericalAnalysis.nat_inv_mul_le_threshold_iff`:
  optimal integer scaling-step characterizations.
- `PaperLib.NumericalAnalysis.exists_nonDiag_phiBackwardErrorSeries_fin_two`:
  nontrivial `Fin 2` witness under the matrix $1$-norm.

## References

- A. H. Al-Mohy and N. J. Higham, *Computing the Action of the Matrix Exponential, with an
  Application to Exponential Integrators*, SIAM Journal on Scientific Computing **33** (2011),
  no. 2, 488–511, `doi:10.1137/100788860`.
- N. J. Higham, *Functions of Matrices: Theory and Computation*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`.
-/

public section

open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.NumericalAnalysis

/-! ### General Banach-Algebra Backward-Error Theorem and Algorithmic Corollaries -/

section BanachBackwardError

private lemma rat_smul_eq_real_smul {A : Type*} [Ring A] [Algebra ℝ A] [Algebra ℚ A]
    (q : ℚ) (y : A) : q • y = (q : ℝ) • y := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1
  exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ A)
    ((algebraMap ℝ A).comp (algebraMap ℚ ℝ))) q

/-- Logarithmic backward-error series
$\Delta x = \sum_{k=0}^\infty c_{m, k+m+2} x^{k+m+2}$. -/
noncomputable def phiBackwardErrorSeries {A : Type*} [Ring A] [TopologicalSpace A]
    [Algebra ℚ A] (m : ℕ) (x : A) : A :=
  ∑' k : ℕ, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))

/-- Definitional unfolding of `phiBackwardErrorSeries`. -/
theorem phiBackwardErrorSeries_def {A : Type*} [Ring A] [TopologicalSpace A]
    [Algebra ℚ A] (m : ℕ) (x : A) :
    phiBackwardErrorSeries m x =
      ∑' k : ℕ, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2)) := by rfl

/-- At `x = 0`, `phiBackwardErrorSeries m 0 = 0`. -/
@[simp, grind =]
theorem phiBackwardErrorSeries_zero {A : Type*} [Ring A] [TopologicalSpace A]
    [Algebra ℚ A] (m : ℕ) : phiBackwardErrorSeries m (0 : A) = 0 := by
  rw [phiBackwardErrorSeries_def]
  have hzero : (fun k : ℕ ↦ phiLogCoeff m (k + (m + 2)) • (0 : A) ^ (k + (m + 2))) = 0 := by
    funext k
    simp [zero_pow (show k + (m + 2) ≠ 0 by omega)]
  rw [hzero]
  exact tsum_zero

/-- Commutation preservation for `phiBackwardErrorSeries` in any Hausdorff topological
`ℚ`-algebra. -/
theorem commute_phiBackwardErrorSeries {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] [Algebra ℚ A] {x y : A} (h : Commute x y) (m : ℕ) :
    Commute (phiBackwardErrorSeries m x) y := by
  rw [phiBackwardErrorSeries_def]
  by_cases hsum : Summable fun k : ℕ ↦ phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))
  · have hlim : Filter.Tendsto
        (fun s : Finset ℕ ↦ ∑ k ∈ s, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2)))
        Filter.atTop
        (𝓝 (∑' k : ℕ, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2)))) := hsum.hasSum
    have hl : Filter.Tendsto
        (fun s : Finset ℕ ↦ (∑ k ∈ s, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))) * y)
        Filter.atTop
        (𝓝 ((∑' k : ℕ, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))) * y)) :=
      (continuous_mul_const y).continuousAt.tendsto.comp hlim
    have hr : Filter.Tendsto
        (fun s : Finset ℕ ↦ y * (∑ k ∈ s, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))))
        Filter.atTop
        (𝓝 (y * (∑' k : ℕ, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))))) :=
      (continuous_const_mul y).continuousAt.tendsto.comp hlim
    have heq :
        (fun s : Finset ℕ ↦ (∑ k ∈ s, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))) * y) =
          fun s : Finset ℕ ↦ y * (∑ k ∈ s, phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))) := by
      funext s
      exact (Commute.sum_left s _ _ fun k _ ↦ (h.pow_left (k + (m + 2))).smul_left _).eq
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  · rw [tsum_eq_zero_of_not_summable hsum]
    exact Commute.zero_left y

/-- Every element `x` commutes with `phiBackwardErrorSeries m x` in any Hausdorff topological
`ℚ`-algebra. -/
theorem commute_phiBackwardErrorSeries_self {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] [Algebra ℚ A] (m : ℕ) (x : A) :
    Commute (phiBackwardErrorSeries m x) x :=
  commute_phiBackwardErrorSeries (Commute.refl x) m

private lemma coeff_pow_eq_zero_of_lt {P : PowerSeries ℚ} {d : ℕ}
    (hP : ∀ i < d, PowerSeries.coeff i P = 0) :
    ∀ l n : ℕ, n < l * d → PowerSeries.coeff n (P ^ l) = 0
  | 0, _, hn => by simp at hn
  | l + 1, n, hn => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 < l * d
    · rw [coeff_pow_eq_zero_of_lt hP l p.1 hp1, zero_mul]
    · have hp2 : p.2 < d := by nlinarith
      rw [hP p.2 hp2, mul_zero]

private lemma coeff_absExpTaylorErrSeries_pow_nonneg (m : ℕ) :
    ∀ l n : ℕ, 0 ≤ PowerSeries.coeff n (absExpTaylorErrSeries m ^ l)
  | 0, n => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> positivity
  | l + 1, n => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (coeff_absExpTaylorErrSeries_pow_nonneg m l p.1) ?_
    rw [coeff_absExpTaylorErrSeries]
    exact abs_nonneg _

private lemma abs_coeff_expTaylorErrSeries_pow_le (m : ℕ) :
    ∀ l n : ℕ,
      |PowerSeries.coeff n (expTaylorErrSeries m ^ l)| ≤
        PowerSeries.coeff n (absExpTaylorErrSeries m ^ l)
  | 0, n => by
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | l + 1, n => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, coeff_absExpTaylorErrSeries, ← expTaylorErrCoeff_def]
    exact mul_le_mul_of_nonneg_right (abs_coeff_expTaylorErrSeries_pow_le m l p.1) (abs_nonneg _)

private lemma summable_coeff_absExpTaylorErrSeries_pow_mul (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ j : ℕ, 1 ≤ j →
      Summable (fun k : ℕ ↦ ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) * r ^ k) ∧
        ∑' k : ℕ, ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ j) : ℚ) : ℝ) * r ^ k =
          expTaylorErrMajorant m r ^ j
  | 0, hj => by omega
  | 1, _ => by
    have hshift :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff (k + (m + 2)) (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) *
            r ^ (k + (m + 2))) := by
      refine (summable_expTaylorErrMajorant m r).congr fun k ↦ ?_
      simp only [pow_one, coeff_absExpTaylorErrSeries, Rat.cast_abs]
    have hsum :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ k) :=
      (summable_nat_add_iff (G := ℝ) (m + 2)).mp hshift
    refine ⟨hsum, ?_⟩
    rw [← hsum.sum_add_tsum_nat_add (m + 2)]
    have hinit :
        ∑ i ∈ Finset.range (m + 2),
          ((PowerSeries.coeff i (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [pow_one, coeff_absExpTaylorErrSeries,
          expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          abs_zero, Rat.cast_zero, zero_mul]
    rw [hinit, zero_add, pow_one, expTaylorErrMajorant_def, pow_one]
    refine tsum_congr fun k ↦ ?_
    simp only [coeff_absExpTaylorErrSeries, Rat.cast_abs]
  | j + 2, _ => by
    obtain ⟨hu_sum, hu_eq⟩ := summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)
    obtain ⟨hv_sum, hv_eq⟩ := summable_coeff_absExpTaylorErrSeries_pow_mul m hr 1 le_rfl
    let u : ℕ → ℝ := fun k ↦
      ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 1)) : ℚ) : ℝ) * r ^ k
    let v : ℕ → ℝ := fun k ↦
      ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ 1) : ℚ) : ℝ) * r ^ k
    have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg
      (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (j + 1) k)) (pow_nonneg hr k)
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ mul_nonneg
      (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m 1 k)) (pow_nonneg hr k)
    have huv_prod : Summable fun p : ℕ × ℕ ↦ u p.1 * v p.2 :=
      Summable.mul_of_nonneg hu_sum hv_sum hu_nn hv_nn
    have hconv_eq :
        (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, u p.1 * v p.2) =
          fun k : ℕ ↦
            ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 2)) : ℚ) : ℝ) * r ^ k := by
      funext k
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul, Rat.cast_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      dsimp only [u, v]
      rw [pow_one, Rat.cast_mul, ← hp_eq, pow_add]
      ring
    have hconv_sum :
        Summable (fun k : ℕ ↦
          ((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 2)) : ℚ) : ℝ) * r ^ k) := by
      rw [← hconv_eq]
      exact summable_sum_mul_antidiagonal_of_summable_mul huv_prod
    refine ⟨hconv_sum, ?_⟩
    rw [← hconv_eq, ← hu_sum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv_sum huv_prod,
      hu_eq, hv_eq, pow_one, ← pow_succ]

@[irreducible] private noncomputable def gridTerm (m : ℕ) (r : ℝ) (q : ℕ × ℕ) : ℝ :=
  (1 / ((q.1 + 1 : ℕ) : ℝ)) *
    (((PowerSeries.coeff q.2 (absExpTaylorErrSeries m ^ (q.1 + 1)) : ℚ) : ℝ) * r ^ q.2)

private lemma gridTerm_apply (m : ℕ) (r : ℝ) (j k : ℕ) :
    gridTerm m r (j, k) =
      (1 / ((j + 1 : ℕ) : ℝ)) *
        (((PowerSeries.coeff k (absExpTaylorErrSeries m ^ (j + 1)) : ℚ) : ℝ) * r ^ k) := by
  unfold gridTerm; rfl

private lemma summable_gridTerm (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hmaj : expTaylorErrMajorant m r < 1) :
    Summable (gridTerm m r) := by
  let S := expTaylorErrMajorant m r
  have hS_nn : 0 ≤ S := expTaylorErrMajorant_nonneg m hr
  have hf_nn : ∀ q : ℕ × ℕ, 0 ≤ gridTerm m r q := fun q ↦ by
    rw [gridTerm_apply]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (q.1 + 1) q.2))
        (pow_nonneg hr q.2))
  have hrow_sum (j : ℕ) : Summable fun k : ℕ ↦ gridTerm m r (j, k) := by
    rw [funext (gridTerm_apply m r j)]
    exact ((summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)).1).mul_left _
  have hlog_shift :
      HasSum (fun j : ℕ ↦ (1 / ((j + 1 : ℕ) : ℝ)) * S ^ (j + 1)) (-Real.log (1 - S)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hS_nn])).congr_fun fun j ↦ by
      push_cast; ring
  have hcol_sum : Summable fun j : ℕ ↦ ∑' k : ℕ, gridTerm m r (j, k) := by
    have hrow_eq : (fun j : ℕ ↦ ∑' k : ℕ, gridTerm m r (j, k)) =
        fun j : ℕ ↦ (1 / ((j + 1 : ℕ) : ℝ)) * S ^ (j + 1) := by
      funext j
      rw [funext (gridTerm_apply m r j), tsum_mul_left,
        (summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)).2]
    rw [hrow_eq]
    exact hlog_shift.summable
  exact (summable_prod_of_nonneg (f := gridTerm m r) hf_nn).mpr ⟨hrow_sum, hcol_sum⟩

section RealBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_phiLogCoeff_term_le {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2)
    (x : A) (k : ℕ) :
    ‖phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))‖ ≤
      ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * alphaParam p x ^ (k + (m + 1))) := by
  rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
  have hk : max 1 (p * (p - 1)) ≤ k + (m + 2) := max_le (by omega) (hpm.trans (by omega))
  have hpow : ‖x ^ (k + (m + 2))‖ ≤ ‖x‖ * alphaParam p x ^ (k + (m + 1)) := by
    simpa only [show k + (m + 2) - 1 = k + (m + 1) by omega] using
      norm_pow_le_norm_mul_alphaParam_pow_pred hp hk x
  calc |(phiLogCoeff m (k + (m + 2)) : ℝ)| * ‖x ^ (k + (m + 2))‖
      ≤ |(phiLogCoeff m (k + (m + 2)) : ℝ)| * (‖x‖ * alphaParam p x ^ (k + (m + 1))) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * alphaParam p x ^ (k + (m + 1))) := by ring

omit [NormedAlgebra ℝ A] in
/-- Convergence of `phiBackwardErrorSeries m x` whenever $1 \le p$, $p(p - 1) \le m + 2$,
and $\alpha_p(x) \le \theta \in \mathcal{D}_m$. -/
theorem hasSum_phiBackwardErrorSeries {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2)
    {θ : ℝ} (hθ : θ ∈ phiBackwardErrorDomain m) {x : A} (hx : alphaParam p x ≤ θ) :
    HasSum (fun k : ℕ ↦ phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2)))
      (phiBackwardErrorSeries m x) := by
  have hdom : Summable fun k : ℕ ↦
      ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1))) :=
    hθ.2.mul_left ‖x‖
  have hnsum : Summable fun k : ℕ ↦
      ‖phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))‖ := by
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    refine (norm_phiLogCoeff_term_le hp hpm x k).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (alphaParam_nonneg p x) hx _) (abs_nonneg _)) (norm_nonneg x)
  exact hnsum.of_norm.hasSum

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- **Al-Mohy–Higham backward-error norm bound** in terms of $\tilde{h}_{m+2}(\alpha_p(x))$. -/
theorem norm_phiBackwardErrorSeries_le {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2)
    {θ : ℝ} (hθ : θ ∈ phiBackwardErrorDomain m) {x : A} (hx : alphaParam p x ≤ θ) :
    ‖phiBackwardErrorSeries m x‖ ≤ ‖x‖ * phiBackwardErrorMajorant m (alphaParam p x) := by
  have hα_dom : alphaParam p x ∈ phiBackwardErrorDomain m :=
    phiBackwardErrorDomain_downward_closed m hθ (alphaParam_nonneg p x) hx
  have hdom : Summable fun k : ℕ ↦
      ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * alphaParam p x ^ (k + (m + 1))) :=
    hα_dom.2.mul_left ‖x‖
  have hnsum : Summable fun k : ℕ ↦
      ‖phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_phiLogCoeff_term_le hp hpm x)
  calc ‖phiBackwardErrorSeries m x‖
      ≤ ∑' k : ℕ, ‖phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))‖ :=
        norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * alphaParam p x ^ (k + (m + 1))) :=
        hnsum.tsum_le_tsum (norm_phiLogCoeff_term_le hp hpm x) hdom
    _ = ‖x‖ * phiBackwardErrorMajorant m (alphaParam p x) := by
        rw [phiBackwardErrorMajorant_def, tsum_mul_left]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- **Al-Mohy–Higham backward-error norm bound** in terms of $\tilde{h}_{m+2}(\theta)$. -/
theorem norm_phiBackwardErrorSeries_le_majorant {m p : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) {θ : ℝ} (hθ : θ ∈ phiBackwardErrorDomain m) {x : A}
    (hx : alphaParam p x ≤ θ) :
    ‖phiBackwardErrorSeries m x‖ ≤ ‖x‖ * phiBackwardErrorMajorant m θ := by
  have hα_dom : alphaParam p x ∈ phiBackwardErrorDomain m :=
    phiBackwardErrorDomain_downward_closed m hθ (alphaParam_nonneg p x) hx
  exact (norm_phiBackwardErrorSeries_le hp hpm hθ hx).trans
    (mul_le_mul_of_nonneg_left (phiBackwardErrorMajorant_monoOn m hα_dom hθ hx) (norm_nonneg x))

omit [NormedAlgebra ℝ A] in
private lemma hasSum_coeff_expTaylorErrSeries_pow_succ_smul {m p : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) (x : A) (j : ℕ) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k (expTaylorErrSeries m ^ (j + 1)) • x ^ k)
      ((NormedSpace.exp (-x) * expTaylor m x - 1) ^ (j + 1)) := by
  have h1_coeff :
      HasSum (fun k : ℕ ↦ expTaylorErrCoeff m k • x ^ k)
        (NormedSpace.exp (-x) * expTaylor m x - 1) := by
    have hshift := hasSum_exp_neg_mul_expTaylor_sub_one m x
    have hinit : ∑ i ∈ Finset.range (m + 2), expTaylorErrCoeff m i • x ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          zero_smul]
    have hmain := (hasSum_nat_add_iff'
      (f := fun k : ℕ ↦ expTaylorErrCoeff m k • x ^ k)
      (g := NormedSpace.exp (-x) * expTaylor m x - 1) (m + 2)).mp
      (by simpa only [hinit, sub_zero] using hshift)
    simpa only [hinit, sub_zero] using hmain
  have h1 :
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k (expTaylorErrSeries m ^ 1) • x ^ k)
        ((NormedSpace.exp (-x) * expTaylor m x - 1) ^ 1) := by
    simpa only [pow_one] using h1_coeff.congr_fun fun k ↦ by rw [expTaylorErrCoeff_def]
  let P := expTaylorErrSeries m
  let absP := absExpTaylorErrSeries m
  let r := alphaParam p x
  have hr : 0 ≤ r := alphaParam_nonneg p x
  have hterm_norm (l n : ℕ) :
      ‖PowerSeries.coeff n (P ^ (l + 1)) • x ^ n‖ ≤
        ((PowerSeries.coeff n (absP ^ (l + 1)) : ℚ) : ℝ) * r ^ n := by
    by_cases hn : n < (l + 1) * (m + 2)
    · rw [coeff_pow_eq_zero_of_lt (fun i hi ↦ by
          rw [← expTaylorErrCoeff_def]
          exact expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp hi)) (l + 1) n hn,
        zero_smul, norm_zero]
      exact mul_nonneg (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (l + 1) n))
        (pow_nonneg hr n)
    · push Not at hn
      rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
      have hn_ge : max 1 (p * (p - 1)) ≤ n := by
        have : m + 2 ≤ (l + 1) * (m + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos l)
        exact max_le (by have := hp; omega) (hpm.trans (this.trans hn))
      exact mul_le_mul (by exact_mod_cast abs_coeff_expTaylorErrSeries_pow_le m (l + 1) n)
        (norm_pow_le_alphaParam_pow hp hn_ge x) (norm_nonneg _)
        (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (l + 1) n))
  induction j with
  | zero => exact h1
  | succ j ih =>
    have hu_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (P ^ (j + 1)) • x ^ n‖ :=
      ((summable_coeff_absExpTaylorErrSeries_pow_mul m hr (j + 1) (by omega)).1).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hterm_norm j)
    have hv_norm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (P ^ 1) • x ^ n‖ :=
      ((summable_coeff_absExpTaylorErrSeries_pow_mul m hr 1 le_rfl).1).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hterm_norm 0)
    have hmul := (summable_sum_mul_antidiagonal_of_summable_norm'
      hu_norm ih.summable hv_norm h1.summable).hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
      hu_norm ih.summable hv_norm h1.summable, ih.tsum_eq, h1.tsum_eq] at hmul
    simp only [pow_one, ← pow_succ] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_eq : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
    rw [Algebra.smul_mul_assoc (PowerSeries.coeff q.1 (P ^ (j + 1))),
      Algebra.mul_smul_comm (PowerSeries.coeff q.2 P), smul_smul, ← pow_add, hq_eq]

omit [NormedAlgebra ℝ A] in
/-- When $W_m(\alpha_p(x)) < 1$ with $1 \le p$ and $p(p - 1) \le m + 2$, the power series
`phiBackwardErrorSeries m x` coincides with `phiBackwardError x m`. -/
theorem phiBackwardErrorSeries_eq_phiBackwardError {m p : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) {x : A}
    (hmaj : expTaylorErrMajorant m (alphaParam p x) < 1) :
    phiBackwardErrorSeries m x = phiBackwardError x m := by
  let r : ℝ := alphaParam p x
  have hr : 0 ≤ r := alphaParam_nonneg p x
  let P := expTaylorErrSeries m
  let y : A := NormedSpace.exp (-x) * expTaylor m x - 1
  have hprod_sum := summable_gridTerm m hr hmaj
  let T : ℕ × ℕ → A := fun q ↦
    ((-1 : ℚ) ^ q.1 / ((q.1 + 1 : ℕ) : ℚ)) •
      (PowerSeries.coeff q.2 (P ^ (q.1 + 1)) • x ^ q.2)
  have hT_le (q : ℕ × ℕ) : ‖T q‖ ≤ gridTerm m r q := by
    rw [gridTerm_apply]
    dsimp only [T]
    rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_div, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos (by positivity : (0 : ℝ) < ((q.1 + 1 : ℕ) : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hq2 : q.2 < (q.1 + 1) * (m + 2)
    · rw [coeff_pow_eq_zero_of_lt (fun _i hi ↦ by
          rw [← expTaylorErrCoeff_def]
          exact expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp hi)) (q.1 + 1) q.2 hq2,
        zero_smul, norm_zero]
      exact mul_nonneg
        (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (q.1 + 1) q.2))
        (pow_nonneg hr q.2)
    · push Not at hq2
      have hq2_ge : max 1 (p * (p - 1)) ≤ q.2 := by
        have : m + 2 ≤ (q.1 + 1) * (m + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q.1)
        exact max_le (by have := hp; omega) (hpm.trans (this.trans hq2))
      rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
      exact mul_le_mul (by exact_mod_cast abs_coeff_expTaylorErrSeries_pow_le m (q.1 + 1) q.2)
        (norm_pow_le_alphaParam_pow hp hq2_ge x) (norm_nonneg _)
        (Rat.cast_nonneg.mpr (coeff_absExpTaylorErrSeries_pow_nonneg m (q.1 + 1) q.2))
  have hT_sum : Summable T :=
    (hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hT_le).of_norm
  have hrow_tsum (j : ℕ) :
      ∑' k : ℕ, T (j, k) = ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) • y ^ (j + 1) :=
    ((hasSum_coeff_expTaylorErrSeries_pow_succ_smul hp hpm x j).const_smul
      ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ))).tsum_eq
  have hcol_tsum (k : ℕ) : ∑' j : ℕ, T (j, k) = phiLogCoeff m k • x ^ k := by
    have hzero_tail : ∀ j ∉ Finset.range k, T (j, k) = 0 := by
      intro j hj
      have hjk : k ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hlt : k < (j + 1) * (m + 2) := by nlinarith
      dsimp only [T]
      rw [coeff_pow_eq_zero_of_lt (fun i hi ↦ by
        rw [← expTaylorErrCoeff_def]
        exact expTaylorErrCoeff_eq_zero_of_le m (Nat.lt_succ_iff.mp hi)) (j + 1) k hlt,
        zero_smul, smul_zero]
    rw [tsum_eq_sum hzero_tail, phiLogCoeff_def]
    split_ifs with hk0
    · subst hk0; simp
    · rw [Finset.sum_smul]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ by
          obtain ⟨hb1, hbk⟩ := Finset.mem_Icc.mp hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun j _ ↦ by
          dsimp only [T]
          rw [Nat.add_sub_cancel]
          exact smul_smul ((-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ))
            (PowerSeries.coeff k (P ^ (j + 1))) (x ^ k))
  have hlhs : ∑' q : ℕ × ℕ, T q = phiBackwardError x m := by
    rw [hT_sum.tsum_prod]
    simp_rw [hrow_tsum]
    have hy_norm : ‖NormedSpace.exp (-x) * expTaylor m x - 1‖ < 1 :=
      (norm_exp_neg_mul_expTaylor_sub_one_le_majorant hp hpm x).trans_lt hmaj
    rw [phiBackwardError_def, NormedSpace.log_eq_tsum ℚ]
    have hlog_sum : Summable fun n : ℕ ↦
        ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (NormedSpace.exp (-x) * expTaylor m x - 1) ^ n := by
      refine Summable.of_norm ?_
      refine (summable_geometric_of_lt_one (norm_nonneg _) hy_norm).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
      rcases n with _ | n
      · simp
      · have hc : |(((-1 : ℚ) ^ (n + 2) / ((n + 1 : ℕ) : ℚ) : ℚ) : ℝ)| ≤ 1 := by
          rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
            abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
        exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
          (by rw [one_mul]; exact norm_pow_le' _ (Nat.succ_pos n))
    have hshift := (hasSum_nat_add_iff' 1).mpr hlog_sum.hasSum
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, zero_smul, sub_zero]
      at hshift
    refine (hshift.congr_fun fun j ↦ ?_).tsum_eq
    dsimp only [y]
    congr 2
    rw [show j + 1 + 1 = j + 2 by omega, pow_add]
    norm_num
  have hrhs : ∑' q : ℕ × ℕ, T q = phiBackwardErrorSeries m x := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq T]
    change (∑' p : ℕ × ℕ, T p.swap) = phiBackwardErrorSeries m x
    rw [(hT_sum.prod_symm).tsum_prod]
    change (∑' b : ℕ, ∑' c : ℕ, T (c, b)) = phiBackwardErrorSeries m x
    rw [tsum_congr fun k ↦ hcol_tsum k]
    have hser_sum := (hasSum_phiBackwardErrorSeries hp hpm
      (mem_phiBackwardErrorDomain_of_expTaylorErrMajorant_lt_one hr hmaj) le_rfl).summable
    have hall_sum : Summable fun k : ℕ ↦ phiLogCoeff m k • x ^ k :=
      (summable_nat_add_iff (m + 2)).mp hser_sum
    have hinit : ∑ i ∈ Finset.range (m + 2), phiLogCoeff m i • x ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [phiLogCoeff_eq_zero_of_lt m (Finset.mem_range.mp hi), zero_smul]
    rw [← hall_sum.sum_add_tsum_nat_add (m + 2), hinit, zero_add, phiBackwardErrorSeries_def]
  exact hrhs.symm.trans hlhs

/-- **Unconditional Banach-algebra backward-error identity**: for every $1 \le p$,
$p(p - 1) \le m + 2$, $\theta \in \mathcal{D}_m$, and $\alpha_p(x) \le \theta$,
$\exp(x + \Delta x) = \tilde{T}_m(x)$ without requiring $W_m(\alpha_p(x)) < 1$. -/
theorem exp_add_phiBackwardErrorSeries {m p : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2)
    {θ : ℝ} (hθ : θ ∈ phiBackwardErrorDomain m) {x : A} (hx : alphaParam p x ≤ θ) :
    NormedSpace.exp (x + phiBackwardErrorSeries m x) = expTaylor m x := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hα0 : alphaParam p x = 0 := le_antisymm hx (alphaParam_nonneg p x)
    have hmaj0 : expTaylorErrMajorant m (alphaParam p x) < 1 := by
      rw [hα0, expTaylorErrMajorant_zero]; exact zero_lt_one
    rw [phiBackwardErrorSeries_eq_phiBackwardError hp hpm hmaj0]
    exact exp_add_phiBackwardError_of_majorant_lt_one hp hpm hmaj0
  · let term : ℕ → A := fun k ↦ phiLogCoeff m (k + (m + 2)) • x ^ (k + (m + 2))
    let g : ℝ → A := fun t ↦ phiBackwardErrorSeries m (t • x)
    have hg_eq (t : ℝ) : g t = ∑' k : ℕ, t ^ (k + (m + 2)) • term k := by
      dsimp only [g, term]
      rw [phiBackwardErrorSeries_def]
      refine tsum_congr fun k ↦ ?_
      rw [smul_pow, rat_smul_eq_real_smul, rat_smul_eq_real_smul, smul_comm]
    have hM_bound (t : ℝ) (ht : |t| ≤ 1) (k : ℕ) :
        ‖t ^ (k + (m + 2)) • term k‖ ≤
          ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1))) := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have ht_pow : |t| ^ (k + (m + 2)) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      calc |t| ^ (k + (m + 2)) * ‖term k‖
          ≤ 1 * ‖term k‖ := mul_le_mul_of_nonneg_right ht_pow (norm_nonneg _)
        _ = ‖term k‖ := one_mul _
        _ ≤ ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * alphaParam p x ^ (k + (m + 1))) :=
            norm_phiLogCoeff_term_le hp hpm x k
        _ ≤ ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (alphaParam_nonneg p x) hx _) (abs_nonneg _)) (norm_nonneg x)
    have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℝ) 1) := by
      have htsum_cont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, t ^ (k + (m + 2)) • term k)
          (Metric.closedBall (0 : ℝ) 1) := by
        refine continuousOn_tsum (u := fun k : ℕ ↦
          ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1)))) (fun k ↦ ?_)
          (hθ.2.mul_left ‖x‖) (fun k t ht ↦ ?_)
        · exact ((continuous_pow _).smul continuous_const).continuousOn
        · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
          exact hM_bound t ht k
      exact htsum_cont.congr fun t _ ↦ hg_eq t
    let P : FormalMultilinearSeries ℝ ℝ A := fun n ↦
      ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (phiLogCoeff m n • x ^ n)
    have hP_rad : (1 : ℝ≥0∞) ≤ P.radius := by
      refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ ?_
      refine P.le_radius_of_summable_norm ?_
      have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr1
      have hdom : Summable fun n : ℕ ↦ ‖phiLogCoeff m n • x ^ n‖ * (r : ℝ) ^ n := by
        refine (summable_nat_add_iff (m + 2)).mp ?_
        refine (hθ.2.mul_left ‖x‖).of_nonneg_of_le
          (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) fun k ↦ ?_
        have hr_pow : (r : ℝ) ^ (k + (m + 2)) ≤ 1 := pow_le_one₀ r.coe_nonneg hr_lt.le
        calc ‖term k‖ * (r : ℝ) ^ (k + (m + 2))
            ≤ ‖term k‖ * 1 := mul_le_mul_of_nonneg_left hr_pow (norm_nonneg _)
          _ = ‖term k‖ := mul_one _
          _ ≤ ‖x‖ * (|(phiLogCoeff m (k + (m + 2)) : ℝ)| * θ ^ (k + (m + 1))) := by
              simpa only [one_pow, one_smul] using hM_bound 1 (by simp) k
      refine hdom.congr fun n ↦ ?_
      rw [ContinuousMultilinearMap.norm_mkPiRing]
    have h01 : (0 : ℝ≥0∞) < 1 := zero_lt_one
    have hP_fps : HasFPowerSeriesOnBall P.sum P 0 1 :=
      (P.hasFPowerSeriesOnBall (lt_of_lt_of_le h01 hP_rad)).mono h01 hP_rad
    have hP_eq_g : Set.EqOn P.sum g (Metric.ball (0 : ℝ) 1) := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have hterm_sum : Summable fun k : ℕ ↦ t ^ (k + (m + 2)) • term k :=
        ((hθ.2.mul_left ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hM_bound t ht.le)).of_norm
      have hall_sum : Summable fun n : ℕ ↦ P n fun _ ↦ t := by
        refine (summable_nat_add_iff (m + 2)).mp ?_
        refine hterm_sum.congr fun k ↦ ?_
        dsimp only [P, term]
        rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]
      have hinit : ∑ i ∈ Finset.range (m + 2), (P i fun _ ↦ t) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          dsimp only [P]
          rw [ContinuousMultilinearMap.mkPiRing_apply,
            phiLogCoeff_eq_zero_of_lt m (Finset.mem_range.mp hi), zero_smul, smul_zero]
      change (∑' n : ℕ, P n fun _ ↦ t) = g t
      rw [← hall_sum.sum_add_tsum_nat_add (m + 2), hinit, zero_add, hg_eq t]
      refine tsum_congr fun k ↦ ?_
      dsimp only [P, term]
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]
    have hg_an : AnalyticOnNhd ℝ g (Metric.ball (0 : ℝ) 1) := by
      intro t ht
      have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_dist]
        exact ENNReal.ofReal_lt_one.mpr ht
      have hP_eq_g_eball : Set.EqOn P.sum g (Metric.eball (0 : ℝ) 1) := by
        intro s hs
        rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one] at hs
        exact hP_eq_g hs
      exact (hP_fps.congr hP_eq_g_eball).analyticAt_of_mem hmem
    let L : ℝ → A := fun t ↦ NormedSpace.exp (t • x + g t)
    let R : ℝ → A := fun t ↦ expTaylor m (t • x)
    have hL_an : AnalyticOnNhd ℝ L (Metric.ball (0 : ℝ) 1) := fun t ht ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
        ((analyticAt_id.smul analyticAt_const).add (hg_an t ht))
    have hR_an : AnalyticOnNhd ℝ R (Metric.ball (0 : ℝ) 1) := by
      intro t _
      change AnalyticAt ℝ (fun s : ℝ ↦ expTaylor m (s • x)) t
      simp_rw [expTaylor_eq_sum]
      refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
      simp_rw [smul_pow, rat_smul_eq_real_smul, ← smul_assoc]
      exact (((analyticAt_const (v := (((k.factorial : ℚ)⁻¹ : ℚ) : ℝ))).mul
        (analyticAt_id.pow k)).smul analyticAt_const)
    have hev : L =ᶠ[𝓝 (0 : ℝ)] R := by
      let b : ℝ → ℝ := fun t ↦
        (|t| * alphaParam p x) ^ (m + 2) * Real.exp (|t| * alphaParam p x)
      have hb_cont : Continuous b :=
        ((continuous_abs.mul continuous_const).pow _).mul
          (Real.continuous_exp.comp (continuous_abs.mul continuous_const))
      have hb0 : b 0 < 1 := by simp [b, zero_pow (show m + 2 ≠ 0 by omega)]
      filter_upwards [(hb_cont.tendsto 0).eventually (gt_mem_nhds hb0)] with t ht
      have hα_t : alphaParam p (t • x) = |t| * alphaParam p x := by
        rw [alphaParam_smul, Real.norm_eq_abs]
      have hmaj_t : expTaylorErrMajorant m (alphaParam p (t • x)) < 1 := by
        rw [hα_t]
        exact (expTaylorErrMajorant_le_pow_mul_exp m
          (mul_nonneg (abs_nonneg t) (alphaParam_nonneg p x))).trans_lt ht
      dsimp only [L, R, g]
      rw [phiBackwardErrorSeries_eq_phiBackwardError hp hpm hmaj_t]
      exact exp_add_phiBackwardError_of_majorant_lt_one hp hpm hmaj_t
    have heq_ball : Set.EqOn L R (Metric.ball (0 : ℝ) 1) :=
      hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
        (convex_ball (0 : ℝ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev
    have hL_cont : ContinuousOn L (Metric.closedBall (0 : ℝ) 1) :=
      NormedSpace.exp_continuous.comp_continuousOn
        ((continuous_id.smul continuous_const).continuousOn.add hg_cont)
    have hR_cont : ContinuousOn R (Metric.closedBall (0 : ℝ) 1) := by
      change ContinuousOn (fun s : ℝ ↦ expTaylor m (s • x)) (Metric.closedBall (0 : ℝ) 1)
      simp_rw [expTaylor_eq_sum]
      refine Finset.induction_on (Finset.range (m + 2)) ?_ ?_
      · simp [continuousOn_const]
      · intro k S _ ih
        simp only [Finset.sum_insert ‹k ∉ S›]
        refine ContinuousOn.add ?_ ih
        simp_rw [smul_pow, rat_smul_eq_real_smul, ← smul_assoc]
        exact (((continuous_const (y := (((k.factorial : ℚ)⁻¹ : ℚ) : ℝ))).mul
          (continuous_id.pow k)).smul continuous_const).continuousOn
    have heq_closed : Set.EqOn L R (Metric.closedBall (0 : ℝ) 1) :=
      heq_ball.of_subset_closure hL_cont hR_cont Metric.ball_subset_closedBall
        (by rw [closure_ball (0 : ℝ) one_ne_zero])
    have h1_mem : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by simp
    have h1 := heq_closed h1_mem
    simpa only [L, R, g, one_smul] using h1

omit [CompleteSpace A] in
private lemma alphaParam_two_pow_inv_smul {m p s : ℕ} {τ : ℝ} {a : A}
    (hstep : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    alphaParam p (((2 ^ s : ℕ) : ℚ)⁻¹ • a) ≤ phiBackwardErrorThreshold m τ := by
  rw [rat_smul_eq_real_smul, alphaParam_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [Rat.cast_inv, Rat.cast_natCast] using hstep

omit [CompleteSpace A] in
/-- **Scaling-and-modified-squaring backward-error norm bound**: when
$2^{-s} \alpha_p(a) \le \theta_m(\tau)$, the backward error
$\Delta^{\mathrm{sq}} a = 2^s \cdot \mathrm{phiBackwardErrorSeries}\; m\; (2^{-s} \cdot a)$
satisfies $\|\Delta^{\mathrm{sq}} a\| \le \|a\| \tilde{h}_{m+2}(2^{-s}\alpha_p(a)) \le \|a\|\tau$.
-/
theorem norm_scalingSquaring_backwardError_le {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := ((2 ^ s : ℕ) : ℚ) • phiBackwardErrorSeries m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)
    ‖Δa‖ ≤ ‖a‖ * phiBackwardErrorMajorant m (((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a) ∧
      ‖Δa‖ ≤ ‖a‖ * τ := by
  dsimp only
  let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
  have hx_α : alphaParam p x = ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a := by
    dsimp only [x]
    rw [rat_smul_eq_real_smul, alphaParam_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Rat.cast_inv, Rat.cast_natCast]
  have hx_norm : ‖x‖ = ((2 ^ s : ℕ) : ℝ)⁻¹ * ‖a‖ := by
    dsimp only [x]
    rw [rat_smul_eq_real_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Rat.cast_inv, Rat.cast_natCast]
  have hθ_dom := phiBackwardErrorThreshold_mem_domain m hτ
  have hx_le := alphaParam_two_pow_inv_smul hstep
  have hser_le := norm_phiBackwardErrorSeries_le hp hpm hθ_dom hx_le
  have h2s_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
  have hΔ_norm :
      ‖((2 ^ s : ℕ) : ℚ) • phiBackwardErrorSeries m x‖ ≤
        ‖a‖ * phiBackwardErrorMajorant m (((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a) := by
    rw [rat_smul_eq_real_smul, norm_smul, Real.norm_eq_abs, Rat.cast_natCast,
      abs_of_pos h2s_pos]
    calc ((2 ^ s : ℕ) : ℝ) * ‖phiBackwardErrorSeries m x‖
        ≤ ((2 ^ s : ℕ) : ℝ) * (‖x‖ * phiBackwardErrorMajorant m (alphaParam p x)) :=
          mul_le_mul_of_nonneg_left hser_le h2s_pos.le
      _ = (((2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)⁻¹) *
            (‖a‖ * phiBackwardErrorMajorant m (((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a)) := by
          rw [hx_norm, hx_α]; ring
      _ = ‖a‖ * phiBackwardErrorMajorant m (((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a) := by
          rw [mul_inv_cancel₀ h2s_pos.ne', one_mul]
  refine ⟨hΔ_norm, hΔ_norm.trans ?_⟩
  have hα_dom : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ∈ phiBackwardErrorDomain m :=
    hx_α ▸ phiBackwardErrorDomain_downward_closed m hθ_dom (alphaParam_nonneg p x) hx_le
  exact mul_le_mul_of_nonneg_left
    ((phiBackwardErrorMajorant_monoOn m hα_dom hθ_dom hstep).trans
      (phiBackwardErrorMajorant_threshold_le m hτ)) (norm_nonneg a)

/-- **Exact scaling-and-modified-squaring backward-error identity** (left multiplication):
when $2^{-s}\alpha_p(a) \le \theta_m(\tau)$,
`a * phiScalingSquaring a m s = NormedSpace.exp (a + Δa) - 1`. -/
theorem mul_phiScalingSquaring_eq_exp_add_sub_one {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := ((2 ^ s : ℕ) : ℚ) • phiBackwardErrorSeries m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)
    a * phiScalingSquaring a m s = NormedSpace.exp (a + Δa) - 1 := by
  dsimp only
  have hexp_x := exp_add_phiBackwardErrorSeries hp hpm
    (phiBackwardErrorThreshold_mem_domain m hτ) (alphaParam_two_pow_inv_smul hstep)
  rw [mul_phiScalingSquaring a m s, ← hexp_x, ← NormedSpace.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_inv_smul₀ (by positivity)]

/-- **Exact scaling-and-modified-squaring backward-error identity** (right multiplication):
when $2^{-s}\alpha_p(a) \le \theta_m(\tau)$,
`phiScalingSquaring a m s * a = NormedSpace.exp (a + Δa) - 1`. -/
theorem phiScalingSquaring_mul_eq_exp_add_sub_one {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := ((2 ^ s : ℕ) : ℚ) • phiBackwardErrorSeries m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)
    phiScalingSquaring a m s * a = NormedSpace.exp (a + Δa) - 1 := by
  rw [(commute_phiScalingSquaring_self a m s).eq]
  exact mul_phiScalingSquaring_eq_exp_add_sub_one hp hpm hτ hstep

/-- Identification of the scaling-and-modified-squaring backward-error series with
`phiBackwardError` for all `m ≤ 49` and `τ ≤ 2 ^ (-53 : ℤ)`. -/
theorem scalingSquaring_backwardError_eq_phiBackwardError {m p s : ℕ} (hm : m ≤ 49)
    (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ53 : τ ≤ (2 : ℝ) ^ (-53 : ℤ)) {a : A}
    (hstep : ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    ((2 ^ s : ℕ) : ℚ) • phiBackwardErrorSeries m (((2 ^ s : ℕ) : ℚ)⁻¹ • a) =
      ((2 ^ s : ℕ) : ℚ) • phiBackwardError (((2 ^ s : ℕ) : ℚ)⁻¹ • a) m := by
  congr 1
  let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
  have hx_le : alphaParam p x ≤ phiBackwardErrorThreshold m ((2 : ℝ) ^ (-53 : ℤ)) := by
    refine (alphaParam_two_pow_inv_smul hstep).trans ?_
    exact (le_phiBackwardErrorThreshold_iff m (by positivity)
      (phiBackwardErrorThreshold_nonneg m hτ0)).mpr
      ⟨phiBackwardErrorThreshold_mem_domain m hτ0,
        (phiBackwardErrorMajorant_threshold_le m hτ0).trans hτ53⟩
  have hmaj : expTaylorErrMajorant m (alphaParam p x) < 1 :=
    (expTaylorErrMajorant_mono m (alphaParam_nonneg p x) hx_le).trans_lt
      (expTaylorErrMajorant_phiBackwardErrorThreshold_lt_one hm)
  exact phiBackwardErrorSeries_eq_phiBackwardError hp hpm hmaj

omit [CompleteSpace A] in
private lemma alphaParam_nat_inv_smul {m p s : ℕ} {τ : ℝ} {a : A}
    (hstep : (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    alphaParam p ((s : ℚ)⁻¹ • a) ≤ phiBackwardErrorThreshold m τ := by
  rw [rat_smul_eq_real_smul, alphaParam_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [Rat.cast_inv, Rat.cast_natCast] using hstep

omit [CompleteSpace A] in
/-- **Scaling-and-sum backward-error norm bound**: when $1 \le s$ and
$s^{-1}\alpha_p(a) \le \theta_m(\tau)$, the backward error
$\Delta^{\mathrm{sum}} a = s \cdot \mathrm{phiBackwardErrorSeries}\; m\; (s^{-1} \cdot a)$ satisfies
$\|\Delta^{\mathrm{sum}} a\| \le \|a\| \tilde{h}_{m+2}(s^{-1}\alpha_p(a)) \le \|a\|\tau$. -/
theorem norm_scalingSum_backwardError_le {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) (hs : 1 ≤ s) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := (s : ℚ) • phiBackwardErrorSeries m ((s : ℚ)⁻¹ • a)
    ‖Δa‖ ≤ ‖a‖ * phiBackwardErrorMajorant m ((s : ℝ)⁻¹ * alphaParam p a) ∧
      ‖Δa‖ ≤ ‖a‖ * τ := by
  dsimp only
  let y := (s : ℚ)⁻¹ • a
  have hy_α : alphaParam p y = (s : ℝ)⁻¹ * alphaParam p a := by
    dsimp only [y]
    rw [rat_smul_eq_real_smul, alphaParam_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Rat.cast_inv, Rat.cast_natCast]
  have hy_norm : ‖y‖ = (s : ℝ)⁻¹ * ‖a‖ := by
    dsimp only [y]
    rw [rat_smul_eq_real_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Rat.cast_inv, Rat.cast_natCast]
  have hθ_dom := phiBackwardErrorThreshold_mem_domain m hτ
  have hy_le := alphaParam_nat_inv_smul hstep
  have hser_le := norm_phiBackwardErrorSeries_le hp hpm hθ_dom hy_le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hΔ_norm :
      ‖(s : ℚ) • phiBackwardErrorSeries m y‖ ≤
        ‖a‖ * phiBackwardErrorMajorant m ((s : ℝ)⁻¹ * alphaParam p a) := by
    rw [rat_smul_eq_real_smul, norm_smul, Real.norm_eq_abs, Rat.cast_natCast, abs_of_pos hs_pos]
    calc (s : ℝ) * ‖phiBackwardErrorSeries m y‖
        ≤ (s : ℝ) * (‖y‖ * phiBackwardErrorMajorant m (alphaParam p y)) :=
          mul_le_mul_of_nonneg_left hser_le hs_pos.le
      _ = ((s : ℝ) * (s : ℝ)⁻¹) *
            (‖a‖ * phiBackwardErrorMajorant m ((s : ℝ)⁻¹ * alphaParam p a)) := by
          rw [hy_norm, hy_α]; ring
      _ = ‖a‖ * phiBackwardErrorMajorant m ((s : ℝ)⁻¹ * alphaParam p a) := by
          rw [mul_inv_cancel₀ hs_pos.ne', one_mul]
  refine ⟨hΔ_norm, hΔ_norm.trans ?_⟩
  have hα_dom : (s : ℝ)⁻¹ * alphaParam p a ∈ phiBackwardErrorDomain m :=
    hy_α ▸ phiBackwardErrorDomain_downward_closed m hθ_dom (alphaParam_nonneg p y) hy_le
  exact mul_le_mul_of_nonneg_left
    ((phiBackwardErrorMajorant_monoOn m hα_dom hθ_dom hstep).trans
      (phiBackwardErrorMajorant_threshold_le m hτ)) (norm_nonneg a)

/-- **Exact scaling-and-sum backward-error identity** (left multiplication): when $1 \le s$ and
$s^{-1}\alpha_p(a) \le \theta_m(\tau)$,
`a * phiScalingSum a m s = NormedSpace.exp (a + Δa) - 1`. -/
theorem mul_phiScalingSum_eq_exp_add_sub_one {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) (hs : 1 ≤ s) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := (s : ℚ) • phiBackwardErrorSeries m ((s : ℚ)⁻¹ • a)
    a * phiScalingSum a m s = NormedSpace.exp (a + Δa) - 1 := by
  dsimp only
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_y := exp_add_phiBackwardErrorSeries hp hpm
    (phiBackwardErrorThreshold_mem_domain m hτ) (alphaParam_nat_inv_smul hstep)
  rw [mul_phiScalingSum a m hs, ← hexp_y, ← NormedSpace.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_inv_smul₀ hs0]

/-- **Exact scaling-and-sum backward-error identity** (right multiplication): when $1 \le s$ and
$s^{-1}\alpha_p(a) \le \theta_m(\tau)$,
`phiScalingSum a m s * a = NormedSpace.exp (a + Δa) - 1`. -/
theorem phiScalingSum_mul_eq_exp_add_sub_one {m p s : ℕ} (hp : 1 ≤ p)
    (hpm : p * (p - 1) ≤ m + 2) (hs : 1 ≤ s) {τ : ℝ} (hτ : 0 ≤ τ) {a : A}
    (hstep : (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    let Δa := (s : ℚ) • phiBackwardErrorSeries m ((s : ℚ)⁻¹ • a)
    phiScalingSum a m s * a = NormedSpace.exp (a + Δa) - 1 := by
  rw [(commute_phiScalingSum_self a m s).eq]
  exact mul_phiScalingSum_eq_exp_add_sub_one hp hpm hs hτ hstep

/-- Identification of the scaling-and-sum backward-error series with `phiBackwardError` for all
`m ≤ 49` and `τ ≤ 2 ^ (-53 : ℤ)`. -/
theorem scalingSum_backwardError_eq_phiBackwardError {m p s : ℕ} (hm : m ≤ 49)
    (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2) (hs : 1 ≤ s) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ53 : τ ≤ (2 : ℝ) ^ (-53 : ℤ)) {a : A}
    (hstep : (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ) :
    (s : ℚ) • phiBackwardErrorSeries m ((s : ℚ)⁻¹ • a) =
      (s : ℚ) • phiBackwardError ((s : ℚ)⁻¹ • a) m := by
  have _ := hs
  congr 1
  let y := (s : ℚ)⁻¹ • a
  have hy_le : alphaParam p y ≤ phiBackwardErrorThreshold m ((2 : ℝ) ^ (-53 : ℤ)) := by
    refine (alphaParam_nat_inv_smul hstep).trans ?_
    exact (le_phiBackwardErrorThreshold_iff m (by positivity)
      (phiBackwardErrorThreshold_nonneg m hτ0)).mpr
      ⟨phiBackwardErrorThreshold_mem_domain m hτ0,
        (phiBackwardErrorMajorant_threshold_le m hτ0).trans hτ53⟩
  have hmaj : expTaylorErrMajorant m (alphaParam p y) < 1 :=
    (expTaylorErrMajorant_mono m (alphaParam_nonneg p y) hy_le).trans_lt
      (expTaylorErrMajorant_phiBackwardErrorThreshold_lt_one hm)
  exact phiBackwardErrorSeries_eq_phiBackwardError hp hpm hmaj

end RealBanach

section MatrixScalingSumBackwardError

/-- **Matrix-vector scaling-and-sum backward-error theorem** (under the matrix $1$-norm):
for $1 \le s$ and $s^{-1}\alpha_p(M) \le \theta_m(\tau)$, the perturbation
$\Delta M = s \cdot \mathrm{phiBackwardErrorSeries}\; m\; (s^{-1} \cdot M)$ satisfies
$\|\Delta M\|_1 \le \|M\|_1 \tilde{h}_{m+2}(s^{-1}\alpha_p(M)) \le \|M\|_1 \tau$ and
$M \cdot \mathrm{phiScalingSumVec}(M, b, m, s) = (\exp(M + \Delta M) - I) b$. -/
theorem matrix_mulVec_phiScalingSumVec_backwardError {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    {m p s : ℕ} (hp : 1 ≤ p) (hpm : p * (p - 1) ≤ m + 2) (hs : 1 ≤ s) {τ : ℝ} (hτ : 0 ≤ τ)
    (M : Matrix n n 𝕜) (b : n → 𝕜)
    (hstep : open scoped PaperLib.Matrix.Norms.L1Operator in
      (s : ℝ)⁻¹ * alphaParam p M ≤ phiBackwardErrorThreshold m τ) :
    open scoped PaperLib.Matrix.Norms.L1Operator in
    let ΔM := (s : ℚ) • phiBackwardErrorSeries m ((s : ℚ)⁻¹ • M)
    ‖ΔM‖ ≤ ‖M‖ * phiBackwardErrorMajorant m ((s : ℝ)⁻¹ * alphaParam p M) ∧
      ‖ΔM‖ ≤ ‖M‖ * τ ∧
      M *ᵥ phiScalingSumVec M b m s = (NormedSpace.exp (M + ΔM) - 1) *ᵥ b := by
  open scoped PaperLib.Matrix.Norms.L1Operator in
  obtain ⟨h1, h2⟩ := norm_scalingSum_backwardError_le hp hpm hs hτ hstep
  have htel := mul_phiScalingSum_eq_exp_add_sub_one hp hpm hs hτ hstep
  refine ⟨h1, h2, ?_⟩
  rw [phiScalingSumVec_def, Matrix.mulVec_mulVec, htel]

end MatrixScalingSumBackwardError

section OptimalSteps

/-- Exact integer scaling-exponent characterization: for `0 < α` and `0 < θ`,
`((2 ^ s : ℕ) : ℝ)⁻¹ * α ≤ θ ↔ max ⌈Real.logb 2 (α / θ)⌉ 0 ≤ (s : ℤ)`. -/
theorem two_pow_inv_mul_le_iff {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (s : ℕ) :
    ((2 ^ s : ℕ) : ℝ)⁻¹ * α ≤ θ ↔ max ⌈Real.logb 2 (α / θ)⌉ 0 ≤ (s : ℤ) := by
  have h2s_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
  calc ((2 ^ s : ℕ) : ℝ)⁻¹ * α ≤ θ
      ↔ α ≤ ((2 ^ s : ℕ) : ℝ) * θ := by
        rw [inv_mul_le_iff₀ h2s_pos]
    _ ↔ α / θ ≤ ((2 ^ s : ℕ) : ℝ) := by
        rw [div_le_iff₀ hθ]
    _ ↔ α / θ ≤ (2 : ℝ) ^ (s : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ↔ Real.logb 2 (α / θ) ≤ (s : ℝ) :=
        (Real.logb_le_iff_le_rpow one_lt_two (div_pos hα hθ)).symm
    _ ↔ ⌈Real.logb 2 (α / θ)⌉ ≤ (s : ℤ) :=
        (Int.ceil_le).symm
    _ ↔ max ⌈Real.logb 2 (α / θ)⌉ 0 ≤ (s : ℤ) := by
        simp [Nat.cast_nonneg]

/-- Optimal scaling-and-squaring step equivalence for `alphaParam p a > 0` and `τ > 0`:
$2^{-s}\alpha_p(a) \le \theta_m(\tau) \iff
\max(\lceil \log_2(\alpha_p(a) / \theta_m(\tau)) \rceil, 0) \le s$. -/
theorem two_pow_inv_mul_le_threshold_iff {A : Type*} [Pow A ℕ] [Norm A] (m p s : ℕ) {τ : ℝ}
    (hτ : 0 < τ) {a : A} (hα : 0 < alphaParam p a) :
    ((2 ^ s : ℕ) : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ ↔
      max ⌈Real.logb 2 (alphaParam p a / phiBackwardErrorThreshold m τ)⌉ 0 ≤ (s : ℤ) :=
  two_pow_inv_mul_le_iff hα (phiBackwardErrorThreshold_pos m hτ) s

/-- Exact integer step characterization for scaling-and-sum: for `0 ≤ α`, `0 < θ`, and `1 ≤ s`,
`(s : ℝ)⁻¹ * α ≤ θ ↔ max ⌈α / θ⌉ 1 ≤ (s : ℤ)`. -/
theorem nat_inv_mul_le_iff {α θ : ℝ} (hθ : 0 < θ) {s : ℕ} (hs : 1 ≤ s) :
    (s : ℝ)⁻¹ * α ≤ θ ↔ max ⌈α / θ⌉ 1 ≤ (s : ℤ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  calc (s : ℝ)⁻¹ * α ≤ θ
      ↔ α ≤ (s : ℝ) * θ := inv_mul_le_iff₀ hs_pos
    _ ↔ α / θ ≤ (s : ℝ) := (div_le_iff₀ hθ).symm
    _ ↔ ⌈α / θ⌉ ≤ (s : ℤ) := (Int.ceil_le).symm
    _ ↔ max ⌈α / θ⌉ 1 ≤ (s : ℤ) := by
        have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
        simp [hs1]

/-- Optimal scaling-and-sum step equivalence for `1 ≤ s` and `τ > 0`:
$s^{-1}\alpha_p(a) \le \theta_m(\tau) \iff
\max(\lceil \alpha_p(a) / \theta_m(\tau) \rceil, 1) \le s$. -/
theorem nat_inv_mul_le_threshold_iff {A : Type*} [Pow A ℕ] [Norm A] (m p : ℕ) {s : ℕ}
    (hs : 1 ≤ s) {τ : ℝ} (hτ : 0 < τ) (a : A) :
    (s : ℝ)⁻¹ * alphaParam p a ≤ phiBackwardErrorThreshold m τ ↔
      max ⌈alphaParam p a / phiBackwardErrorThreshold m τ⌉ 1 ≤ (s : ℤ) :=
  nat_inv_mul_le_iff (phiBackwardErrorThreshold_pos m hτ) hs

end OptimalSteps

end BanachBackwardError

/-! ### Nontrivial `Fin 2` Witness -/

section Witness

private noncomputable def beWitnessMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else (1 / 16 : ℝ)

private theorem beWitnessMat_pow_nonneg (k : ℕ) (i j : Fin 2) :
    0 ≤ (beWitnessMat ^ k) i j := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) ?_
    fin_cases l <;> fin_cases j <;> norm_num [beWitnessMat]

private theorem beWitnessMat_pow_three_pos : 0 < (beWitnessMat ^ 3) 1 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [beWitnessMat]

/-- Nontrivial `Fin 2` witness on a non-diagonal, non-triangular `2 × 2` real matrix:
at `m = 1, p = 1` under the matrix $1$-norm, `phiBackwardErrorSeries 1 A` coincides with
`phiBackwardError A 1`, satisfies the exact backward-error identity
`NormedSpace.exp (A + phiBackwardErrorSeries 1 A) = expTaylor 1 A`, obeys the Al-Mohy–Higham
norm bound `‖phiBackwardErrorSeries 1 A‖ ≤ ‖A‖ * phiBackwardErrorMajorant 1 (alphaParam 1 A)`, and
is strictly nonzero (`phiBackwardErrorSeries 1 A ≠ 0`). -/
theorem exists_nonDiag_phiBackwardErrorSeries_fin_two :
    open scoped PaperLib.Matrix.Norms.L1Operator in
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      phiBackwardErrorSeries 1 A = phiBackwardError A 1 ∧
      NormedSpace.exp (A + phiBackwardErrorSeries 1 A) = expTaylor 1 A ∧
      ‖phiBackwardErrorSeries 1 A‖ ≤ ‖A‖ * phiBackwardErrorMajorant 1 (alphaParam 1 A) ∧
      phiBackwardErrorSeries 1 A ≠ 0 := by
  open scoped PaperLib.Matrix.Norms.L1Operator in
  have hnorm : ‖beWitnessMat‖ = 1 / 8 := by
    rw [PaperLib.Matrix.l1_opNorm_def]
    have hcol0 : Matrix.colL1Norm beWitnessMat 0 = 1 / 16 := by
      simp [Matrix.colL1Norm_def, Fin.sum_univ_two, beWitnessMat]
    have hcol1 : Matrix.colL1Norm beWitnessMat 1 = 1 / 8 := by
      simp [Matrix.colL1Norm_def, beWitnessMat]; norm_num
    refine le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
      (hcol1 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 1)
    fin_cases j <;> simp [hcol0, hcol1]; norm_num
  have hα : alphaParam 1 beWitnessMat = 1 / 8 := by rw [alphaParam_one, hnorm]
  have hmaj : expTaylorErrMajorant 1 (alphaParam 1 beWitnessMat) < 1 := by
    rw [hα]
    calc expTaylorErrMajorant 1 (1 / 8 : ℝ)
        ≤ (1 / 8 : ℝ) ^ 3 * Real.exp (1 / 8 : ℝ) :=
          expTaylorErrMajorant_le_pow_mul_exp 1 (by norm_num)
      _ ≤ (1 / 8 : ℝ) ^ 3 * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
      _ < (1 / 8 : ℝ) ^ 3 * 3 :=
          mul_lt_mul_of_pos_left (Real.exp_one_lt_d9.trans (by norm_num)) (by norm_num)
      _ < 1 := by norm_num
  have hdom : alphaParam 1 beWitnessMat ∈ phiBackwardErrorDomain 1 :=
    mem_phiBackwardErrorDomain_of_expTaylorErrMajorant_lt_one (alphaParam_nonneg 1 _) hmaj
  have hser_eq :=
    phiBackwardErrorSeries_eq_phiBackwardError (m := 1) (p := 1) le_rfl (by omega) hmaj
  have hexp_eq := exp_add_phiBackwardErrorSeries (m := 1) (p := 1) le_rfl (by omega) hdom le_rfl
  have hbound := norm_phiBackwardErrorSeries_le (m := 1) (p := 1) le_rfl (by omega) hdom le_rfl
  refine ⟨beWitnessMat, by norm_num [beWitnessMat], by norm_num [beWitnessMat],
    hser_eq, hexp_eq, hbound, ?_⟩
  intro hzero
  rw [hzero, add_zero] at hexp_eq
  have htail : NormedSpace.expTail 3 beWitnessMat = 0 := by
    rw [← exp_sub_expTaylor_eq_expTail 1 beWitnessMat, hexp_eq, sub_self]
  have hsum : HasSum (fun k : ℕ ↦ (((k + 3).factorial : ℚ)⁻¹) • (beWitnessMat ^ (k + 3)) 1 1)
      ((NormedSpace.expTail 3 beWitnessMat) 1 1) := by
    let e : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ :=
      { toFun := fun M ↦ M 1 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have he_apply : ∀ M, e M = M 1 1 := fun _ ↦ rfl
    simpa only [Function.comp_def, he_apply, Matrix.smul_apply] using
      (NormedSpace.matrix_hasSum_expTail 3 beWitnessMat).map e (continuous_id.matrix_elem 1 1)
  have hpos_term : (0 : ℝ) < (((0 + 3).factorial : ℚ)⁻¹) • (beWitnessMat ^ (0 + 3)) 1 1 := by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      beWitnessMat_pow_three_pos
  have hnn_term : ∀ k : ℕ, 0 ≤ (((k + 3).factorial : ℚ)⁻¹) • (beWitnessMat ^ (k + 3)) 1 1 :=
    fun k ↦ by
      rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (beWitnessMat_pow_nonneg (k + 3) 1 1)
  have hpos_sum : 0 < (NormedSpace.expTail 3 beWitnessMat) 1 1 :=
    (lt_of_lt_of_le hpos_term (hsum.summable.le_tsum 0 fun k _ ↦ hnn_term k)).trans_eq hsum.tsum_eq
  rw [htail, Matrix.zero_apply] at hpos_sum
  exact lt_irrefl (0 : ℝ) hpos_sum

end Witness

end PaperLib.NumericalAnalysis
