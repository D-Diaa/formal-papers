/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.ThompsonCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Norm Comparison Bounds via the Thompson Part Metric on the Positive Orthant

Upper bounds for coordinatewise, $\ell^1$, supremum, and Euclidean (`PiLp 2`) differences of
positive vectors $x, y \in \mathrm{PosOrthant}(\iota)$ in terms of the Thompson part distance
`Metric.thompsonDist x y` and the maximum norm $\max(\|x\|, \|y\|)$. All results are proved
unconditionally under standard Lean axioms.

## Main results

* `Metric.abs_sub_le_max_mul_thompsonDist`: coordinatewise inequality
  $|x_i - y_i| \le \max(x_i, y_i) \, d_T(x, y)$ on `Metric.PosOrthant ι`.
* `Metric.norm_sub_le_max_norm_mul_thompsonDist`: supremum-norm inequality
  $\|x - y\| \le \max(\|x\|, \|y\|) \, d_T(x, y)$ on `Metric.PosOrthant ι`.
* `Metric.sum_abs_sub_le_card_mul_max_norm_mul_thompsonDist`: $\ell^1$ inequality
  $\sum_i |x_i - y_i| \le \max(\|x\|, \|y\|) \, |\iota| \, d_T(x, y)$.
* `Metric.euclid_norm_sub_le_card_mul_max_norm_mul_thompsonDist`: Euclidean
  `EuclideanSpace ℝ ι` inequality
  $\|x - y\|_2 \le \max(\|x\|_2, \|y\|_2) \, |\iota| \, d_T(x.\mathrm{ofLp}, y.\mathrm{ofLp})$.
* `Metric.thompsonDist_norm_bound_witness_finTwo`,
  `Metric.not_norm_sub_le_thompsonDist_without_scale`: concrete bound and scale-necessity
  witnesses on `Fin 2`.

## References

* B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge University Press,
  2012, doi:10.1017/cbo9781139026079.
* A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*, Proc.
  Amer. Math. Soc. 14 (1963), 438–443, doi:10.1090/s0002-9939-1963-0149237-7.
-/

public section

namespace Metric

section CoordAndPiBounds

/-- Elementary logarithm comparison bound: for $0 < a, b \le M$,
$|a - b| \le M |\log a - \log b|$. -/
private lemma abs_sub_le_mul_abs_log_sub {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haM : a ≤ M) (hbM : b ≤ M) :
    |a - b| ≤ M * |Real.log a - Real.log b| := by
  suffices hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ M → v - u ≤ M * (Real.log v - Real.log u) by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)), neg_sub]
      exact hmono a b ha hab hbM
    · rw [abs_of_nonneg (sub_nonneg.mpr hba),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba))]
      exact hmono b a hb hba haM
  intro u v hu huv hvM
  have hv : 0 < v := hu.trans_le huv
  have hlog : Real.log u - Real.log v ≤ u / v - 1 := by
    simpa [Real.log_div hu.ne' hv.ne'] using Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hdiff : v - u ≤ v * (Real.log v - Real.log u) := by
    have hmul := mul_le_mul_of_nonneg_left hlog hv.le
    have hdiv : v * (u / v - 1) = u - v := by field_simp
    linarith
  exact hdiff.trans (mul_le_mul_of_nonneg_right hvM (sub_nonneg.mpr (Real.log_le_log hu huv)))

/-- Coordinatewise difference bound on `Metric.PosOrthant ι`:
$|x_i - y_i| \le \max(x_i, y_i) \, d_T(x, y)$. -/
theorem abs_sub_le_max_mul_thompsonDist {ι : Type*} [Finite ι] {x y : ι → ℝ}
    (hx : x ∈ PosOrthant ι) (hy : y ∈ PosOrthant ι) (i : ι) :
    |x i - y i| ≤ max (x i) (y i) * thompsonDist x y := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 := abs_sub_le_mul_abs_log_sub (hx i) (hy i) (le_max_left _ _) (le_max_right _ _)
  have h2 : |Real.log (x i) - Real.log (y i)| ≤ thompsonDist x y := by
    rw [thompsonDist_eq_norm_log_sub hx hy]
    have hpi := norm_le_pi_norm ((fun j ↦ Real.log (x j)) - fun j ↦ Real.log (y j)) i
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hpi
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_of_le_left (hx i).le))

/-- Supremum-norm difference bound on `Metric.PosOrthant ι`:
$\|x - y\| \le \max(\|x\|, \|y\|) \, d_T(x, y)$. -/
theorem norm_sub_le_max_norm_mul_thompsonDist {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : x ∈ PosOrthant ι) (hy : y ∈ PosOrthant ι) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ * thompsonDist x y := by
  have hnonneg : 0 ≤ max ‖x‖ ‖y‖ * thompsonDist x y :=
    mul_nonneg (le_max_of_le_left (norm_nonneg x)) (thompsonDist_nonneg hx hy)
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hmax : max (x i) (y i) ≤ max ‖x‖ ‖y‖ := by
    refine max_le_max ?_ ?_
    · exact (le_abs_self (x i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
    · exact (le_abs_self (y i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
  exact (abs_sub_le_max_mul_thompsonDist hx hy i).trans
    (mul_le_mul_of_nonneg_right hmax (thompsonDist_nonneg hx hy))

/-- $\ell^1$ difference bound on `Metric.PosOrthant ι`:
$\sum_{i \in \iota} |x_i - y_i| \le \max(\|x\|, \|y\|) \, |\iota| \, d_T(x, y)$. -/
theorem sum_abs_sub_le_card_mul_max_norm_mul_thompsonDist {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : x ∈ PosOrthant ι) (hy : y ∈ PosOrthant ι) :
    ∑ i : ι, |x i - y i| ≤ max ‖x‖ ‖y‖ * (Fintype.card ι : ℝ) * thompsonDist x y := by
  calc
    ∑ i : ι, |x i - y i| ≤ ∑ _i : ι, max ‖x‖ ‖y‖ * thompsonDist x y := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (x - y) i).trans (norm_sub_le_max_norm_mul_thompsonDist hx hy)
    _ = max ‖x‖ ‖y‖ * (Fintype.card ι : ℝ) * thompsonDist x y := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CoordAndPiBounds

section EuclideanBounds

variable {ι : Type*} [Fintype ι]

/-- Euclidean (`EuclideanSpace ℝ ι`) difference bound on the positive orthant:
$\|x - y\|_2 \le \max(\|x\|_2, \|y\|_2) \, |\iota| \, d_T(x, y)$. -/
theorem euclid_norm_sub_le_card_mul_max_norm_mul_thompsonDist {x y : EuclideanSpace ℝ ι}
    (hx : x.ofLp ∈ PosOrthant ι) (hy : y.ofLp ∈ PosOrthant ι) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ * (Fintype.card ι : ℝ) * thompsonDist x.ofLp y.ofLp := by
  have hl2_l1 : ‖x - y‖ ≤ ∑ i : ι, |x.ofLp i - y.ofLp i| := by
    have hsq : ‖x - y‖ ^ 2 ≤ (∑ i : ι, |x.ofLp i - y.ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∑ i : ι, ‖(x - y).ofLp i‖ ^ 2 = ∑ i : ι, |x.ofLp i - y.ofLp i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
      rw [hterm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    have hsum_nn : 0 ≤ ∑ i : ι, |x.ofLp i - y.ofLp i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (x - y), hsum_nn]
  have hpi_l2 : max ‖x.ofLp‖ ‖y.ofLp‖ ≤ max ‖x‖ ‖y‖ :=
    max_le_max
      ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr (PiLp.norm_apply_le y))
  have htd_nonneg : 0 ≤ (Fintype.card ι : ℝ) * thompsonDist x.ofLp y.ofLp :=
    mul_nonneg (Nat.cast_nonneg _) (thompsonDist_nonneg hx hy)
  calc
    ‖x - y‖ ≤ ∑ i : ι, |x.ofLp i - y.ofLp i| := hl2_l1
    _ ≤ max ‖x.ofLp‖ ‖y.ofLp‖ * (Fintype.card ι : ℝ) * thompsonDist x.ofLp y.ofLp :=
      sum_abs_sub_le_card_mul_max_norm_mul_thompsonDist hx hy
    _ ≤ max ‖x‖ ‖y‖ * (Fintype.card ι : ℝ) * thompsonDist x.ofLp y.ofLp := by
      rw [mul_assoc (max ‖x.ofLp‖ ‖y.ofLp‖), mul_assoc (max ‖x‖ ‖y‖)]
      exact mul_le_mul_of_nonneg_right hpi_l2 htd_nonneg

end EuclideanBounds

section Witnesses

/-- Concrete positive-orthant bound witness on `Fin 2`: for $x = (1, e)$ and $y = (1, 1)$,
$\|x - y\|_\infty = e - 1 \le e = \max(\|x\|_\infty, \|y\|_\infty) \, d_T(x, y)$. -/
theorem thompsonDist_norm_bound_witness_finTwo :
    let x : Fin 2 → ℝ := ![1, Real.exp 1]
    let y : Fin 2 → ℝ := ![1, 1]
    x ∈ PosOrthant (Fin 2) ∧ y ∈ PosOrthant (Fin 2) ∧
      ‖x - y‖ ≤ max ‖x‖ ‖y‖ * thompsonDist x y := by
  intro x y
  have hx : x ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact Real.exp_pos 1
  have hy : y ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> exact zero_lt_one
  exact ⟨hx, hy, norm_sub_le_max_norm_mul_thompsonDist hx hy⟩

/-- Scale-factor necessity witness on `Fin 2`: for $x = (10, 10)$ and $y = (10 e, 10 e)$,
$d_T(x, y) = 1 < 10 (e - 1) = \|x - y\|_\infty$, so the scaling factor $\max(\|x\|, \|y\|)$
cannot be omitted. -/
theorem not_norm_sub_le_thompsonDist_without_scale :
    ∃ x y : Fin 2 → ℝ,
      x ∈ PosOrthant (Fin 2) ∧ y ∈ PosOrthant (Fin 2) ∧
        thompsonDist x y < ‖x - y‖ := by
  let x : Fin 2 → ℝ := ![10, 10]
  let y : Fin 2 → ℝ := ![10 * Real.exp 1, 10 * Real.exp 1]
  have hx : x ∈ PosOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : y ∈ PosOrthant (Fin 2) := fun i ↦ by
    fin_cases i <;> exact mul_pos (by norm_num) (Real.exp_pos 1)
  have htd : thompsonDist x y = 1 := by
    rw [thompsonDist_eq_sup'_abs_log hx hy]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;>
        simp [x, y, show (10 : ℝ) / (10 * Real.exp 1) = (Real.exp 1)⁻¹ by field_simp,
          Real.log_inv, Real.log_exp]
    · refine le_trans ?_ (Finset.le_sup'
        (f := fun i : Fin 2 ↦ |Real.log (x i / y i)|) (Finset.mem_univ (0 : Fin 2)))
      simp [x, y, show (10 : ℝ) / (10 * Real.exp 1) = (Real.exp 1)⁻¹ by field_simp,
        Real.log_inv, Real.log_exp]
  have hnorm : (10 : ℝ) * (Real.exp 1 - 1) ≤ ‖x - y‖ := by
    have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) (0 : Fin 2)
    have hdiff : |x 0 - y 0| = 10 * (Real.exp 1 - 1) := by
      simp only [Matrix.cons_val_zero, x, y]
      have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      rw [abs_of_nonpos (by linarith)]
      ring
    linarith
  refine ⟨x, y, hx, hy, ?_⟩
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

end Witnesses

end Metric

end
