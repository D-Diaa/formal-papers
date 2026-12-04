module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Luo–Tseng Global Linear Convergence for Composite Exponential Coordinate Descent

Global linear convergence of exact cyclic coordinate descent (and block-separable parallel
coordinate updates) for composite exponential objectives
`z ↦ (∑ e : S, q e * Real.exp (E z e)) + ∑ r : Fin M, c r * z r`
with arbitrary linear coupling `E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)`, including rank-deficient couplings
with nontrivial kernel `LinearMap.ker E ≠ ⊥` (following Zhi-Quan Luo and Paul Tseng, *On the
convergence of the coordinate descent method for convex differentiable minimization*, Journal of
Optimization Theory and Applications 72(1):7–35, 1992, Theorem 2.1).

## Main declarations

* `Optimization.expCompositeObj`, `Optimization.expCompositeCoordDeriv`,
  `Optimization.expBregmanDiv`, `Optimization.hasDerivAt_expCompositeObj_update`,
  `Optimization.deriv_expCompositeObj_update`, `Optimization.convexOn_expCompositeObj_update`,
  `Optimization.expCompositeCoordDeriv_eq_zero_iff_isMinOn`:
  composite exponential objective, partial coordinate derivatives, weighted Bregman divergence,
  and univariate coordinate slice calculus and optimality.
* `Optimization.expCompositeCoordDeriv_eq_zero_of_isMinOn`,
  `Optimization.expCompositeObj_sub_eq_expBregmanDiv`, `Optimization.expBregmanDiv_nonneg`,
  `Optimization.expBregmanDiv_eq_zero_iff`, `Optimization.map_eq_of_isMinOn_expCompositeObj`:
  stationarity, exact Bregman suboptimality identity, and uniqueness of `E zStar`.
* `Optimization.abs_le_one_add_exp_sub_one_sub`, `Optimization.exp_neg_div_two_mul_sq_le_exp_sub`,
  `Optimization.exp_sub_le_exp_div_two_mul_sq`, `Optimization.abs_exp_sub_exp_le`,
  `Optimization.exists_abs_le_of_expBregmanDiv_le`,
  `Optimization.exists_quadratic_bounds_expBregmanDiv`,
  `Optimization.exists_polyak_lojasiewicz_expCompositeObj`:
  scalar exponential estimates, sublevel boundedness, and subspace Polyak–Łojasiewicz inequality.
* `Optimization.IsExactCyclicCoordSweep`, `Optimization.IsExactCyclicCoordSeq`,
  `Optimization.luo_tseng_expComposite_linear_convergence`,
  `Optimization.expCompositeCoordDeriv_eq_of_disjoint_block_support`,
  `Optimization.isExactCyclicCoordSweep_of_parallel_block_updates`:
  exact cyclic sweeps, Luo–Tseng linear convergence, and block-separable parallel update bridge.
* `Optimization.exists_rank_deficient_expComposite_witness`,
  `Optimization.exists_unattained_sublinear_expComposite_counterexample`:
  rank-deficient witness and unattained-infimum `1 / (2 * k + 1)` sublinear counterexample.
-/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Section 1: Composite exponential objective, coordinate calculus, and Bregman divergence -/

section ObjectiveAndCalculus

variable {S : Type*} [Fintype S] {M : ℕ}

/-- Composite exponential objective
`z ↦ (∑ e : S, q e * Real.exp (E z e)) + ∑ r : Fin M, c r * z r`. -/
noncomputable def expCompositeObj (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z : Fin M → ℝ) : ℝ :=
  (∑ e : S, q e * Real.exp (E z e)) + ∑ r : Fin M, c r * z r

/-- Unfolding identity for `Optimization.expCompositeObj`. -/
theorem expCompositeObj_def (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (c z : Fin M → ℝ) :
    expCompositeObj q E c z = (∑ e : S, q e * Real.exp (E z e)) + ∑ r : Fin M, c r * z r := rfl

@[simp, grind =]
theorem expCompositeObj_zero (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (c : Fin M → ℝ) :
    expCompositeObj q E c 0 = ∑ e : S, q e := by simp [expCompositeObj_def]

/-- Partial coordinate derivative `∂_r f(z)` of `Optimization.expCompositeObj q E c` at `z` along
coordinate `r : Fin M`. -/
noncomputable def expCompositeCoordDeriv (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z : Fin M → ℝ) (r : Fin M) : ℝ :=
  (∑ e : S, q e * Real.exp (E z e) * E (Pi.single r 1) e) + c r

theorem expCompositeCoordDeriv_def (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z : Fin M → ℝ) (r : Fin M) :
    expCompositeCoordDeriv q E c z r =
      (∑ e : S, q e * Real.exp (E z e) * E (Pi.single r 1) e) + c r := rfl

@[simp, grind =]
theorem expCompositeCoordDeriv_zero_weights (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z : Fin M → ℝ) (r : Fin M) : expCompositeCoordDeriv 0 E c z r = c r := by
  simp [expCompositeCoordDeriv_def]

private lemma function_update_eq_add_smul_single (z : Fin M → ℝ) (r : Fin M) (t : ℝ) :
    Function.update z r t = z + (t - z r) • Pi.single r (1 : ℝ) := by
  ext j; rcases eq_or_ne j r with rfl | hj
  · simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

omit [Fintype S] in
private lemma map_update_apply (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (z : Fin M → ℝ)
    (r : Fin M) (t : ℝ) (e : S) :
    E (Function.update z r t) e = E z e + (t - z r) * E (Pi.single r 1) e := by
  rw [function_update_eq_add_smul_single, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

private lemma sum_mul_update (c z : Fin M → ℝ) (r : Fin M) (t : ℝ) :
    (∑ j : Fin M, c j * Function.update z r t j) = (∑ j : Fin M, c j * z j) + c r * (t - z r) := by
  rw [← Finset.sum_add_sum_compl {r}, ← Finset.sum_add_sum_compl {r}, Finset.sum_singleton,
    Finset.sum_singleton, Function.update_self]
  have hc : ∑ j ∈ ({r} : Finset (Fin M))ᶜ, c j * Function.update z r t j =
      ∑ j ∈ ({r} : Finset (Fin M))ᶜ, c j * z j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp hj))]
  rw [hc]; ring

/-- Exact derivative of the univariate coordinate slice
`t ↦ expCompositeObj q E c (Function.update z r t)`. -/
theorem hasDerivAt_expCompositeObj_update (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z : Fin M → ℝ) (r : Fin M) (t : ℝ) :
    HasDerivAt (fun s ↦ expCompositeObj q E c (Function.update z r s))
      (expCompositeCoordDeriv q E c (Function.update z r t) r) t := by
  have hfun : (fun s ↦ expCompositeObj q E c (Function.update z r s)) =
      fun s ↦ (∑ e ∈ (Finset.univ : Finset S),
          q e * Real.exp (E z e + (s - z r) * E (Pi.single r 1) e)) +
        ((∑ j : Fin M, c j * z j) + c r * (s - z r)) := by
    ext s; simp only [expCompositeObj_def, sum_mul_update, map_update_apply]
  rw [hfun, expCompositeCoordDeriv_def]
  have hsum : HasDerivAt
      (fun s ↦ ∑ e ∈ (Finset.univ : Finset S),
        q e * Real.exp (E z e + (s - z r) * E (Pi.single r 1) e))
      (∑ e ∈ (Finset.univ : Finset S),
        q e * Real.exp (E (Function.update z r t) e) * E (Pi.single r 1) e) t := by
    refine HasDerivAt.fun_sum fun e _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ E z e + (s - z r) * E (Pi.single r 1) e)
        (E (Pi.single r 1) e) t := by
      simpa using (((hasDerivAt_id t).sub_const (z r)).mul_const (E (Pi.single r 1) e)).const_add
        (E z e)
    have hexp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul (q e)
    rw [← map_update_apply] at hexp
    simpa [mul_assoc] using hexp
  have hlin2 : HasDerivAt (fun s : ℝ ↦ (∑ j : Fin M, c j * z j) + c r * (s - z r)) (c r) t := by
    simpa using (((hasDerivAt_id t).sub_const (z r)).const_mul (c r)).const_add
      (∑ j : Fin M, c j * z j)
  exact hsum.add hlin2

/-- Derivative formula for the univariate coordinate slice
`t ↦ expCompositeObj q E c (Function.update z r t)`. -/
theorem deriv_expCompositeObj_update (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z : Fin M → ℝ) (r : Fin M) (t : ℝ) :
    deriv (fun s ↦ expCompositeObj q E c (Function.update z r s)) t =
      expCompositeCoordDeriv q E c (Function.update z r t) r :=
  (hasDerivAt_expCompositeObj_update q E c z r t).deriv

/-- Convexity of the coordinate slice `t ↦ expCompositeObj q E c (Function.update z r t)` when all
weights `q e` are nonnegative. -/
theorem convexOn_expCompositeObj_update {q : S → ℝ} (hq : ∀ e : S, 0 ≤ q e)
    (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (c z : Fin M → ℝ) (r : Fin M) :
    ConvexOn ℝ Set.univ (fun t ↦ expCompositeObj q E c (Function.update z r t)) := by
  have hdiff : Differentiable ℝ (fun t ↦ expCompositeObj q E c (Function.update z r t)) :=
    fun t ↦ (hasDerivAt_expCompositeObj_update q E c z r t).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn fun t₁ _ t₂ _ ht ↦ ?_
  rw [deriv_expCompositeObj_update, deriv_expCompositeObj_update, expCompositeCoordDeriv_def,
    expCompositeCoordDeriv_def, add_le_add_iff_right]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  set d : ℝ := E (Pi.single r 1) e
  have hsub : E (Function.update z r t₂) e - E (Function.update z r t₁) e = (t₂ - t₁) * d := by
    rw [map_update_apply, map_update_apply]; ring
  rcases le_or_gt 0 d with hd | hd
  · have hle : E (Function.update z r t₁) e ≤ E (Function.update z r t₂) e := by
      linarith [mul_nonneg (sub_nonneg.mpr ht) hd]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (hq e)) hd
  · have hle : E (Function.update z r t₂) e ≤ E (Function.update z r t₁) e := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hd.le]
    exact mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (hq e)) hd.le

/-- When `∀ e, 0 ≤ q e`, vanishing of the `r`-th partial coordinate derivative at `z'` is
equivalent to global optimality of `z' r` along the `r`-th coordinate slice through `z'`. -/
theorem expCompositeCoordDeriv_eq_zero_iff_isMinOn {q : S → ℝ} (hq : ∀ e : S, 0 ≤ q e)
    (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (c z' : Fin M → ℝ) (r : Fin M) :
    expCompositeCoordDeriv q E c z' r = 0 ↔
      IsMinOn (fun t ↦ expCompositeObj q E c (Function.update z' r t)) Set.univ (z' r) := by
  set φ : ℝ → ℝ := fun t ↦ expCompositeObj q E c (Function.update z' r t)
  have hderiv : HasDerivAt φ (expCompositeCoordDeriv q E c z' r) (z' r) := by
    simpa [φ, Function.update_eq_self] using hasDerivAt_expCompositeObj_update q E c z' r (z' r)
  refine ⟨fun hzero ↦ ?_, fun hmin ↦ (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hderiv⟩
  rw [hzero] at hderiv
  have hconv := convexOn_expCompositeObj_update hq E c z' r
  rw [isMinOn_iff]
  intro t _
  rcases lt_trichotomy t (z' r) with hlt | rfl | hgt
  · have hs := hconv.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ (z' r)) hlt hderiv
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonpos] at hs
  · exact le_rfl
  · have hs := hconv.le_slope_of_hasDerivAt (Set.mem_univ (z' r)) (Set.mem_univ t) hgt hderiv
    rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_nonneg] at hs

/-- Weighted exponential Bregman divergence
`∑ e : S, q e * (Real.exp (w e) - Real.exp (wStar e) - Real.exp (wStar e) * (w e - wStar e))`. -/
noncomputable def expBregmanDiv (q : S → ℝ) (wStar w : S → ℝ) : ℝ :=
  ∑ e : S, q e * (Real.exp (w e) - Real.exp (wStar e) - Real.exp (wStar e) * (w e - wStar e))

/-- Unfolding identity for `Optimization.expBregmanDiv`. -/
theorem expBregmanDiv_def (q : S → ℝ) (wStar w : S → ℝ) :
    expBregmanDiv q wStar w =
      ∑ e : S,
        q e * (Real.exp (w e) - Real.exp (wStar e) - Real.exp (wStar e) * (w e - wStar e)) := rfl

@[simp, grind =]
theorem expBregmanDiv_self (q : S → ℝ) (w : S → ℝ) :
    expBregmanDiv q w w = 0 := by
  simp [expBregmanDiv_def]

end ObjectiveAndCalculus

/-! ### Section 2: Stationarity, Bregman identity, scalar bounds, and subspace PL inequality -/

section BregmanAndPL

variable {S : Type*} [Fintype S] {M : ℕ}

/-- Every global minimizer `zStar` of `Optimization.expCompositeObj q E c` on `Set.univ` has
vanishing coordinate partial derivatives along all coordinates `r : Fin M`. -/
theorem expCompositeCoordDeriv_eq_zero_of_isMinOn {q : S → ℝ}
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c zStar : Fin M → ℝ}
    (hmin : IsMinOn (expCompositeObj q E c) Set.univ zStar) (r : Fin M) :
    expCompositeCoordDeriv q E c zStar r = 0 := by
  have hslice : IsMinOn (fun t ↦ expCompositeObj q E c (Function.update zStar r t))
      Set.univ (zStar r) := by
    rw [isMinOn_iff]; intro t _
    simpa [Function.update_eq_self] using isMinOn_iff.mp hmin _ (Set.mem_univ _)
  have hderiv : HasDerivAt (fun t ↦ expCompositeObj q E c (Function.update zStar r t))
      (expCompositeCoordDeriv q E c zStar r) (zStar r) := by
    simpa [Function.update_eq_self] using
      hasDerivAt_expCompositeObj_update q E c zStar r (zStar r)
  exact (hslice.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hderiv

omit [Fintype S] in
private lemma map_apply_eq_sum_single (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) (v : Fin M → ℝ) (e : S) :
    E v e = ∑ r : Fin M, v r * E (Pi.single r 1) e := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- Exact Bregman suboptimality identity around any global minimizer `zStar` of
`Optimization.expCompositeObj q E c`. -/
theorem expCompositeObj_sub_eq_expBregmanDiv {q : S → ℝ}
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c zStar : Fin M → ℝ}
    (hmin : IsMinOn (expCompositeObj q E c) Set.univ zStar) (z : Fin M → ℝ) :
    expCompositeObj q E c z - expCompositeObj q E c zStar = expBregmanDiv q (E zStar) (E z) := by
  have hlin : (∑ r : Fin M, c r * z r) - (∑ r : Fin M, c r * zStar r) =
      -∑ e : S, q e * Real.exp (E zStar e) * (E z e - E zStar e) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ r : Fin M, (c r * z r - c r * zStar r)) =
        ∑ r : Fin M, ∑ e : S,
          -(q e * Real.exp (E zStar e) * ((z r - zStar r) * E (Pi.single r 1) e)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr := expCompositeCoordDeriv_eq_zero_of_isMinOn hmin r
      rw [expCompositeCoordDeriv_def] at hr
      have hcr : c r = -∑ e : S, q e * Real.exp (E zStar e) * E (Pi.single r 1) e := by linarith
      have hmul : c r * z r - c r * zStar r = c r * (z r - zStar r) := by ring
      rw [hmul, hcr, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, Finset.sum_comm]
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub : (∑ i : Fin M, (z i - zStar i) * E (Pi.single i 1) e) =
        ∑ i : Fin M, (z - zStar) i * E (Pi.single i 1) e := rfl
    rw [← Finset.mul_sum, hsub, ← map_apply_eq_sum_single E (z - zStar) e, map_sub, Pi.sub_apply]
  rw [expCompositeObj_def, expCompositeObj_def, expBregmanDiv_def]
  have hrearr : ((∑ e : S, q e * Real.exp (E z e)) + ∑ r : Fin M, c r * z r) -
      ((∑ e : S, q e * Real.exp (E zStar e)) + ∑ r : Fin M, c r * zStar r) =
      ((∑ e : S, q e * Real.exp (E z e)) - ∑ e : S, q e * Real.exp (E zStar e)) +
        ((∑ r : Fin M, c r * z r) - ∑ r : Fin M, c r * zStar r) := by ring
  rw [hrearr, hlin, ← Finset.sum_sub_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma expBregman_term_eq (a b : ℝ) :
    Real.exp b - Real.exp a - Real.exp a * (b - a) =
      Real.exp a * (Real.exp (b - a) - 1 - (b - a)) := by
  rw [show Real.exp b = Real.exp (a + (b - a)) by rw [add_sub_cancel], Real.exp_add]; ring

private lemma exp_sub_one_sub_nonneg (u : ℝ) : 0 ≤ Real.exp u - 1 - u := by
  linarith [Real.add_one_le_exp u]

/-- Global nonnegativity of `Optimization.expBregmanDiv q wStar w` for nonnegative weights `q`. -/
theorem expBregmanDiv_nonneg {q : S → ℝ} (hq : ∀ e : S, 0 ≤ q e) (wStar w : S → ℝ) :
    0 ≤ expBregmanDiv q wStar w := by
  rw [expBregmanDiv_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  rw [expBregman_term_eq]
  exact mul_nonneg (hq e) (mul_nonneg (Real.exp_pos _).le (exp_sub_one_sub_nonneg _))

/-- Strict definiteness of `Optimization.expBregmanDiv`: when `∀ e, 0 < q e`,
`expBregmanDiv q wStar w = 0` holds if and only if `w = wStar`. -/
theorem expBregmanDiv_eq_zero_iff {q : S → ℝ} (hq : ∀ e : S, 0 < q e) {wStar w : S → ℝ} :
    expBregmanDiv q wStar w = 0 ↔ w = wStar := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ expBregmanDiv_self q wStar⟩
  rw [expBregmanDiv_def] at hzero
  have hnn : ∀ e ∈ (Finset.univ : Finset S),
      0 ≤ q e * (Real.exp (w e) - Real.exp (wStar e) - Real.exp (wStar e) * (w e - wStar e)) := by
    intro e _; rw [expBregman_term_eq]
    exact mul_nonneg (hq e).le (mul_nonneg (Real.exp_pos _).le (exp_sub_one_sub_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  ext e
  have he := hall e (Finset.mem_univ e)
  rw [expBregman_term_eq, mul_eq_zero, mul_eq_zero] at he
  rcases he with hqe | hexp | hrem
  · exact absurd hqe (hq e).ne'
  · exact absurd hexp (Real.exp_pos _).ne'
  · by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    linarith

/-- Uniqueness of the coupled linear image `E zStar` across all global minimizers of
`Optimization.expCompositeObj q E c` when `∀ e, 0 < q e`, even when `LinearMap.ker E ≠ ⊥`. -/
theorem map_eq_of_isMinOn_expCompositeObj {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c zStar₁ zStar₂ : Fin M → ℝ}
    (hmin₁ : IsMinOn (expCompositeObj q E c) Set.univ zStar₁)
    (hmin₂ : IsMinOn (expCompositeObj q E c) Set.univ zStar₂) :
    E zStar₁ = E zStar₂ := by
  have hle₁ := isMinOn_iff.mp hmin₁ zStar₂ (Set.mem_univ _)
  have hle₂ := isMinOn_iff.mp hmin₂ zStar₁ (Set.mem_univ _)
  have hsub : expCompositeObj q E c zStar₁ - expCompositeObj q E c zStar₂ = 0 := by linarith
  rw [expCompositeObj_sub_eq_expBregmanDiv hmin₂ zStar₁] at hsub
  exact (expBregmanDiv_eq_zero_iff hq).mp hsub

private lemma hasDerivAt_const_mul_sq (α t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ α / 2 * s ^ 2) (α * t) t := by
  convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (α / 2) using 1
  · ext s; simp [sq]
  · ring

/-- Scalar coercivity bound `|u| ≤ 1 + (Real.exp u - 1 - u)` for all `u : ℝ`. -/
theorem abs_le_one_add_exp_sub_one_sub (u : ℝ) :
    |u| ≤ 1 + (Real.exp u - 1 - u) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  · rw [abs_of_pos hu]
    set φ : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - (1 : ℝ) / 2 * t ^ 2
    have hd : ∀ t, HasDerivAt φ (Real.exp t - 1 - t) t := fun t ↦ by
      convert (((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t)).fun_sub
        (hasDerivAt_const_mul_sq 1 t) using 1
      ring
    have hm : Monotone φ := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
      rw [(hd t).deriv]; exact exp_sub_one_sub_nonneg t
    have hq : 0 ≤ Real.exp u - 1 - u - (1 : ℝ) / 2 * u ^ 2 := by
      have h0 := hm hu.le; simp only [φ, Real.exp_zero] at h0; linarith
    nlinarith [sq_nonneg (u - 1)]

private lemma nonneg_of_deriv_mono_on_Icc {φ ψ : ℝ → ℝ} {a b u : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hu : u ∈ Set.Icc a b) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφd : ∀ t, HasDerivAt φ (ψ t) t) (hψm : MonotoneOn ψ (Set.Icc a b)) : 0 ≤ φ u := by
  have hφf : Differentiable ℝ φ := fun t ↦ (hφd t).differentiableAt
  rcases le_or_gt 0 u with hu0 | hu0
  · have hm : MonotoneOn φ (Set.Icc 0 b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hφf.continuous.continuousOn
        hφf.differentiableOn fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hφd t).deriv, ← hψ0]
          exact hψm ⟨ha, hb⟩ ⟨ha.trans htm.1, htm.2⟩ htm.1
    rw [← hφ0]; exact hm ⟨le_rfl, hb⟩ ⟨hu0, hu.2⟩ hu0
  · have hant : AntitoneOn φ (Set.Icc a 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a 0) hφf.continuous.continuousOn
        hφf.differentiableOn fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hφd t).deriv, ← hψ0]
          exact hψm ⟨htm.1, htm.2.trans hb⟩ ⟨ha, hb⟩ htm.2
    rw [← hφ0]; exact hant ⟨hu.1, hu0.le⟩ ⟨ha, le_rfl⟩ hu0.le

/-- Local quadratic lower bound `Real.exp (-K) / 2 * u ^ 2 ≤ Real.exp u - 1 - u` on `[-K, K]` for
`0 ≤ K`. -/
theorem exp_neg_div_two_mul_sq_le_exp_sub {u K : ℝ} (hK : 0 ≤ K) (hu : |u| ≤ K) :
    Real.exp (-K) / 2 * u ^ 2 ≤ Real.exp u - 1 - u := by
  set ψ : ℝ → ℝ := fun t ↦ Real.exp t - 1 - Real.exp (-K) * t
  have hψd : ∀ t, HasDerivAt ψ (Real.exp t - Real.exp (-K)) t := fun t ↦
    ((Real.hasDerivAt_exp t).sub_const 1).fun_sub
      (by simpa using (hasDerivAt_id' t).const_mul (Real.exp (-K)))
  have hψf : Differentiable ℝ ψ := fun t ↦ (hψd t).differentiableAt
  have hψm : MonotoneOn ψ (Set.Icc (-K) K) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-K) K) hψf.continuous.continuousOn
      hψf.differentiableOn fun t ht ↦ by
        rw [(hψd t).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset ht).1)
  have h := nonneg_of_deriv_mono_on_Icc
    (φ := fun t ↦ Real.exp t - 1 - t - Real.exp (-K) / 2 * t ^ 2)
    (neg_nonpos.mpr hK) hK (abs_le.mp hu) (by simp) (by simp)
    (fun t ↦ (((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t)).fun_sub
      (hasDerivAt_const_mul_sq (Real.exp (-K)) t)) hψm
  linarith

/-- Local quadratic upper bound `Real.exp u - 1 - u ≤ Real.exp K / 2 * u ^ 2` on `[-K, K]` for
`0 ≤ K`. -/
theorem exp_sub_le_exp_div_two_mul_sq {u K : ℝ} (hK : 0 ≤ K) (hu : |u| ≤ K) :
    Real.exp u - 1 - u ≤ Real.exp K / 2 * u ^ 2 := by
  set ψ : ℝ → ℝ := fun t ↦ Real.exp K * t - (Real.exp t - 1)
  have hψd : ∀ t, HasDerivAt ψ (Real.exp K - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp K * s) (Real.exp K) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.exp K)
    exact h1.fun_sub ((Real.hasDerivAt_exp t).sub_const 1)
  have hψf : Differentiable ℝ ψ := fun t ↦ (hψd t).differentiableAt
  have hψm : MonotoneOn ψ (Set.Icc (-K) K) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-K) K) hψf.continuous.continuousOn
      hψf.differentiableOn fun t ht ↦ by
        rw [(hψd t).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset ht).2)
  have h := nonneg_of_deriv_mono_on_Icc
    (φ := fun t ↦ Real.exp K / 2 * t ^ 2 - (Real.exp t - 1 - t))
    (neg_nonpos.mpr hK) hK (abs_le.mp hu) (by simp) (by simp)
    (fun t ↦ (hasDerivAt_const_mul_sq (Real.exp K) t).fun_sub
      (((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t))) hψm
  linarith

/-- Local Lipschitz bound `|Real.exp b - Real.exp a| ≤ Real.exp R * |b - a|` on `[-R, R]`. -/
theorem abs_exp_sub_exp_le {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |Real.exp b - Real.exp a| ≤ Real.exp R * |b - a| := by
  have haux : ∀ x y : ℝ, x < y → |x| ≤ R → |y| ≤ R →
      |Real.exp y - Real.exp x| ≤ Real.exp R * |y - x| := fun x y hxy _ hy ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hxy
      Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hxy)), abs_of_pos hpos,
      ((eq_div_iff hpos.ne').mp hslope).symm]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hξ.2.le.trans (abs_le.mp hy).2)) hpos.le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact haux a b hlt ha hb
  · simp
  · rw [abs_sub_comm (Real.exp b), abs_sub_comm b]; exact haux b a hgt hb ha

private lemma mul_sq_le_exp_sub_mul_sub {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Real.exp (-R) * (b - a) ^ 2 ≤ (Real.exp b - Real.exp a) * (b - a) := by
  have haux : ∀ x y : ℝ, x < y → |x| ≤ R → |y| ≤ R →
      Real.exp (-R) * (y - x) ^ 2 ≤ (Real.exp y - Real.exp x) * (y - x) := fun x y hxy hx _ ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hxy
      Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [((eq_div_iff hpos.ne').mp hslope).symm]
    have hξR : Real.exp (-R) ≤ Real.exp ξ := Real.exp_le_exp.mpr ((abs_le.mp hx).1.trans hξ.1.le)
    nlinarith [sq_nonneg (y - x)]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact haux a b hlt ha hb
  · simp
  · linarith [haux b a hgt hb ha, show (a - b) ^ 2 = (b - a) ^ 2 by ring,
      show (Real.exp a - Real.exp b) * (a - b) = (Real.exp b - Real.exp a) * (b - a) by ring]

/-- Sublevel sets `{w | expBregmanDiv q wStar w ≤ B}` are uniformly bounded in `ℓ^∞` whenever
`∀ e, 0 < q e`. -/
theorem exists_abs_le_of_expBregmanDiv_le {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    (wStar : S → ℝ) (B : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : S → ℝ, expBregmanDiv q wStar w ≤ B → ∀ e : S, |w e| ≤ R := by
  let b : S → ℝ := fun e ↦ |wStar e| + 1 + max B 0 / (q e * Real.exp (wStar e))
  have hb_nn : ∀ e, 0 ≤ b e := fun e ↦ by
    have hd : 0 < q e * Real.exp (wStar e) := mul_pos (hq e) (Real.exp_pos _)
    dsimp only [b]; linarith [abs_nonneg (wStar e), div_nonneg (le_max_right B 0) hd.le]
  refine ⟨∑ e' : S, b e', Finset.sum_nonneg fun e' _ ↦ hb_nn e', fun w hw e ↦ ?_⟩
  have hsingle : q e * (Real.exp (w e) - Real.exp (wStar e) -
      Real.exp (wStar e) * (w e - wStar e)) ≤ max B 0 := by
    refine (Finset.single_le_sum (fun e' _ ↦ ?_) (Finset.mem_univ e)).trans
      (hw.trans (le_max_left B 0))
    rw [expBregman_term_eq]
    exact mul_nonneg (hq e').le (mul_nonneg (Real.exp_pos _).le (exp_sub_one_sub_nonneg _))
  rw [expBregman_term_eq, ← mul_assoc] at hsingle
  have hden : 0 < q e * Real.exp (wStar e) := mul_pos (hq e) (Real.exp_pos _)
  have hrem : Real.exp (w e - wStar e) - 1 - (w e - wStar e) ≤
      max B 0 / (q e * Real.exp (wStar e)) := (le_div_iff₀ hden).mpr (by linarith)
  have habs : |w e| ≤ b e := by
    have htri : |w e| ≤ |wStar e| + |w e - wStar e| := by
      simpa [add_sub_cancel] using abs_add_le (wStar e) (w e - wStar e)
    dsimp only [b]; linarith [abs_le_one_add_exp_sub_one_sub (w e - wStar e)]
  exact habs.trans (Finset.single_le_sum (fun e' _ ↦ hb_nn e') (Finset.mem_univ e))

/-- Two-sided quadratic bounds on `Optimization.expBregmanDiv q wStar w` over `[-R, R]^S` when
`∀ e, 0 < q e` and `0 ≤ R`. -/
theorem exists_quadratic_bounds_expBregmanDiv {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ m L : ℝ, 0 < m ∧ m ≤ L ∧
      ∀ wStar w : S → ℝ, (∀ e : S, |wStar e| ≤ R) → (∀ e : S, |w e| ≤ R) →
        m * (∑ e : S, (w e - wStar e) ^ 2) ≤ expBregmanDiv q wStar w ∧
          expBregmanDiv q wStar w ≤ L * (∑ e : S, (w e - wStar e) ^ 2) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun wStar w _ _ ↦ ?_⟩
    simp [expBregmanDiv_def]
  · have hne : (Finset.univ : Finset S).Nonempty := Finset.univ_nonempty
    let qMin : ℝ := Finset.univ.inf' hne q
    let qMax : ℝ := Finset.univ.sup' hne q
    have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff hne).mpr fun e _ ↦ hq e
    have hqMin_le : ∀ e, qMin ≤ q e := fun e ↦ Finset.inf'_le q (Finset.mem_univ e)
    have hq_le_Max : ∀ e, q e ≤ qMax := fun e ↦ Finset.le_sup' q (Finset.mem_univ e)
    have hqMin_Max : qMin ≤ qMax := let ⟨e₀⟩ := hS; (hqMin_le e₀).trans (hq_le_Max e₀)
    have hm_pos : 0 < qMin * Real.exp (-R) * (Real.exp (-(2 * R)) / 2) :=
      mul_pos (mul_pos hqMin_pos (Real.exp_pos _)) (div_pos (Real.exp_pos _) zero_lt_two)
    let m : ℝ := qMin * Real.exp (-R) * (Real.exp (-(2 * R)) / 2)
    let L : ℝ := qMax * Real.exp R * (Real.exp (2 * R) / 2)
    have hmL : m ≤ L := mul_le_mul
      (mul_le_mul hqMin_Max (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (hqMin_pos.le.trans hqMin_Max))
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
      (div_pos (Real.exp_pos _) zero_lt_two).le
      (mul_pos (hqMin_pos.trans_le hqMin_Max) (Real.exp_pos _)).le
    refine ⟨m, L, hm_pos, hmL, fun wStar w hwStar hw ↦ ?_⟩
    rw [expBregmanDiv_def, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun e _ ↦ ?_, Finset.sum_le_sum fun e _ ↦ ?_⟩
    · rw [expBregman_term_eq]
      have hd : |w e - wStar e| ≤ 2 * R := by linarith [abs_sub (w e) (wStar e), hw e, hwStar e]
      have hlow := exp_neg_div_two_mul_sq_le_exp_sub (mul_nonneg zero_le_two hR) hd
      have h1 : qMin * Real.exp (-R) ≤ q e * Real.exp (wStar e) :=
        mul_le_mul (hqMin_le e) (Real.exp_le_exp.mpr (abs_le.mp (hwStar e)).1)
          (Real.exp_pos _).le (hq e).le
      calc m * (w e - wStar e) ^ 2
          = (qMin * Real.exp (-R)) * (Real.exp (-(2 * R)) / 2 * (w e - wStar e) ^ 2) := by
            dsimp only [m]; ring
        _ ≤ (q e * Real.exp (wStar e)) * (Real.exp (w e - wStar e) - 1 - (w e - wStar e)) :=
          mul_le_mul h1 hlow (mul_nonneg (div_nonneg (Real.exp_pos _).le zero_le_two) (sq_nonneg _))
            (mul_pos (hq e) (Real.exp_pos _)).le
        _ = _ := by ring
    · rw [expBregman_term_eq]
      have hd : |w e - wStar e| ≤ 2 * R := by linarith [abs_sub (w e) (wStar e), hw e, hwStar e]
      have hup := exp_sub_le_exp_div_two_mul_sq (mul_nonneg zero_le_two hR) hd
      have h1 : q e * Real.exp (wStar e) ≤ qMax * Real.exp R :=
        mul_le_mul (hq_le_Max e) (Real.exp_le_exp.mpr (abs_le.mp (hwStar e)).2)
          (Real.exp_pos _).le (hqMin_pos.le.trans hqMin_Max)
      calc q e * (Real.exp (wStar e) * (Real.exp (w e - wStar e) - 1 - (w e - wStar e)))
          = (q e * Real.exp (wStar e)) *
              (Real.exp (w e - wStar e) - 1 - (w e - wStar e)) := by ring
        _ ≤ (qMax * Real.exp R) * (Real.exp (2 * R) / 2 * (w e - wStar e) ^ 2) :=
          mul_le_mul h1 hup (exp_sub_one_sub_nonneg _)
            (mul_pos (hqMin_pos.trans_le hqMin_Max) (Real.exp_pos _)).le
        _ = L * (w e - wStar e) ^ 2 := by dsimp only [L]; ring

private lemma exists_range_projection_coercive (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (u : S → ℝ) (z : Fin M → ℝ),
      σ * (∑ e : S, u e * E z e) ≤
        √(∑ r : Fin M, (∑ e : S, u e * E (Pi.single r 1) e) ^ 2) *
          √(∑ e : S, (E z e) ^ 2) := by
  let ιS : (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S := (EuclideanSpace.equiv S ℝ).symm.toLinearEquiv
  let ιM : (Fin M → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    (EuclideanSpace.equiv (Fin M) ℝ).symm.toLinearEquiv
  let EEucl : (Fin M → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S := ιS.toLinearMap.comp E
  let W : Submodule ℝ (EuclideanSpace ℝ S) := LinearMap.range EEucl
  let adjRaw : (S → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun u r ↦ ∑ e : S, u e * E (Pi.single r 1) e
      map_add' := fun u₁ u₂ ↦ by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun α u ↦ by ext r; simp [mul_assoc, Finset.mul_sum] }
  let A : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    ιM.toLinearMap.comp (adjRaw.comp ιS.symm.toLinearMap)
  have hadj : ∀ (u : EuclideanSpace ℝ S) (v : Fin M → ℝ),
      ⟪u, EEucl v⟫_ℝ = ∑ r : Fin M, v r * (ιM.symm (A u) r) := fun u v ↦ by
    rw [PiLp.inner_apply]
    have h1 : (∑ e : S, ⟪u.ofLp e, (EEucl v).ofLp e⟫_ℝ) =
        ∑ e : S, ∑ r : Fin M, v r * ((ιS.symm u e) * E (Pi.single r 1) e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hin : ⟪u.ofLp e, (EEucl v).ofLp e⟫_ℝ = (ιS.symm u e) * E v e := by
        simp [EEucl, ιS, mul_comm]
      rw [hin, map_apply_eq_sum_single E v e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]; rfl
  have hA_orth : ∀ u ∈ Wᗮ, A u = 0 := fun u hu ↦ by
    apply ιM.symm.injective; rw [map_zero]; ext r
    have h0 : ⟪u, EEucl (Pi.single r 1)⟫_ℝ = 0 :=
      (W.mem_orthogonal' u).mp hu _ (LinearMap.mem_range_self EEucl _)
    rw [hadj] at h0
    have hsingle : (∑ j : Fin M, (Pi.single r (1 : ℝ) : Fin M → ℝ) j * (ιM.symm (A u) j)) =
        ιM.symm (A u) r := by
      rw [← Finset.sum_add_sum_compl {r}, Finset.sum_singleton, Pi.single_eq_same, one_mul]
      have hc : ∑ j ∈ ({r} : Finset (Fin M))ᶜ,
          (Pi.single r (1 : ℝ) : Fin M → ℝ) j * (ιM.symm (A u) j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Pi.single_eq_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)), zero_mul]
      rw [hc, add_zero]
    simpa [hsingle] using h0
  have hker : LinearMap.ker (A.domRestrict W) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro w₁ w₂ hw
    have hsub : A ((w₁ - w₂ : W) : EuclideanSpace ℝ S) = 0 := by
      simpa [LinearMap.domRestrict_apply, map_sub] using sub_eq_zero_of_eq hw
    obtain ⟨v, hv⟩ := (w₁ - w₂).2
    have hnorm0 : ⟪((w₁ - w₂ : W) : EuclideanSpace ℝ S), EEucl v⟫_ℝ = 0 := by
      rw [hadj, hsub, map_zero]; simp
    rw [hv] at hnorm0
    exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hnorm0))
  obtain ⟨K_anti, hK_pos, hanti⟩ := (A.domRestrict W).exists_antilipschitzWith hker
  have hK_r : 0 < (K_anti : ℝ) := NNReal.coe_pos.mpr hK_pos
  refine ⟨(K_anti : ℝ)⁻¹, inv_pos.mpr hK_r, fun u z ↦ ?_⟩
  let g : EuclideanSpace ℝ S := ιS u
  let p : EuclideanSpace ℝ S := W.starProjection g
  have hAg : A g = A p :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hA_orth _ (W.sub_starProjection_mem_orthogonal g))
  have hsig : (K_anti : ℝ)⁻¹ * ‖p‖ ≤ ‖A g‖ := by
    have hd := hanti.le_mul_dist ⟨p, W.starProjection_apply_mem g⟩ 0
    simp only [dist_zero_right, LinearMap.domRestrict_apply, map_zero] at hd
    have hd' : ‖p‖ ≤ (K_anti : ℝ) * ‖A g‖ := by rw [hAg]; exact hd
    exact (inv_mul_le_iff₀ hK_r).mpr hd'
  have hin : ∑ e : S, u e * E z e = ⟪p, EEucl z⟫_ℝ := by
    have h0 := W.starProjection_inner_eq_zero g (EEucl z) (LinearMap.mem_range_self EEucl z)
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← h0, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [g, EEucl, ιS, mul_comm]
  have hnormA : ‖A g‖ = √(∑ r : Fin M, (∑ e : S, u e * E (Pi.single r 1) e) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp [A, adjRaw, g, ιM, ιS, Real.norm_eq_abs, sq_abs]
  have hnormE : ‖EEucl z‖ = √(∑ e : S, (E z e) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by simp [EEucl, ιS, Real.norm_eq_abs, sq_abs]
  rw [hin, ← hnormA, ← hnormE]
  calc (K_anti : ℝ)⁻¹ * ⟪p, EEucl z⟫_ℝ
      ≤ (K_anti : ℝ)⁻¹ * (‖p‖ * ‖EEucl z‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm p (EEucl z)) (inv_pos.mpr hK_r).le
    _ = ((K_anti : ℝ)⁻¹ * ‖p‖) * ‖EEucl z‖ := by ring
    _ ≤ ‖A g‖ * ‖EEucl z‖ := mul_le_mul_of_nonneg_right hsig (norm_nonneg _)

/-- Subspace Polyak–Łojasiewicz inequality on sublevel sets
`{z | expCompositeObj q E c z ≤ B}` when `∀ e, 0 < q e` and `zStar` is a global minimizer,
holding unconditionally even when `LinearMap.ker E ≠ ⊥`. -/
theorem exists_polyak_lojasiewicz_expCompositeObj {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c zStar : Fin M → ℝ}
    (hmin : IsMinOn (expCompositeObj q E c) Set.univ zStar) (B : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z : Fin M → ℝ, expCompositeObj q E c z ≤ B →
      μ * (expCompositeObj q E c z - expCompositeObj q E c zStar) ≤
        ∑ r : Fin M, (expCompositeCoordDeriv q E c z r) ^ 2 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
    rw [expCompositeObj_sub_eq_expBregmanDiv hmin z]
    simp only [expBregmanDiv_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨σ, hσ_pos, hproj⟩ := exists_range_projection_coercive E
    set B' : ℝ := max (B - expCompositeObj q E c zStar) 0
    obtain ⟨R, hR_nn, hR_bd⟩ := exists_abs_le_of_expBregmanDiv_le hq (E zStar) B'
    have hzStar_R : ∀ e, |E zStar e| ≤ R :=
      hR_bd (E zStar) (by rw [expBregmanDiv_self]; exact le_max_right _ 0)
    obtain ⟨_, L_R, hm_pos, hmL, hquad⟩ := exists_quadratic_bounds_expBregmanDiv hq R hR_nn
    have hL_pos : 0 < L_R := hm_pos.trans_le hmL
    let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
    have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ hq e
    have hqMin_le : ∀ e, qMin ≤ q e := fun e ↦ Finset.inf'_le q (Finset.mem_univ e)
    let γ : ℝ := σ * (qMin * Real.exp (-R))
    have hγ_pos : 0 < γ := mul_pos hσ_pos (mul_pos hqMin_pos (Real.exp_pos _))
    refine ⟨γ ^ 2 / L_R, div_pos (sq_pos_of_pos hγ_pos) hL_pos, fun z hzB ↦ ?_⟩
    have hz_R : ∀ e, |E z e| ≤ R := hR_bd (E z) (by
      rw [← expCompositeObj_sub_eq_expBregmanDiv hmin z]
      exact le_max_of_le_left (by linarith))
    let u : S → ℝ := fun e ↦ q e * (Real.exp (E z e) - Real.exp (E zStar e))
    set S_grad : ℝ := ∑ r : Fin M, (expCompositeCoordDeriv q E c z r) ^ 2
    set S_diff : ℝ := ∑ e : S, (E z e - E zStar e) ^ 2
    have hS_grad_nn : 0 ≤ S_grad := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_diff_nn : 0 ≤ S_diff := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgrad_eq : (∑ r : Fin M, (∑ e : S, u e * E (Pi.single r 1) e) ^ 2) = S_grad := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h0 := expCompositeCoordDeriv_eq_zero_of_isMinOn hmin r
      have hc : (∑ e : S, u e * E (Pi.single r 1) e) = expCompositeCoordDeriv q E c z r := by
        rw [show expCompositeCoordDeriv q E c z r =
          expCompositeCoordDeriv q E c z r - expCompositeCoordDeriv q E c zStar r by
            rw [h0, sub_zero],
          expCompositeCoordDeriv_def, expCompositeCoordDeriv_def, add_sub_add_right_eq_sub,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [u]; ring
      rw [hc]
    have hcoerc : (qMin * Real.exp (-R)) * S_diff ≤ ∑ e : S, u e * E (z - zStar) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [map_sub, Pi.sub_apply]
      have hmvt := mul_sq_le_exp_sub_mul_sub (hzStar_R e) (hz_R e)
      calc qMin * Real.exp (-R) * (E z e - E zStar e) ^ 2
          = qMin * (Real.exp (-R) * (E z e - E zStar e) ^ 2) := by ring
        _ ≤ q e * ((Real.exp (E z e) - Real.exp (E zStar e)) * (E z e - E zStar e)) :=
          mul_le_mul (hqMin_le e) hmvt
            (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hq e).le
        _ = u e * (E z e - E zStar e) := by dsimp only [u]; ring
    have hproj_z := hproj u (z - zStar)
    have hdiff_eq : (∑ e : S, (E (z - zStar) e) ^ 2) = S_diff :=
      Finset.sum_congr rfl fun e _ ↦ by rw [map_sub, Pi.sub_apply]
    rw [hgrad_eq, hdiff_eq] at hproj_z
    have hsqrt_ineq : γ * √S_diff ≤ √S_grad := by
      by_cases h0 : √S_diff = 0
      · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
      · have hpos : 0 < √S_diff := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hmul : (γ * √S_diff) * √S_diff ≤ √S_grad * √S_diff := by
          calc (γ * √S_diff) * √S_diff = γ * (√S_diff ^ 2) := by ring
            _ = σ * ((qMin * Real.exp (-R)) * S_diff) := by
              rw [Real.sq_sqrt hS_diff_nn]; dsimp only [γ]; ring
            _ ≤ σ * (∑ e : S, u e * E (z - zStar) e) :=
              mul_le_mul_of_nonneg_left hcoerc hσ_pos.le
            _ ≤ √S_grad * √S_diff := hproj_z
        exact le_of_mul_le_mul_right hmul hpos
    have hsq_ineq : γ ^ 2 * S_diff ≤ S_grad := by
      have h1 : (γ * √S_diff) ^ 2 ≤ (√S_grad) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hγ_pos.le (Real.sqrt_nonneg _)) hsqrt_ineq 2
      rwa [mul_pow, Real.sq_sqrt hS_diff_nn, Real.sq_sqrt hS_grad_nn] at h1
    have hup : expCompositeObj q E c z - expCompositeObj q E c zStar ≤ L_R * S_diff := by
      rw [expCompositeObj_sub_eq_expBregmanDiv hmin z]
      exact (hquad (E zStar) (E z) hzStar_R hz_R).2
    calc (γ ^ 2 / L_R) * (expCompositeObj q E c z - expCompositeObj q E c zStar)
        ≤ (γ ^ 2 / L_R) * (L_R * S_diff) :=
          mul_le_mul_of_nonneg_left hup (div_nonneg (sq_nonneg _) hL_pos.le)
      _ = γ ^ 2 * S_diff := by field_simp [hL_pos.ne']
      _ ≤ S_grad := hsq_ineq

end BregmanAndPL

/-! ### Section 3: Exact cyclic coordinate descent and Luo–Tseng linear convergence -/

section CyclicConvergence

variable {S : Type*} [Fintype S] {M : ℕ}

/-- One exact cyclic coordinate sweep from `z` to `z'` across coordinates `0, ..., M - 1`. -/
def IsExactCyclicCoordSweep (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z z' : Fin M → ℝ) : Prop :=
  ∃ s : Fin (M + 1) → Fin M → ℝ, s 0 = z ∧ s (Fin.last M) = z' ∧
    ∀ r : Fin M,
      (∀ j : Fin M, j ≠ r → s r.succ j = s r.castSucc j) ∧
        expCompositeCoordDeriv q E c (s r.succ) r = 0

/-- Unfolding identity for `Optimization.IsExactCyclicCoordSweep`. -/
theorem isExactCyclicCoordSweep_def (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z z' : Fin M → ℝ) :
    IsExactCyclicCoordSweep q E c z z' =
      (∃ s : Fin (M + 1) → Fin M → ℝ, s 0 = z ∧ s (Fin.last M) = z' ∧
        ∀ r : Fin M,
          (∀ j : Fin M, j ≠ r → s r.succ j = s r.castSucc j) ∧
            expCompositeCoordDeriv q E c (s r.succ) r = 0) := rfl

theorem isExactCyclicCoordSweep_iff (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c z z' : Fin M → ℝ) :
    IsExactCyclicCoordSweep q E c z z' ↔
      ∃ s : Fin (M + 1) → Fin M → ℝ, s 0 = z ∧ s (Fin.last M) = z' ∧
        ∀ r : Fin M, (∀ j : Fin M, j ≠ r → s r.succ j = s r.castSucc j) ∧
          expCompositeCoordDeriv q E c (s r.succ) r = 0 := Iff.rfl

/-- Sequence `(z k)_{k ∈ ℕ}` generated by repeated exact cyclic coordinate sweeps. -/
def IsExactCyclicCoordSeq (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z : ℕ → Fin M → ℝ) : Prop :=
  ∀ k : ℕ, IsExactCyclicCoordSweep q E c (z k) (z (k + 1))

theorem isExactCyclicCoordSeq_def (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z : ℕ → Fin M → ℝ) :
    IsExactCyclicCoordSeq q E c z = (∀ k, IsExactCyclicCoordSweep q E c (z k) (z (k + 1))) := rfl

theorem isExactCyclicCoordSeq_iff (q : S → ℝ) (E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ))
    (c : Fin M → ℝ) (z : ℕ → Fin M → ℝ) :
    IsExactCyclicCoordSeq q E c z ↔ ∀ k, IsExactCyclicCoordSweep q E c (z k) (z (k + 1)) := Iff.rfl

private lemma expCompositeObj_sub_eq_expBregmanDiv_of_coord_step
    {q : S → ℝ} {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c u u' : Fin M → ℝ} {r : Fin M}
    (hoff : ∀ j : Fin M, j ≠ r → u' j = u j) (hstat : expCompositeCoordDeriv q E c u' r = 0) :
    expCompositeObj q E c u - expCompositeObj q E c u' = expBregmanDiv q (E u') (E u) := by
  have hdiff_vec : u - u' = (u r - u' r) • Pi.single r (1 : ℝ) := by
    ext j; rcases eq_or_ne j r with rfl | hj
    · simp
    · simp [hoff j hj, Pi.single_eq_of_ne hj]
  have hEdiff : ∀ e : S, E u e - E u' e = (u r - u' r) * E (Pi.single r 1) e := fun e ↦ by
    simpa [map_sub, map_smul, smul_eq_mul] using congrFun (congrArg E hdiff_vec) e
  have hlin : (∑ j : Fin M, c j * u j) - (∑ j : Fin M, c j * u' j) = c r * (u r - u' r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl {r}, Finset.sum_singleton]
    have hc : ∑ j ∈ ({r} : Finset (Fin M))ᶜ, (c j * u j - c j * u' j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hoff j (Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)), sub_self]
    rw [hc, add_zero]; ring
  have hcr : c r = -∑ e : S, q e * Real.exp (E u' e) * E (Pi.single r 1) e := by
    rw [expCompositeCoordDeriv_def] at hstat; linarith
  have hlin2 : c r * (u r - u' r) =
      -∑ e : S, q e * Real.exp (E u' e) * (E u e - E u' e) := by
    rw [hcr, neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hEdiff e]; ring
  rw [expCompositeObj_def, expCompositeObj_def, expBregmanDiv_def]
  have hrearr : ((∑ e : S, q e * Real.exp (E u e)) + ∑ j : Fin M, c j * u j) -
      ((∑ e : S, q e * Real.exp (E u' e)) + ∑ j : Fin M, c j * u' j) =
      ((∑ e : S, q e * Real.exp (E u e)) - ∑ e : S, q e * Real.exp (E u' e)) +
        ((∑ j : Fin M, c j * u j) - ∑ j : Fin M, c j * u' j) := by ring
  rw [hrearr, hlin, hlin2, ← Finset.sum_sub_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : ι, ∑ j : ι, (f i - f j) ^ 2) =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, (f i) ^ 2) - 2 * (∑ i : ι, f i) ^ 2 := by
    have h1 : ∀ i : ι, (∑ j : ι, (f i - f j) ^ 2) =
        (Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
      intro i
      have hpt : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : ∀ i : ι, (Fintype.card ι : ℝ) * (f i) ^ 2 - (2 * f i) * (∑ j : ι, f j) +
        ∑ j : ι, (f j) ^ 2 =
        (Fintype.card ι : ℝ) * (f i) ^ 2 - f i * (2 * ∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

private lemma abs_sub_fin_zero_le_sum {N : ℕ} (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    |a 0 - a i| ≤ ∑ t : Fin N, |a t.castSucc - a t.succ| := by
  suffices h : |a 0 - a i| ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ t.val < i.val), |a t.castSucc - a t.succ| from
    h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ abs_nonneg _)
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    simp only [Fin.val_castSucc] at ih
    have hfilt : Finset.univ.filter (fun t : Fin N ↦ t.val < j.succ.val) =
        insert j (Finset.univ.filter (fun t : Fin N ↦ t.val < j.val)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
      tauto
    rw [hfilt, Finset.sum_insert (by simp)]
    linarith [abs_sub_le (a 0) (a j.castSucc) (a j.succ)]

private lemma sweep_telescope_sum {N : ℕ} (f : Fin (N + 1) → ℝ) :
    f 0 - f (Fin.last N) = ∑ r : Fin N, (f r.castSucc - f r.succ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (n + 1) ↦ f i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hsum_eq : (∑ i : Fin n, (f i.castSucc.castSucc - f i.succ.castSucc)) =
        ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hsum_eq] at hprev
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [← hlast]; linarith

private lemma sweep_mono_and_grad_sq_le {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c : Fin M → ℝ}
    {B₀ R m_R : ℝ} (hm_pos : 0 < m_R)
    (hsub_R : ∀ v : Fin M → ℝ, expCompositeObj q E c v ≤ B₀ → ∀ e : S, |E v e| ≤ R)
    (hquad_low : ∀ wStar w : S → ℝ, (∀ e, |wStar e| ≤ R) → (∀ e, |w e| ≤ R) →
      m_R * (∑ e : S, (w e - wStar e) ^ 2) ≤ expBregmanDiv q wStar w)
    {u u' : Fin M → ℝ} (hsweep : IsExactCyclicCoordSweep q E c u u')
    (huB : expCompositeObj q E c u ≤ B₀) :
    expCompositeObj q E c u' ≤ expCompositeObj q E c u ∧
      (∑ r : Fin M, (expCompositeCoordDeriv q E c u r) ^ 2) ≤
        ((1 + (M : ℝ) * (Fintype.card S : ℝ) *
          ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2) / m_R) *
          (expCompositeObj q E c u - expCompositeObj q E c u') := by
  have hq_nn : ∀ e, 0 ≤ q e := fun e ↦ (hq e).le
  obtain ⟨s, rfl, rfl, hs⟩ := hsweep
  have hstep_nn : ∀ t : Fin M,
      0 ≤ expCompositeObj q E c (s t.castSucc) - expCompositeObj q E c (s t.succ) := fun t ↦ by
    rw [expCompositeObj_sub_eq_expBregmanDiv_of_coord_step (hs t).1 (hs t).2]
    exact expBregmanDiv_nonneg hq_nn _ _
  have hmono : expCompositeObj q E c (s (Fin.last M)) ≤ expCompositeObj q E c (s 0) := by
    have htel := sweep_telescope_sum (fun i ↦ expCompositeObj q E c (s i))
    linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ hstep_nn t]
  have hs_B0 : ∀ i : Fin (M + 1), expCompositeObj q E c (s i) ≤ B₀ := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact huB
    | succ t ih => linarith [hstep_nn t]
  have hs_R : ∀ i : Fin (M + 1), ∀ e : S, |E (s i) e| ≤ R := fun i ↦ hsub_R (s i) (hs_B0 i)
  set D : ℝ := ∑ t : Fin M, ∑ e : S, (E (s t.castSucc) e - E (s t.succ) e) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdec : m_R * D ≤
      expCompositeObj q E c (s 0) - expCompositeObj q E c (s (Fin.last M)) := by
    rw [sweep_telescope_sum (fun i ↦ expCompositeObj q E c (s i)), Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [expCompositeObj_sub_eq_expBregmanDiv_of_coord_step (hs t).1 (hs t).2]
    exact hquad_low (E (s t.succ)) (E (s t.castSucc)) (hs_R t.succ) (hs_R t.castSucc)
  let L_step : ℝ := 1 + (M : ℝ) * (Fintype.card S : ℝ) *
    ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2
  have hL_pos : 0 < L_step := by
    have hnn : 0 ≤ (M : ℝ) * (Fintype.card S : ℝ) *
        ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [L_step]; linarith
  have hcoord : ∀ r : Fin M, (expCompositeCoordDeriv q E c (s 0) r) ^ 2 ≤
      ((M : ℝ) * (Fintype.card S : ℝ) *
        ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2) * D := fun r ↦ by
    have hdiff_r : expCompositeCoordDeriv q E c (s 0) r =
        ∑ e : S, q e * (Real.exp (E (s 0) e) - Real.exp (E (s r.succ) e)) *
          E (Pi.single r 1) e := by
      rw [show expCompositeCoordDeriv q E c (s 0) r =
        expCompositeCoordDeriv q E c (s 0) r - expCompositeCoordDeriv q E c (s r.succ) r by
          rw [(hs r).2, sub_zero],
        expCompositeCoordDeriv_def, expCompositeCoordDeriv_def, add_sub_add_right_eq_sub,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have habs : |expCompositeCoordDeriv q E c (s 0) r| ≤
        ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) * |E (s 0) e - E (s r.succ) e| := by
      rw [hdiff_r]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hq e)]
      have hlip := abs_exp_sub_exp_le (hs_R r.succ e) (hs_R 0 e)
      calc q e * |Real.exp (E (s 0) e) - Real.exp (E (s r.succ) e)| * |E (Pi.single r 1) e|
          ≤ q e * (Real.exp R * |E (s 0) e - E (s r.succ) e|) * |E (Pi.single r 1) e| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip (hq e).le) (abs_nonneg _)
        _ = (q e * Real.exp R * |E (Pi.single r 1) e|) * |E (s 0) e - E (s r.succ) e| := by ring
    have hsq1 : (expCompositeCoordDeriv q E c (s 0) r) ^ 2 ≤
        (Fintype.card S : ℝ) * ∑ e : S,
          ((q e * Real.exp R * |E (Pi.single r 1) e|) * |E (s 0) e - E (s r.succ) e|) ^ 2 := by
      have hle := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hle
      exact hle.trans (sq_sum_le_card_mul_sum_sq _)
    have he_D : ∀ e : S, (E (s 0) e - E (s r.succ) e) ^ 2 ≤ (M : ℝ) * D := fun e ↦ by
      have htel := abs_sub_fin_zero_le_sum (fun i ↦ E (s i) e) r.succ
      have hsq_e := pow_le_pow_left₀ (abs_nonneg _) htel 2
      rw [sq_abs] at hsq_e
      have hcs := sq_sum_le_card_mul_sum_sq (fun t : Fin M ↦ |E (s t.castSucc) e - E (s t.succ) e|)
      simp only [Fintype.card_fin, sq_abs] at hcs
      have hDe : ∑ t : Fin M, (E (s t.castSucc) e - E (s t.succ) e) ^ 2 ≤ D := by
        rw [show D = ∑ e' : S, ∑ t : Fin M, (E (s t.castSucc) e' - E (s t.succ) e') ^ 2 from
          Finset.sum_comm]
        exact Finset.single_le_sum
          (f := fun e' ↦ ∑ t : Fin M, (E (s t.castSucc) e' - E (s t.succ) e') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
      exact (hsq_e.trans hcs).trans (mul_le_mul_of_nonneg_left hDe (Nat.cast_nonneg _))
    calc (expCompositeCoordDeriv q E c (s 0) r) ^ 2
        ≤ (Fintype.card S : ℝ) * ∑ e : S,
            (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2 * ((M : ℝ) * D) := by
          refine hsq1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_)
            (Nat.cast_nonneg _))
          rw [mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left (he_D e) (sq_nonneg _)
      _ = ((M : ℝ) * (Fintype.card S : ℝ) *
            ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2) * D := by
          rw [← Finset.sum_mul]; ring
  have hsum_r : (∑ r : Fin M, (expCompositeCoordDeriv q E c (s 0) r) ^ 2) ≤ L_step * D := by
    have h1 : (∑ r : Fin M, (expCompositeCoordDeriv q E c (s 0) r) ^ 2) ≤
        ((M : ℝ) * (Fintype.card S : ℝ) *
          ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2) * D := by
      refine (Finset.sum_le_sum fun r _ ↦ hcoord r).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [L_step]; linarith) hD_nn)
  refine ⟨hmono, ?_⟩
  have hD_le : D ≤ (expCompositeObj q E c (s 0) - expCompositeObj q E c (s (Fin.last M))) / m_R :=
    (le_div_iff₀ hm_pos).mpr (by linarith)
  calc (∑ r : Fin M, (expCompositeCoordDeriv q E c (s 0) r) ^ 2)
      ≤ L_step * ((expCompositeObj q E c (s 0) - expCompositeObj q E c (s (Fin.last M))) / m_R) :=
        hsum_r.trans (mul_le_mul_of_nonneg_left hD_le hL_pos.le)
    _ = (L_step / m_R) * (expCompositeObj q E c (s 0) - expCompositeObj q E c (s (Fin.last M))) :=
        by ring

/-- **Luo–Tseng global linear convergence of composite exponential coordinate descent**:
if `∀ e, 0 < q e`, `zStar` is a global minimizer of `Optimization.expCompositeObj q E c` on
`Set.univ`, and `(z k)_{k ∈ ℕ}` is an exact cyclic coordinate sequence, then the objective
suboptimality contracts Q-linearly at rate `ρ ∈ [0, 1)` and both `E (z k)` and the exponential
weights `q e * Real.exp (E (z k) e)` converge R-linearly at rate `√ρ` to their unique optimal
values, even when `LinearMap.ker E ≠ ⊥`. -/
theorem luo_tseng_expComposite_linear_convergence {q : S → ℝ} (hq : ∀ e : S, 0 < q e)
    {E : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ)} {c zStar : Fin M → ℝ}
    (hmin : IsMinOn (expCompositeObj q E c) Set.univ zStar)
    {z : ℕ → Fin M → ℝ} (hseq : IsExactCyclicCoordSeq q E c z) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ∀ k : ℕ,
        expCompositeObj q E c (z (k + 1)) - expCompositeObj q E c zStar ≤
          ρ * (expCompositeObj q E c (z k) - expCompositeObj q E c zStar) ∧
        expCompositeObj q E c (z k) - expCompositeObj q E c zStar ≤
          (expCompositeObj q E c (z 0) - expCompositeObj q E c zStar) * ρ ^ k ∧
        (∀ e : S, |E (z k) e - E zStar e| ≤ C * (√ρ) ^ k) ∧
        (∀ e : S, |q e * Real.exp (E (z k) e) - q e * Real.exp (E zStar e)| ≤ C * (√ρ) ^ k) := by
  set fStar : ℝ := expCompositeObj q E c zStar
  set B₀ : ℝ := expCompositeObj q E c (z 0)
  have hfStar_le : ∀ u, fStar ≤ expCompositeObj q E c u :=
    fun u ↦ isMinOn_iff.mp hmin u (Set.mem_univ u)
  set Δ₀ : ℝ := B₀ - fStar
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hfStar_le (z 0))
  obtain ⟨R, hR_nn, hR_bd⟩ := exists_abs_le_of_expBregmanDiv_le hq (E zStar) Δ₀
  have hzStar_R : ∀ e, |E zStar e| ≤ R :=
    hR_bd (E zStar) (by rw [expBregmanDiv_self]; exact hΔ₀_nn)
  have hsub_R : ∀ u, expCompositeObj q E c u ≤ B₀ → ∀ e, |E u e| ≤ R := fun u hu ↦
    hR_bd (E u) (by rw [← expCompositeObj_sub_eq_expBregmanDiv hmin u]; linarith)
  obtain ⟨m_R, _, hm_pos, _, hquad⟩ := exists_quadratic_bounds_expBregmanDiv hq R hR_nn
  obtain ⟨μ, hμ_pos, hPL⟩ := exists_polyak_lojasiewicz_expCompositeObj hq hmin B₀
  have hz_B0 : ∀ k : ℕ, expCompositeObj q E c (z k) ≤ B₀ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (sweep_mono_and_grad_sq_le hq hm_pos hsub_R
        (fun w₁ w₂ h₁ h₂ ↦ (hquad w₁ w₂ h₁ h₂).1) (hseq k) ih).1.trans ih
  let L_step : ℝ := 1 + (M : ℝ) * (Fintype.card S : ℝ) *
    ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2
  have hL_pos : 0 < L_step := by
    have hnn : 0 ≤ (M : ℝ) * (Fintype.card S : ℝ) *
        ∑ r : Fin M, ∑ e : S, (q e * Real.exp R * |E (Pi.single r 1) e|) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [L_step]; linarith
  let α : ℝ := min (μ * m_R / L_step) (1 / 2)
  have hα_pos : 0 < α := lt_min (div_pos (mul_pos hμ_pos hm_pos) hL_pos) (by norm_num)
  let ρ : ℝ := 1 - α
  have hρ_nn : 0 ≤ ρ := by linarith [min_le_right (μ * m_R / L_step) (1 / 2)]
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hcontract : ∀ k : ℕ,
      expCompositeObj q E c (z (k + 1)) - fStar ≤ ρ * (expCompositeObj q E c (z k) - fStar) := by
    intro k
    have hgrad := (sweep_mono_and_grad_sq_le hq hm_pos hsub_R
      (fun w₁ w₂ h₁ h₂ ↦ (hquad w₁ w₂ h₁ h₂).1) (hseq k) (hz_B0 k)).2
    have h1 := (hPL (z k) (hz_B0 k)).trans hgrad
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hm_pos.le hL_pos.le)
    have h2 : (μ * m_R / L_step) * (expCompositeObj q E c (z k) - fStar) ≤
        expCompositeObj q E c (z k) - expCompositeObj q E c (z (k + 1)) := by
      have hrhs : (m_R / L_step) * ((L_step / m_R) *
          (expCompositeObj q E c (z k) - expCompositeObj q E c (z (k + 1)))) =
          expCompositeObj q E c (z k) - expCompositeObj q E c (z (k + 1)) := by
        field_simp [hm_pos.ne', hL_pos.ne']
      linarith [show (m_R / L_step) * (μ * (expCompositeObj q E c (z k) - fStar)) =
        (μ * m_R / L_step) * (expCompositeObj q E c (z k) - fStar) by ring]
    have h3 := (mul_le_mul_of_nonneg_right (min_le_left _ (1 / 2))
      (sub_nonneg.mpr (hfStar_le (z k)))).trans h2
    dsimp only [ρ, α] at h3 ⊢; linarith
  have hpow : ∀ k : ℕ, expCompositeObj q E c (z k) - fStar ≤ Δ₀ * ρ ^ k := fun k ↦ by
    induction k with
    | zero => simp [Δ₀, B₀]
    | succ k ih =>
      calc expCompositeObj q E c (z (k + 1)) - fStar
          ≤ ρ * (expCompositeObj q E c (z k) - fStar) := hcontract k
        _ ≤ ρ * (Δ₀ * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = Δ₀ * ρ ^ (k + 1) := by rw [pow_succ]; ring
  let C₁ : ℝ := √(Δ₀ / m_R)
  let qSum : ℝ := ∑ e' : S, q e'
  let C : ℝ := max C₁ (qSum * Real.exp R * C₁)
  refine ⟨ρ, C, hρ_nn, hρ_lt, le_max_of_le_left (Real.sqrt_nonneg _), fun k ↦ ?_⟩
  have himg : ∀ e : S, |E (z k) e - E zStar e| ≤ C₁ * (√ρ) ^ k := fun e ↦ by
    have hz_R : ∀ e', |E (z k) e'| ≤ R := hsub_R (z k) (hz_B0 k)
    have hlow := (hquad (E zStar) (E (z k)) hzStar_R hz_R).1
    have hsingle : (E (z k) e - E zStar e) ^ 2 ≤ ∑ e' : S, (E (z k) e' - E zStar e') ^ 2 :=
      Finset.single_le_sum (f := fun e' ↦ (E (z k) e' - E zStar e') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
    have hbreg : expBregmanDiv q (E zStar) (E (z k)) ≤ Δ₀ * ρ ^ k := by
      rw [← expCompositeObj_sub_eq_expBregmanDiv hmin (z k)]; exact hpow k
    have hsq_le : (E (z k) e - E zStar e) ^ 2 ≤ (C₁ * (√ρ) ^ k) ^ 2 := by
      have h1 : (E (z k) e - E zStar e) ^ 2 ≤ (Δ₀ / m_R) * ρ ^ k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm _ m_R]
        exact (mul_le_mul_of_nonneg_left hsingle hm_pos.le).trans (hlow.trans hbreg)
      rwa [mul_pow, Real.sq_sqrt (div_nonneg hΔ₀_nn hm_pos.le), ← pow_mul, mul_comm k 2,
        pow_mul, Real.sq_sqrt hρ_nn]
    have hnn : 0 ≤ C₁ * (√ρ) ^ k :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) k)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_le
  refine ⟨hcontract k, hpow k, fun e ↦ (himg e).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (pow_nonneg (Real.sqrt_nonneg _) k)), fun e ↦ ?_⟩
  have hz_R : ∀ e', |E (z k) e'| ≤ R := hsub_R (z k) (hz_B0 k)
  have hlip := abs_exp_sub_exp_le (hzStar_R e) (hz_R e)
  have hqe_le : q e ≤ qSum := Finset.single_le_sum (fun e' _ ↦ (hq e').le) (Finset.mem_univ e)
  have hqSum_nn : 0 ≤ qSum := Finset.sum_nonneg fun e' _ ↦ (hq e').le
  have h1 : |q e * Real.exp (E (z k) e) - q e * Real.exp (E zStar e)| ≤
      (qSum * Real.exp R * C₁) * (√ρ) ^ k := by
    rw [← mul_sub, abs_mul, abs_of_pos (hq e)]
    calc q e * |Real.exp (E (z k) e) - Real.exp (E zStar e)|
        ≤ qSum * (Real.exp R * |E (z k) e - E zStar e|) :=
          mul_le_mul hqe_le hlip (abs_nonneg _) hqSum_nn
      _ ≤ qSum * (Real.exp R * (C₁ * (√ρ) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (himg e) (Real.exp_pos R).le)
            hqSum_nn
      _ = (qSum * Real.exp R * C₁) * (√ρ) ^ k := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (Real.sqrt_nonneg _) k))

end CyclicConvergence

/-! ### Section 4: Block-separable parallel coordinate updates (`Fin K × Fin n ≃ Fin (K * n)`) -/

section BlockSeparableParallel

variable {S : Type*} [Fintype S] {K n : ℕ}

/-- Under pairwise disjoint intra-block `E`-supports in block `ℓ`, the partial coordinate
derivative along `(ℓ, r)` depends only on coordinate `(ℓ, r)` and coordinates outside block `ℓ`. -/
theorem expCompositeCoordDeriv_eq_of_disjoint_block_support
    (q : S → ℝ) (E : (Fin (K * n) → ℝ) →ₗ[ℝ] (S → ℝ)) (c : Fin (K * n) → ℝ)
    {ℓ : Fin K}
    (hdisj : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → ∀ e : S,
      E (Pi.single (finProdFinEquiv (ℓ, r₁)) 1) e = 0 ∨
        E (Pi.single (finProdFinEquiv (ℓ, r₂)) 1) e = 0)
    {u v : Fin (K * n) → ℝ} {r : Fin n}
    (hself : u (finProdFinEquiv (ℓ, r)) = v (finProdFinEquiv (ℓ, r)))
    (hout : ∀ ℓ' : Fin K, ℓ' ≠ ℓ → ∀ r' : Fin n,
      u (finProdFinEquiv (ℓ', r')) = v (finProdFinEquiv (ℓ', r'))) :
    expCompositeCoordDeriv q E c u (finProdFinEquiv (ℓ, r)) =
      expCompositeCoordDeriv q E c v (finProdFinEquiv (ℓ, r)) := by
  rw [expCompositeCoordDeriv_def, expCompositeCoordDeriv_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hEr : E (Pi.single (finProdFinEquiv (ℓ, r)) 1) e = 0
  · simp [hEr]
  · have hdiff : E (u - v) e = 0 := by
      rw [map_apply_eq_sum_single E (u - v) e]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨⟨ℓ', r'⟩, rfl⟩ := finProdFinEquiv.surjective j
      by_cases hℓ' : ℓ' = ℓ
      · subst hℓ'
        by_cases hr' : r' = r
        · subst hr'; simp [hself]
        · rcases hdisj r r' (Ne.symm hr') e with h1 | h2
          · exact absurd h1 hEr
          · simp [h2]
      · simp [hout ℓ' hℓ' r']
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hdiff
    rw [hdiff]

/-- **Block-separable parallel update bridge**: if `M = K * n` and within each block `ℓ : Fin K`
the coordinates `(ℓ, 0), ..., (ℓ, n - 1)` have pairwise disjoint `E`-supports, then updating all
`n` coordinates of block `ℓ` in parallel from `b ℓ.castSucc` (sequentially across
`ℓ = 0, ..., K - 1`) produces a genuine `Optimization.IsExactCyclicCoordSweep` on `Fin (K * n)`. -/
theorem isExactCyclicCoordSweep_of_parallel_block_updates
    (q : S → ℝ) (E : (Fin (K * n) → ℝ) →ₗ[ℝ] (S → ℝ)) (c : Fin (K * n) → ℝ)
    (hdisj : ∀ ℓ : Fin K, ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → ∀ e : S,
      E (Pi.single (finProdFinEquiv (ℓ, r₁)) 1) e = 0 ∨
        E (Pi.single (finProdFinEquiv (ℓ, r₂)) 1) e = 0)
    {z z' : Fin (K * n) → ℝ} (b : Fin (K + 1) → Fin (K * n) → ℝ)
    (hb0 : b 0 = z) (hbK : b (Fin.last K) = z')
    (hb_off : ∀ ℓ ℓ' : Fin K, ℓ' ≠ ℓ → ∀ r : Fin n,
      b ℓ.succ (finProdFinEquiv (ℓ', r)) = b ℓ.castSucc (finProdFinEquiv (ℓ', r)))
    (hb_opt : ∀ ℓ : Fin K, ∀ r : Fin n,
      expCompositeCoordDeriv q E c
        (Function.update (b ℓ.castSucc) (finProdFinEquiv (ℓ, r))
          (b ℓ.succ (finProdFinEquiv (ℓ, r))))
        (finProdFinEquiv (ℓ, r)) = 0) :
    IsExactCyclicCoordSweep q E c z z' := by
  have hb_before : ∀ (m : Fin (K + 1)) (ℓ' : Fin K) (r' : Fin n),
      m.val ≤ ℓ'.val → b m (finProdFinEquiv (ℓ', r')) = z (finProdFinEquiv (ℓ', r')) := by
    intro m ℓ' r' hm
    induction m using Fin.induction with
    | zero => rw [hb0]
    | succ k ih =>
      have hk : k.val < ℓ'.val := Nat.lt_of_succ_le hm
      rw [hb_off k ℓ' (fun h ↦ Nat.lt_irrefl _ (h ▸ hk)) r', ih hk.le]
  have hb_after : ∀ (m : Fin (K + 1)) (ℓ' : Fin K) (r' : Fin n),
      ℓ'.val < m.val → b m (finProdFinEquiv (ℓ', r')) = b ℓ'.succ (finProdFinEquiv (ℓ', r')) := by
    intro m ℓ' r' hm
    induction m using Fin.induction with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [hb_off k ℓ' (fun h ↦ Nat.lt_irrefl _ (h ▸ hlt)) r', ih hlt]
      · exact congrFun (congrArg b (congrArg Fin.succ (Fin.ext heq.symm))) _
  have hz'_eq : ∀ (ℓ' : Fin K) (r' : Fin n),
      z' (finProdFinEquiv (ℓ', r')) = b ℓ'.succ (finProdFinEquiv (ℓ', r')) := fun ℓ' r' ↦ by
    rw [← hbK]; exact hb_after (Fin.last K) ℓ' r' ℓ'.isLt
  let s : Fin (K * n + 1) → Fin (K * n) → ℝ := fun i j ↦ if j.val < i.val then z' j else z j
  refine ⟨s, funext fun j ↦ by simp [s], funext fun j ↦ by simp [s, j.isLt], fun p ↦ ⟨?_, ?_⟩⟩
  · intro j hj
    have hjval : j.val ≠ p.val := fun h ↦ hj (Fin.ext h)
    have hiff : j.val < p.succ.val ↔ j.val < p.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ h.resolve_right hjval, Or.inl⟩
    dsimp only [s]; simp only [hiff]
  · obtain ⟨⟨ℓ, r⟩, hp_eq⟩ := finProdFinEquiv.surjective p
    subst hp_eq
    set p₀ : Fin (K * n) := finProdFinEquiv (ℓ, r)
    have hp₀_val : p₀.val = r.val + n * ℓ.val := rfl
    let u : Fin (K * n) → ℝ := Function.update (b ℓ.castSucc) p₀ (b ℓ.succ p₀)
    have heq_deriv : expCompositeCoordDeriv q E c (s p₀.succ) p₀ =
        expCompositeCoordDeriv q E c u p₀ := by
      refine expCompositeCoordDeriv_eq_of_disjoint_block_support q E c (hdisj ℓ) ?_ ?_
      · have hp_lt : p₀.val < p₀.succ.val := Nat.lt_succ_self _
        change (if p₀.val < p₀.succ.val then z' p₀ else z p₀) = u p₀
        simp only [hp_lt, ↓reduceIte, u, Function.update_self]; exact hz'_eq ℓ r
      · intro ℓ' hℓ' r'
        set j : Fin (K * n) := finProdFinEquiv (ℓ', r')
        have hj_val : j.val = r'.val + n * ℓ'.val := rfl
        have hj_ne : j ≠ p₀ := fun h ↦ hℓ' (Prod.mk.inj (finProdFinEquiv.injective h)).1
        rw [show u j = b ℓ.castSucc j from Function.update_of_ne hj_ne _ _]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hℓ') with hlt | hgt
        · have hj_lt : j.val < p₀.succ.val := by
            rw [Fin.val_succ, hj_val, hp₀_val]
            have hmul := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
            rw [Nat.mul_succ] at hmul; have := r'.isLt; omega
          simp only [s, hj_lt, ↓reduceIte]; rw [hz'_eq ℓ' r', hb_after ℓ.castSucc ℓ' r' hlt]
        · have hj_not_lt : ¬ (j.val < p₀.succ.val) := by
            rw [Fin.val_succ, hj_val, hp₀_val, not_lt]
            have hmul := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
            rw [Nat.mul_succ] at hmul; have := r.isLt; omega
          simp only [s, hj_not_lt, ↓reduceIte]; exact (hb_before ℓ.castSucc ℓ' r' hgt.le).symm
    rw [heq_deriv]; exact hb_opt ℓ r

end BlockSeparableParallel

/-! ### Section 5: Rank-deficient positive witness and unattained-infimum counterexample -/

section WitnessesAndCounterexamples

/-- **Positive rank-deficient witness**: for `M = 2`, `S = Unit`, `E z () = z 0 + z 1`, `q () = 1`,
and `c = ![-1, -1]`, the coupling `E` has a nontrivial kernel (`LinearMap.ker E ≠ ⊥`),
`(0 : Fin 2 → ℝ)` is a global minimizer, and exact cyclic coordinate descent starting from `(1, 1)`
forms a valid `Optimization.IsExactCyclicCoordSeq` converging in a single sweep. -/
theorem exists_rank_deficient_expComposite_witness :
    ∃ (E : (Fin 2 → ℝ) →ₗ[ℝ] (Unit → ℝ)) (q : Unit → ℝ) (c zStar : Fin 2 → ℝ)
      (z : ℕ → Fin 2 → ℝ),
      (∀ e : Unit, 0 < q e) ∧
      LinearMap.ker E ≠ ⊥ ∧
      IsMinOn (expCompositeObj q E c) Set.univ zStar ∧
      IsExactCyclicCoordSeq q E c z ∧
      E (z 0) () ≠ E zStar () ∧
      ∀ k : ℕ, 1 ≤ k → E (z k) = E zStar := by
  let E : (Fin 2 → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
    { toFun := fun v _ ↦ v 0 + v 1
      map_add' := fun u v ↦ by ext ⟨⟩; simp; ring
      map_smul' := fun α v ↦ by ext ⟨⟩; simp; ring }
  let q : Unit → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ -1
  let zStar : Fin 2 → ℝ := 0
  let vInit : Fin 2 → ℝ := fun _ ↦ 1
  let vOpt : Fin 2 → ℝ := fun r ↦ if r = 0 then -1 else 1
  let z : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then vInit else vOpt
  refine ⟨E, q, c, zStar, z, fun ⟨⟩ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro hker
    have hmem : vOpt ∈ LinearMap.ker E := by rw [LinearMap.mem_ker]; ext ⟨⟩; simp [E, vOpt]
    rw [hker, Submodule.mem_bot] at hmem
    have h0 : vOpt 0 = 0 := congrFun hmem 0
    norm_num [vOpt] at h0
  · rw [isMinOn_iff]; intro v _
    simp only [expCompositeObj_def, Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_two,
      q, E, c, zStar, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, add_zero, Real.exp_zero,
      mul_zero, one_mul]
    linarith [Real.add_one_le_exp (v 0 + v 1)]
  · intro k
    by_cases hk : k = 0
    · subst hk
      let s : Fin 3 → Fin 2 → ℝ := fun i ↦ if i.val = 0 then vInit else vOpt
      refine ⟨s, rfl, rfl, fun r ↦ ?_⟩
      fin_cases r
      · refine ⟨fun j hj ↦ by fin_cases j; exacts [absurd rfl hj, rfl], ?_⟩
        simp [expCompositeCoordDeriv_def, s, q, E, c, vOpt]
      · refine ⟨fun j hj ↦ by fin_cases j; exacts [rfl, absurd rfl hj], ?_⟩
        simp [expCompositeCoordDeriv_def, s, q, E, c, vOpt]
    · let s : Fin 3 → Fin 2 → ℝ := fun _ ↦ vOpt
      refine ⟨s, by simp [s, z, hk], by simp [s, z], fun r ↦ ?_⟩
      fin_cases r <;> refine ⟨fun _ _ ↦ rfl, ?_⟩ <;>
        simp [expCompositeCoordDeriv_def, s, q, E, c, vOpt]
  · simp [z, vInit, zStar, E]
  · intro k hk
    ext ⟨⟩; simp [z, Nat.pos_iff_ne_zero.mp hk, vOpt, zStar, E]

private def counterexampleMap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v e := if e = 0 then -v 0 - v 2 else if e = 1 then -v 1 - v 2 else -v 1 - v 3
  map_add' u v := by ext e; fin_cases e <;> simp <;> ring
  map_smul' α v := by ext e; fin_cases e <;> simp <;> ring

private noncomputable def counterexampleCDPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let Ck := (counterexampleCDPair k).1
    ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2) * Ck, Ck / (2 * (k : ℝ) + 2))

private lemma counterexampleCDPair_pos_and_ratio (k : ℕ) :
    0 < (counterexampleCDPair k).1 ∧
      0 < (counterexampleCDPair k).2 ∧
      (counterexampleCDPair k).1 = (2 * (k : ℝ) + 1) * (counterexampleCDPair k).2 := by
  induction k with
  | zero => simp [counterexampleCDPair]
  | succ k ih =>
    rcases ih with ⟨hCk, _, _⟩
    have hden : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have hnum : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    simp only [counterexampleCDPair, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_pos (div_pos hnum hden) hCk, div_pos hCk hden, ?_⟩
    field_simp [hden.ne']; ring

private noncomputable def counterexampleSeq : ℕ → Fin 4 → ℝ
  | 0 => 0
  | m + 1 => fun j ↦
    if j = 0 then -Real.log (counterexampleCDPair m).1
    else if j = 1 then Real.log ((2 * (m : ℝ) + 2) / (counterexampleCDPair m).1)
    else if j = 2 then Real.log (counterexampleCDPair (m + 1)).1
    else Real.log (counterexampleCDPair (m + 1)).2

private lemma counterexample_no_minimizer :
    ¬ ∃ zStar : Fin 4 → ℝ,
      IsMinOn (expCompositeObj (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)) Set.univ zStar := by
  rintro ⟨zStar, hmin⟩
  have hgt2 : 2 < expCompositeObj (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1) zStar := by
    simp only [expCompositeObj_def, Fin.sum_univ_three, Fin.sum_univ_four, counterexampleMap,
      LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    norm_num
    linarith [Real.add_one_le_exp (-zStar 0 - zStar 2),
      Real.add_one_le_exp (-zStar 1 - zStar 3), Real.exp_pos (-zStar 1 - zStar 2)]
  set δ : ℝ := expCompositeObj (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1) zStar - 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let t : ℝ := max 0 (-Real.log (δ / 2))
  let zt : Fin 4 → ℝ := fun j ↦ if j = 0 ∨ j = 3 then -t else t
  have hval_t : expCompositeObj (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1) zt =
      2 + Real.exp (-2 * t) := by
    have heval : expCompositeObj (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1) zt =
        Real.exp (-(-t) - t) + Real.exp (-t - t) + Real.exp (-t - (-t)) +
          (-t + t + t + -t) := by
      simp [expCompositeObj_def, Fin.sum_univ_three, Fin.sum_univ_four, counterexampleMap, zt]
    rw [heval, show -(-t) - t = 0 by ring, show -t - t = -2 * t by ring,
      show -t - (-t) = 0 by ring, Real.exp_zero]
    ring
  have hle_exp : -2 * t ≤ Real.log (δ / 2) := by
    linarith [le_max_left 0 (-Real.log (δ / 2)), le_max_right 0 (-Real.log (δ / 2))]
  have hexp_le : Real.exp (-2 * t) ≤ δ / 2 :=
    (Real.exp_le_exp.mpr hle_exp).trans_eq (Real.exp_log (half_pos hδ_pos))
  have hle_min := isMinOn_iff.mp hmin zt (Set.mem_univ zt)
  rw [hval_t] at hle_min; linarith

private lemma counterexample_isExactCyclicCoordSeq :
    IsExactCyclicCoordSeq (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1) counterexampleSeq := by
  intro k
  have ⟨hCk, hDk, hrat⟩ := counterexampleCDPair_pos_and_ratio k
  have ⟨hCk1, hDk1, _⟩ := counterexampleCDPair_pos_and_ratio (k + 1)
  let C_prev : ℝ := (counterexampleCDPair k).1
  let D_prev : ℝ := (counterexampleCDPair k).2
  let B_cur : ℝ := (2 * (k : ℝ) + 2) / C_prev
  let C_cur : ℝ := (counterexampleCDPair (k + 1)).1
  let D_cur : ℝ := (counterexampleCDPair (k + 1)).2
  have hB_pos : 0 < B_cur := div_pos (by positivity) hCk
  have hz_prev2 : Real.exp (counterexampleSeq k 2) = C_prev := by
    cases k with
    | zero => simp [counterexampleSeq, C_prev, counterexampleCDPair]
    | succ m =>
      simp only [counterexampleSeq, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
      exact Real.exp_log (counterexampleCDPair_pos_and_ratio (m + 1)).1
  have hz_prev3 : Real.exp (counterexampleSeq k 3) = D_prev := by
    cases k with
    | zero => simp [counterexampleSeq, D_prev, counterexampleCDPair]
    | succ m =>
      simp only [counterexampleSeq, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      exact Real.exp_log (counterexampleCDPair_pos_and_ratio (m + 1)).2.1
  let s : Fin 5 → Fin 4 → ℝ := fun i j ↦
    if j.val < i.val then counterexampleSeq (k + 1) j else counterexampleSeq k j
  refine ⟨s, funext fun j ↦ by simp [s], funext fun j ↦ by simp [s, j.isLt], fun r ↦ ⟨?_, ?_⟩⟩
  · intro j hj
    have hjv : j.val ≠ r.val := fun h ↦ hj (Fin.ext h)
    have hiff : j.val < r.succ.val ↔ j.val < r.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ h.resolve_right hjv, Or.inl⟩
    dsimp only [s]; simp only [hiff]
  · fin_cases r
    · change expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (0 : Fin 4).succ) 0 = 0
      have hgoal : expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (0 : Fin 4).succ) 0 =
          -Real.exp (Real.log C_prev - counterexampleSeq k 2) + 1 := by
        rw [expCompositeCoordDeriv_def, Fin.sum_univ_three]
        simp [counterexampleMap, s, counterexampleSeq, C_prev]
      rw [hgoal, Real.exp_sub, Real.exp_log hCk, hz_prev2, div_self hCk.ne']; ring
    · change expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (1 : Fin 4).succ) 1 = 0
      have hgoal : expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (1 : Fin 4).succ) 1 =
          -Real.exp (-Real.log B_cur - counterexampleSeq k 2) -
            Real.exp (-Real.log B_cur - counterexampleSeq k 3) + 1 := by
        rw [expCompositeCoordDeriv_def, Fin.sum_univ_three]
        simp [counterexampleMap, s, counterexampleSeq, B_cur, C_prev]; ring
      rw [hgoal, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_log hB_pos,
        hz_prev2, hz_prev3]
      dsimp only [B_cur, C_prev, D_prev] at hCk hDk hrat ⊢
      rw [hrat]
      have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hCk.ne', hDk.ne', h2k2, h2k1]; ring
    · change expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (2 : Fin 4).succ) 2 = 0
      have hgoal : expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (2 : Fin 4).succ) 2 =
          -Real.exp (Real.log C_prev - Real.log C_cur) -
            Real.exp (-Real.log B_cur - Real.log C_cur) + 1 := by
        rw [expCompositeCoordDeriv_def, Fin.sum_univ_three]
        simp [counterexampleMap, s, counterexampleSeq, B_cur, C_prev, C_cur]; ring
      rw [hgoal, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_log hCk,
        Real.exp_log hCk1, Real.exp_log hB_pos]
      dsimp only [B_cur, C_prev, C_cur, counterexampleCDPair] at hCk ⊢
      have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hCk.ne', h2k2, h2k3]; ring
    · change expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (3 : Fin 4).succ) 3 = 0
      have hgoal : expCompositeCoordDeriv (fun _ ↦ 1) counterexampleMap (fun _ ↦ 1)
          (s (3 : Fin 4).succ) 3 =
          -Real.exp (-Real.log B_cur - Real.log D_cur) + 1 := by
        rw [expCompositeCoordDeriv_def, Fin.sum_univ_three]
        simp [counterexampleMap, s, counterexampleSeq, B_cur, C_prev, D_cur]
      rw [hgoal, Real.exp_sub, Real.exp_neg, Real.exp_log hB_pos, Real.exp_log hDk1]
      dsimp only [B_cur, C_prev, D_cur, counterexampleCDPair] at hCk ⊢
      have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hCk.ne', h2k2]; ring

private lemma counterexample_exp_eq (k : ℕ) :
    Real.exp (counterexampleMap (counterexampleSeq k) 1) = 1 / (2 * (k : ℝ) + 1) := by
  cases k with
  | zero => simp [counterexampleSeq, counterexampleMap]
  | succ m =>
    have ⟨hCm, _, _⟩ := counterexampleCDPair_pos_and_ratio m
    have ⟨hCm1, _, _⟩ := counterexampleCDPair_pos_and_ratio (m + 1)
    let C_prev : ℝ := (counterexampleCDPair m).1
    let B_cur : ℝ := (2 * (m : ℝ) + 2) / C_prev
    let C_cur : ℝ := (counterexampleCDPair (m + 1)).1
    have hB_pos : 0 < B_cur := div_pos (by positivity) hCm
    have harg : counterexampleMap (counterexampleSeq (m + 1)) 1 =
        -Real.log B_cur - Real.log C_cur := by
      simp [counterexampleMap, counterexampleSeq, B_cur, C_prev, C_cur]
    rw [harg, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hB_pos,
      Real.exp_log hCm1]
    dsimp only [B_cur, C_prev, C_cur, counterexampleCDPair] at hCm ⊢
    have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h2m3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp [hCm.ne', h2m2, h2m3]; ring

private lemma not_geometric_bound_harmonic :
    ¬ (∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ,
        |(1 : ℝ) * (1 / (2 * (k : ℝ) + 1)) - 0| ≤ C * ρ ^ k) := by
  rintro ⟨C, hC_nn, ρ, ⟨hρ_nn, hρ_lt⟩, hbound⟩
  have hform : ∀ k : ℕ, 1 / (2 * (k : ℝ) + 1) ≤ C * ρ ^ k := fun k ↦ by
    have hk := hbound k
    rwa [one_mul, sub_zero, abs_of_pos (by positivity)] at hk
  rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
  · have h1 := hform 1; norm_num at h1
  · set δ : ℝ := ρ⁻¹ - 1
    have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hρ_pos).mpr hρ_lt)
    have hρ_inv : ρ * (1 + δ) = 1 := by
      dsimp only [δ]; rw [add_sub_cancel, mul_inv_cancel₀ hρ_pos.ne']
    let N : ℕ := Nat.ceil ((5 * C + 1) / δ ^ 2) + 1
    have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN_pos
    have hN_gt : 5 * C + 1 < (N : ℝ) * δ ^ 2 := by
      rw [← div_lt_iff₀ (sq_pos_of_pos hδ_pos)]
      have hle : (5 * C + 1) / δ ^ 2 ≤ (Nat.ceil ((5 * C + 1) / δ ^ 2) : ℝ) := Nat.le_ceil _
      exact hle.trans_lt (by dsimp only [N]; push_cast; linarith)
    have hbern : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
      linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) N]
    have hpow2N : (N : ℝ) ^ 2 * δ ^ 2 ≤ (1 + δ) ^ (2 * N) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbern 2
      rw [← pow_mul, mul_comm N 2] at h1
      exact (by nlinarith [mul_pos hN0 hδ_pos] :
        (N : ℝ) ^ 2 * δ ^ 2 ≤ (1 + (N : ℝ) * δ) ^ 2).trans h1
    have hprod1 : ρ ^ (2 * N) * (1 + δ) ^ (2 * N) = 1 := by rw [← mul_pow, hρ_inv, one_pow]
    have hden_pos : (0 : ℝ) < 2 * ((2 * N : ℕ) : ℝ) + 1 := by positivity
    have h1δ_nn : (0 : ℝ) ≤ 1 + δ := by linarith
    have hmul_ineq : (1 + δ) ^ (2 * N) ≤ C * (2 * ((2 * N : ℕ) : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_right (hform (2 * N))
        (mul_nonneg hden_pos.le (pow_nonneg h1δ_nn (2 * N)))
      have hlhs : (1 / (2 * ((2 * N : ℕ) : ℝ) + 1)) *
          ((2 * ((2 * N : ℕ) : ℝ) + 1) * (1 + δ) ^ (2 * N)) = (1 + δ) ^ (2 * N) := by
        field_simp [hden_pos.ne']
      have hrhs : (C * ρ ^ (2 * N)) * ((2 * ((2 * N : ℕ) : ℝ) + 1) * (1 + δ) ^ (2 * N)) =
          C * (2 * ((2 * N : ℕ) : ℝ) + 1) := by
        rw [show (C * ρ ^ (2 * N)) * ((2 * ((2 * N : ℕ) : ℝ) + 1) * (1 + δ) ^ (2 * N)) =
          C * (2 * ((2 * N : ℕ) : ℝ) + 1) * (ρ ^ (2 * N) * (1 + δ) ^ (2 * N)) by ring,
          hprod1, mul_one]
      linarith
    have h5CN : C * (2 * ((2 * N : ℕ) : ℝ) + 1) ≤ 5 * C * (N : ℝ) := by
      push_cast; nlinarith [hC_nn, hN_pos]
    nlinarith [hpow2N.trans (hmul_ineq.trans h5CN), hN_gt, hN_pos]

/-- **Sharpness of global-minimizer attainment in Luo–Tseng linear convergence**:
for `M = 4`, `S = Fin 3`, `E (μ₀, μ₁, ν₀, ν₁) = ![-μ₀ - ν₀, -μ₁ - ν₀, -μ₁ - ν₁]`, `q = 1`, and
`c = ![1, 1, 1, 1]`, the objective has finite infimum `2` with no global minimizer on `Set.univ`,
exact cyclic coordinate descent from `0` exists for all steps `k : ℕ` with
`Real.exp (E (z k) 1) = 1 / (2 * (k : ℝ) + 1)`, and the primal-like exponential weights fail to
converge R-linearly to their limiting value `0`. -/
theorem exists_unattained_sublinear_expComposite_counterexample :
    ∃ (E : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (c : Fin 4 → ℝ)
      (z : ℕ → Fin 4 → ℝ),
      (∀ e : Fin 3, 0 < q e) ∧
      (¬ ∃ zStar : Fin 4 → ℝ, IsMinOn (expCompositeObj q E c) Set.univ zStar) ∧
      z 0 = 0 ∧
      IsExactCyclicCoordSeq q E c z ∧
      (∀ k : ℕ, Real.exp (E (z k) 1) = 1 / (2 * (k : ℝ) + 1)) ∧
      ¬ (∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ,
          |q 1 * Real.exp (E (z k) 1) - 0| ≤ C * ρ ^ k) := by
  refine ⟨counterexampleMap, fun _ ↦ 1, fun _ ↦ 1, counterexampleSeq,
    fun _ ↦ zero_lt_one, counterexample_no_minimizer, rfl,
    counterexample_isExactCyclicCoordSeq, counterexample_exp_eq, ?_⟩
  simpa [counterexample_exp_eq] using not_geometric_bound_harmonic

end WitnessesAndCounterexamples

end Optimization
