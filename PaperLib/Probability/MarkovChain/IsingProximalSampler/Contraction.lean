/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovChain.IsingProximalSampler.Decomposition
public import PaperLib.Probability.MarkovChain.EntropyContraction

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Pinsker

/-!
# Ising Proximal Sampler: Pinsker Gradient Bound, Entropy Contraction, MLSI, and Witnesses

This module completes the Chen–Eldan (FOCS 2022) entropy-contraction proof for the finite Ising
proximal sampler / restricted Gaussian dynamics (`isingProximalKernel`) built in
`PaperLib.Probability.MarkovChain.IsingProximalSampler.Decomposition`:

1. **Product covariance–entropy bound (Section 3)**:
   `prodSpinProb`, `prodSpinMeasure`, `spinMeanMeasure`, `spinCovMeasure`,
   `isingCondMeasure_eq_prodSpinMeasure`, the two-point Pinsker and KL-subadditivity bound
   `norm_spinCovMeasure_sq_div_le_two_mul_entropy_prodSpinMeasure`, and the pointwise gradient
   bound `norm_fderiv_sqrt_isingCondExpect_sq_le` for $\psi = \sqrt{g}$.
2. **Main entropy contraction, KL contraction, and MLSI (Section 4)**:
   `entropy_isingProximalOp_le_mul` ($\mathrm{Ent}_\mu(Pf) \le (1-\delta)\mathrm{Ent}_\mu(f)$),
   `satisfiesEntropyContraction_isingProximalKernel`, `klDiv_pow_isingProximalKernel_le`,
   `tvDist_pow_isingProximalKernel_le`, the discrete-time modified log-Sobolev inequality
   `mlsi_isingProximal` for `isingProximalDirichletForm`, and the diagonal-shift reduction
   `entropy_isingProximalOp_shift_le`.
3. **Boundary and two-spin witnesses (Section 5)**:
   zero-coupling collapse at $J = 0$, $\delta = 1$ (`isingProximalTransProb_zero`,
   `entropy_isingProximalOp_zero`) and the non-degenerate coupled two-spin witness
   `twoSpinCouplingMatrix` on `Fin 2` for $\delta \in (0, 1)$.

## References

* Y. Chen and R. Eldan, "Localization Schemes: A Framework for Proving Mixing Bounds for Markov
  Chains", *2022 IEEE 63rd Annual Symposium on Foundations of Computer Science (FOCS)*, 2022,
  110–122.
* D. Bakry and M. Émery, "Diffusions hypercontractives", *Séminaire de Probabilités XIX*, Lecture
  Notes in Math. **1123**, Springer, 1985, 177–206, `doi:10.1007/bfb0075847`.
* S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete Settings",
  *J. Theor. Probab.* **19** (2006), 289–336, `doi:10.1007/s10959-006-0016-3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace PaperLib.Probability.MarkovChain

/-! ### 3. Product Covariance–Entropy Bound and Gradient Estimate -/

section PinskerAndGradientBound

variable {V : Type*} [Fintype V]

/-- Product probability mass function $\prod_{i \in V} \pi_i(\sigma_i)$ on `V → Bool` with
$\pi_i(\mathrm{true}) = p_i$ and $\pi_i(\mathrm{false}) = 1 - p_i$. -/
@[expose] def prodSpinProb (p : V → ℝ) (σ : V → Bool) : ℝ :=
  ∏ i : V, if σ i then p i else 1 - p i

/-- Positivity of `prodSpinProb p σ` when `p i ∈ (0, 1)` for all `i`. -/
theorem prodSpinProb_pos {p : V → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (σ : V → Bool) : 0 < prodSpinProb p σ := by
  refine Finset.prod_pos fun i _ ↦ ?_
  cases σ i <;> simp <;> linarith [hp0 i, hp1 i]

/-- Normalization $\sum_{\sigma} \pi(\sigma) = 1$ for `prodSpinProb`. -/
theorem sum_prodSpinProb [DecidableEq V] (p : V → ℝ) :
    ∑ σ : V → Bool, prodSpinProb p σ = 1 := by
  simp only [prodSpinProb]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then p i else 1 - p i)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Product probability measure on `V → Bool` with coordinate marginals `p i`. -/
@[expose] def prodSpinMeasure (p : V → ℝ) : Measure (V → Bool) :=
  Measure.count.withDensity fun σ ↦ ENNReal.ofReal (prodSpinProb p σ)

/-- Singleton mass of `prodSpinMeasure p`. -/
@[simp] theorem prodSpinMeasure_singleton (p : V → ℝ) (σ : V → Bool) :
    prodSpinMeasure p {σ} = ENNReal.ofReal (prodSpinProb p σ) := by
  rw [prodSpinMeasure, withDensity_apply _ (measurableSet_singleton σ), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac]

/-- Real singleton mass of `prodSpinMeasure p`. -/
@[simp] theorem prodSpinMeasure_real_singleton {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (σ : V → Bool) :
    (prodSpinMeasure p).real {σ} = prodSpinProb p σ := by
  rw [Measure.real, prodSpinMeasure_singleton, ENNReal.toReal_ofReal]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases σ i <;> simp <;> linarith [hp0 i, hp1 i]

/-- `prodSpinMeasure p` is a probability measure whenever `0 ≤ p i ≤ 1` for all `i`. -/
theorem isProbabilityMeasure_prodSpinMeasure {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) : IsProbabilityMeasure (prodSpinMeasure p) := by
  classical
  refine ⟨?_⟩
  rw [prodSpinMeasure, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_fintype]
  have hnn : ∀ σ : V → Bool, 0 ≤ prodSpinProb p σ := fun σ ↦ by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    cases σ i <;> simp <;> linarith [hp0 i, hp1 i]
  have hsum : (∑ σ : V → Bool, ENNReal.ofReal (prodSpinProb p σ) * Measure.count {σ}) =
      ENNReal.ofReal (∑ σ : V → Bool, prodSpinProb p σ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hnn σ]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Measure.count_singleton, mul_one]
  rw [hsum, sum_prodSpinProb, ENNReal.ofReal_one]

omit [Fintype V] in
/-- Mean spin vector $\mathbb{E}_\mu[X] \in \mathbb{R}^V$ of a measure $\mu$ on `V → Bool`. -/
@[expose] def spinMeanMeasure (μ : Measure (V → Bool)) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i : V ↦ ∫ σ : V → Bool, isingSpin (σ i) ∂μ

omit [Fintype V] in
/-- Coordinate evaluation of `spinMeanMeasure`. -/
@[simp] theorem spinMeanMeasure_apply (μ : Measure (V → Bool)) (i : V) :
    spinMeanMeasure μ i = ∫ σ : V → Bool, isingSpin (σ i) ∂μ := rfl

omit [Fintype V] in
/-- Covariance vector $\mathrm{Cov}_\mu(f, X) = \int f(\sigma)(X(\sigma) - \mathbb{E}_\mu[X])\,
\mathrm{d}\mu(\sigma) \in \mathbb{R}^V$. -/
@[expose] def spinCovMeasure (μ : Measure (V → Bool)) (f : (V → Bool) → ℝ) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i : V ↦ ∫ σ : V → Bool, f σ * (isingSpin (σ i) - spinMeanMeasure μ i) ∂μ

omit [Fintype V] in
/-- Coordinate evaluation of `spinCovMeasure`. -/
@[simp] theorem spinCovMeasure_apply (μ : Measure (V → Bool)) (f : (V → Bool) → ℝ) (i : V) :
    spinCovMeasure μ f i = ∫ σ : V → Bool, f σ * (isingSpin (σ i) - spinMeanMeasure μ i) ∂μ := rfl

omit [Fintype V] in
private lemma sum_ofLp {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ V) (i : V) :
    (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih => rw [Finset.sum_insert hks, PiLp.add_apply, ih, Finset.sum_insert hks]

/-- In `isingCondMeasure J h y`, the mean spin vector equals $\sum_\sigma \mu_y(\sigma) x_\sigma$.
-/
theorem spinMeanMeasure_isingCondMeasure_eq_sum [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) :
    spinMeanMeasure (isingCondMeasure J h y) =
      ∑ σ : V → Bool, isingCondProb J h y σ • isingSpinVec σ := by
  ext i
  rw [spinMeanMeasure_apply, integral_isingCondMeasure, sum_ofLp]
  simp only [PiLp.smul_apply, isingSpinVec_apply, smul_eq_mul]

/-- In `isingCondMeasure J h y`, `spinCovMeasure` equals
$\sum_\sigma \mu_y(\sigma) f(\sigma) (x_\sigma - m(y))$. -/
theorem spinCovMeasure_isingCondMeasure_eq_sum [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (f : (V → Bool) → ℝ) :
    spinCovMeasure (isingCondMeasure J h y) f =
      ∑ σ : V → Bool, (isingCondProb J h y σ * f σ) •
        (isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y)) := by
  ext i
  rw [spinCovMeasure_apply, integral_isingCondMeasure, sum_ofLp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [PiLp.smul_apply, PiLp.sub_apply, isingSpinVec_apply, smul_eq_mul]
  ring

private lemma prodSpinProb_marginal_true [DecidableEq V] (p : V → ℝ) (i : V) :
    (∑ σ : V → Bool with σ i = true, prodSpinProb p σ) = p i := by
  have hsum : (∑ σ : V → Bool, (if σ i then 1 else 0) * prodSpinProb p σ) =
      ∑ σ : V → Bool with σ i = true, prodSpinProb p σ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ _ ↦ by cases σ i <;> simp
  rw [← hsum]
  have hfact : ∀ σ : V → Bool,
      (if σ i then (1 : ℝ) else 0) * prodSpinProb p σ =
        if σ i then p i * ∏ j ∈ Finset.univ.erase i, (if σ j then p j else 1 - p j) else 0 := by
    intro σ
    cases hσi : σ i
    · simp
    · simp only [↓reduceIte, one_mul, prodSpinProb]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left hσi]
  simp_rw [hfact]
  rw [← Finset.sum_filter]
  have hinj : Function.Injective
      (fun (τ : ∀ j : {j : V // j ≠ i}, Bool) j ↦ if hj : j = i then true else τ ⟨j, hj⟩) := by
    intro τ₁ τ₂ h
    ext x
    have hx := congrFun h x.1
    dsimp only at hx
    rwa [dite_eq_right x.2, dite_eq_right x.2] at hx
  let emb : (∀ j : {j : V // j ≠ i}, Bool) ↪ (V → Bool) := ⟨_, hinj⟩
  have hfilt : (Finset.univ.filter fun σ : V → Bool ↦ σ i = true) = Finset.univ.map emb := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hσ ↦ ⟨fun ⟨j, _⟩ ↦ σ j, funext fun j ↦ ?_⟩, fun ⟨τ, hτ⟩ ↦ by rw [← hτ]; simp⟩
    by_cases hj : j = i
    · simp [hj, hσ]
    · simp [hj]
  rw [hfilt, Finset.sum_map]
  have hprod_rest : ∀ τ : ∀ j : {j : V // j ≠ i}, Bool,
      p i * (∏ j ∈ Finset.univ.erase i, if emb τ j then p j else 1 - p j) =
      p i * ∏ j : {j : V // j ≠ i}, if τ j then p j.1 else 1 - p j.1 := fun τ ↦ by
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun j ↦ ?_
    dsimp only [Equiv.subtypeEquivRight_apply, emb, Function.Embedding.coeFn_mk]
    simp only [dite_eq_right (Finset.mem_erase.mp j.2).1]
  simp_rw [hprod_rest, ← Finset.mul_sum]
  have hsum1 : ∑ τ : ∀ j : {j : V // j ≠ i}, Bool,
      ∏ j : {j : V // j ≠ i}, (if τ j then p j.1 else 1 - p j.1) = 1 := by
    rw [← Fintype.prod_sum
      (fun (j : {j : V // j ≠ i}) (b : Bool) ↦ if b = true then p j.1 else 1 - p j.1)]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  rw [hsum1, mul_one]

private lemma spinMeanMeasure_prodSpinMeasure {p : V → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (i : V) :
    spinMeanMeasure (prodSpinMeasure p) i = 2 * p i - 1 := by
  classical
  have : IsProbabilityMeasure (prodSpinMeasure p) := isProbabilityMeasure_prodSpinMeasure hp0 hp1
  rw [spinMeanMeasure_apply, integral_fintype Integrable.of_finite]
  have hrewrite : ∑ σ : V → Bool, (prodSpinMeasure p).real {σ} • isingSpin (σ i) =
      2 * (∑ σ : V → Bool with σ i = true, prodSpinProb p σ) -
        ∑ σ : V → Bool, prodSpinProb p σ := by
    have hsplit : ∀ σ : V → Bool,
        prodSpinProb p σ * isingSpin (σ i) =
          (if σ i = true then 2 * prodSpinProb p σ else 0) - prodSpinProb p σ := fun σ ↦ by
      cases σ i <;> simp; ring
    simp_rw [smul_eq_mul, prodSpinMeasure_real_singleton hp0 hp1, hsplit, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.mul_sum]
  rw [hrewrite, prodSpinProb_marginal_true, sum_prodSpinProb]

private lemma binaryKL_toReal_eq {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (InformationTheory.binaryKL ⟨q, ⟨hq0, hq1⟩⟩ ⟨p, ⟨hp0.le, hp1.le⟩⟩).toReal =
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one _ hp0 hp1]
  have hnn : 0 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    rcases hq0.eq_or_lt with rfl | hq_pos
    · simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero, one_mul, one_div]
      rw [Real.log_inv, neg_nonneg]
      exact Real.log_nonpos (by linarith) (by linarith)
    · rcases (sub_nonneg.mpr hq1).eq_or_lt with h1q | h1q_pos
      · have hq_eq : q = 1 := by linarith
        subst hq_eq
        simp only [sub_self, zero_div, Real.log_zero, mul_zero, add_zero, one_mul, one_div]
        rw [Real.log_inv, neg_nonneg]
        exact Real.log_nonpos hp0.le hp1.le
      · have hp1' : 0 < 1 - p := sub_pos.mpr hp1
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq_pos)
        rw [Real.log_div hp0.ne' hq_pos.ne'] at hlog1
        have ht1 : 0 ≤ q * Real.log (q / p) - q * (1 - p / q) := by
          have h1 : 1 - p / q ≤ Real.log (q / p) := by
            rw [Real.log_div hq_pos.ne' hp0.ne']; linarith
          linarith [mul_le_mul_of_nonneg_left h1 hq_pos.le]
        have hlog2 := Real.log_le_sub_one_of_pos (div_pos hp1' h1q_pos)
        rw [Real.log_div hp1'.ne' h1q_pos.ne'] at hlog2
        have ht2 : 0 ≤ (1 - q) * Real.log ((1 - q) / (1 - p)) -
            (1 - q) * (1 - (1 - p) / (1 - q)) := by
          have h2 : 1 - (1 - p) / (1 - q) ≤ Real.log ((1 - q) / (1 - p)) := by
            rw [Real.log_div h1q_pos.ne' hp1'.ne']; linarith
          linarith [mul_le_mul_of_nonneg_left h2 h1q_pos.le]
        have hsum1 : q * (1 - p / q) + (1 - q) * (1 - (1 - p) / (1 - q)) = 0 := by
          field_simp [hq_pos.ne', h1q_pos.ne']; ring
        linarith
  exact ENNReal.toReal_ofReal hnn

/-- **Lemma 5**: Product-measure relative-entropy subadditivity and two-point Pinsker
covariance–entropy inequality: for any product probability measure $\pi$ on `V → Bool` with
coordinate weights $p_i \in (0, 1)$ and any nonnegative $f$ with $\mathbb{E}_\pi[f] > 0$,
$\|\mathrm{Cov}_\pi(f, X)\|_2^2 / \mathbb{E}_\pi[f] \le 2\,\mathrm{Ent}_\pi(f)$. -/
theorem norm_spinCovMeasure_sq_div_le_two_mul_entropy_prodSpinMeasure
    {p : V → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hpos : 0 < ∫ σ : V → Bool, f σ ∂prodSpinMeasure p) :
    ‖spinCovMeasure (prodSpinMeasure p) f‖ ^ 2 /
        (∫ σ : V → Bool, f σ ∂prodSpinMeasure p) ≤
      2 * (prodSpinMeasure p).entropy f := by
  classical
  let μ := prodSpinMeasure p
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_prodSpinMeasure (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
  set c : ℝ := ∫ σ : V → Bool, f σ ∂μ
  have hc_pos : 0 < c := hpos
  let ν : (V → Bool) → ℝ := fun σ ↦ prodSpinProb p σ * f σ / c
  have hν_nn : ∀ σ, 0 ≤ ν σ := fun σ ↦
    div_nonneg (mul_nonneg (prodSpinProb_pos hp0 hp1 σ).le (hf σ)) hc_pos.le
  have hc_sum : c = ∑ σ : V → Bool, prodSpinProb p σ * f σ := by
    rw [show c = ∫ σ : V → Bool, f σ ∂μ from rfl, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_eq_mul, prodSpinMeasure_real_singleton (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)]
  have hν_sum : ∑ σ : V → Bool, ν σ = 1 := by
    simp only [ν, ← Finset.sum_div, ← hc_sum, div_self hc_pos.ne']
  let q : V → ℝ := fun i ↦ ∑ σ : V → Bool with σ i = true, ν σ
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ Finset.sum_nonneg fun σ _ ↦ hν_nn σ
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun σ _ _ ↦ hν_nn σ).trans_eq hν_sum
  have hcov_coord : ∀ i : V,
      spinCovMeasure μ f i / c = 2 * (q i - p i) := fun i ↦ by
    have hmean_num : (∫ σ : V → Bool, f σ * isingSpin (σ i) ∂μ) / c =
        2 * q i - 1 := by
      rw [integral_fintype Integrable.of_finite]
      have hnum : (∑ σ : V → Bool, μ.real {σ} • (f σ * isingSpin (σ i))) / c =
          ∑ σ : V → Bool, ν σ * isingSpin (σ i) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [smul_eq_mul, prodSpinMeasure_real_singleton (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le)]
        simp only [ν]; ring
      have hsplit : ∑ σ : V → Bool, ν σ * isingSpin (σ i) =
          2 * q i - ∑ σ : V → Bool, ν σ := by
        have hpt : ∀ σ : V → Bool,
            ν σ * isingSpin (σ i) = (if σ i = true then 2 * ν σ else 0) - ν σ := fun σ ↦ by
          cases σ i <;> simp; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
        rfl
      rw [hnum, hsplit, hν_sum]
    have hsub_int : ∫ σ : V → Bool, f σ * (isingSpin (σ i) - spinMeanMeasure μ i) ∂μ =
        (∫ σ : V → Bool, f σ * isingSpin (σ i) ∂μ) -
          (∫ σ : V → Bool, f σ ∂μ) * spinMeanMeasure μ i := by
      have hpt : (fun σ : V → Bool ↦ f σ * (isingSpin (σ i) - spinMeanMeasure μ i)) =
          fun σ ↦ f σ * isingSpin (σ i) - f σ * spinMeanMeasure μ i := funext fun σ ↦ by ring
      rw [hpt, integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const]
    rw [spinCovMeasure_apply, hsub_int, sub_div, hmean_num,
      show (∫ σ : V → Bool, f σ ∂μ) * spinMeanMeasure μ i / c = spinMeanMeasure μ i by
        change c * spinMeanMeasure μ i / c = spinMeanMeasure μ i
        rw [mul_div_cancel_left₀ _ hc_pos.ne'],
      spinMeanMeasure_prodSpinMeasure (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le)]
    ring
  have hent_div : μ.entropy f / c =
      ∑ σ : V → Bool, ν σ * Real.log (ν σ / prodSpinProb p σ) := by
    have hflog : ∫ σ : V → Bool, f σ * Real.log (f σ) ∂μ =
        ∑ σ : V → Bool, prodSpinProb p σ * (f σ * Real.log (f σ)) := by
      rw [integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [smul_eq_mul, prodSpinMeasure_real_singleton (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le)]
    rw [Measure.entropy_def, hflog]
    have hterm : ∀ σ : V → Bool,
        prodSpinProb p σ * (f σ * Real.log (f σ)) / c - ν σ * Real.log c =
          ν σ * Real.log (ν σ / prodSpinProb p σ) := fun σ ↦ by
      rcases (hf σ).eq_or_lt with h0 | hf_pos
      · have : ν σ = 0 := by simp [ν, ← h0]
        simp [← h0, this]
      · have hpi := prodSpinProb_pos hp0 hp1 σ
        have hdiv_eq : ν σ / prodSpinProb p σ = f σ / c := by
          simp only [ν]; field_simp [hpi.ne', hc_pos.ne']
        rw [hdiv_eq, Real.log_div hf_pos.ne' hc_pos.ne']
        simp only [ν]; ring
    have hcomb : (∑ σ : V → Bool, prodSpinProb p σ * (f σ * Real.log (f σ))) / c - Real.log c =
        ∑ σ : V → Bool, (prodSpinProb p σ * (f σ * Real.log (f σ)) / c - ν σ * Real.log c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_mul, hν_sum, one_mul]
    calc
      ((∑ σ : V → Bool, prodSpinProb p σ * (f σ * Real.log (f σ))) - c * Real.log c) / c
        = (∑ σ : V → Bool, prodSpinProb p σ * (f σ * Real.log (f σ))) / c - Real.log c := by
          rw [sub_div, mul_div_cancel_left₀ _ hc_pos.ne']
      _ = ∑ σ : V → Bool, ν σ * Real.log (ν σ / prodSpinProb p σ) := by
          rw [hcomb]
          exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  let νmarg : V → Bool → ℝ := fun i b ↦ if b then q i else 1 - q i
  have hνmarg_nn : ∀ i b, 0 ≤ νmarg i b := fun i b ↦ by
    cases b <;> simp [νmarg] <;> linarith [hq0 i, hq1 i]
  have hν_le_marg : ∀ σ i, ν σ ≤ νmarg i (σ i) := fun σ i ↦ by
    cases hσi : σ i
    · have hsum_false : νmarg i false = ∑ τ : V → Bool with τ i = false, ν τ := by
        have htot : (∑ τ : V → Bool with τ i = true, ν τ) +
            ∑ τ : V → Bool with τ i = false, ν τ = ∑ τ : V → Bool, ν τ := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun τ _ ↦ by cases τ i <;> simp
        simp [νmarg, q]
        linarith [htot, hν_sum]
      rw [hsum_false]
      exact Finset.single_le_sum (fun τ _ ↦ hν_nn τ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩)
    · exact Finset.single_le_sum (fun τ _ ↦ hν_nn τ)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi⟩)
  have hkl_coord : ∀ i : V,
      (InformationTheory.binaryKL ⟨q i, ⟨hq0 i, hq1 i⟩⟩ ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩).toReal =
        ∑ σ : V → Bool, ν σ * Real.log (νmarg i (σ i) / if σ i then p i else 1 - p i) := by
    intro i
    rw [binaryKL_toReal_eq (hq0 i) (hq1 i) (hp0 i) (hp1 i)]
    have hsplit : (∑ σ : V → Bool, ν σ * Real.log (νmarg i (σ i) / if σ i then p i else 1 - p i)) =
        (∑ σ : V → Bool with σ i = true, ν σ * Real.log (q i / p i)) +
          (∑ σ : V → Bool with σ i = false, ν σ * Real.log ((1 - q i) / (1 - p i))) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by cases σ i <;> simp [νmarg]
    have hfalse_sum : ∑ σ : V → Bool with σ i = false, ν σ = 1 - q i := by
      have htot : (∑ σ : V → Bool with σ i = true, ν σ) +
          ∑ σ : V → Bool with σ i = false, ν σ = ∑ σ : V → Bool, ν σ := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by cases σ i <;> simp
      linarith [hν_sum]
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, hfalse_sum]
  have hsubadd : ∑ i : V,
      (InformationTheory.binaryKL ⟨q i, ⟨hq0 i, hq1 i⟩⟩
        ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩).toReal ≤
      ∑ σ : V → Bool, ν σ * Real.log (ν σ / prodSpinProb p σ) := by
    simp_rw [hkl_coord]
    rw [Finset.sum_comm]
    have hdiff : (∑ σ : V → Bool, ν σ * Real.log (ν σ / prodSpinProb p σ)) -
        ∑ σ : V → Bool, ∑ i : V, ν σ * Real.log (νmarg i (σ i) / if σ i then p i else 1 - p i) =
        ∑ σ : V → Bool, if 0 < ν σ then
          -(ν σ * Real.log ((∏ i : V, νmarg i (σ i)) / ν σ)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : 0 < ν σ
      · rw [ite_eq_left hσ]
        have hm_pos : ∀ i, 0 < νmarg i (σ i) := fun i ↦ lt_of_lt_of_le hσ (hν_le_marg σ i)
        have hp_pos : ∀ i, 0 < if σ i then p i else 1 - p i := fun i ↦ by
          cases σ i <;> simp <;> linarith [hp0 i, hp1 i]
        have hsum_log : (∑ i : V, ν σ * Real.log (νmarg i (σ i) / if σ i then p i else 1 - p i)) =
            ν σ * Real.log ((∏ i : V, νmarg i (σ i)) / prodSpinProb p σ) := by
          rw [← Finset.mul_sum, prodSpinProb, ← Finset.prod_div_distrib, Real.log_prod]
          exact fun i _ ↦ div_ne_zero (hm_pos i).ne' (hp_pos i).ne'
        rw [hsum_log, Real.log_div hσ.ne' (prodSpinProb_pos hp0 hp1 σ).ne',
          Real.log_div (Finset.prod_pos fun i _ ↦ hm_pos i).ne' (prodSpinProb_pos hp0 hp1 σ).ne',
          Real.log_div (Finset.prod_pos fun i _ ↦ hm_pos i).ne' hσ.ne']
        ring
      · have h0 : ν σ = 0 := le_antisymm (not_lt.mp hσ) (hν_nn σ)
        simp [h0]
    rw [← sub_nonneg, hdiff]
    have hprod_sum : ∑ σ : V → Bool, (∏ i : V, νmarg i (σ i)) = 1 :=
      sum_prodSpinProb q
    have hterm_ge : ∀ σ : V → Bool,
        ν σ - ∏ i : V, νmarg i (σ i) ≤
          if 0 < ν σ then -(ν σ * Real.log ((∏ i : V, νmarg i (σ i)) / ν σ)) else 0 := by
      intro σ
      by_cases hσ : 0 < ν σ
      · rw [ite_eq_left hσ]
        have hm_pos : 0 < ∏ i : V, νmarg i (σ i) :=
          Finset.prod_pos fun i _ ↦ lt_of_lt_of_le hσ (hν_le_marg σ i)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hσ)
        have hmul := mul_le_mul_of_nonneg_left hlog hσ.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hσ.ne'] at hmul
        linarith
      · have h0 : ν σ = 0 := le_antisymm (not_lt.mp hσ) (hν_nn σ)
        rw [ite_eq_right hσ, h0, zero_sub]
        exact neg_nonpos.mpr (Finset.prod_nonneg fun i _ ↦ hνmarg_nn i (σ i))
    calc
      (0 : ℝ) = ∑ σ : V → Bool, (ν σ - ∏ i : V, νmarg i (σ i)) := by
          rw [Finset.sum_sub_distrib, hν_sum, hprod_sum, sub_self]
      _ ≤ ∑ σ : V → Bool, if 0 < ν σ then
            -(ν σ * Real.log ((∏ i : V, νmarg i (σ i)) / ν σ)) else 0 :=
          Finset.sum_le_sum fun σ _ ↦ hterm_ge σ
  have hpinsker : ∀ i : V,
      (2 * (q i - p i)) ^ 2 ≤
        2 * (InformationTheory.binaryKL ⟨q i, ⟨hq0 i, hq1 i⟩⟩
          ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩).toReal := fun i ↦ by
    have hb := (ENNReal.ofReal_le_iff_le_toReal
      (InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ (hp0 i) (hp1 i))).mp
      (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL
        ⟨q i, ⟨hq0 i, hq1 i⟩⟩ ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩)
    dsimp only at hb
    linarith
  have hnorm_div : ‖spinCovMeasure μ f‖ ^ 2 / c ^ 2 ≤ 2 * (μ.entropy f / c) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    calc
      ∑ i : V, (spinCovMeasure μ f i) ^ 2 / c ^ 2
        = ∑ i : V, (spinCovMeasure μ f i / c) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]
      _ = ∑ i : V, (2 * (q i - p i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcov_coord i]
      _ ≤ ∑ i : V, 2 * (InformationTheory.binaryKL ⟨q i, ⟨hq0 i, hq1 i⟩⟩
            ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩).toReal :=
          Finset.sum_le_sum fun i _ ↦ hpinsker i
      _ = 2 * ∑ i : V, (InformationTheory.binaryKL ⟨q i, ⟨hq0 i, hq1 i⟩⟩
            ⟨p i, ⟨(hp0 i).le, (hp1 i).le⟩⟩).toReal := by rw [← Finset.mul_sum]
      _ ≤ 2 * (μ.entropy f / c) := by
          rw [hent_div]
          exact mul_le_mul_of_nonneg_left hsubadd (by norm_num)
  have hres := mul_le_mul_of_nonneg_left hnorm_div hc_pos.le
  calc
    ‖spinCovMeasure μ f‖ ^ 2 / c = c * (‖spinCovMeasure μ f‖ ^ 2 / c ^ 2) := by
        field_simp [hc_pos.ne']
    _ ≤ c * (2 * (μ.entropy f / c)) := hres
    _ = 2 * μ.entropy f := by field_simp [hc_pos.ne']

/-- Coordinate weights of the conditional product measure $\mu_y$ under `J.PosSemidef`. -/
@[expose] def isingCondMargProb [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (i : V) : ℝ :=
  Real.exp (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i) /
    (2 * Real.cosh (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i))

/-- Strict interior membership `0 < isingCondMargProb J h y i < 1`. -/
theorem isingCondMargProb_pos [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (i : V) : 0 < isingCondMargProb J h y i :=
  div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))

/-- Strict upper bound `isingCondMargProb J h y i < 1`. -/
theorem isingCondMargProb_lt_one [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (i : V) : isingCondMargProb J h y i < 1 := by
  have hsub : 1 - isingCondMargProb J h y i =
      Real.exp (-(h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i)) /
        (2 * Real.cosh (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i)) := by
    rw [isingCondMargProb, Real.cosh_eq]
    have hc : 0 < Real.exp (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i) +
        Real.exp (-(h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i)) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    field_simp [hc.ne']
    ring
  have hpos : 0 < 1 - isingCondMargProb J h y i := by
    rw [hsub]
    exact div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))
  linarith

/-- Identification `isingCondMeasure J h y = prodSpinMeasure (isingCondMargProb J h y)` whenever
$J \succeq 0$. -/
theorem isingCondMeasure_eq_prodSpinMeasure [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.PosSemidef) (h : V → ℝ) (y : EuclideanSpace ℝ V) :
    isingCondMeasure J h y = prodSpinMeasure (isingCondMargProb J h y) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [isingCondMeasure_singleton, prodSpinMeasure_singleton]
  congr 1
  rw [isingCondProb_eq_prod hJ, prodSpinProb]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hσi : σ i
  · rw [ite_eq_right Bool.false_ne_true, isingSpin_false, mul_neg_one, isingCondMargProb,
      Real.cosh_eq]
    have hc : 0 < Real.exp (h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i) +
        Real.exp (-(h i + Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J) y i)) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    field_simp [hc.ne']
    ring
  · simp [isingCondMargProb]

/-- Lemma 6(i)(a): strict positivity $g(y) > 0$ for every $y \in \mathbb{R}^V$ when
$J \succeq 0$, $f \ge 0$, and $\mathbb{E}_\mu[f] > 0$. -/
theorem isingCondExpect_pos [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.PosSemidef) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h)
    (y : EuclideanSpace ℝ V) : 0 < isingCondExpect J h f y := by
  have hne : ∃ σ₀ : V → Bool, 0 < f σ₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : f = 0 := funext fun σ ↦ le_antisymm (hnot σ) (hf σ)
    rw [hzero] at hf_pos
    simp at hf_pos
  obtain ⟨σ₀, hσ₀⟩ := hne
  have _ := hJ
  have hterm : isingCondProb J h y σ₀ * f σ₀ ≤ isingCondExpect J h f y :=
    Finset.single_le_sum (fun σ _ ↦ mul_nonneg (isingCondProb_nonneg J h y σ) (hf σ))
      (Finset.mem_univ σ₀)
  exact lt_of_lt_of_le (mul_pos (isingCondProb_pos J h y σ₀) hσ₀) hterm

/-- Lemma 6(i)(b): smoothness $\psi = \sqrt{g} \in C^\infty(\mathbb{R}^V, \mathbb{R})$. -/
theorem contDiff_sqrt_isingCondExpect [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (h : V → ℝ) {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h) :
    ContDiff ℝ ∞ fun y ↦ Real.sqrt (isingCondExpect J h f y) :=
  (contDiff_isingCondExpect hJ h f).sqrt fun y ↦ (isingCondExpect_pos hJ h hf hf_pos y).ne'

/-- Lemma 6(i)(c): pointwise upper bound $\sqrt{g(y)} \le \sqrt{M}$ when $f \le M$. -/
theorem sqrt_isingCondExpect_le [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ)
    {f : (V → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, f σ ≤ M) (y : EuclideanSpace ℝ V) :
    Real.sqrt (isingCondExpect J h f y) ≤ Real.sqrt M :=
  Real.sqrt_le_sqrt (isingCondExpect_le_of_le J h hM y)

/-- Lemma 6(ii)(a): Fréchet derivative $\nabla g(y) = S\,\mathrm{Cov}_{\mu_y}(f, X)$. -/
theorem fderiv_isingCondExpect_eq [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (h : V → ℝ) (f : (V → Bool) → ℝ) (y : EuclideanSpace ℝ V) :
    fderiv ℝ (isingCondExpect J h f) y =
      (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
          (spinCovMeasure (isingCondMeasure J h y) f)) := by
  set S := isingCouplingSqrt J
  set TS : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let u : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun z ↦ WithLp.toLp 2 h + TS z
  let w : (V → Bool) → EuclideanSpace ℝ V → ℝ := fun τ z ↦ Real.exp ⟪u z, isingSpinVec τ⟫_ℝ
  let N : EuclideanSpace ℝ V → ℝ := fun z ↦ ∑ τ : V → Bool, f τ * w τ z
  let D : EuclideanSpace ℝ V → ℝ := fun z ↦ ∑ τ : V → Bool, w τ z
  have hg_eq : isingCondExpect J h f = fun z ↦ N z * (D z)⁻¹ := by
    ext z
    simp only [isingCondExpect_def, isingCondProb_eq_exp_div_sum hJ h z, N, D, w, u, div_eq_mul_inv,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  have hw_deriv : ∀ τ : V → Bool, HasFDerivAt (w τ)
      (w τ y • (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
        (TS (isingSpinVec τ))) y := fun τ ↦ by
    have hu : HasFDerivAt u TS y := TS.hasFDerivAt.const_add (WithLp.toLp 2 h)
    have hinn : HasFDerivAt (fun z ↦ ⟪u z, isingSpinVec τ⟫_ℝ)
        ((innerSL ℝ (isingSpinVec τ)).comp TS) y := by
      have hinn_pt : ∀ z, ⟪u z, isingSpinVec τ⟫_ℝ = ⟪isingSpinVec τ, u z⟫_ℝ :=
        fun z ↦ real_inner_comm _ _
      simp_rw [hinn_pt]
      exact ((innerSL ℝ (isingSpinVec τ)).hasFDerivAt).comp y hu
    have hexp := (Real.hasDerivAt_exp ⟪u y, isingSpinVec τ⟫_ℝ).comp_hasFDerivAt y hinn
    refine hexp.congr_fderiv ?_
    ext v
    have hT_symm : ∀ a b : EuclideanSpace ℝ V, ⟪TS a, b⟫_ℝ = ⟪a, TS b⟫_ℝ := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change b.ofLp ⬝ᵥ (S *ᵥ a.ofLp) = (S *ᵥ b.ofLp) ⬝ᵥ a.ofLp
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_isingCouplingSqrt J]
    change w τ y * (innerSL ℝ (isingSpinVec τ)) (TS v) =
      w τ y * (innerSL ℝ (TS (isingSpinVec τ))) v
    rw [innerSL_apply_apply, innerSL_apply_apply, hT_symm (isingSpinVec τ) v]
  let dN : EuclideanSpace ℝ V →L[ℝ] ℝ :=
    ∑ τ : V → Bool, (f τ * w τ y) •
      (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ) (TS (isingSpinVec τ))
  let dD : EuclideanSpace ℝ V →L[ℝ] ℝ :=
    ∑ τ : V → Bool, w τ y •
      (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ) (TS (isingSpinVec τ))
  have hN_deriv : HasFDerivAt N dN y := by
    have hsum : HasFDerivAt N (∑ τ : V → Bool, f τ • (w τ y •
        (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
          (TS (isingSpinVec τ)))) y :=
      HasFDerivAt.fun_sum fun τ _ ↦ (hw_deriv τ).const_mul (f τ)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [dN, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, mul_assoc]
  have hD_deriv : HasFDerivAt D dD y :=
    HasFDerivAt.fun_sum fun τ _ ↦ hw_deriv τ
  have hD_pos : 0 < D y := Finset.sum_pos (fun τ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hDinv_deriv : HasFDerivAt (fun z ↦ (D z)⁻¹) (-(D y ^ 2)⁻¹ • dD) y :=
    (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt y hD_deriv
  have hq := hN_deriv.fun_mul hDinv_deriv
  rw [hg_eq, hq.fderiv]
  ext v
  have hμ : ∀ τ : V → Bool, isingCondProb J h y τ = w τ y / D y := fun τ ↦ by
    simpa [D, w, u, TS, S] using isingCondProb_eq_exp_div_sum hJ h y τ
  have hg_y : isingCondExpect J h f y = N y / D y := by
    rw [congrFun hg_eq y, div_eq_mul_inv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hterm1 : (D y)⁻¹ * dN v =
      ∑ τ : V → Bool, isingCondProb J h y τ * f τ * ⟪TS (isingSpinVec τ), v⟫_ℝ := by
    simp only [dN, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hμ τ, innerSL_apply_apply]
    ring
  have hterm2 : N y * (-(D y ^ 2)⁻¹ * dD v) =
      -(∑ τ : V → Bool, isingCondProb J h y τ * f τ *
        ⟪TS (spinMeanMeasure (isingCondMeasure J h y)), v⟫_ℝ) := by
    have hmean_sum : (D y)⁻¹ * dD v = ⟪TS (spinMeanMeasure (isingCondMeasure J h y)), v⟫_ℝ := by
      simp only [dD, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [spinMeanMeasure_isingCondMeasure_eq_sum, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hμ τ, innerSL_apply_apply, map_smul, real_inner_smul_left]
      ring
    have hcoeff : N y * (-(D y ^ 2)⁻¹ * dD v) = -(isingCondExpect J h f y * ((D y)⁻¹ * dD v)) := by
      rw [hg_y]
      field_simp [hD_pos.ne']
    rw [hcoeff, hmean_sum, isingCondExpect_def, Finset.sum_mul]
  rw [add_comm, hterm1, hterm2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    spinCovMeasure_isingCondMeasure_eq_sum, map_sum, innerSL_apply_apply, sum_inner]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, map_sub, real_inner_smul_left, inner_sub_left]
  ring

/-- Lemma 6(ii)(b): Fréchet derivative of $\psi = \sqrt{g}$:
$D\psi(y) = \frac{1}{2\sqrt{g(y)}} D g(y)$. -/
theorem fderiv_sqrt_isingCondExpect_eq [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    (h : V → ℝ) {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h)
    (y : EuclideanSpace ℝ V) :
    fderiv ℝ (fun z ↦ Real.sqrt (isingCondExpect J h f z)) y =
      (1 / (2 * Real.sqrt (isingCondExpect J h f y))) •
        (innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
            (spinCovMeasure (isingCondMeasure J h y) f)) := by
  have hg_diff : DifferentiableAt ℝ (isingCondExpect J h f) y :=
    (contDiff_isingCondExpect hJ h f).differentiable (by simp) y
  have hg_pos : 0 < isingCondExpect J h f y := isingCondExpect_pos hJ h hf hf_pos y
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (isingCondExpect J h f y)))
      (isingCondExpect J h f y) := by
    simpa [one_div] using (hasDerivAt_id (isingCondExpect J h f y)).sqrt hg_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt y hg_diff.hasFDerivAt
  rw [show (fun z ↦ Real.sqrt (isingCondExpect J h f z)) = Real.sqrt ∘ isingCondExpect J h f
      from rfl, hcomp.fderiv, fderiv_isingCondExpect_eq hJ h f y]

private lemma norm_innerSL_le (w : EuclideanSpace ℝ V) :
    ‖(innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ) w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_real_inner_le_norm w v

/-- Lemma 6(iii): uniform gradient bound $\|\nabla\psi(y)\|_2 \le \sqrt{(1-\delta) n M_f}$ when
$0 \preceq J \preceq (1-\delta) I_V$ with $\delta \in (0, 1]$ and $f \le M_f$. -/
theorem norm_fderiv_sqrt_isingCondExpect_le [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h)
    {M : ℝ} (hM : ∀ σ, f σ ≤ M) (y : EuclideanSpace ℝ V) :
    ‖fderiv ℝ (fun z ↦ Real.sqrt (isingCondExpect J h f z)) y‖ ≤
      Real.sqrt ((1 - δ) * (Fintype.card V : ℝ) * M) := by
  rw [fderiv_sqrt_isingCondExpect_eq hJ h hf hf_pos y, norm_smul]
  have hg_pos : 0 < isingCondExpect J h f y := isingCondExpect_pos hJ h hf hf_pos y
  have hnorm_smul : ‖1 / (2 * Real.sqrt (isingCondExpect J h f y))‖ =
      1 / (2 * Real.sqrt (isingCondExpect J h f y)) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hS_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
      (spinCovMeasure (isingCondMeasure J h y) f)‖ ≤
      2 * Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * isingCondExpect J h f y := by
    have hmean_bd : ∀ i : V, |spinMeanMeasure (isingCondMeasure J h y) i| ≤ 1 := fun i ↦ by
      rw [spinMeanMeasure_apply, integral_isingCondMeasure]
      calc
        |∑ σ : V → Bool, isingCondProb J h y σ * isingSpin (σ i)|
          ≤ ∑ σ : V → Bool, |isingCondProb J h y σ * isingSpin (σ i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ σ : V → Bool, isingCondProb J h y σ := Finset.sum_congr rfl fun σ _ ↦ by
            rw [abs_mul, abs_of_nonneg (isingCondProb_nonneg J h y σ), abs_isingSpin, mul_one]
        _ = 1 := sum_isingCondProb J h y
    have hdiff_norm : ∀ σ : V → Bool,
        ‖isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y)‖ ≤
          2 * Real.sqrt (Fintype.card V : ℝ) := fun σ ↦ by
      have hsq : ‖isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y)‖ ^ 2 ≤
          4 * (Fintype.card V : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          ∑ i : V, ((isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y)) i) ^ 2
            ≤ ∑ _i : V, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ ?_
          _ = 4 * (Fintype.card V : ℝ) := by simp [mul_comm]
        rw [PiLp.sub_apply, isingSpinVec_apply, ← sq_abs]
        have habs : |isingSpin (σ i) - spinMeanMeasure (isingCondMeasure J h y) i| ≤ 2 := by
          have := abs_sub (isingSpin (σ i)) (spinMeanMeasure (isingCondMeasure J h y) i)
          linarith [abs_isingSpin (σ i), hmean_bd i]
        nlinarith [abs_nonneg (isingSpin (σ i) - spinMeanMeasure (isingCondMeasure J h y) i)]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [show (4 : ℝ) * (Fintype.card V : ℝ) = 2 ^ 2 * (Fintype.card V : ℝ) by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hcov_norm : ‖spinCovMeasure (isingCondMeasure J h y) f‖ ≤
        2 * Real.sqrt (Fintype.card V : ℝ) * isingCondExpect J h f y := by
      rw [spinCovMeasure_isingCondMeasure_eq_sum]
      calc
        ‖∑ σ : V → Bool, (isingCondProb J h y σ * f σ) •
            (isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y))‖
          ≤ ∑ σ : V → Bool, ‖(isingCondProb J h y σ * f σ) •
              (isingSpinVec σ - spinMeanMeasure (isingCondMeasure J h y))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ σ : V → Bool, (isingCondProb J h y σ * f σ) *
              (2 * Real.sqrt (Fintype.card V : ℝ)) := Finset.sum_le_sum fun σ _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (isingCondProb_nonneg J h y σ) (hf σ))]
            exact mul_le_mul_of_nonneg_left (hdiff_norm σ)
              (mul_nonneg (isingCondProb_nonneg J h y σ) (hf σ))
        _ = 2 * Real.sqrt (Fintype.card V : ℝ) * isingCondExpect J h f y := by
            rw [← Finset.sum_mul, ← isingCondExpect_def, mul_comm]
    have hS_sq := norm_toEuclideanCLM_isingCouplingSqrt_sq_le hJ hJ_ub
      (spinCovMeasure (isingCondMeasure J h y) f)
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hS_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
        (spinCovMeasure (isingCondMeasure J h y) f)‖ ≤
        Real.sqrt (1 - δ) * ‖spinCovMeasure (isingCondMeasure J h y) f‖ := by
      have hsq := Real.sqrt_le_sqrt hS_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h1δ, Real.sqrt_sq (norm_nonneg _)] at hsq
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
          (spinCovMeasure (isingCondMeasure J h y) f)‖
        ≤ Real.sqrt (1 - δ) * ‖spinCovMeasure (isingCondMeasure J h y) f‖ := hS_le
      _ ≤ Real.sqrt (1 - δ) *
          (2 * Real.sqrt (Fintype.card V : ℝ) * isingCondExpect J h f y) :=
          mul_le_mul_of_nonneg_left hcov_norm (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * isingCondExpect J h f y := by
          rw [Real.sqrt_mul h1δ]; ring
  have hg_le : isingCondExpect J h f y ≤ M := isingCondExpect_le_of_le J h hM y
  calc
    ‖1 / (2 * Real.sqrt (isingCondExpect J h f y))‖ *
        ‖(innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
            (spinCovMeasure (isingCondMeasure J h y) f))‖
      ≤ (1 / (2 * Real.sqrt (isingCondExpect J h f y))) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
            (spinCovMeasure (isingCondMeasure J h y) f)‖ := by
          rw [hnorm_smul]
          exact mul_le_mul_of_nonneg_left (norm_innerSL_le _) (by positivity)
    _ ≤ (1 / (2 * Real.sqrt (isingCondExpect J h f y))) *
          (2 * Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * isingCondExpect J h f y) :=
          mul_le_mul_of_nonneg_left hS_norm (by positivity)
    _ = Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * Real.sqrt (isingCondExpect J h f y) := by
        have hsqrt_pos : 0 < Real.sqrt (isingCondExpect J h f y) := Real.sqrt_pos.mpr hg_pos
        calc
          (1 / (2 * Real.sqrt (isingCondExpect J h f y))) *
              (2 * Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * isingCondExpect J h f y)
            = Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) *
                (isingCondExpect J h f y / Real.sqrt (isingCondExpect J h f y)) := by ring
          _ = Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) *
                Real.sqrt (isingCondExpect J h f y) := by
              congr 1
              rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hg_pos.le]
    _ ≤ Real.sqrt ((1 - δ) * (Fintype.card V : ℝ)) * Real.sqrt M :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 - δ) * (Fintype.card V : ℝ) * M) :=
        (Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hδ1) (Nat.cast_nonneg _)) M).symm

/-- Lemma 6(iv): pointwise gradient–entropy bound
$\|\nabla\psi(y)\|_2^2 \le \frac{1 - \delta}{2} \mathrm{Ent}_{\mu_y}(f)$. -/
theorem norm_fderiv_sqrt_isingCondExpect_sq_le [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.PosSemidef) {δ : ℝ} (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ))
    (h : V → ℝ) {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h)
    (y : EuclideanSpace ℝ V) :
    ‖fderiv ℝ (fun z ↦ Real.sqrt (isingCondExpect J h f z)) y‖ ^ 2 ≤
      ((1 - δ) / 2) * (isingCondMeasure J h y).entropy f := by
  have hg_pos : 0 < isingCondExpect J h f y := isingCondExpect_pos hJ h hf hf_pos y
  have hprod := isingCondMeasure_eq_prodSpinMeasure hJ h y
  have hp0 : ∀ i, 0 < isingCondMargProb J h y i := isingCondMargProb_pos J h y
  have hp1 : ∀ i, isingCondMargProb J h y i < 1 := isingCondMargProb_lt_one J h y
  have hpinsker := norm_spinCovMeasure_sq_div_le_two_mul_entropy_prodSpinMeasure hp0 hp1 hf
    (by rwa [← hprod, ← isingCondExpect_eq_integral])
  rw [← hprod, ← isingCondExpect_eq_integral] at hpinsker
  have hS_sq := norm_toEuclideanCLM_isingCouplingSqrt_sq_le hJ hJ_ub
    (spinCovMeasure (isingCondMeasure J h y) f)
  rw [fderiv_sqrt_isingCondExpect_eq hJ h hf hf_pos y, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    (1 / (2 * Real.sqrt (isingCondExpect J h f y)) *
        ‖(innerSL ℝ : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V →L[ℝ] ℝ)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
            (spinCovMeasure (isingCondMeasure J h y) f))‖) ^ 2
      ≤ (1 / (2 * Real.sqrt (isingCondExpect J h f y)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
            (spinCovMeasure (isingCondMeasure J h y) f)‖) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_left (norm_innerSL_le _) (by positivity)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (isingCouplingSqrt J)
          (spinCovMeasure (isingCondMeasure J h y) f)‖ ^ 2 / (4 * isingCondExpect J h f y) := by
        rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hg_pos.le]
        ring
    _ ≤ ((1 - δ) * ‖spinCovMeasure (isingCondMeasure J h y) f‖ ^ 2) /
          (4 * isingCondExpect J h f y) :=
        div_le_div_of_nonneg_right hS_sq (by positivity)
    _ = ((1 - δ) / 4) *
          (‖spinCovMeasure (isingCondMeasure J h y) f‖ ^ 2 / isingCondExpect J h f y) := by ring
    _ ≤ ((1 - δ) / 4) * (2 * (isingCondMeasure J h y).entropy f) :=
        mul_le_mul_of_nonneg_left hpinsker (by positivity)
    _ = ((1 - δ) / 2) * (isingCondMeasure J h y).entropy f := by ring

end PinskerAndGradientBound

/-! ### 4. Main Entropy Contraction, KL Contraction, MLSI, and Shift Reduction -/

section MainContractionAndMLSI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 7 (Chen–Eldan 2022)**: Entropy contraction
$\mathrm{Ent}_\mu(P f) \le (1 - \delta)\,\mathrm{Ent}_\mu(f)$ for the Ising proximal sampler /
restricted Gaussian dynamics whenever $0 \preceq J \preceq (1 - \delta) I_V$ with
$\delta \in (0, 1]$ and $f \ge 0$. -/
theorem entropy_isingProximalOp_le_mul {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    (isingGibbsMeasure 1 J h).entropy (isingProximalOp J h f) ≤
      (1 - δ) * (isingGibbsMeasure 1 J h).entropy f := by
  by_cases hf_pos : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h
  · let g := isingCondExpect J h f
    let ψ : EuclideanSpace ℝ V → ℝ := fun y ↦ Real.sqrt (g y)
    let M : ℝ := Finset.univ.sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ f
    have hM : ∀ σ, f σ ≤ M := fun σ ↦ Finset.le_sup' f (Finset.mem_univ σ)
    have hψ_c : ContDiff ℝ ∞ ψ := contDiff_sqrt_isingCondExpect hJ h hf hf_pos
    have hψ_bd : ∀ y, |ψ y| ≤ Real.sqrt M := fun y ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_isingCondExpect_le J h hM y
    have hgrad_bd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ Real.sqrt ((1 - δ) * (Fintype.card V : ℝ) * M) :=
      fun y ↦ norm_fderiv_sqrt_isingCondExpect_le hJ hδ1 hJ_ub h hf hf_pos hM y
    have hlsi := entropy_sq_le_isingYMeasure_of_bdd hJ hδ hJ_ub h hψ_c hψ_bd hgrad_bd
    have hψ2 : (fun y ↦ ψ y ^ 2) = g := funext fun y ↦
      Real.sq_sqrt (isingCondExpect_nonneg J h hf y)
    have hgrad_int :
        Integrable (fun y ↦ ‖fderiv ℝ ψ y‖ ^ 2) (isingYMeasure J h) :=
      (integrable_const _).mono'
        (((hψ_c.continuous_fderiv (by simp)).norm).pow 2).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd y) 2)
    have hent_int :
        Integrable (fun y ↦ ((1 - δ) / 2) * (isingCondMeasure J h y).entropy f)
          (isingYMeasure J h) :=
      (integrable_entropy_isingCondMeasure J h hf).const_mul ((1 - δ) / 2)
    have hint_le :
        (2 / δ) * ∫ y : EuclideanSpace ℝ V, ‖fderiv ℝ ψ y‖ ^ 2 ∂isingYMeasure J h ≤
          ((1 - δ) / δ) *
            ∫ y : EuclideanSpace ℝ V, (isingCondMeasure J h y).entropy f ∂isingYMeasure J h := by
      have hmono := integral_mono hgrad_int hent_int fun y ↦
        norm_fderiv_sqrt_isingCondExpect_sq_le hJ hδ1 hJ_ub h hf hf_pos y
      rw [integral_const_mul] at hmono
      calc
        (2 / δ) * ∫ y : EuclideanSpace ℝ V, ‖fderiv ℝ ψ y‖ ^ 2 ∂isingYMeasure J h
          ≤ (2 / δ) * (((1 - δ) / 2) *
              ∫ y : EuclideanSpace ℝ V, (isingCondMeasure J h y).entropy f ∂isingYMeasure J h) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = ((1 - δ) / δ) *
              ∫ y : EuclideanSpace ℝ V, (isingCondMeasure J h y).entropy f ∂isingYMeasure J h := by
            ring
    rw [hψ2] at hlsi
    have hcomb := hlsi.trans hint_le
    have htot : ∫ y : EuclideanSpace ℝ V, (isingCondMeasure J h y).entropy f ∂isingYMeasure J h =
        (isingGibbsMeasure 1 J h).entropy f - (isingYMeasure J h).entropy g := by
      linarith [entropy_isingGibbsMeasure_eq_add J h hf]
    rw [htot] at hcomb
    have hmulδ := mul_le_mul_of_nonneg_left hcomb hδ.le
    have hg_le : (isingYMeasure J h).entropy g ≤
        (1 - δ) * (isingGibbsMeasure 1 J h).entropy f := by
      have hlhs : δ * (isingYMeasure J h).entropy g ≤
          (1 - δ) * ((isingGibbsMeasure 1 J h).entropy f - (isingYMeasure J h).entropy g) := by
        calc
          δ * (isingYMeasure J h).entropy g
            ≤ δ * (((1 - δ) / δ) *
                ((isingGibbsMeasure 1 J h).entropy f - (isingYMeasure J h).entropy g)) := hmulδ
          _ = (1 - δ) * ((isingGibbsMeasure 1 J h).entropy f -
                (isingYMeasure J h).entropy g) := by
              field_simp [hδ.ne']
      linarith
    exact (entropy_isingProximalOp_le J h hf).trans hg_le
  · have hzero : f = 0 := by
      by_contra hne
      have hpos_int : 0 < ∫ σ : V → Bool, f σ ∂isingGibbsMeasure 1 J h := by
        rw [integral_fintype Integrable.of_finite]
        have hex : ∃ σ, f σ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨σ₀, hσ₀⟩ := hex
        have hle := Finset.single_le_sum (fun σ _ ↦ mul_nonneg (isingGibbsVec_nonneg 1 J h σ)
          (hf σ)) (Finset.mem_univ σ₀)
        simp only [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]
        exact lt_of_lt_of_le (mul_pos (isingGibbsVec_pos 1 J h σ₀)
          (lt_of_le_of_ne (hf σ₀) hσ₀.symm)) hle
      exact hf_pos hpos_int
    have hPop : isingProximalOp J h f = 0 := by
      ext σ; simp [isingProximalOp_def, hzero]
    rw [hPop, hzero, show (0 : (V → Bool) → ℝ) = fun _ ↦ 0 from rfl,
      Measure.entropy_zero, mul_zero]

omit [DecidableEq V] in
private lemma isingGibbsMeasure_absolutelyContinuous (J : Matrix V V ℝ) (h : V → ℝ)
    (ν : Measure (V → Bool)) :
    ν ≪ isingGibbsMeasure 1 J h := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  by_contra hνs
  have hne : s.Nonempty := by
    by_contra hsemp
    rw [Set.not_nonempty_iff_eq_empty.mp hsemp] at hνs
    exact hνs measure_empty
  obtain ⟨σ, hσ⟩ := hne
  have hlt : 0 < isingGibbsMeasure 1 J h s := by
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hσ))
    rw [isingGibbsMeasure_singleton, ← isingGibbsVec_def, ENNReal.ofReal_pos]
    exact isingGibbsVec_pos 1 J h σ
  exact hlt.ne' hμs

private lemma comp_isingProximalKernel_eq_withDensity (J : Matrix V V ℝ) (h : V → ℝ)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    let f : (V → Bool) → ℝ := fun σ ↦ ν.real {σ} / isingGibbsVec 1 J h σ
    ν = (isingGibbsMeasure 1 J h).withDensity (fun σ ↦ ENNReal.ofReal (f σ)) ∧
      isingProximalKernel J h ∘ₘ ν =
        (isingGibbsMeasure 1 J h).withDensity
          (fun σ' ↦ ENNReal.ofReal (isingProximalOp J h f σ')) := by
  intro f
  have hf_nn : ∀ σ, 0 ≤ f σ := fun σ ↦
    div_nonneg ENNReal.toReal_nonneg (isingGibbsVec_pos 1 J h σ).le
  have hν_eq : ν = (isingGibbsMeasure 1 J h).withDensity fun σ ↦ ENNReal.ofReal (f σ) := by
    refine Measure.ext_of_singleton fun σ ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton σ), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
      isingGibbsMeasure_singleton, ← isingGibbsVec_def]
    simp only [f]
    rw [← ENNReal.ofReal_mul (hf_nn σ), div_mul_cancel₀ _ (isingGibbsVec_pos 1 J h σ).ne',
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν {σ})]
  refine ⟨hν_eq, Measure.ext_of_singleton fun σ' ↦ ?_⟩
  rw [Measure.bind_apply (measurableSet_singleton σ') (isingProximalKernel J h).aemeasurable,
    lintegral_fintype, withDensity_apply _ (measurableSet_singleton σ'), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    isingGibbsMeasure_singleton, ← isingGibbsVec_def]
  rw [← ENNReal.ofReal_mul (isingGibbsVec_nonneg 1 J h σ'), isingProximalOp_def, Finset.mul_sum]
  have hrhs_eq : (∑ σ : V → Bool, isingGibbsVec 1 J h σ' *
      (isingProximalTransProb J h σ' σ * f σ)) =
      ∑ σ : V → Bool, ν.real {σ} * isingProximalTransProb J h σ σ' := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_assoc, ← isingProximalTransProb_reversible J h σ σ', mul_right_comm,
      mul_comm (isingGibbsVec 1 J h σ) (f σ),
      div_mul_cancel₀ _ (isingGibbsVec_pos 1 J h σ).ne']
  have hlhs_eq : (∑ σ : V → Bool, isingProximalKernel J h σ {σ'} * ν {σ}) =
      ENNReal.ofReal (∑ σ : V → Bool, ν.real {σ} * isingProximalTransProb J h σ σ') := by
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
      mul_nonneg (show 0 ≤ ν.real {σ} from ENNReal.toReal_nonneg)
        (isingProximalTransProb_nonneg J h σ σ')]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [isingProximalKernel_apply_singleton, mul_comm]
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν {σ}),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rfl
  rw [hlhs_eq, hrhs_eq]

/-- Corollary 8(i): `isingProximalKernel J h` satisfies relative-entropy contraction at rate `δ`
with respect to `isingGibbsMeasure 1 J h`. -/
theorem satisfiesEntropyContraction_isingProximalKernel {J : Matrix V V ℝ} (hJ : J.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ))
    (h : V → ℝ) :
    (isingProximalKernel J h).SatisfiesEntropyContraction (isingGibbsMeasure 1 J h) δ := by
  intro ν _ _
  let μ := isingGibbsMeasure 1 J h
  let f : (V → Bool) → ℝ := fun σ ↦ ν.real {σ} / isingGibbsVec 1 J h σ
  have hf_nn : ∀ σ, 0 ≤ f σ := fun σ ↦
    div_nonneg ENNReal.toReal_nonneg (isingGibbsVec_pos 1 J h σ).le
  have h1 : ∫ σ : V → Bool, f σ ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite]
    have hsum : ∑ σ : V → Bool, μ.real {σ} • f σ = ∑ σ : V → Bool, ν.real {σ} :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec,
          mul_div_cancel₀ _ (isingGibbsVec_pos 1 J h σ).ne']
    have hprob : (∑ σ : V → Bool, ν.real {σ}) = ν.real Set.univ := by
      have huniv : (Set.univ : Set (V → Bool)) =
          ⋃ σ ∈ (Finset.univ : Finset (V → Bool)), {σ} := by ext σ; simp
      rw [huniv, measureReal_biUnion_finset (by intro a _ b _ hab; simp [hab])
        fun σ _ ↦ measurableSet_singleton σ]
    rw [hsum, hprob, probReal_univ]
  have hP1 : ∫ σ : V → Bool, isingProximalOp J h f σ ∂μ = 1 := by
    rw [integral_isingProximalOp_isingGibbsMeasure, h1]
  obtain ⟨hν_wd, hPν_wd⟩ := comp_isingProximalKernel_eq_withDensity J h ν
  have hkl_ν : InformationTheory.klDiv ν μ = ENNReal.ofReal (μ.entropy f) := by
    conv_lhs => rw [hν_wd]
    exact Measure.klDiv_withDensity_eq_ofReal_entropy (ae_of_all _ hf_nn) Integrable.of_finite
      Integrable.of_finite h1
  have hkl_Pν : InformationTheory.klDiv (isingProximalKernel J h ∘ₘ ν) μ =
      ENNReal.ofReal (μ.entropy (isingProximalOp J h f)) := by
    conv_lhs => rw [hPν_wd]
    exact Measure.klDiv_withDensity_eq_ofReal_entropy
      (ae_of_all _ fun σ ↦ Finset.sum_nonneg fun σ' _ ↦
        mul_nonneg (isingProximalTransProb_nonneg J h σ σ') (hf_nn σ'))
      Integrable.of_finite Integrable.of_finite hP1
  rw [(isingProximalKernel_invariant J h).def, hkl_Pν, hkl_ν,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1)]
  exact ENNReal.ofReal_le_ofReal (entropy_isingProximalOp_le_mul hJ hδ hδ1 hJ_ub h hf_nn)

/-- Corollary 8(ii): multi-step relative-entropy decay
$D_{\mathrm{KL}}(\nu P^t \Vert \mu) \le (1 - \delta)^t D_{\mathrm{KL}}(\nu \Vert \mu)$ for any
probability measure $\nu$ on `V → Bool`. -/
theorem klDiv_pow_isingProximalKernel_le {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    (t : ℕ) (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    InformationTheory.klDiv (((isingProximalKernel J h) ^ t) ∘ₘ ν) (isingGibbsMeasure 1 J h) ≤
      ENNReal.ofReal ((1 - δ) ^ t) * InformationTheory.klDiv ν (isingGibbsMeasure 1 J h) :=
  (satisfiesEntropyContraction_isingProximalKernel hJ hδ hδ1 hJ_ub h).pow
    (isingProximalKernel_invariant J h) hδ1 t ν (isingGibbsMeasure_absolutelyContinuous J h ν)

omit [DecidableEq V] in
private lemma klDiv_isingGibbsMeasure_ne_top (J : Matrix V V ℝ) (h : V → ℝ)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (isingGibbsMeasure 1 J h) ≠ ⊤ := by
  classical
  let μ := isingGibbsMeasure 1 J h
  let f : (V → Bool) → ℝ := fun σ ↦ ν.real {σ} / isingGibbsVec 1 J h σ
  have hf_nn : ∀ σ, 0 ≤ f σ := fun σ ↦
    div_nonneg ENNReal.toReal_nonneg (isingGibbsVec_pos 1 J h σ).le
  have h1 : ∫ σ : V → Bool, f σ ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite]
    have hsum : ∑ σ : V → Bool, μ.real {σ} • f σ = ∑ σ : V → Bool, ν.real {σ} :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec,
          mul_div_cancel₀ _ (isingGibbsVec_pos 1 J h σ).ne']
    have hprob : (∑ σ : V → Bool, ν.real {σ}) = ν.real Set.univ := by
      have huniv : (Set.univ : Set (V → Bool)) =
          ⋃ σ ∈ (Finset.univ : Finset (V → Bool)), {σ} := by ext σ; simp
      rw [huniv, measureReal_biUnion_finset (by intro a _ b _ hab; simp [hab])
        fun σ _ ↦ measurableSet_singleton σ]
    rw [hsum, hprob, probReal_univ]
  have hν_wd := (comp_isingProximalKernel_eq_withDensity J h ν).1
  rw [show InformationTheory.klDiv ν μ = ENNReal.ofReal (μ.entropy f) from by
    conv_lhs => rw [hν_wd]
    exact Measure.klDiv_withDensity_eq_ofReal_entropy (ae_of_all _ hf_nn) Integrable.of_finite
      Integrable.of_finite h1]
  exact ENNReal.ofReal_ne_top

/-- Corollary 8(iii): multi-step extended total-variation mixing bound via Pinsker's inequality. -/
theorem etvDist_pow_isingProximalKernel_le {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    (t : ℕ) (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    etvDist (((isingProximalKernel J h) ^ t) ∘ₘ ν) (isingGibbsMeasure 1 J h) ≤
      (2 * (ENNReal.ofReal ((1 - δ) ^ t) *
        InformationTheory.klDiv ν (isingGibbsMeasure 1 J h))) ^ ((2 : ℝ)⁻¹) := by
  rw [etvDist_comm]
  refine (PaperLib.InformationTheory.KullbackLeibler.pinsker_etvDist_le _ _).trans ?_
  exact ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left (klDiv_pow_isingProximalKernel_le hJ hδ hδ1 hJ_ub h t ν) zero_le)
    (by norm_num)

/-- Corollary 8(iv): multi-step total-variation mixing bound
$d_{\mathrm{TV}}(\nu P^t, \mu) \le \sqrt{2 (1 - \delta)^t D_{\mathrm{KL}}(\nu \Vert \mu)}$. -/
theorem tvDist_pow_isingProximalKernel_le {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    (t : ℕ) (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    tvDist (((isingProximalKernel J h) ^ t) ∘ₘ ν) (isingGibbsMeasure 1 J h) ≤
      Real.sqrt (2 * (1 - δ) ^ t *
        (InformationTheory.klDiv ν (isingGibbsMeasure 1 J h)).toReal) := by
  have hetv := etvDist_pow_isingProximalKernel_le hJ hδ hδ1 hJ_ub h t ν
  have hfin : 2 * (ENNReal.ofReal ((1 - δ) ^ t) *
      InformationTheory.klDiv ν (isingGibbsMeasure 1 J h)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (klDiv_isingGibbsMeasure_ne_top J h ν))
  have hrhs_ne : (2 * (ENNReal.ofReal ((1 - δ) ^ t) *
      InformationTheory.klDiv ν (isingGibbsMeasure 1 J h))) ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have htoReal := ENNReal.toReal_mono hrhs_ne hetv
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hδ1) t), ← mul_assoc,
    ← one_div, ← Real.sqrt_eq_rpow] at htoReal
  exact htoReal

/-- Discrete-time Dirichlet form $\mathcal{E}_P(f, g) = \frac{1}{2} \sum_{x, x'} \mu(x) P(x, x')
(f(x) - f(x'))(g(x) - g(x'))$. -/
@[expose] def isingProximalDirichletForm (J : Matrix V V ℝ) (h : V → ℝ)
    (f g : (V → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : V → Bool, ∑ σ' : V → Bool,
    isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ - f σ') * (g σ - g σ')

/-- Corollary 9(i): Dirichlet-form identity $\mathcal{E}_P(f, \log f) =
\langle (I - P) f, \log f \rangle_\mu$. -/
theorem isingProximalDirichletForm_eq_sub (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) :
    isingProximalDirichletForm J h f (fun σ ↦ Real.log (f σ)) =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (f σ - isingProximalOp J h f σ) * Real.log (f σ) := by
  have hswap : (∑ σ : V → Bool, ∑ σ' : V → Bool,
      isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
        (-f σ' * (Real.log (f σ) - Real.log (f σ')))) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool,
        isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
          (f σ * (Real.log (f σ) - Real.log (f σ'))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [isingProximalTransProb_reversible J h σ' σ]
    ring
  have hdir : isingProximalDirichletForm J h f (fun σ ↦ Real.log (f σ)) =
      ∑ σ : V → Bool, ∑ σ' : V → Bool,
        isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
          (f σ * (Real.log (f σ) - Real.log (f σ'))) := by
    rw [isingProximalDirichletForm]
    have hsplit : (∑ σ : V → Bool, ∑ σ' : V → Bool,
        isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
          (f σ - f σ') * (Real.log (f σ) - Real.log (f σ'))) =
        (∑ σ : V → Bool, ∑ σ' : V → Bool,
          isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
            (f σ * (Real.log (f σ) - Real.log (f σ')))) +
          (∑ σ : V → Bool, ∑ σ' : V → Bool,
            isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
              (-f σ' * (Real.log (f σ) - Real.log (f σ')))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by ring
    rw [hsplit, hswap, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
  rw [hdir]
  have hrhs1 : (∑ σ : V → Bool, ∑ σ' : V → Bool,
      isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ))) =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ * Real.log (f σ) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpt : (∑ σ' : V → Bool,
        isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ))) =
        (∑ σ' : V → Bool, isingProximalTransProb J h σ σ') *
          (isingGibbsVec 1 J h σ * f σ * Real.log (f σ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ' _ ↦ by ring
    rw [hpt, sum_isingProximalTransProb, one_mul]
  have hrhs2 : (∑ σ : V → Bool, ∑ σ' : V → Bool,
      isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ'))) =
      ∑ σ' : V → Bool, isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' * Real.log (f σ') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    simp_rw [isingProximalOp_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrev := isingProximalTransProb_reversible J h σ σ'
    calc
      isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ'))
        = (isingGibbsVec 1 J h σ' * isingProximalTransProb J h σ' σ) * f σ * Real.log (f σ') := by
          rw [hrev]; ring
      _ = isingGibbsVec 1 J h σ' * (isingProximalTransProb J h σ' σ * f σ) * Real.log (f σ') := by
          ring
  have hsub_sum : (∑ σ : V → Bool, ∑ σ' : V → Bool,
      isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' *
        (f σ * (Real.log (f σ) - Real.log (f σ')))) =
      (∑ σ : V → Bool, ∑ σ' : V → Bool,
        isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ))) -
        (∑ σ : V → Bool, ∑ σ' : V → Bool,
          isingGibbsVec 1 J h σ * isingProximalTransProb J h σ σ' * (f σ * Real.log (f σ'))) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by ring
  rw [hsub_sum, hrhs1, hrhs2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Corollary 9(ii): discrete-time modified log-Sobolev inequality
$\delta\,\mathrm{Ent}_\mu(f) \le \mathrm{Ent}_\mu(f) - \mathrm{Ent}_\mu(P f) \le
\mathcal{E}_P(f, \log f)$ for all strictly positive $f : \Omega_V \to (0, \infty)$. -/
theorem mlsi_isingProximal {J : Matrix V V ℝ} (hJ : J.PosSemidef) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ)) (h : V → ℝ)
    {f : (V → Bool) → ℝ} (hf : ∀ σ, 0 < f σ) :
    δ * (isingGibbsMeasure 1 J h).entropy f ≤
        (isingGibbsMeasure 1 J h).entropy f -
          (isingGibbsMeasure 1 J h).entropy (isingProximalOp J h f) ∧
      (isingGibbsMeasure 1 J h).entropy f -
          (isingGibbsMeasure 1 J h).entropy (isingProximalOp J h f) ≤
        isingProximalDirichletForm J h f (fun σ ↦ Real.log (f σ)) := by
  have h1 : δ * (isingGibbsMeasure 1 J h).entropy f ≤
      (isingGibbsMeasure 1 J h).entropy f -
        (isingGibbsMeasure 1 J h).entropy (isingProximalOp J h f) := by
    have hc := entropy_isingProximalOp_le_mul hJ hδ hδ1 hJ_ub h fun σ ↦ (hf σ).le
    linarith
  refine ⟨h1, ?_⟩
  rw [isingProximalDirichletForm_eq_sub]
  have hPf_pos : ∀ σ', 0 < isingProximalOp J h f σ' := fun σ' ↦ by
    refine Finset.sum_pos (fun σ _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (isingProximalTransProb_pos J h σ' σ) (hf σ)
  have hineq : ∀ σ', isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' * Real.log (f σ') ≤
      isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' * Real.log (isingProximalOp J h f σ') +
        isingGibbsVec 1 J h σ' * f σ' - isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' := by
    intro σ'
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf σ') (hPf_pos σ'))
    rw [Real.log_div (hf σ').ne' (hPf_pos σ').ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (mul_pos (isingGibbsVec_pos 1 J h σ') (hPf_pos σ')).le
    have hdiv : (isingGibbsVec 1 J h σ' * isingProximalOp J h f σ') *
        (f σ' / isingProximalOp J h f σ' - 1) =
        isingGibbsVec 1 J h σ' * f σ' - isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' := by
      field_simp [(hPf_pos σ').ne']
    linarith
  have hsum_le : (∑ σ' : V → Bool, isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' *
      Real.log (f σ')) ≤
      ∑ σ' : V → Bool, isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' *
        Real.log (isingProximalOp J h f σ') := by
    have hinv_sum : (∑ σ' : V → Bool, (isingGibbsVec 1 J h σ' * f σ' -
        isingGibbsVec 1 J h σ' * isingProximalOp J h f σ')) = 0 := by
      have hint_eq := integral_isingProximalOp_isingGibbsMeasure J h f
      simp only [integral_fintype Integrable.of_finite, smul_eq_mul,
        isingGibbsMeasure_real_singleton_eq_isingGibbsVec] at hint_eq
      rw [Finset.sum_sub_distrib, hint_eq, sub_self]
    calc
      ∑ σ' : V → Bool, isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' * Real.log (f σ')
        ≤ ∑ σ' : V → Bool, (isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' *
            Real.log (isingProximalOp J h f σ') +
            (isingGibbsVec 1 J h σ' * f σ' -
              isingGibbsVec 1 J h σ' * isingProximalOp J h f σ')) :=
          Finset.sum_le_sum fun σ' _ ↦ by linarith [hineq σ']
      _ = ∑ σ' : V → Bool, isingGibbsVec 1 J h σ' * isingProximalOp J h f σ' *
            Real.log (isingProximalOp J h f σ') := by
          rw [Finset.sum_add_distrib, hinv_sum, add_zero]
  have hint_f : ∫ σ : V → Bool, f σ * Real.log (f σ) ∂isingGibbsMeasure 1 J h =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ * Real.log (f σ) := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec, mul_assoc]
  have hint_Pf : ∫ σ : V → Bool, isingProximalOp J h f σ * Real.log (isingProximalOp J h f σ)
      ∂isingGibbsMeasure 1 J h =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * isingProximalOp J h f σ *
        Real.log (isingProximalOp J h f σ) := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [smul_eq_mul, isingGibbsMeasure_real_singleton_eq_isingGibbsVec, mul_assoc]
  rw [Measure.entropy_def, Measure.entropy_def, hint_f, hint_Pf,
    integral_isingProximalOp_isingGibbsMeasure]
  have hsub_eq : (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (f σ - isingProximalOp J h f σ) *
      Real.log (f σ)) =
      (∑ σ : V → Bool, isingGibbsVec 1 J h σ * f σ * Real.log (f σ)) -
        ∑ σ : V → Bool, isingGibbsVec 1 J h σ * isingProximalOp J h f σ * Real.log (f σ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hsub_eq]
  linarith

/-- Corollary 10(i): diagonal-shift invariance of the Ising Gibbs measure: subtracting a scalar
multiple of the identity leaves `isingGibbsMeasure 1 J₀ h` unchanged. -/
theorem isingGibbsMeasure_sub_smul_one_eq (J₀ : Matrix V V ℝ) (lamMin : ℝ) (h : V → ℝ) :
    isingGibbsMeasure 1 (J₀ - lamMin • (1 : Matrix V V ℝ)) h = isingGibbsMeasure 1 J₀ h := by
  let J := J₀ - lamMin • (1 : Matrix V V ℝ)
  have hweight : ∀ σ : V → Bool,
      isingBoltzmannWeight 1 J₀ h σ =
        Real.exp ((1 / 2 : ℝ) * lamMin * (Fintype.card V : ℝ)) *
          isingBoltzmannWeight 1 J h σ := fun σ ↦ by
    rw [isingBoltzmannWeight_one_eq_exp_inner, isingBoltzmannWeight_one_eq_exp_inner]
    have hinner : ⟪isingSpinVec σ, Matrix.toEuclideanCLM (𝕜 := ℝ) J₀ (isingSpinVec σ)⟫_ℝ =
        ⟪isingSpinVec σ, Matrix.toEuclideanCLM (𝕜 := ℝ) J (isingSpinVec σ)⟫_ℝ +
          lamMin * (Fintype.card V : ℝ) := by
      have hmat : J₀ = J + lamMin • (1 : Matrix V V ℝ) := by simp [J]
      rw [hmat, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_isingSpinVec_sq]
    rw [hinner, ← Real.exp_add]
    congr 1; ring
  have hpart : isingPartition 1 J₀ h =
      Real.exp ((1 / 2 : ℝ) * lamMin * (Fintype.card V : ℝ)) * isingPartition 1 J h := by
    rw [← sum_isingBoltzmannWeight_eq_isingPartition, ← sum_isingBoltzmannWeight_eq_isingPartition,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hweight σ
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [isingGibbsMeasure_singleton, isingGibbsMeasure_singleton, hweight σ, hpart]
  have hc_ne : Real.exp ((1 / 2 : ℝ) * lamMin * (Fintype.card V : ℝ)) ≠ 0 := Real.exp_ne_zero _
  rw [mul_div_mul_left _ _ hc_ne]

/-- Corollary 10(ii): diagonal-shift reduction for arbitrary symmetric couplings satisfying
$\lambda_{\min} I_V \preceq J_0 \preceq \lambda_{\max} I_V$ with
$\lambda_{\max} - \lambda_{\min} \le 1 - \delta$, $\delta \in (0, 1]$. -/
theorem entropy_isingProximalOp_shift_le {J₀ : Matrix V V ℝ} (hJ₀_sym : J₀.IsHermitian)
    {lamMin lamMax δ : ℝ} (hlo : lamMin • (1 : Matrix V V ℝ) ≤ J₀)
    (hhi : J₀ ≤ lamMax • (1 : Matrix V V ℝ)) (hgap : lamMax - lamMin ≤ 1 - δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : V → ℝ) :
    let J := J₀ - lamMin • (1 : Matrix V V ℝ)
    J.PosSemidef ∧ J ≤ (1 - δ) • (1 : Matrix V V ℝ) ∧
      ∀ (f : (V → Bool) → ℝ), (∀ σ, 0 ≤ f σ) →
        (isingGibbsMeasure 1 J₀ h).entropy (isingProximalOp J h f) ≤
          (1 - δ) * (isingGibbsMeasure 1 J₀ h).entropy f := by
  intro J
  have hJ_psd : J.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg]
    exact hlo
  have hJ_ub : J ≤ (1 - δ) • (1 : Matrix V V ℝ) := by
    have h1 : J ≤ (lamMax - lamMin) • (1 : Matrix V V ℝ) := by
      rw [sub_smul]
      exact sub_le_sub_right hhi _
    have h2 : (lamMax - lamMin) • (1 : Matrix V V ℝ) ≤ (1 - δ) • (1 : Matrix V V ℝ) :=
      smul_le_smul_of_nonneg_right hgap (Matrix.PosSemidef.one).nonneg
    exact h1.trans h2
  have _ := hJ₀_sym
  refine ⟨hJ_psd, hJ_ub, fun f hf ↦ ?_⟩
  rw [← isingGibbsMeasure_sub_smul_one_eq J₀ lamMin h]
  exact entropy_isingProximalOp_le_mul hJ_psd hδ hδ1 hJ_ub h hf

end MainContractionAndMLSI

/-! ### 5. Boundary Collapse and Coupled Two-Spin Witnesses -/

section BoundaryAndTwoSpinWitnesses

/-- Matrix square root of the zero coupling matrix is zero. -/
theorem isingCouplingSqrt_zero (V : Type*) [Fintype V] [DecidableEq V] :
    isingCouplingSqrt (0 : Matrix V V ℝ) = 0 := by
  rw [isingCouplingSqrt_def, CFC.sqrt_zero]

/-- Proposition 11(i)(a): when $J = 0$ ($\delta = 1$), the conditional distribution $\mu_y$ is
independent of $y$ and equals $\mu_{0, h}$. -/
theorem isingCondProb_zero {V : Type*} [Fintype V] [DecidableEq V] (h : V → ℝ)
    (y : EuclideanSpace ℝ V) (σ : V → Bool) :
    isingCondProb (0 : Matrix V V ℝ) h y σ = isingGibbsVec 1 (0 : Matrix V V ℝ) h σ := by
  rw [isingCondProb_eq_exp_div_sum Matrix.PosSemidef.zero, isingCouplingSqrt_zero, map_zero,
    zero_apply, add_zero]
  have hweight : ∀ τ : V → Bool,
      Real.exp ⟪WithLp.toLp 2 h, isingSpinVec τ⟫_ℝ =
        isingBoltzmannWeight 1 (0 : Matrix V V ℝ) h τ := fun τ ↦ by
    rw [isingBoltzmannWeight_one_eq_exp_inner, map_zero, zero_apply,
      inner_zero_right, mul_zero, zero_add]
  simp_rw [hweight, sum_isingBoltzmannWeight_eq_isingPartition, isingGibbsVec_def]

/-- Proposition 11(i)(b): when $J = 0$ ($\delta = 1$), the proximal sampler transition matrix
collapses to the exact target distribution $P(x, x') = \mu_{0, h}(x')$. -/
theorem isingProximalTransProb_zero {V : Type*} [Fintype V] [DecidableEq V] (h : V → ℝ)
    (σ σ' : V → Bool) :
    isingProximalTransProb (0 : Matrix V V ℝ) h σ σ' =
      isingGibbsVec 1 (0 : Matrix V V ℝ) h σ' := by
  rw [isingProximalTransProb_def]
  simp_rw [isingCondProb_zero]
  rw [integral_mul_const, integral_isingForwardDensity, one_mul]

/-- Proposition 11(i)(c): boundary case $\delta = 1$, $J = 0$: $\mathrm{Ent}_{\mu_{0, h}}(P f) = 0$
for every $f : \Omega_V \to [0, \infty)$. -/
theorem entropy_isingProximalOp_zero {V : Type*} [Fintype V] [DecidableEq V] (h : V → ℝ)
    (f : (V → Bool) → ℝ) :
    (isingGibbsMeasure 1 (0 : Matrix V V ℝ) h).entropy
        (isingProximalOp (0 : Matrix V V ℝ) h f) = 0 := by
  have hconst : isingProximalOp (0 : Matrix V V ℝ) h f =
      fun _ ↦ ∑ σ' : V → Bool, isingGibbsVec 1 (0 : Matrix V V ℝ) h σ' * f σ' := by
    ext σ
    simp only [isingProximalOp_def, isingProximalTransProb_zero]
  rw [hconst, Measure.entropy_const]

/-- Rank-1 symmetric coupled two-spin coupling matrix
$J(\delta) = \frac{1 - \delta}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ on `Fin 2`. -/
@[expose] def twoSpinCouplingMatrix (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - δ) / 2) • Matrix.of ![![1, 1], ![1, 1]]

/-- Nonzero off-diagonal coupling of `twoSpinCouplingMatrix δ` whenever $\delta < 1$. -/
theorem twoSpinCouplingMatrix_offDiag_pos {δ : ℝ} (hδ1 : δ < 1) :
    0 < twoSpinCouplingMatrix δ 0 1 := by
  simp only [twoSpinCouplingMatrix, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_one]
  linarith

/-- Proposition 11(ii)(a): positive semidefiniteness $0 \preceq J(\delta)$ for $\delta \le 1$. -/
theorem twoSpinCouplingMatrix_posSemidef {δ : ℝ} (hδ1 : δ ≤ 1) :
    (twoSpinCouplingMatrix δ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoSpinCouplingMatrix]
  · have hquad : star v ⬝ᵥ twoSpinCouplingMatrix δ *ᵥ v =
        ((1 - δ) / 2) * (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoSpinCouplingMatrix,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    rw [hquad]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Proposition 11(ii)(b): Loewner upper bound $J(\delta) \preceq (1 - \delta) I_2$ for
$\delta \le 1$. -/
theorem twoSpinCouplingMatrix_le {δ : ℝ} (hδ1 : δ ≤ 1) :
    twoSpinCouplingMatrix δ ≤ (1 - δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoSpinCouplingMatrix]
  · have hquad : star v ⬝ᵥ ((1 - δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        twoSpinCouplingMatrix δ) *ᵥ v = ((1 - δ) / 2) * (v 0 - v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        twoSpinCouplingMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      norm_num
      ring
    rw [hquad]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Proposition 11(ii)(c): coupled two-spin entropy contraction witness on `Fin 2` for any
$\delta \in (0, 1)$ with strictly positive off-diagonal coupling $(1 - \delta)/2 > 0$. -/
theorem entropy_isingProximalOp_twoSpin_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin 2 → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    (isingGibbsMeasure 1 (twoSpinCouplingMatrix δ) 0).entropy
        (isingProximalOp (twoSpinCouplingMatrix δ) 0 f) ≤
      (1 - δ) * (isingGibbsMeasure 1 (twoSpinCouplingMatrix δ) 0).entropy f :=
  entropy_isingProximalOp_le_mul (twoSpinCouplingMatrix_posSemidef hδ1.le) hδ hδ1.le
    (twoSpinCouplingMatrix_le hδ1.le) 0 hf

end BoundaryAndTwoSpinWitnesses

end PaperLib.Probability.MarkovChain
