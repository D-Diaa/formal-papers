module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Combinatorics.Discrepancy.GaussianSlab
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Combinatorics.Discrepancy.CoordinateFiltering
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sub-Gaussian Rademacher Prefix Concentration and Prefix Vector Balancing

This module develops sub-Gaussian concentration under finite product Rademacher measures,
unconditional prefix variance signed series bounds, row-$\ell_2$ and column-$\ell_2$ hypercube
prefix balancing, the unconditional $m = n = 1$ refutation of unscaled Gaussian convex-body prefix
balancing, and $O(\sqrt{n \log(nm)})$ prefix Komlós and prefix Beck--Fiala discrepancy bounds.

1. **Product Rademacher measure, signed prefix sums, and prefix variance proxy**
   (`Discrepancy.rademacherPi`, `Discrepancy.rademacherPiFin`, `Discrepancy.signedPrefixSum`,
   `Discrepancy.prefixVarProxy`, `Discrepancy.prefixVarProxyNNReal`): finite product measure built
   directly on `TauCeti.Probability.rademacherMeasure`, coordinate measure preservation and mutual
   independence (`Discrepancy.measurePreserving_eval_rademacherPi`,
   `Discrepancy.iIndepFun_eval_rademacherPi`), and prefix sum / variance proxy APIs.
2. **Sub-Gaussian signed series concentration and hypercube prefix balancing**
   (`Discrepancy.ae_isSignVector_rademacherPi`, `Discrepancy.hasSubgaussianMGF_signedPrefixSum`,
   `Discrepancy.rademacherPi_real_abs_signedPrefixSum_ge_le`,
   `Discrepancy.exists_isSignVector_abs_signedPrefixSum_le_sqrt_prefixVarProxy_mul_banaszczyk`):
   almost-sure sign support, $1$-sub-Gaussian Rademacher coordinates, prefix MGF and two-sided
   Chernoff tail bounds, deterministic initial-step sharpening $k = 0$ yielding union-bound mass at
   most $(n - 1) / n < 1$, and unconditional row-$\ell_2$ and Komlós hypercube prefix balancing.
3. **Unconditional refutation of unscaled Gaussian convex-body prefix balancing**
   (`Discrepancy.UnscaledGaussianPrefixBalancing`,
   `Discrepancy.not_unscaledGaussianPrefixBalancing`): explicit $m = n = 1$ refutation using
   $K = Q_1(3/4)$ with $\gamma_1(K) > 1/2 = 1 - 1/(2 \cdot 1)$ and $v^{(0)} = (1) \in B_2([1])$.
4. **Unconditional prefix Komlós and dimension-independent prefix Beck--Fiala bounds**
   (`Discrepancy.isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius`,
   `Discrepancy.prefixKomlosDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius`,
   `Discrepancy.isPrefixBeckFialaBound_sqrt_mul_banaszczykHypercubeRadius`,
   `Discrepancy.prefixBeckFialaDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius`,
   `Discrepancy.isPrefixBeckFialaBound_max_one_sqrt_mul_banaszczykHypercubeRadius`,
   `Discrepancy.prefixBeckFialaDiscrepancy_le_max_one_sqrt_mul_banaszczykHypercubeRadius`).

## Main declarations

* `Discrepancy.rademacherPi`, `Discrepancy.rademacherPiFin`,
  `Discrepancy.instIsProbabilityMeasureRademacherPi`,
  `Discrepancy.measurePreserving_eval_rademacherPi`, `Discrepancy.iIndepFun_eval_rademacherPi`:
  product Rademacher probability measure and independent coordinate projections.
* `Discrepancy.signedPrefixSum`, `Discrepancy.prefixVarProxy`, `Discrepancy.prefixVarProxyNNReal`:
  signed prefix coordinate sums and prefix variance proxies.
* `Discrepancy.ae_isSignVector_rademacherPi`,
  `Discrepancy.hasSubgaussianMGF_id_rademacherMeasure`,
  `Discrepancy.hasSubgaussianMGF_eval_rademacherPi`,
  `Discrepancy.hasSubgaussianMGF_signedPrefixSum`,
  `Discrepancy.integral_signedPrefixSum_rademacherPi`, `Discrepancy.mgf_signedPrefixSum_le`,
  `Discrepancy.rademacherPi_real_abs_signedPrefixSum_ge_le`: sub-Gaussian MGF, zero expectation, and
  two-sided Chernoff tail bounds for signed prefix sums.
* `Discrepancy.exists_isSignVector_abs_signedPrefixSum_le_sqrt_prefixVarProxy_mul_banaszczyk`,
  `Discrepancy.exists_isSignVector_sum_mem_gaussianHypercube_of_row_mem_komlosBall`,
  `Discrepancy.exists_isSignVector_norm_sum_le_of_row_mem_komlosBall`,
  `Discrepancy.hasPrefixDiscrepancyAtMost_banaszczykHypercubeRadius_of_row_mem_komlosBall`,
  `Discrepancy.exists_isSignVector_sum_mem_gaussianHypercube_of_isKomlosSeq`,
  `Discrepancy.exists_isSignVector_norm_sum_le_of_isKomlosSeq`,
  `Discrepancy.IsKomlosSeq.hasPrefixDiscrepancyAtMost_sqrt_mul_banaszczykHypercubeRadius`:
  unconditional prefix variance signed series bound and row/column $\ell_2$ prefix balancing.
* `Discrepancy.UnscaledGaussianPrefixBalancing`,
  `Discrepancy.exists_counterexample_unscaledGaussianPrefixBalancing_one`,
  `Discrepancy.not_unscaledGaussianPrefixBalancing`: refutation of unscaled Gaussian prefix
  balancing.
* `Discrepancy.isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius`,
  `Discrepancy.prefixKomlosDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius`,
  `Discrepancy.isPrefixBeckFialaBound_sqrt_mul_banaszczykHypercubeRadius`,
  `Discrepancy.prefixBeckFialaDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius`,
  `Discrepancy.isPrefixBeckFialaBound_max_one_sqrt_mul_banaszczykHypercubeRadius`,
  `Discrepancy.prefixBeckFialaDiscrepancy_le_max_one_sqrt_mul_banaszczykHypercubeRadius`:
  unconditional $\sqrt{n}\sqrt{2\log(2nm)}$ prefix Komlós and Beck--Fiala bounds together with
  dimension-independent $\max(1, \sqrt{n}\sqrt{2\log(2n^2)})$ prefix Beck--Fiala bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Discrepancy

/-! ### Section 1: Product Rademacher Measure, Signed Prefix Sums, and Variance Proxy -/

section RademacherPrefix

/-- The product Rademacher probability measure $\mu_{\mathrm{Rad}}^{\otimes \iota} =
\bigotimes_{j \in \iota} \mu_{\mathrm{Rad}}$ on $\iota \to \mathbb{R}$ for a finite index type
$\iota$. -/
noncomputable def rademacherPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)

/-- Explicit definitional formula for `Discrepancy.rademacherPi`. -/
theorem rademacherPi_def (ι : Type*) [Fintype ι] :
    rademacherPi ι = Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) :=
  rfl

/-- The $n$-coordinate product Rademacher probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$.
-/
noncomputable abbrev rademacherPiFin (n : ℕ) : Measure (Fin n → ℝ) :=
  rademacherPi (Fin n)

/-- The product Rademacher measure `Discrepancy.rademacherPi` on a finite index type $\iota$ is a
probability measure. -/
instance instIsProbabilityMeasureRademacherPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (rademacherPi ι) := by
  rw [rademacherPi_def]
  infer_instance

/-- Reindexing coordinates along an equivalence $e : \iota \simeq \kappa$ preserves
`Discrepancy.rademacherPi`. -/
theorem measurePreserving_rademacherPi_piCongrLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e)
      (rademacherPi ι) (rademacherPi κ) :=
  measurePreserving_piCongrLeft (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) e

/-- Under `Discrepancy.rademacherPi`, each coordinate evaluation map $\varepsilon \mapsto
\varepsilon_j$ is measure-preserving onto `TauCeti.Probability.rademacherMeasure`. -/
theorem measurePreserving_eval_rademacherPi {ι : Type*} [Fintype ι] (j : ι) :
    MeasurePreserving (Function.eval j) (rademacherPi ι)
      TauCeti.Probability.rademacherMeasure :=
  measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) j

/-- Under `Discrepancy.rademacherPi`, the coordinate projections $\varepsilon \mapsto \varepsilon_j$
are mutually independent random variables. -/
theorem iIndepFun_eval_rademacherPi (ι : Type*) [Fintype ι] :
    iIndepFun (fun (j : ι) (ε : ι → ℝ) ↦ ε j) (rademacherPi ι) := by
  rw [rademacherPi_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- The signed prefix coordinate sum $S_{k, i}(\varepsilon) = \sum_{j \le k} \varepsilon_j v_{j, i}$
of a vector sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ up to index $k$ along coordinate
$i$. -/
def signedPrefixSum {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι)
    (ε : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Iic k, ε j * v j i

/-- Explicit function-level formula for `Discrepancy.signedPrefixSum`. -/
lemma signedPrefixSum_def {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    signedPrefixSum v k i = fun ε ↦ ∑ j ∈ Finset.Iic k, ε j * v j i :=
  rfl

/-- Pointwise evaluation formula for `Discrepancy.signedPrefixSum`. -/
@[simp, grind =]
lemma signedPrefixSum_apply {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι)
    (ε : Fin n → ℝ) :
    signedPrefixSum v k i ε = ∑ j ∈ Finset.Iic k, ε j * v j i :=
  rfl

/-- The signed prefix sum of the zero vector sequence vanishes identically. -/
lemma signedPrefixSum_zero_seq {n : ℕ} {ι : Type*} (k : Fin n) (i : ι) (ε : Fin n → ℝ) :
    signedPrefixSum (0 : Fin n → ι → ℝ) k i ε = 0 := by
  simp

/-- Negating the sign vector negates `Discrepancy.signedPrefixSum`. -/
lemma signedPrefixSum_neg_sign {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι)
    (ε : Fin n → ℝ) :
    signedPrefixSum v k i (-ε) = -signedPrefixSum v k i ε := by
  simp [signedPrefixSum_apply, neg_mul, Finset.sum_neg_distrib]

/-- The prefix variance proxy $\sigma_{k, i}^2 = \sum_{j \le k} v_{j, i}^2$ of a vector sequence
$v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$ up to index $k$ along coordinate $i$. -/
def prefixVarProxy {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) : ℝ :=
  ∑ j ∈ Finset.Iic k, (v j i) ^ 2

/-- Explicit definitional formula for `Discrepancy.prefixVarProxy`. -/
lemma prefixVarProxy_def {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    prefixVarProxy v k i = ∑ j ∈ Finset.Iic k, (v j i) ^ 2 :=
  rfl

/-- The prefix variance proxy $\sum_{j \le k} v_{j, i}^2$ is always nonnegative. -/
lemma prefixVarProxy_nonneg {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    0 ≤ prefixVarProxy v k i :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j i)

/-- The prefix variance proxy of the zero vector sequence vanishes identically. -/
@[simp]
lemma prefixVarProxy_zero_seq {n : ℕ} {ι : Type*} (k : Fin n) (i : ι) :
    prefixVarProxy (0 : Fin n → ι → ℝ) k i = 0 := by
  simp [prefixVarProxy_def]

/-- Nonnegative-real (`ℝ≥0`) prefix variance proxy for `ProbabilityTheory.HasSubgaussianMGF`. -/
def prefixVarProxyNNReal {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) : ℝ≥0 :=
  ⟨prefixVarProxy v k i, prefixVarProxy_nonneg v k i⟩

/-- Explicit definitional formula for `Discrepancy.prefixVarProxyNNReal`. -/
lemma prefixVarProxyNNReal_def {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    prefixVarProxyNNReal v k i = ⟨prefixVarProxy v k i, prefixVarProxy_nonneg v k i⟩ :=
  rfl

/-- Coercion of `Discrepancy.prefixVarProxyNNReal` to `ℝ` recovers `Discrepancy.prefixVarProxy`. -/
@[simp, norm_cast, grind =]
lemma coe_prefixVarProxyNNReal {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι) :
    ((prefixVarProxyNNReal v k i : ℝ≥0) : ℝ) = prefixVarProxy v k i :=
  rfl

end RademacherPrefix

/-! ### Section 2: Sub-Gaussian Signed Series Concentration and Hypercube Prefix Balancing -/

section SubgaussianConcentration

/-- On a countable index type $\iota$, the hypercube sign-vector set
$\{\varepsilon : \iota \to \mathbb{R} \mid \mathrm{IsSignVector}\,\varepsilon\}$ is measurable. -/
theorem measurableSet_isSignVector {ι : Type*} [Countable ι] :
    MeasurableSet {ε : ι → ℝ | IsSignVector ε} := by
  have heq : {ε : ι → ℝ | IsSignVector ε} =
      ⋂ j : ι, (Function.eval j) ⁻¹' {x : ℝ | x = 1 ∨ x = -1} := by
    ext ε
    simp only [mem_ofPred_eq, isSignVector_iff, mem_iInter, mem_preimage]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).preimage
      (measurable_pi_apply j)

/-- Under `Discrepancy.rademacherPi`, almost every vector $\varepsilon : \iota \to \mathbb{R}$ is a
hypercube sign vector in $\{-1, 1\}^\iota$. -/
theorem ae_isSignVector_rademacherPi {ι : Type*} [Fintype ι] :
    ∀ᵐ ε ∂(rademacherPi ι), IsSignVector ε := by
  have hcoord : ∀ j : ι, ∀ᵐ ε ∂(rademacherPi ι), ε j = 1 ∨ ε j = -1 := fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval_rademacherPi j).map_eq
  exact (ae_all_iff.mpr hcoord).mono fun _ hε ↦ isSignVector_iff.mpr hε

/-- The complement of `Discrepancy.IsSignVector` has `Discrepancy.rademacherPi`-measure zero. -/
theorem rademacherPi_not_isSignVector (ι : Type*) [Fintype ι] :
    (rademacherPi ι) {ε : ι → ℝ | ¬ IsSignVector ε} = 0 :=
  ae_iff.mp ae_isSignVector_rademacherPi

/-- Under `Discrepancy.rademacherPi`, the set of hypercube sign vectors has real measure $1$. -/
theorem rademacherPi_real_isSignVector (ι : Type*) [Fintype ι] :
    (rademacherPi ι).real {ε : ι → ℝ | IsSignVector ε} = 1 := by
  have h := measureReal_add_measureReal_compl (μ := rademacherPi ι)
    (s := {ε : ι → ℝ | IsSignVector ε}) measurableSet_isSignVector
  have hc : (rademacherPi ι).real ({ε : ι → ℝ | IsSignVector ε})ᶜ = 0 :=
    (measureReal_eq_zero_iff).mpr (rademacherPi_not_isSignVector ι)
  rw [hc, add_zero, probReal_univ] at h
  exact h

/-- Under `Discrepancy.rademacherPi`, the set of hypercube sign vectors has measure $1$. -/
theorem rademacherPi_isSignVector (ι : Type*) [Fintype ι] :
    (rademacherPi ι) {ε : ι → ℝ | IsSignVector ε} = 1 := by
  rw [← ofReal_measureReal (μ := rademacherPi ι) (s := {ε : ι → ℝ | IsSignVector ε}),
    rademacherPi_real_isSignVector, ENNReal.ofReal_one]

/-- Under `TauCeti.Probability.rademacherMeasure`, the identity variable $x \mapsto x$ has
$1$-sub-Gaussian moment-generating function. -/
theorem hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))] with x hx
    rcases hx with rfl | rfl <;> norm_num
  have hc_eq : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one]
    norm_num
  exact hc_eq ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hae
    TauCeti.Probability.integral_id_rademacherMeasure

/-- Under `Discrepancy.rademacherPi`, each coordinate projection $\varepsilon \mapsto \varepsilon_j$
has $1$-sub-Gaussian moment-generating function. -/
theorem hasSubgaussianMGF_eval_rademacherPi {ι : Type*} [Fintype ι] (j : ι) :
    HasSubgaussianMGF (fun ε : ι → ℝ ↦ ε j) 1 (rademacherPi ι) := by
  rw [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval_rademacherPi j).map_eq]
  exact hasSubgaussianMGF_id_rademacherMeasure

/-- Under `Discrepancy.rademacherPi (Fin n)`, every signed prefix sum `signedPrefixSum v k i` has
sub-Gaussian moment-generating function with variance proxy `prefixVarProxyNNReal v k i`. -/
theorem hasSubgaussianMGF_signedPrefixSum {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n)
    (i : ι) :
    HasSubgaussianMGF (signedPrefixSum v k i) (prefixVarProxyNNReal v k i)
      (rademacherPi (Fin n)) := by
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun j ε ↦ v j i * ε j
  let c : Fin n → ℝ≥0 := fun j ↦ ⟨(v j i) ^ 2, sq_nonneg (v j i)⟩
  have hindep : iIndepFun Y (rademacherPi (Fin n)) :=
    (iIndepFun_eval_rademacherPi (Fin n)).comp (fun j x ↦ v j i * x)
      fun j ↦ measurable_const_mul (v j i)
  have hY : ∀ j ∈ Finset.Iic k, HasSubgaussianMGF (Y j) (c j) (rademacherPi (Fin n)) := by
    intro j _
    have hc_one : (⟨(v j i) ^ 2, sq_nonneg (v j i)⟩ : ℝ≥0) * 1 = c j := by
      ext
      simp [c]
    exact hc_one ▸ (hasSubgaussianMGF_eval_rademacherPi j).const_mul (v j i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep hY
  have hfun : (fun ε : Fin n → ℝ ↦ ∑ j ∈ Finset.Iic k, Y j ε) = signedPrefixSum v k i := by
    ext ε
    rw [signedPrefixSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j i) (ε j)
  have hproxy : (∑ j ∈ Finset.Iic k, c j) = prefixVarProxyNNReal v k i := by
    ext
    push_cast
    rfl
  rwa [hfun, hproxy] at hsum

/-- Every signed prefix sum has expectation $0$ under `Discrepancy.rademacherPi (Fin n)`. -/
theorem integral_signedPrefixSum_rademacherPi {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ)
    (k : Fin n) (i : ι) :
    ∫ ε, signedPrefixSum v k i ε ∂(rademacherPi (Fin n)) = 0 :=
  (hasSubgaussianMGF_signedPrefixSum v k i).integral_eq_zero

/-- Sub-Gaussian moment-generating function bound for `Discrepancy.signedPrefixSum`:
$\int e^{t S_{k, i}(\varepsilon)} \, d\mu_{\mathrm{Rad}}^{\otimes [n]}(\varepsilon) \le
\exp(\sigma_{k, i}^2 t^2 / 2)$ for all $t \in \mathbb{R}$. -/
theorem mgf_signedPrefixSum_le {n : ℕ} {ι : Type*} (v : Fin n → ι → ℝ) (k : Fin n) (i : ι)
    (t : ℝ) :
    ∫ ε, Real.exp (t * signedPrefixSum v k i ε) ∂(rademacherPi (Fin n)) ≤
      Real.exp (prefixVarProxy v k i * t ^ 2 / 2) := by
  simpa only [mgf, coe_prefixVarProxyNNReal] using
    (hasSubgaussianMGF_signedPrefixSum v k i).mgf_le t

/-- One-sided Chernoff upper-tail bound for `Discrepancy.signedPrefixSum` when
`0 < prefixVarProxy v k i` and `0 ≤ t`. -/
theorem rademacherPi_real_signedPrefixSum_ge_le {n : ℕ} {ι : Type*} {v : Fin n → ι → ℝ}
    {k : Fin n} {i : ι} {t : ℝ} (hσ : 0 < prefixVarProxy v k i) (ht : 0 ≤ t) :
    (rademacherPi (Fin n)).real {ε | t ≤ signedPrefixSum v k i ε} ≤
      Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) := by
  let s : ℝ := t / prefixVarProxy v k i
  have hs : 0 ≤ s := div_nonneg ht hσ.le
  have hint := (hasSubgaussianMGF_signedPrefixSum v k i).integrable_exp_mul s
  have hne : prefixVarProxy v k i ≠ 0 := hσ.ne'
  calc
    (rademacherPi (Fin n)).real {ε | t ≤ signedPrefixSum v k i ε}
      ≤ Real.exp (-s * t) * mgf (signedPrefixSum v k i) (rademacherPi (Fin n)) s :=
        measure_ge_le_exp_mul_mgf t hs hint
    _ ≤ Real.exp (-s * t) * Real.exp (prefixVarProxy v k i * s ^ 2 / 2) := by
        gcongr
        exact mgf_signedPrefixSum_le v k i s
    _ = Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [s]
        field_simp
        ring

/-- Two-sided Chernoff tail bound for `Discrepancy.signedPrefixSum`: whenever
`0 < prefixVarProxy v k i` and `0 ≤ t`,
$\mu_{\mathrm{Rad}}^{\otimes [n]}(\{\varepsilon \mid t \le |S_{k, i}(\varepsilon)|\}) \le
2 \exp(-t^2 / (2 \sigma_{k, i}^2))$. -/
theorem rademacherPi_real_abs_signedPrefixSum_ge_le {n : ℕ} {ι : Type*} {v : Fin n → ι → ℝ}
    {k : Fin n} {i : ι} {t : ℝ} (hσ : 0 < prefixVarProxy v k i) (ht : 0 ≤ t) :
    (rademacherPi (Fin n)).real {ε | t ≤ |signedPrefixSum v k i ε|} ≤
      2 * Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) := by
  have hneg_var : prefixVarProxy (-v) k i = prefixVarProxy v k i := by
    simp [prefixVarProxy_def]
  have hneg_sum : ∀ ε : Fin n → ℝ, -signedPrefixSum v k i ε = signedPrefixSum (-v) k i ε := by
    intro ε
    simp [signedPrefixSum_apply, mul_neg, Finset.sum_neg_distrib]
  have hσ_neg : 0 < prefixVarProxy (-v) k i := hneg_var.symm ▸ hσ
  calc
    (rademacherPi (Fin n)).real {ε | t ≤ |signedPrefixSum v k i ε|}
      ≤ (rademacherPi (Fin n)).real {ε | t ≤ signedPrefixSum v k i ε} +
          (rademacherPi (Fin n)).real {ε | t ≤ -signedPrefixSum v k i ε} :=
        TauCeti.measureReal_le_abs_le_add (f := signedPrefixSum v k i)
    _ = (rademacherPi (Fin n)).real {ε | t ≤ signedPrefixSum v k i ε} +
          (rademacherPi (Fin n)).real {ε | t ≤ signedPrefixSum (-v) k i ε} := by
        simp_rw [hneg_sum]
    _ ≤ Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) +
          Real.exp (-t ^ 2 / (2 * prefixVarProxy (-v) k i)) :=
        add_le_add (rademacherPi_real_signedPrefixSum_ge_le hσ ht)
          (rademacherPi_real_signedPrefixSum_ge_le hσ_neg ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) := by
        rw [hneg_var, ← two_mul]

/-- Strict-inequality two-sided Chernoff tail bound for `Discrepancy.signedPrefixSum` when
`0 < prefixVarProxy v k i` and `0 ≤ t`. -/
theorem rademacherPi_real_abs_signedPrefixSum_gt_le {n : ℕ} {ι : Type*} {v : Fin n → ι → ℝ}
    {k : Fin n} {i : ι} {t : ℝ} (hσ : 0 < prefixVarProxy v k i) (ht : 0 ≤ t) :
    (rademacherPi (Fin n)).real {ε | t < |signedPrefixSum v k i ε|} ≤
      2 * Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) := by
  refine (measureReal_mono ?_).trans (rademacherPi_real_abs_signedPrefixSum_ge_le hσ ht)
  exact fun _ h ↦ mem_ofPred.mpr (le_of_lt (mem_ofPred.mp h))

private lemma rademacherPi_real_badEvent_zero_eq_zero {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (i : Fin m) :
    (rademacherPi (Fin n)).real
      {ε | √(prefixVarProxy v ⟨0, hn⟩ i) * banaszczykHypercubeRadius m n <
        |signedPrefixSum v ⟨0, hn⟩ i ε|} = 0 := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hIic0 : Finset.Iic k₀ = {k₀} := by
    ext j
    simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_singleton, Fin.ext_iff, k₀, Nat.le_zero]
  have hR1 : 1 ≤ banaszczykHypercubeRadius m n := one_le_banaszczykHypercubeRadius hm hn
  have hsub :
      {ε : Fin n → ℝ | √(prefixVarProxy v k₀ i) * banaszczykHypercubeRadius m n <
        |signedPrefixSum v k₀ i ε|} ⊆ {ε : Fin n → ℝ | ¬ IsSignVector ε} := by
    intro ε hlt hε
    rw [mem_ofPred_eq, signedPrefixSum_apply, prefixVarProxy_def, hIic0, Finset.sum_singleton,
      Finset.sum_singleton, hε.abs_mul k₀ (v k₀ i), Real.sqrt_sq_eq_abs] at hlt
    exact not_le_of_gt hlt (le_mul_of_one_le_right (abs_nonneg (v k₀ i)) hR1)
  exact measureReal_mono_null hsub
    ((measureReal_eq_zero_iff).mpr (rademacherPi_not_isSignVector (Fin n)))

private lemma rademacherPi_real_badEvent_le_one_div_mul {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (k : Fin n) (i : Fin m) :
    (rademacherPi (Fin n)).real
      {ε | √(prefixVarProxy v k i) * banaszczykHypercubeRadius m n <
        |signedPrefixSum v k i ε|} ≤ 1 / ((n : ℝ) * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases (prefixVarProxy_nonneg v k i).eq_or_lt with h0 | hσ
  · have hv0 : ∀ j ∈ Finset.Iic k, v j i = 0 := by
      have hsum0 : ∑ j ∈ Finset.Iic k, (v j i) ^ 2 = 0 := by
        rw [← prefixVarProxy_def, ← h0]
      intro j hj
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (v l i)).mp hsum0 j hj)
    have hempty :
        {ε : Fin n → ℝ | √(prefixVarProxy v k i) * banaszczykHypercubeRadius m n <
          |signedPrefixSum v k i ε|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ε hlt ↦ ?_
      have hS0 : signedPrefixSum v k i ε = 0 := by
        rw [signedPrefixSum_apply]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [hv0 j hj, mul_zero]
      rw [mem_ofPred_eq, ← h0, Real.sqrt_zero, zero_mul, hS0, abs_zero] at hlt
      exact lt_irrefl 0 hlt
    rw [hempty, measureReal_empty]
    positivity
  · let t : ℝ := √(prefixVarProxy v k i) * banaszczykHypercubeRadius m n
    have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (banaszczykHypercubeRadius_nonneg m n)
    have htail := rademacherPi_real_abs_signedPrefixSum_gt_le hσ ht
    have hσ_ne : prefixVarProxy v k i ≠ 0 := hσ.ne'
    have hexp : -t ^ 2 / (2 * prefixVarProxy v k i) = -Real.log (2 * (n : ℝ) * (m : ℝ)) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt hσ.le, sq_banaszczykHypercubeRadius hm hn]
      field_simp
    have hrhs : 2 * Real.exp (-t ^ 2 / (2 * prefixVarProxy v k i)) =
        1 / ((n : ℝ) * (m : ℝ)) := by
      rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    exact htail.trans_eq hrhs

/-- Unconditional prefix variance signed series bound: for every $m, n \in \mathbb{N}$ and every
vector sequence $v : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, there exists a sign vector
$\varepsilon \in \{-1, 1\}^n$ such that $|\sum_{j \le k} \varepsilon_j v_{j, i}| \le
\sqrt{\sum_{j \le k} v_{j, i}^2} \cdot R_{m, n}$ for all $k \in \mathrm{Fin}\,n$ and
$i \in \mathrm{Fin}\,m$. -/
theorem exists_isSignVector_abs_signedPrefixSum_le_sqrt_prefixVarProxy_mul_banaszczyk
    {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ (k : Fin n) (i : Fin m),
        |∑ j ∈ Finset.Iic k, ε j * v j i| ≤
          √(prefixVarProxy v k i) * banaszczykHypercubeRadius m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun _ i ↦ Fin.elim0 i⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ 1, isSignVector_const_one (Fin 0), fun k _ ↦ Fin.elim0 k⟩
  let B : Fin n → Fin m → Set (Fin n → ℝ) := fun k i ↦
    {ε | √(prefixVarProxy v k i) * banaszczykHypercubeRadius m n < |signedPrefixSum v k i ε|}
  let U : Set (Fin n → ℝ) := ⋃ k : Fin n, ⋃ i : Fin m, B k i
  let S : Set (Fin n → ℝ) := {ε | IsSignVector ε}
  let k₀ : Fin n := ⟨0, hn⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hU_le : (rademacherPi (Fin n)).real U ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have hk0 : ∑ i : Fin m, (rademacherPi (Fin n)).real (B k₀ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ rademacherPi_real_badEvent_zero_eq_zero hm hn v i
    have hke : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase k₀,
        ∑ i : Fin m, (rademacherPi (Fin n)).real (B k i) ≤ 1 / (n : ℝ) := by
      intro k _
      calc
        ∑ i : Fin m, (rademacherPi (Fin n)).real (B k i)
          ≤ ∑ _i : Fin m, (1 / ((n : ℝ) * (m : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ rademacherPi_real_badEvent_le_one_div_mul hm hn v k i
        _ = 1 / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hcard : (((Finset.univ : Finset (Fin n)).erase k₀).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn, Nat.cast_one]
    calc
      (rademacherPi (Fin n)).real U
        ≤ ∑ k : Fin n, (rademacherPi (Fin n)).real (⋃ i : Fin m, B k i) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ k : Fin n, ∑ i : Fin m, (rademacherPi (Fin n)).real (B k i) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_iUnion_fintype_le _
      _ = (∑ i : Fin m, (rademacherPi (Fin n)).real (B k₀ i)) +
            ∑ k ∈ (Finset.univ : Finset (Fin n)).erase k₀,
              ∑ i : Fin m, (rademacherPi (Fin n)).real (B k i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      _ ≤ 0 + ∑ _k ∈ (Finset.univ : Finset (Fin n)).erase k₀, (1 / (n : ℝ)) :=
          add_le_add hk0.le (Finset.sum_le_sum hke)
      _ = ((n : ℝ) - 1) / (n : ℝ) := by
          rw [zero_add, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
  have hlt1 : ((n : ℝ) - 1) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    linarith
  have hcov : S ⊆ (S \ U) ∪ U := fun ε hε ↦ by
    by_cases hεU : ε ∈ U
    · exact Or.inr hεU
    · exact Or.inl ⟨hε, hεU⟩
  have h1 : 1 ≤ (rademacherPi (Fin n)).real (S \ U) + (rademacherPi (Fin n)).real U := by
    calc
      (1 : ℝ) = (rademacherPi (Fin n)).real S := (rademacherPi_real_isSignVector (Fin n)).symm
      _ ≤ (rademacherPi (Fin n)).real ((S \ U) ∪ U) := measureReal_mono hcov
      _ ≤ (rademacherPi (Fin n)).real (S \ U) + (rademacherPi (Fin n)).real U :=
          measureReal_union_le (S \ U) U
  have hpos : 0 < (rademacherPi (Fin n)).real (S \ U) := by linarith
  obtain ⟨ε, hεS, hεU⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  refine ⟨ε, hεS, fun k i ↦ le_of_not_gt fun hgt ↦ hεU ?_⟩
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, by simpa only [B, mem_ofPred_eq,
    signedPrefixSum_apply] using hgt⟩⟩

/-- Unconditional row-$\ell_2$ hypercube prefix balancing: if every row $j \mapsto v_{j, i}$ lies in
`Discrepancy.komlosBall (Fin n)`, there exists a sign vector $\varepsilon \in \{-1, 1\}^n$ keeping
all signed prefix sums inside
`Discrepancy.gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n)`. -/
theorem exists_isSignVector_sum_mem_gaussianHypercube_of_row_mem_komlosBall {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : ∀ i : Fin m, (fun j : Fin n ↦ v j i) ∈ komlosBall (Fin n)) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ k : Fin n,
        (∑ j ∈ Finset.Iic k, ε j • v j) ∈
          gaussianHypercube (Fin m) (banaszczykHypercubeRadius m n) := by
  obtain ⟨ε, hε, hbound⟩ :=
    exists_isSignVector_abs_signedPrefixSum_le_sqrt_prefixVarProxy_mul_banaszczyk v
  refine ⟨ε, hε, fun k ↦ mem_gaussianHypercube_iff.mpr fun i ↦ ?_⟩
  have hvar : prefixVarProxy v k i ≤ 1 := by
    rw [prefixVarProxy_def]
    exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j i)).trans
      (mem_komlosBall_iff.mp (hv i))
  have hsqrt : √(prefixVarProxy v k i) ≤ 1 := Real.sqrt_le_one.mpr hvar
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (hbound k i).trans
    (mul_le_of_le_one_left (banaszczykHypercubeRadius_nonneg m n) hsqrt)

/-- Unconditional row-$\ell_2$ prefix discrepancy bound: if every row $j \mapsto v_{j, i}$ lies in
`Discrepancy.komlosBall (Fin n)`, then $v$ has prefix discrepancy at most
`Discrepancy.banaszczykHypercubeRadius m n`. -/
theorem hasPrefixDiscrepancyAtMost_banaszczykHypercubeRadius_of_row_mem_komlosBall {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : ∀ i : Fin m, (fun j : Fin n ↦ v j i) ∈ komlosBall (Fin n)) :
    HasPrefixDiscrepancyAtMost v (banaszczykHypercubeRadius m n) := by
  obtain ⟨ε, hε, hmem⟩ :=
    exists_isSignVector_sum_mem_gaussianHypercube_of_row_mem_komlosBall hv
  refine hasPrefixDiscrepancyAtMost_iff.mpr ⟨ε, hε, fun k i ↦ ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    mem_gaussianHypercube_iff.mp (hmem k) i

/-- Supremum-norm form of unconditional row-$\ell_2$ prefix balancing: if every row
$j \mapsto v_{j, i}$ lies in `Discrepancy.komlosBall (Fin n)`, there exists $\varepsilon \in
\{-1, 1\}^n$ such that $\lVert \sum_{j \le k} \varepsilon_j v^{(j)} \rVert_\infty \le R_{m, n}$
for all $k \in \mathrm{Fin}\,n$. -/
theorem exists_isSignVector_norm_sum_le_of_row_mem_komlosBall {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : ∀ i : Fin m, (fun j : Fin n ↦ v j i) ∈ komlosBall (Fin n)) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ k : Fin n, ‖∑ j ∈ Finset.Iic k, ε j • v j‖ ≤ banaszczykHypercubeRadius m n :=
  (hasPrefixDiscrepancyAtMost_iff_norm_le (banaszczykHypercubeRadius_nonneg m n)).mp
    (hasPrefixDiscrepancyAtMost_banaszczykHypercubeRadius_of_row_mem_komlosBall hv)

/-- Unconditional column-$\ell_2$ (`Discrepancy.IsKomlosSeq`) hypercube prefix balancing: for every
Komlós sequence $v : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, there exists a sign vector
$\varepsilon \in \{-1, 1\}^n$ keeping all signed prefix sums inside
`Discrepancy.gaussianHypercube (Fin m) (√n * banaszczykHypercubeRadius m n)`. -/
theorem exists_isSignVector_sum_mem_gaussianHypercube_of_isKomlosSeq {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : IsKomlosSeq v) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ k : Fin n,
        (∑ j ∈ Finset.Iic k, ε j • v j) ∈
          gaussianHypercube (Fin m) (√(n : ℝ) * banaszczykHypercubeRadius m n) := by
  obtain ⟨ε, hε, hbound⟩ :=
    exists_isSignVector_abs_signedPrefixSum_le_sqrt_prefixVarProxy_mul_banaszczyk v
  refine ⟨ε, hε, fun k ↦ mem_gaussianHypercube_iff.mpr fun i ↦ ?_⟩
  have hvar : prefixVarProxy v k i ≤ (n : ℝ) := by
    rw [prefixVarProxy_def]
    calc
      ∑ j ∈ Finset.Iic k, (v j i) ^ 2
        ≤ ∑ _j ∈ Finset.Iic k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hv.sq_le_one j i
      _ = ((Finset.Iic k).card : ℝ) := by simp
      _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
          exact_mod_cast Finset.card_le_univ (Finset.Iic k)
      _ = (n : ℝ) := by simp
  have hsqrt : √(prefixVarProxy v k i) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hvar
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (hbound k i).trans
    (mul_le_mul_of_nonneg_right hsqrt (banaszczykHypercubeRadius_nonneg m n))

/-- Every Komlós sequence $v : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ has prefix
discrepancy at most $\sqrt{n}\,R_{m, n}$. -/
theorem IsKomlosSeq.hasPrefixDiscrepancyAtMost_sqrt_mul_banaszczykHypercubeRadius {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : IsKomlosSeq v) :
    HasPrefixDiscrepancyAtMost v (√(n : ℝ) * banaszczykHypercubeRadius m n) := by
  obtain ⟨ε, hε, hmem⟩ := exists_isSignVector_sum_mem_gaussianHypercube_of_isKomlosSeq hv
  refine hasPrefixDiscrepancyAtMost_iff.mpr ⟨ε, hε, fun k i ↦ ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    mem_gaussianHypercube_iff.mp (hmem k) i

/-- Supremum-norm form of unconditional Komlós prefix balancing: for every Komlós sequence
$v : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$, there exists $\varepsilon \in \{-1, 1\}^n$
such that $\lVert \sum_{j \le k} \varepsilon_j v^{(j)} \rVert_\infty \le \sqrt{n}\,R_{m, n}$ for
all $k \in \mathrm{Fin}\,n$. -/
theorem exists_isSignVector_norm_sum_le_of_isKomlosSeq {n m : ℕ}
    {v : Fin n → Fin m → ℝ} (hv : IsKomlosSeq v) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ k : Fin n,
        ‖∑ j ∈ Finset.Iic k, ε j • v j‖ ≤ √(n : ℝ) * banaszczykHypercubeRadius m n :=
  (hasPrefixDiscrepancyAtMost_iff_norm_le
    (mul_nonneg (Real.sqrt_nonneg _) (banaszczykHypercubeRadius_nonneg m n))).mp
    hv.hasPrefixDiscrepancyAtMost_sqrt_mul_banaszczykHypercubeRadius

end SubgaussianConcentration

/-! ### Section 3: Unconditional Refutation of Unscaled Gaussian Prefix Balancing -/

section UnscaledRefutation

/-- The unscaled Gaussian convex-body prefix-balancing assertion $\mathcal{H}_{\mathrm{unscaled}}$:
for all $m, n \in \mathbb{N}$, every $0$-symmetric convex measurable body
$K \subseteq \mathbb{R}^{[m]}$ with $\gamma_m(K) \ge 1 - 1/(2n)$, and every Komlós sequence $v$,
some sign vector $\varepsilon \in \{-1, 1\}^n$ keeps all prefix sums $\sum_{j \le k} \varepsilon_j
v^{(j)}$ inside $K$ without constant dilation. -/
def UnscaledGaussianPrefixBalancing : Prop :=
  ∀ (m n : ℕ) (K : Set (Fin m → ℝ)),
    IsZeroSymmetric K → Convex ℝ K → MeasurableSet K →
    1 - 1 / (2 * (n : ℝ)) ≤ (gaussianPiFin m).real K →
    ∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v →
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧
        ∀ k : Fin n, (∑ j ∈ Finset.Iic k, ε j • v j) ∈ K

/-- Explicit definitional formula for `Discrepancy.UnscaledGaussianPrefixBalancing`. -/
lemma unscaledGaussianPrefixBalancing_def :
    UnscaledGaussianPrefixBalancing =
      (∀ (m n : ℕ) (K : Set (Fin m → ℝ)),
        IsZeroSymmetric K → Convex ℝ K → MeasurableSet K →
        1 - 1 / (2 * (n : ℝ)) ≤ (gaussianPiFin m).real K →
        ∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v →
          ∃ ε : Fin n → ℝ, IsSignVector ε ∧
            ∀ k : Fin n, (∑ j ∈ Finset.Iic k, ε j • v j) ∈ K) :=
  rfl

/-- Logical equivalence characterization of `Discrepancy.UnscaledGaussianPrefixBalancing`. -/
@[simp, grind =]
lemma unscaledGaussianPrefixBalancing_iff :
    UnscaledGaussianPrefixBalancing ↔
      ∀ (m n : ℕ) (K : Set (Fin m → ℝ)),
        IsZeroSymmetric K → Convex ℝ K → MeasurableSet K →
        1 - 1 / (2 * (n : ℝ)) ≤ (gaussianPiFin m).real K →
        ∀ v : Fin n → Fin m → ℝ, IsKomlosSeq v →
          ∃ ε : Fin n → ℝ, IsSignVector ε ∧
            ∀ k : Fin n, (∑ j ∈ Finset.Iic k, ε j • v j) ∈ K :=
  Iff.rfl

/-- Explicit $m = n = 1$ counterexample to unscaled Gaussian convex-body prefix balancing:
$K = Q_1(3/4)$ is $0$-symmetric, convex, and measurable with
$\gamma_1(K) > 1/2 = 1 - 1/(2 \cdot 1)$, and $v^{(0)} = (1)$ is a Komlós sequence, yet
$\varepsilon_0 v^{(0)} \notin K$ for every sign vector $\varepsilon \in \{-1, 1\}^1$. -/
theorem exists_counterexample_unscaledGaussianPrefixBalancing_one :
    IsZeroSymmetric (gaussianHypercube (Fin 1) (3 / 4)) ∧
      Convex ℝ (gaussianHypercube (Fin 1) (3 / 4)) ∧
      MeasurableSet (gaussianHypercube (Fin 1) (3 / 4)) ∧
      1 - 1 / (2 * (1 : ℝ)) <
        (gaussianPiFin 1).real (gaussianHypercube (Fin 1) (3 / 4)) ∧
      IsKomlosSeq (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) ∧
      ∀ ε : Fin 1 → ℝ, IsSignVector ε →
        (∑ j ∈ Finset.Iic (0 : Fin 1), ε j • (fun _ : Fin 1 ↦ (1 : ℝ))) ∉
          gaussianHypercube (Fin 1) (3 / 4) := by
  refine ⟨isZeroSymmetric_gaussianHypercube (Fin 1) (3 / 4),
    convex_gaussianHypercube (Fin 1) (3 / 4),
    measurableSet_gaussianHypercube (Fin 1) (3 / 4), ?_, ?_, ?_⟩
  · rw [gaussianPi_real_gaussianHypercube_eq (Fin 1) (3 / 4), Fintype.card_fin, pow_one]
    have hIcc : Icc (-(3 / 4 : ℝ)) (3 / 4) = Icc (-3 / 4 : ℝ) (3 / 4) := by ring_nf
    rw [hIcc]
    linarith [gaussianReal_real_Icc_three_quarters_gt_half]
  · exact isKomlosSeq_iff.mpr fun _ ↦ mem_komlosBall_iff.mpr (by simp)
  · intro ε hε hmem
    have h0 := mem_gaussianHypercube_iff.mp hmem 0
    have hIic : Finset.Iic (0 : Fin 1) = {0} := by
      ext j
      simp [Subsingleton.elim j 0]
    rw [hIic, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, mul_one, hε.abs_eq_one 0] at h0
    norm_num at h0

/-- Unconditional refutation of `Discrepancy.UnscaledGaussianPrefixBalancing`. -/
theorem not_unscaledGaussianPrefixBalancing : ¬ UnscaledGaussianPrefixBalancing := by
  intro h
  obtain ⟨hsymm, hconv, hmeas, hprob, hv, hno⟩ :=
    exists_counterexample_unscaledGaussianPrefixBalancing_one
  obtain ⟨ε, hε, hk⟩ := h 1 1 (gaussianHypercube (Fin 1) (3 / 4)) hsymm hconv hmeas
    (by simpa only [Nat.cast_one] using hprob.le) (fun _ _ ↦ 1) hv
  exact hno ε hε (hk 0)

end UnscaledRefutation

/-! ### Section 4: Unconditional Prefix Komlós and Prefix Beck--Fiala Discrepancy Bounds -/

section PrefixBounds

/-- For all $n, m \in \mathbb{N}$, $\sqrt{n}\,R_{m, n}$ is a valid prefix Komlós discrepancy bound.
-/
theorem isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    IsPrefixKomlosBound n m (√(n : ℝ) * banaszczykHypercubeRadius m n) :=
  isPrefixKomlosBound_iff.mpr fun _ hv ↦
    hv.hasPrefixDiscrepancyAtMost_sqrt_mul_banaszczykHypercubeRadius

/-- Explicit logarithmic form: for $n > 0$ and $m > 0$, $\sqrt{n}\sqrt{2\log(2nm)}$ is a valid
prefix Komlós bound for $(n, m)$. -/
theorem isPrefixKomlosBound_sqrt_mul_sqrt_two_mul_log {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsPrefixKomlosBound n m (√(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) * (m : ℝ)))) := by
  rw [← banaszczykHypercubeRadius_of_pos hm hn]
  exact isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius n m

/-- Unconditional upper bound $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{Kom}}(n, m) \le
\sqrt{n}\,R_{m, n}$ for all $n, m \in \mathbb{N}$. -/
theorem prefixKomlosDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    prefixKomlosDiscrepancy n m ≤ √(n : ℝ) * banaszczykHypercubeRadius m n :=
  prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound
    (mul_nonneg (Real.sqrt_nonneg _) (banaszczykHypercubeRadius_nonneg m n))
    (isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius n m)

/-- Explicit logarithmic upper bound $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{Kom}}(n, m) \le
\sqrt{n}\sqrt{2\log(2nm)}$ for $n > 0$ and $m > 0$. -/
theorem prefixKomlosDiscrepancy_le_sqrt_mul_sqrt_two_mul_log {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) :
    prefixKomlosDiscrepancy n m ≤ √(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) * (m : ℝ))) := by
  rw [← banaszczykHypercubeRadius_of_pos hm hn]
  exact prefixKomlosDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius n m

/-- For all $n, m \in \mathbb{N}$, $\sqrt{n}\,R_{m, n}$ is a valid prefix Beck--Fiala discrepancy
bound. -/
theorem isPrefixBeckFialaBound_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    IsPrefixBeckFialaBound n m (√(n : ℝ) * banaszczykHypercubeRadius m n) :=
  (isPrefixKomlosBound_sqrt_mul_banaszczykHypercubeRadius n m).isPrefixBeckFialaBound

/-- Explicit logarithmic form: for $n > 0$ and $m > 0$, $\sqrt{n}\sqrt{2\log(2nm)}$ is a valid
prefix Beck--Fiala bound for $(n, m)$. -/
theorem isPrefixBeckFialaBound_sqrt_mul_sqrt_two_mul_log {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsPrefixBeckFialaBound n m (√(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) * (m : ℝ)))) := by
  rw [← banaszczykHypercubeRadius_of_pos hm hn]
  exact isPrefixBeckFialaBound_sqrt_mul_banaszczykHypercubeRadius n m

/-- Unconditional upper bound $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le
\sqrt{n}\,R_{m, n}$ for all $n, m \in \mathbb{N}$. -/
theorem prefixBeckFialaDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤ √(n : ℝ) * banaszczykHypercubeRadius m n :=
  (prefixBeckFialaDiscrepancy_le_prefixKomlosDiscrepancy n m).trans
    (prefixKomlosDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius n m)

/-- Explicit logarithmic upper bound $\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le
\sqrt{n}\sqrt{2\log(2nm)}$ for $n > 0$ and $m > 0$. -/
theorem prefixBeckFialaDiscrepancy_le_sqrt_mul_sqrt_two_mul_log {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) :
    prefixBeckFialaDiscrepancy n m ≤ √(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) * (m : ℝ))) := by
  rw [← banaszczykHypercubeRadius_of_pos hm hn]
  exact prefixBeckFialaDiscrepancy_le_sqrt_mul_banaszczykHypercubeRadius n m

/-- Dimension-independent prefix Beck--Fiala bound: $\max(1, \sqrt{n}\,R_{n, n})$ is a valid prefix
Beck--Fiala discrepancy bound for all $n, m \in \mathbb{N}$. -/
theorem isPrefixBeckFialaBound_max_one_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    IsPrefixBeckFialaBound n m (max 1 (√(n : ℝ) * banaszczykHypercubeRadius n n)) :=
  isPrefixBeckFialaBound_max_of_diag
    (isPrefixBeckFialaBound_sqrt_mul_banaszczykHypercubeRadius n n)

/-- Explicit logarithmic form of the dimension-independent prefix Beck--Fiala bound: for $n > 0$ and
every $m \in \mathbb{N}$, $\max(1, \sqrt{n}\sqrt{2\log(2n^2)})$ is a valid prefix Beck--Fiala
discrepancy bound for $(n, m)$. -/
theorem isPrefixBeckFialaBound_max_one_sqrt_mul_sqrt_two_mul_log {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsPrefixBeckFialaBound n m (max 1 (√(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) ^ 2)))) := by
  have hsq : 2 * (n : ℝ) ^ 2 = 2 * (n : ℝ) * (n : ℝ) := by ring
  rw [hsq, ← banaszczykHypercubeRadius_of_pos hn hn]
  exact isPrefixBeckFialaBound_max_one_sqrt_mul_banaszczykHypercubeRadius n m

/-- Unconditional dimension-independent upper bound
$\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le \max(1, \sqrt{n}\,R_{n, n})$ for all
$n, m \in \mathbb{N}$. -/
theorem prefixBeckFialaDiscrepancy_le_max_one_sqrt_mul_banaszczykHypercubeRadius (n m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤ max 1 (√(n : ℝ) * banaszczykHypercubeRadius n n) :=
  prefixBeckFialaDiscrepancy_le_of_isPrefixBeckFialaBound
    (zero_le_one.trans (le_max_left 1 _))
    (isPrefixBeckFialaBound_max_one_sqrt_mul_banaszczykHypercubeRadius n m)

/-- Explicit logarithmic dimension-independent upper bound
$\mathrm{disc}^{\mathrm{pref}}_{\mathrm{BF}}(n, m) \le \max(1, \sqrt{n}\sqrt{2\log(2n^2)})$ for
$n > 0$ and all $m \in \mathbb{N}$. -/
theorem prefixBeckFialaDiscrepancy_le_max_one_sqrt_mul_sqrt_two_mul_log {n : ℕ} (hn : 0 < n)
    (m : ℕ) :
    prefixBeckFialaDiscrepancy n m ≤
      max 1 (√(n : ℝ) * √(2 * Real.log (2 * (n : ℝ) ^ 2))) := by
  have hsq : 2 * (n : ℝ) ^ 2 = 2 * (n : ℝ) * (n : ℝ) := by ring
  rw [hsq, ← banaszczykHypercubeRadius_of_pos hn hn]
  exact prefixBeckFialaDiscrepancy_le_max_one_sqrt_mul_banaszczykHypercubeRadius n m

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2 \to \mathbb{R}$: there exists a
nonzero Komlós sequence with strictly positive prefix variance proxy at $(0, 0)$ for which the
Chernoff tail bound and Banaszczyk prefix bound apply actively. -/
theorem exists_komlosSeq_prefixVarProxy_pos_fin2 :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ IsKomlosSeq v ∧
      0 < prefixVarProxy v 0 0 ∧
      (rademacherPiFin 2).real {ε | 1 ≤ |signedPrefixSum v 0 0 ε|} ≤
        2 * Real.exp (-1 ^ 2 / (2 * prefixVarProxy v 0 0)) ∧
      HasPrefixDiscrepancyAtMost v (√(2 : ℝ) * banaszczykHypercubeRadius 2 2) := by
  classical
  let v : Fin 2 → Fin 2 → ℝ := fun _ ↦ Pi.single 0 1
  have hv : IsKomlosSeq v := isKomlosSeq_iff.mpr fun _ ↦ single_mem_komlosBall 0 (by norm_num)
  have hσ : 0 < prefixVarProxy v 0 0 := by
    have hIic : Finset.Iic (0 : Fin 2) = {0} := by
      ext j
      simp only [Finset.mem_Iic, Fin.le_def, Fin.val_zero, Finset.mem_singleton, Fin.ext_iff,
        Nat.le_zero]
    rw [prefixVarProxy_def, hIic, Finset.sum_singleton]
    norm_num [v]
  refine ⟨v, fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congr_fun (congr_fun h 0) 0),
    hv, hσ, rademacherPi_real_abs_signedPrefixSum_ge_le hσ zero_le_one,
    hv.hasPrefixDiscrepancyAtMost_sqrt_mul_banaszczykHypercubeRadius⟩

end PrefixBounds

end Discrepancy
