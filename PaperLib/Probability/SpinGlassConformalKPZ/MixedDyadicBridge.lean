module

public import PaperLib.Probability.SpinGlassConformalKPZ.CavityBridge
public import PaperLib.Probability.SpinGlassConformalKPZ.RuellePolyEval
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedParisiTrunc
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleNode

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.TietzeExtension

/-!
# Mixed $p$-Spin Dyadic Parisi Bridge and Polynomial Observables

Provides the foundational pieces for the mixed $p$-spin cavity lower bound at finite truncation
`M`:
1. Hadamard powers `hadamardPowGen`, mixed covariance matrices `mixedCovDerivMat` and
   `mixedCovThetaMat`, and their PSD / Lipschitz / uniform bounds on `[-1, 1]`.
2. Tietze-extended continuous mixed cavity polynomial observables
   `mixedCavityPolyMap M β h L Pz Py`.
3. Finite-atom dyadic `ParisiMeasure` bridge `parisiVariationalInf_le_dyadicFunctional`.
4. Generalized Ruelle–CRP approximation `exists_posBranching_mixed_ruelle_and_crp_approx_upto`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix Polynomial

namespace ProbabilityTheory

/-! ### Hadamard powers and finite-truncation mixed $p$-spin covariance matrices -/

section MixedCovMatrices

/-- Entrywise `p`-th Hadamard power `(A^{∘p})_{ij} = (A_{ij})^p` of a matrix. -/
def hadamardPowGen {n : Type*} (A : Matrix n n ℝ) (p : ℕ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ A i j ^ p

@[simp]
lemma hadamardPow_applyGen {n : Type*} (A : Matrix n n ℝ) (p : ℕ) (i j : n) :
    hadamardPowGen A p i j = A i j ^ p := rfl

lemma continuous_hadamardPowGen {n : Type*} (p : ℕ) : Continuous (hadamardPowGen (n := n) · p) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply j).comp (continuous_apply i)).pow p

lemma posSemidef_hadamardPow_succ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) : ∀ p : ℕ, (hadamardPowGen A (p + 1)).PosSemidef
  | 0 => by
    have heq : hadamardPowGen A 1 = A := by ext i j; simp [hadamardPowGen]
    rw [heq]; exact hA
  | p + 1 => by
    have ih := posSemidef_hadamardPow_succ hA p
    have heq : hadamardPowGen A (p + 2) =
        Matrix.of fun i j ↦ hadamardPowGen A (p + 1) i j * A i j := by
      ext i j; simp [hadamardPowGen, pow_succ]
    rw [heq]
    exact posSemidef_hadamard ih hA

private lemma posSemidef_finset_sum {r : ℕ} {ι : Type*} (s : Finset ι)
    {M : ι → Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- Entrywise `ξ'_M(A_{ij})` matrix for finite truncation `M`. -/
noncomputable def mixedCovDerivMat (M : ℕ) (β : ℕ → ℝ) {n : Type*} (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ pSpinCovDeriv (pSpinTruncWeights M β) (A i j)

@[simp]
lemma mixedCovDerivMat_apply (M : ℕ) (β : ℕ → ℝ) {n : Type*}
    (A : Matrix n n ℝ) (i j : n) :
    mixedCovDerivMat M β A i j = pSpinCovDeriv (pSpinTruncWeights M β) (A i j) := rfl

/-- Entrywise `θ_M(A_{ij})` matrix for finite truncation `M`. -/
noncomputable def mixedCovThetaMat (M : ℕ) (β : ℕ → ℝ) {n : Type*} (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ pSpinCovTheta (pSpinTruncWeights M β) (A i j)

@[simp]
lemma mixedCovThetaMat_apply (M : ℕ) (β : ℕ → ℝ) {n : Type*}
    (A : Matrix n n ℝ) (i j : n) :
    mixedCovThetaMat M β A i j = pSpinCovTheta (pSpinTruncWeights M β) (A i j) := rfl

lemma pSpinCovDeriv_trunc_eq_sum (M : ℕ) (β : ℕ → ℝ) (q : ℝ) :
    pSpinCovDeriv (pSpinTruncWeights M β) q =
      ∑ k : Fin M, ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * q ^ (k.1 + 1) := by
  rw [pSpinCovDeriv_def, tsum_eq_sum (s := Finset.range M) fun k hk ↦ ?_]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [pSpinTruncWeights_def, show k.1 + 2 < M + 2 by omega]
  · rw [Finset.mem_range, not_lt] at hk
    simp [pSpinTruncWeights_def, show ¬ k + 2 < M + 2 by omega]

lemma pSpinCovTheta_trunc_eq_sum (M : ℕ) (β : ℕ → ℝ) (q : ℝ) :
    pSpinCovTheta (pSpinTruncWeights M β) q =
      ∑ k : Fin M, ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * q ^ (k.1 + 2) := by
  rw [pSpinCovTheta_def, pSpinCovDeriv_trunc_eq_sum, pSpinCovSeries_pSpinTruncWeights_eq,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

lemma continuous_mixedCovDerivMat (M : ℕ) (β : ℕ → ℝ) {n : Type*} :
    Continuous (mixedCovDerivMat M β (n := n)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [mixedCovDerivMat_apply, pSpinCovDeriv_trunc_eq_sum]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (((continuous_apply j).comp (continuous_apply i)).pow (k.1 + 1))

lemma continuous_mixedCovThetaMat (M : ℕ) (β : ℕ → ℝ) {n : Type*} :
    Continuous (mixedCovThetaMat M β (n := n)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [mixedCovThetaMat_apply, pSpinCovTheta_trunc_eq_sum]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (((continuous_apply j).comp (continuous_apply i)).pow (k.1 + 2))

lemma posSemidef_mixedCovDerivMat (M : ℕ) (β : ℕ → ℝ) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    (mixedCovDerivMat M β A).PosSemidef := by
  have heq : mixedCovDerivMat M β A =
      ∑ k : Fin M, (((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2) • hadamardPowGen A (k.1 + 1) := by
    ext i j
    simp only [mixedCovDerivMat_apply, pSpinCovDeriv_trunc_eq_sum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hadamardPow_applyGen]
  rw [heq]
  refine posSemidef_finset_sum Finset.univ fun k _ ↦
    posSemidef_smul (by positivity) (posSemidef_hadamardPow_succ hA k.1)

lemma posSemidef_mixedCovThetaMat (M : ℕ) (β : ℕ → ℝ) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    (mixedCovThetaMat M β A).PosSemidef := by
  have heq : mixedCovThetaMat M β A =
      ∑ k : Fin M, (((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2) • hadamardPowGen A (k.1 + 2) := by
    ext i j
    simp only [mixedCovThetaMat_apply, pSpinCovTheta_trunc_eq_sum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hadamardPow_applyGen]
  rw [heq]
  refine posSemidef_finset_sum Finset.univ fun k _ ↦
    posSemidef_smul (by positivity) (posSemidef_hadamardPow_succ hA (k.1 + 1))

private lemma abs_pow_sub_pow_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ∀ p : ℕ, |x ^ p - y ^ p| ≤ (p : ℝ) * |x - y|
  | 0 => by simp
  | p + 1 => by
    have ih := abs_pow_sub_pow_le hx hy p
    have heq : x ^ (p + 1) - y ^ (p + 1) = (x - y) * x ^ p + y * (x ^ p - y ^ p) := by ring
    rw [heq]
    have hxp : |x ^ p| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
    calc |(x - y) * x ^ p + y * (x ^ p - y ^ p)|
        ≤ |x - y| * |x ^ p| + |y| * |x ^ p - y ^ p| := by
          simpa [abs_mul] using abs_add_le ((x - y) * x ^ p) (y * (x ^ p - y ^ p))
      _ ≤ |x - y| * 1 + 1 * ((p : ℝ) * |x - y|) :=
          add_le_add (mul_le_mul_of_nonneg_left hxp (abs_nonneg _))
            (mul_le_mul hy ih (abs_nonneg _) zero_le_one)
      _ = ((p + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

lemma abs_pSpinCovDeriv_trunc_le (M : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |pSpinCovDeriv (pSpinTruncWeights M β) x| ≤ pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
  simp only [pSpinCovDeriv_trunc_eq_sum, one_pow, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)

lemma abs_pSpinCovTheta_trunc_le (M : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |pSpinCovTheta (pSpinTruncWeights M β) x| ≤ pSpinCovTheta (pSpinTruncWeights M β) 1 := by
  simp only [pSpinCovTheta_trunc_eq_sum, one_pow, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)

lemma pSpinCovSecondDeriv_trunc_eq_sum (M : ℕ) (β : ℕ → ℝ) (q : ℝ) :
    pSpinCovSecondDeriv (pSpinTruncWeights M β) q =
      ∑ k : Fin M, ((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) *
        β (k.1 + 2) ^ 2 * q ^ k.1 := by
  rw [pSpinCovSecondDeriv_def, tsum_eq_sum (s := Finset.range M) fun k hk ↦ ?_]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [pSpinTruncWeights_def, show k.1 + 2 < M + 2 by omega]
  · rw [Finset.mem_range, not_lt] at hk
    simp [pSpinTruncWeights_def, show ¬ k + 2 < M + 2 by omega]

lemma abs_pSpinCovDeriv_trunc_sub_le (M : ℕ) (β : ℕ → ℝ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |pSpinCovDeriv (pSpinTruncWeights M β) x - pSpinCovDeriv (pSpinTruncWeights M β) y| ≤
      pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * |x - y| := by
  rw [pSpinCovDeriv_trunc_eq_sum, pSpinCovDeriv_trunc_eq_sum, pSpinCovSecondDeriv_trunc_eq_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have heq : ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * x ^ (k.1 + 1) -
      ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * y ^ (k.1 + 1) =
      (((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2) * (x ^ (k.1 + 1) - y ^ (k.1 + 1)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity), one_pow, mul_one]
  calc ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * |x ^ (k.1 + 1) - y ^ (k.1 + 1)|
      ≤ ((k.1 + 2 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le hx hy (k.1 + 1)) (by positivity)
    _ = ((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * |x - y| := by ring

lemma abs_pSpinCovTheta_trunc_sub_le' (M : ℕ) (β : ℕ → ℝ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |pSpinCovTheta (pSpinTruncWeights M β) x - pSpinCovTheta (pSpinTruncWeights M β) y| ≤
      pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * |x - y| := by
  rw [pSpinCovTheta_trunc_eq_sum, pSpinCovTheta_trunc_eq_sum, pSpinCovSecondDeriv_trunc_eq_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have heq : ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * x ^ (k.1 + 2) -
      ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * y ^ (k.1 + 2) =
      (((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2) * (x ^ (k.1 + 2) - y ^ (k.1 + 2)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity), one_pow, mul_one]
  calc ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * |x ^ (k.1 + 2) - y ^ (k.1 + 2)|
      ≤ ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * (((k.1 + 2 : ℕ) : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le hx hy (k.1 + 2)) (by positivity)
    _ = ((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * β (k.1 + 2) ^ 2 * |x - y| := by ring

lemma isAdmissiblePSpinWeights_pSpinTruncWeights_self (M : ℕ) (β : ℕ → ℝ) :
    IsAdmissiblePSpinWeights (pSpinTruncWeights M β) := by
  rw [isAdmissiblePSpinWeights_iff]
  refine summable_of_ne_finset_zero (s := Finset.range M) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [pSpinTruncWeights_def, show ¬ k + 2 < M + 2 by omega]

end MixedCovMatrices

/-! ### Continuous mixed cavity polynomial observables on `OverlapArray` -/

section MixedCavityPolyObservable

/-- Raw mixed-$p$-spin cavity polynomial functional on `OverlapArray`, using Gaussian product
expectations of truncated `2 cosh(z + h)` and `exp(y)` against covariance matrices
`mixedCovDerivMat M β (principalMat r Q)` and `mixedCovThetaMat M β (principalMat r Q)`. -/
noncomputable def mixedCavityPolyRaw (M : ℕ) (β : ℕ → ℝ) (h L : ℝ) (Pz Py : ℝ[X])
    (Q : OverlapArray) : ℝ :=
  (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
    Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
      (mixedCovDerivMat M β (principalMat r Q))) -
  (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
    Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
      (mixedCovThetaMat M β (principalMat r Q)))

lemma mixedCavityPolyRaw_def (M : ℕ) (β : ℕ → ℝ) (h L : ℝ) (Pz Py : ℝ[X])
    (Q : OverlapArray) :
    mixedCavityPolyRaw M β h L Pz Py Q =
      (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (mixedCovDerivMat M β (principalMat r Q))) -
      (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (mixedCovThetaMat M β (principalMat r Q))) := rfl

lemma abs_mixedCavityPolyRaw_le (M : ℕ) (β : ℕ → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) (Q : OverlapArray) :
    |mixedCavityPolyRaw M β h L Pz Py Q| ≤ cavityPolyBound h L Pz Py := by
  have hfz : ∀ z, |2 * Real.cosh (satL L z + h)| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm.1])]
    exact hm.2
  have hfy : ∀ y, |Real.exp (satL L y)| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  have h1 : |Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
      Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
        (mixedCovDerivMat M β (principalMat r Q))| ≤
      |Pz.eval 0| + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussProdExpect_le (by fun_prop) (by positivity) hfz r _) (abs_nonneg _)
  have h2 : |Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
      Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
        (mixedCovThetaMat M β (principalMat r Q))| ≤
      |Py.eval 0| + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        |Py.coeff r| * (Real.exp L) ^ r := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussProdExpect_le (by fun_prop) (Real.exp_pos _).le hfy r _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuousOn_mixedCavityPolyRaw (M : ℕ) (β : ℕ → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) :
    ContinuousOn (mixedCavityPolyRaw M β h L Pz Py) psdOverlapCone := by
  have hfz : Continuous (fun z ↦ 2 * Real.cosh (satL L z + h)) := by fun_prop
  have hfy : Continuous (fun y ↦ Real.exp (satL L y)) := by fun_prop
  have hfz_bdd : ∀ z, |2 * Real.cosh (satL L z + h)| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm.1])]
    exact hm.2
  have hfy_bdd : ∀ y, |Real.exp (satL L y)| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  have h1 : ContinuousOn (fun Q : OverlapArray ↦ Pz.eval 0 +
      ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (mixedCovDerivMat M β (principalMat r Q))) psdOverlapCone := by
    refine continuousOn_const.add (continuousOn_finsetSum _ fun r _ ↦ continuousOn_const.mul ?_)
    have hcont_g := continuousOn_gaussProdExpect hfz (by positivity) hfz_bdd r
    have hmap : Continuous (fun Q : OverlapArray ↦ mixedCovDerivMat M β (principalMat r Q)) :=
      (continuous_mixedCovDerivMat M β).comp (continuous_principalMat r)
    exact hcont_g.comp hmap.continuousOn fun Q hQ ↦
      posSemidef_mixedCovDerivMat M β (posSemidef_principalMat hQ)
  have h2 : ContinuousOn (fun Q : OverlapArray ↦ Py.eval 0 +
      ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (mixedCovThetaMat M β (principalMat r Q))) psdOverlapCone := by
    refine continuousOn_const.add (continuousOn_finsetSum _ fun r _ ↦ continuousOn_const.mul ?_)
    have hcont_g := continuousOn_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r
    have hmap : Continuous (fun Q : OverlapArray ↦ mixedCovThetaMat M β (principalMat r Q)) :=
      (continuous_mixedCovThetaMat M β).comp (continuous_principalMat r)
    exact hcont_g.comp hmap.continuousOn fun Q hQ ↦
      posSemidef_mixedCovThetaMat M β (posSemidef_principalMat hQ)
  exact h1.sub h2

/-- Existence of a bounded continuous Tietze extension of `mixedCavityPolyRaw` from
`psdOverlapCone` to all of `OverlapArray`. -/
lemma exists_mixedCavityPolyMap (M : ℕ) (β : ℕ → ℝ) (h L : ℝ) (Pz Py : ℝ[X]) :
    ∃ F : OverlapArray →ᵇ ℝ,
      (∀ Q, |F Q| ≤ cavityPolyBound h L Pz Py) ∧
      ((0 ≤ L) → ∀ Q ∈ psdOverlapCone, F Q = mixedCavityPolyRaw M β h L Pz Py Q) := by
  by_cases hL : 0 ≤ L
  · let B := cavityPolyBound h L Pz Py
    have hB : 0 ≤ B := cavityPolyBound_nonneg h L Pz Py
    let f : psdOverlapCone →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun Q : psdOverlapCone ↦ mixedCavityPolyRaw M β h L Pz Py Q.1)
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_mixedCavityPolyRaw M β h hL Pz Py))
        B fun Q ↦ by
          rw [Real.norm_eq_abs]; exact abs_mixedCavityPolyRaw_le M β h hL Pz Py Q.1
    obtain ⟨g, hg_mem, hg_eq⟩ :=
      BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed
        f isClosed_psdOverlapCone (t := Set.Icc (-B) B)
        (fun Q ↦ abs_le.mp (abs_mixedCavityPolyRaw_le M β h hL Pz Py Q.1))
        ⟨0, by linarith, hB⟩
    refine ⟨g, fun Q ↦ abs_le.mpr (hg_mem Q), fun _ Q hQ ↦ ?_⟩
    exact congrFun (congrArg DFunLike.coe hg_eq) ⟨Q, hQ⟩
  · refine ⟨0, fun _ ↦ by simpa using cavityPolyBound_nonneg h L Pz Py,
      fun hc ↦ (hL hc).elim⟩

/-- Tietze-extended bounded continuous mixed-$p$-spin cavity polynomial observable on
`OverlapArray`, agreeing with `mixedCavityPolyRaw M β h L Pz Py` on `psdOverlapCone` when
`0 ≤ L`. -/
noncomputable def mixedCavityPolyMap (M : ℕ) (β : ℕ → ℝ) (h L : ℝ) (Pz Py : ℝ[X]) :
    OverlapArray →ᵇ ℝ :=
  (exists_mixedCavityPolyMap M β h L Pz Py).choose

lemma abs_mixedCavityPolyMap_le (M : ℕ) (β : ℕ → ℝ) (h L : ℝ) (Pz Py : ℝ[X])
    (Q : OverlapArray) :
    |mixedCavityPolyMap M β h L Pz Py Q| ≤ cavityPolyBound h L Pz Py :=
  (exists_mixedCavityPolyMap M β h L Pz Py).choose_spec.1 Q

lemma mixedCavityPolyMap_eq_raw (M : ℕ) (β : ℕ → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) {Q : OverlapArray} (hQ : Q ∈ psdOverlapCone) :
    mixedCavityPolyMap M β h L Pz Py Q = mixedCavityPolyRaw M β h L Pz Py Q :=
  (exists_mixedCavityPolyMap M β h L Pz Py).choose_spec.2 hL Q hQ

end MixedCavityPolyObservable

/-! ### Finite-atom dyadic `ParisiMeasure` bridge -/

section DyadicParisiMeasure

private def dyadicExtLevel (k : ℕ) (m : Fin k → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if h : j - 1 < k then m ⟨j - 1, h⟩ else 1

private lemma dyadicExtLevel_zero {k : ℕ} (m : Fin k → ℝ) : dyadicExtLevel k m 0 = 0 := rfl

private lemma dyadicExtLevel_succ_lt {k : ℕ} (m : Fin k → ℝ) {r : ℕ} (hr : r < k) :
    dyadicExtLevel k m (r + 1) = m ⟨r, hr⟩ := by
  simp [dyadicExtLevel, hr]

private lemma dyadicExtLevel_succ_last (k : ℕ) (m : Fin k → ℝ) :
    dyadicExtLevel k m (k + 1) = 1 := by
  simp [dyadicExtLevel]

private lemma monotone_dyadicExtLevel {k : ℕ} {m : Fin k → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) :
    ∀ {a b : ℕ}, a ≤ b → dyadicExtLevel k m a ≤ dyadicExtLevel k m b := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    rw [dyadicExtLevel_zero]
    dsimp only [dyadicExtLevel]
    split_ifs
    · exact le_rfl
    · exact (hm0 _).1
    · exact zero_le_one
  · have hb : b ≠ 0 := by omega
    simp only [dyadicExtLevel, ha, hb, ↓reduceIte]
    split_ifs with h1 h2 h2
    · exact hm_mono (Fin.mk_le_mk.mpr (by omega))
    · exact (hm0 _).2
    · omega
    · exact le_rfl

private noncomputable def dyadicPt (n : ℕ) (j : Fin (2 ^ n + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(j.1 : ℝ) / (2 : ℝ) ^ n, div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩

private noncomputable def dyadicWeight {n : ℕ} (m : Fin (2 ^ n) → ℝ)
    (j : Fin (2 ^ n + 1)) : ℝ :=
  dyadicExtLevel (2 ^ n) m (j.1 + 1) - dyadicExtLevel (2 ^ n) m j.1

private lemma dyadicWeight_nonneg {n : ℕ} {m : Fin (2 ^ n) → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) (j : Fin (2 ^ n + 1)) :
    0 ≤ dyadicWeight m j :=
  sub_nonneg.mpr (monotone_dyadicExtLevel hm0 hm_mono (Nat.le_succ j.1))

private lemma sum_dyadicWeight {n : ℕ} (m : Fin (2 ^ n) → ℝ) :
    ∑ j : Fin (2 ^ n + 1), dyadicWeight m j = 1 := by
  have hsum : (∑ j : Fin (2 ^ n + 1), dyadicWeight m j) =
      ∑ j ∈ Finset.range (2 ^ n + 1),
        (dyadicExtLevel (2 ^ n) m (j + 1) - dyadicExtLevel (2 ^ n) m j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hsum, Finset.sum_range_sub (dyadicExtLevel (2 ^ n) m) (2 ^ n + 1),
    dyadicExtLevel_succ_last, dyadicExtLevel_zero, sub_zero]

private lemma sum_ofReal_smul_dirac_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) t =
      ∑ i ∈ s, ENNReal.ofReal (w i) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ht, ih]
    rfl

private lemma integral_sum_ofReal_smul_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → α)
    (f : α → ℝ) (hf : ∀ i, Integrable f (Measure.dirac (x i))) :
    (∫ a, f a ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i))) =
      ∑ i ∈ s, w i * f (x i) := by
  classical
  have hsm (t : Finset ι) :
      Integrable f (∑ j ∈ t, ENNReal.ofReal (w j) • Measure.dirac (x j)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj iht =>
      rw [Finset.sum_insert hj]
      exact ((hf j).smul_measure ENNReal.ofReal_ne_top).add_measure iht
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure ((hf i).smul_measure ENNReal.ofReal_ne_top) (hsm s),
      integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac, ih]

private noncomputable def dyadicParisiMeasure (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) : ParisiMeasure :=
  ⟨∑ j : Fin (2 ^ n + 1), (dyadicWeight m j).toNNReal • Measure.dirac (dyadicPt n j),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      simp_rw [Real.coe_toNNReal _ (dyadicWeight_nonneg hm0 hm_mono _)]
      exact sum_dyadicWeight m)
      (dyadicPt n)⟩

private lemma dyadicParisiMeasure_toMeasure_eq (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) :
    (dyadicParisiMeasure n hm0 hm_mono : Measure (Set.Icc (0 : ℝ) 1)) =
      ∑ j : Fin (2 ^ n + 1), ENNReal.ofReal (dyadicWeight m j) •
        Measure.dirac (dyadicPt n j) := by
  refine Measure.ext fun t ht ↦ ?_
  change (∑ j : Fin (2 ^ n + 1), (dyadicWeight m j).toNNReal •
      Measure.dirac (dyadicPt n j)) t = _
  have h1 : (∑ j : Fin (2 ^ n + 1), (dyadicWeight m j).toNNReal •
      Measure.dirac (dyadicPt n j)) t =
      ∑ j : Fin (2 ^ n + 1), ENNReal.ofReal (dyadicWeight m j) *
        Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (dyadicPt n j) := by
    classical
    induction (Finset.univ : Finset (Fin (2 ^ n + 1))) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply,
        Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ ht, ih]
      rfl
  rw [h1, sum_ofReal_smul_dirac_apply _ _ _ ht]

private lemma parisiCDF_dyadicParisiMeasure_eq (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) (r : Fin (2 ^ n))
    {t : ℝ} (ht_lo : (r.1 : ℝ) / (2 : ℝ) ^ n ≤ t)
    (ht_hi : t < ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :
    parisiCDF (dyadicParisiMeasure n hm0 hm_mono) t = m r := by
  let A : Set (Set.Icc (0 : ℝ) 1) := {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hmem_iff (j : Fin (2 ^ n + 1)) : dyadicPt n j ∈ A ↔ j.1 ≤ r.1 := by
    simp only [A, Set.mem_ofPred_eq, dyadicPt]
    constructor
    · intro hle
      have hlt : (j.1 : ℝ) / (2 : ℝ) ^ n < ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        hle.trans_lt ht_hi
      have hj_lt : (j.1 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) :=
        (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hlt
      have hj_nat : j.1 < r.1 + 1 := by exact_mod_cast hj_lt
      omega
    · intro hle
      have hdiv : (j.1 : ℝ) / (2 : ℝ) ^ n ≤ (r.1 : ℝ) / (2 : ℝ) ^ n := by gcongr
      exact hdiv.trans ht_lo
  rw [parisiCDF_def, Measure.real_def, dyadicParisiMeasure_toMeasure_eq,
    sum_ofReal_smul_dirac_apply _ _ _ hA_meas]
  have hind (j : Fin (2 ^ n + 1)) :
      ENNReal.ofReal (dyadicWeight m j) *
          Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (dyadicPt n j) =
        ENNReal.ofReal (if j.1 ≤ r.1 then dyadicWeight m j else 0) := by
    by_cases hj : j.1 ≤ r.1
    · have hm : dyadicPt n j ∈ A := (hmem_iff j).mpr hj
      simp [hm, hj]
    · have hnm : dyadicPt n j ∉ A := fun h ↦ hj ((hmem_iff j).mp h)
      simp [hnm, hj]
  have hsum_ofReal :
      (∑ j : Fin (2 ^ n + 1),
        ENNReal.ofReal (dyadicWeight m j) *
          Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (dyadicPt n j)) =
      ENNReal.ofReal (∑ j : Fin (2 ^ n + 1),
        if j.1 ≤ r.1 then dyadicWeight m j else 0) := by
    simp_rw [hind]
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro j _
    split_ifs
    · exact dyadicWeight_nonneg hm0 hm_mono j
    · exact le_rfl
  rw [hsum_ofReal, ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact dyadicWeight_nonneg hm0 hm_mono j
    · exact le_rfl)]
  have hsum_eq : (∑ j : Fin (2 ^ n + 1), if j.1 ≤ r.1 then dyadicWeight m j else 0) =
      ∑ j ∈ Finset.range (r.1 + 1),
        (dyadicExtLevel (2 ^ n) m (j + 1) - dyadicExtLevel (2 ^ n) m j) := by
    let s : Finset (Fin (2 ^ n + 1)) := Finset.univ.filter (fun j ↦ j.1 ≤ r.1)
    let e : s ≃ Fin (r.1 + 1) :=
      { toFun := fun j ↦ ⟨j.1.1, by
          have hj := (Finset.mem_filter.mp j.2).2; omega⟩
        invFun := fun i ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only; omega⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_filter (p := fun j : Fin (2 ^ n + 1) ↦ j.1 ≤ r.1), ← Finset.sum_coe_sort]
    calc ∑ j : s, dyadicWeight m j.1
        = ∑ i : Fin (r.1 + 1),
            (dyadicExtLevel (2 ^ n) m (i.1 + 1) - dyadicExtLevel (2 ^ n) m i.1) :=
          Fintype.sum_equiv e (fun j : s ↦ dyadicWeight m j.1)
            (fun i : Fin (r.1 + 1) ↦
              dyadicExtLevel (2 ^ n) m (i.1 + 1) - dyadicExtLevel (2 ^ n) m i.1)
            (fun _ ↦ rfl)
      _ = ∑ j ∈ Finset.range (r.1 + 1),
            (dyadicExtLevel (2 ^ n) m (j + 1) - dyadicExtLevel (2 ^ n) m j) :=
          Fin.sum_univ_eq_sum_range
            (fun j : ℕ ↦ dyadicExtLevel (2 ^ n) m (j + 1) - dyadicExtLevel (2 ^ n) m j)
            (r.1 + 1)
  rw [hsum_eq, Finset.sum_range_sub (dyadicExtLevel (2 ^ n) m),
    dyadicExtLevel_succ_lt m r.2, dyadicExtLevel_zero, sub_zero]

private lemma parisiDyadicBackward_block {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (n : ℕ) {m : Fin (2 ^ n) → ℝ} (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m)
    (d : ℕ) :
    ∀ (b : ℕ) (hb : b ≤ 2 ^ n), ∀ x : ℝ,
      parisiDyadicBackward β (dyadicParisiMeasure n hm0 hm_mono) (n + d) (b * 2 ^ d) x =
        parisiCascadeOp
          (fun r : Fin b ↦ m ⟨2 ^ n - b + r.1, by have := r.2; omega⟩)
          (fun r : Fin b ↦
            pSpinCovDeriv β (((2 ^ n - b + r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - b + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) x
  | 0, _, x => by simp
  | b + 1, hb, x => by
    let ζ := dyadicParisiMeasure n hm0 hm_mono
    have hlt_b : b < 2 ^ n := Nat.lt_of_succ_le hb
    have ih := fun y ↦ parisiDyadicBackward_block hβ n hm0 hm_mono d b hlt_b.le y
    have hpow : 2 ^ (n + d) = 2 ^ n * 2 ^ d := by rw [pow_add]
    let r₀ : ℕ := 2 ^ n - (b + 1)
    have hr₀ : r₀ < 2 ^ n := by omega
    have hinner_step :
        ∀ (t : ℕ), t ≤ 2 ^ d → ∀ y : ℝ,
          parisiDyadicBackward β ζ (n + d) (b * 2 ^ d + t) y =
            parisiStepOp (m ⟨r₀, hr₀⟩)
              (pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)) -
                pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d - t : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)))
              (parisiDyadicBackward β ζ (n + d) (b * 2 ^ d)) y := by
      intro t ht y
      induction t generalizing y with
      | zero =>
        simp [sub_self, parisiStepOp_zero_var]
      | succ t ih_t =>
        have ht_lt : t < 2 ^ d := Nat.lt_of_succ_le ht
        have hstep_lt : b * 2 ^ d + t < 2 ^ (n + d) := by
          rw [hpow]
          have : b * 2 ^ d + t < b * 2 ^ d + 2 ^ d := by omega
          have : (b + 1) * 2 ^ d ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right _ hb
          linarith
        have hr_eq : 2 ^ (n + d) - 1 - (b * 2 ^ d + t) = r₀ * 2 ^ d + (2 ^ d - 1 - t) := by
          have h2n : 2 ^ n = r₀ + (b + 1) := by dsimp only [r₀]; omega
          have h_eq : 2 ^ (n + d) = r₀ * 2 ^ d + b * 2 ^ d + 2 ^ d := by
            rw [hpow, h2n]; ring
          rw [h_eq]
          omega
        let rN : ℕ := r₀ * 2 ^ d + (2 ^ d - 1 - t)
        let qR : ℝ := (rN : ℝ) / (2 : ℝ) ^ (n + d)
        let qNext : ℝ := ((rN + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)
        have hrN_succ : rN + 1 = r₀ * 2 ^ d + 2 ^ d - t := by dsimp only [rN]; omega
        have hrN_lo : ((r₀ : ℝ) / (2 : ℝ) ^ n) ≤ qR := by
          have hq : (r₀ : ℝ) / (2 : ℝ) ^ n = ((r₀ * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            rw [pow_add]; push_cast; ring
          rw [hq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r₀ * 2 ^ d ≤ rN))
            (by positivity)
        have hrN_hi : qR < ((r₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          have hq : ((r₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n =
              (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ)) / (2 : ℝ) ^ (n + d) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            rw [pow_add]; push_cast; ring
          rw [hq]
          refine div_lt_div_of_pos_right ?_ (by positivity)
          exact_mod_cast (by dsimp only [rN]; omega : rN < r₀ * 2 ^ d + 2 ^ d)
        have hcdf_eq : parisiCDF ζ qR = m ⟨r₀, hr₀⟩ :=
          parisiCDF_dyadicParisiMeasure_eq n hm0 hm_mono ⟨r₀, hr₀⟩ hrN_lo hrN_hi
        have hsucc_eq : parisiDyadicBackward β ζ (n + d) (b * 2 ^ d + (t + 1)) y =
            parisiStepOp (m ⟨r₀, hr₀⟩) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
              (parisiDyadicBackward β ζ (n + d) (b * 2 ^ d + t)) y := by
          change parisiDyadicBackward β ζ (n + d) ((b * 2 ^ d + t) + 1) y = _
          rw [parisiDyadicBackward_succ_lt β ζ (n + d) (b * 2 ^ d + t) hstep_lt]
          change parisiStepOp
              (parisiCDF ζ (((2 ^ (n + d) - 1 - (b * 2 ^ d + t) : ℕ) : ℝ) /
                (2 : ℝ) ^ (n + d)))
              (pSpinCovDeriv β (((2 ^ (n + d) - 1 - (b * 2 ^ d + t) + 1 : ℕ) : ℝ) /
                  (2 : ℝ) ^ (n + d)) -
                pSpinCovDeriv β (((2 ^ (n + d) - 1 - (b * 2 ^ d + t) : ℕ) : ℝ) /
                  (2 : ℝ) ^ (n + d)))
              (parisiDyadicBackward β ζ (n + d) (b * 2 ^ d + t)) y = _
          rw [hr_eq]
          change parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            _ y = _
          rw [hcdf_eq]
        have hf_lip : ∀ a₁ a₂,
            |parisiDyadicBackward β ζ (n + d) (b * 2 ^ d) a₁ -
              parisiDyadicBackward β ζ (n + d) (b * 2 ^ d) a₂| ≤ |a₁ - a₂| :=
          parisiDyadicBackward_lipschitz_one β ζ (n + d) (b * 2 ^ d)
        have htop_nat : r₀ * 2 ^ d + 2 ^ d ≤ 2 ^ (n + d) := by
          rw [hpow]
          calc r₀ * 2 ^ d + 2 ^ d = (r₀ + 1) * 2 ^ d := by ring
            _ ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        have hqR_mem : qR ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
          exact_mod_cast (by dsimp only [rN]; omega : rN ≤ 2 ^ (n + d))
        have hqNext_mem : qNext ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
          exact_mod_cast (by dsimp only [rN]; omega : rN + 1 ≤ 2 ^ (n + d))
        have hqTop_mem : (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)) ∈
            Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast htop_nat)⟩
        have hqR_le_qNext : qR ≤ qNext := by
          dsimp only [qR, qNext]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ rN) (by positivity)
        have hqNext_le_qTop :
            qNext ≤ ((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) := by
          dsimp only [qNext]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : rN + 1 ≤ r₀ * 2 ^ d + 2 ^ d)
        have hv1 : 0 ≤ pSpinCovDeriv β qNext - pSpinCovDeriv β qR :=
          sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ hqR_mem hqNext_mem hqR_le_qNext)
        have hv2 : 0 ≤ pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)) -
            pSpinCovDeriv β qNext :=
          sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ hqNext_mem hqTop_mem hqNext_le_qTop)
        rw [hsucc_eq, funext (ih_t ht_lt.le)]
        have hqNext_eq :
            qNext = ((r₀ * 2 ^ d + 2 ^ d - t : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) := by
          dsimp only [qNext]; rw [hrN_succ]
        have hvar_eq :
            pSpinCovDeriv β qNext - pSpinCovDeriv β qR +
              (pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)) -
                pSpinCovDeriv β qNext) =
            pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d)) -
              pSpinCovDeriv β (((r₀ * 2 ^ d + 2 ^ d - (t + 1) : ℕ) : ℝ) /
                (2 : ℝ) ^ (n + d)) := by
          have hrN_sub : rN = r₀ * 2 ^ d + 2 ^ d - (t + 1) := by dsimp only [rN]; omega
          dsimp only [qR]
          rw [hrN_sub]
          ring
        rw [← hqNext_eq, parisiStepOp_semigroupGen (hm0 _).1 hv1 hv2 hf_lip y, hvar_eq]
    have hfull := hinner_step (2 ^ d) le_rfl x
    rw [show b * 2 ^ d + 2 ^ d = (b + 1) * 2 ^ d by ring, Nat.add_sub_cancel] at hfull
    rw [hfull, funext ih, parisiCascadeOp_succ]
    have hq0_eq : ((r₀ * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) = (r₀ : ℝ) / (2 : ℝ) ^ n := by
      rw [div_eq_div_iff (by positivity) (by positivity), pow_add]; push_cast; ring
    have hq1_eq : ((r₀ * 2 ^ d + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) =
        ((r₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [div_eq_div_iff (by positivity) (by positivity), pow_add]; push_cast; ring
    rw [hq0_eq, hq1_eq]
    have hm_tail :
        (fun r : Fin b ↦ m ⟨2 ^ n - b + r.1, by have := r.2; omega⟩) =
          fun r : Fin b ↦ m ⟨2 ^ n - (b + 1) + r.succ.1, by have := r.2; omega⟩ := by
      funext r; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    have hv_tail :
        (fun r : Fin b ↦
            pSpinCovDeriv β (((2 ^ n - b + r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - b + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
          fun r : Fin b ↦
            pSpinCovDeriv β (((2 ^ n - (b + 1) + r.succ.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - (b + 1) + r.succ.1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      funext r
      have hidx : 2 ^ n - (b + 1) + r.succ.1 = 2 ^ n - b + r.1 := by
        simp only [Fin.val_succ]; omega
      rw [hidx]
    rw [hm_tail, hv_tail]
    congr 2

/-- Any finite-atom dyadic Ruelle cascade value upper bounds `parisiVariationalInf`. -/
theorem parisiVariationalInf_le_dyadicFunctional {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) (n : ℕ) {m : Fin (2 ^ n) → ℝ}
    (hm0 : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) :
    let q := unifGrid (2 ^ n)
    parisiVariationalInf β h ≤
      parisiCascadeOp m
        (fun r : Fin (2 ^ n) ↦
          pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)) h -
      (1 / 2 : ℝ) * ∑ r : Fin (2 ^ n),
        m r * (pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)) := by
  let q := unifGrid (2 ^ n)
  have hq_val (t : Fin (2 ^ n + 1)) : q t = (t.1 : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [q]; rw [unifGrid_def]; simp
  let ζ := dyadicParisiMeasure n hm0 hm_mono
  have hinit_eq : ∀ N ≥ n,
      parisiDyadicInit β ζ N h =
        parisiCascadeOp m
          (fun r : Fin (2 ^ n) ↦
            pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)) h := by
    intro N hN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [parisiDyadicInit_def, show (2 : ℕ) ^ (n + d) = 2 ^ n * 2 ^ d from pow_add 2 n d]
    have hblk := parisiDyadicBackward_block hβ n hm0 hm_mono d (2 ^ n) le_rfl h
    simpa [ζ, hq_val, Nat.sub_self, zero_add, Fin.val_succ, Fin.val_castSucc] using hblk
  have hinit :
      parisiInit β ζ h =
        parisiCascadeOp m
          (fun r : Fin (2 ^ n) ↦
            pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)) h := by
    rw [parisiInit_def]
    exact (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n, fun N hN ↦ (hinit_eq N hN).symm⟩)).limUnder_eq
  have htheta :
      ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t =
        ∑ r : Fin (2 ^ n),
          m r * (pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)) := by
    rw [integral_Icc_mul_parisiCDF_eq hβ ζ]
    let fθ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ pSpinCovTheta β 1 - pSpinCovTheta β (x : ℝ)
    have hfθ_int (j : Fin (2 ^ n + 1)) : Integrable fθ (Measure.dirac (dyadicPt n j)) :=
      integrable_dirac eNorm_lt_top
    have hζ_eq : (ζ : Measure (Set.Icc (0 : ℝ) 1)) =
        ∑ j : Fin (2 ^ n + 1), ENNReal.ofReal (dyadicWeight m j) •
          Measure.dirac (dyadicPt n j) := dyadicParisiMeasure_toMeasure_eq n hm0 hm_mono
    have hint_sum :
        (∫ x : Set.Icc (0 : ℝ) 1, fθ x ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) =
          ∑ j : Fin (2 ^ n + 1), dyadicWeight m j * fθ (dyadicPt n j) := by
      rw [hζ_eq]
      exact integral_sum_ofReal_smul_dirac Finset.univ (dyadicWeight m)
        (dyadicWeight_nonneg hm0 hm_mono) (dyadicPt n) fθ hfθ_int
    rw [hint_sum]
    let F : ℕ → ℝ := fun j ↦
      pSpinCovTheta β 1 - pSpinCovTheta β ((j : ℝ) / (2 : ℝ) ^ n)
    have hterm_eq (j : Fin (2 ^ n + 1)) :
        dyadicWeight m j * fθ (dyadicPt n j) =
          (dyadicExtLevel (2 ^ n) m (j.1 + 1) - dyadicExtLevel (2 ^ n) m j.1) * F j.1 :=
      rfl
    simp_rw [hterm_eq]
    have heq_sbp :
        (∑ j : Fin (2 ^ n + 1),
          (dyadicExtLevel (2 ^ n) m (j.1 + 1) - dyadicExtLevel (2 ^ n) m j.1) * F j.1) =
          ∑ r : Fin (2 ^ n), m r * (F r.1 - F (r.1 + 1)) := by
      have hsplit :
          (∑ j : Fin (2 ^ n + 1),
            (dyadicExtLevel (2 ^ n) m (j.1 + 1) - dyadicExtLevel (2 ^ n) m j.1) * F j.1) =
            (∑ j : Fin (2 ^ n + 1), dyadicExtLevel (2 ^ n) m (j.1 + 1) * F j.1) -
              (∑ j : Fin (2 ^ n + 1), dyadicExtLevel (2 ^ n) m j.1 * F j.1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hF_last : F (2 ^ n) = 0 := by
        dsimp only [F]
        rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ n ≠ 0), sub_self]
      have h1 : (∑ j : Fin (2 ^ n + 1), dyadicExtLevel (2 ^ n) m (j.1 + 1) * F j.1) =
          ∑ r : Fin (2 ^ n), m r * F r.1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, hF_last, mul_zero, add_zero, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [dyadicExtLevel_succ_lt m r.2]
      have h2 : (∑ j : Fin (2 ^ n + 1), dyadicExtLevel (2 ^ n) m j.1 * F j.1) =
          ∑ r : Fin (2 ^ n), m r * F (r.1 + 1) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, dyadicExtLevel_zero, zero_mul, zero_add, Fin.val_succ]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [dyadicExtLevel_succ_lt m r.2]
      rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [heq_sbp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [F]
    rw [hq_val r.succ, hq_val r.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring
  have hfunc : parisiFunctional β h ζ =
      parisiCascadeOp m
        (fun r : Fin (2 ^ n) ↦
          pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)) h -
      (1 / 2 : ℝ) * ∑ r : Fin (2 ^ n),
        m r * (pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)) := by
    rw [parisiFunctional_def, hinit, htheta]
  dsimp only
  rw [← hfunc, parisiVariationalInf_def]
  exact csInf_le (isCompact_univ.image (continuous_parisiFunctionalGen hβ h) |>.bddBelow.mono
    (by simp)) ⟨ζ, rfl⟩

end DyadicParisiMeasure

/-! ### Generalized Ruelle–CRP iterated limit and finite-branching selector -/

section MixedRuelleIteratedLim

/-- Field increment vector `√(ξ'_M(q_{r+1}) - ξ'_M(q_r))` for the cavity Z-cascade. -/
noncomputable def mixedInc (M : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ)
    (r : Fin k) : ℝ :=
  √(pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
    pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc))

lemma mixedInc_def (M : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    mixedInc M β q r = √(pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
      pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc)) := rfl

/-- Field increment vector `√(θ_M(q_{r+1}) - θ_M(q_r))` for the cavity Y-cascade. -/
noncomputable def mixedRadInc (M : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ)
    (r : Fin k) : ℝ :=
  √(pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
    pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc))

lemma mixedRadInc_def (M : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ) (r : Fin k) :
    mixedRadInc M β q r = √(pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
      pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc)) := rfl

private lemma cascadeExp_one_eq_gen :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a (fun _ ↦ (1 : ℝ)) x = 1
  | 0, _, _, _, _ => by simp [cascadeExp_zero]
  | _ + 1, m, a, hm, x => by
    rw [cascadeExp_succ]
    have hinner (z : ℝ) :
        (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (fun _ ↦ (1 : ℝ)) (x + a 0 * z)) ^ (m 0) = 1 := by
      rw [cascadeExp_one_eq_gen _ _ (fun r ↦ hm r.succ) _, Real.one_rpow]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul, Real.one_rpow]

lemma ruelle_parisi_mixed_iteratedLim (M : ℕ) (β : ℕ → ℝ) (h : ℝ) {k : ℕ}
    {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q)
    (hq0 : 0 ≤ q 0) (hq1 : q (Fin.last k) ≤ 1) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B)
      (parisiCascadeOp m
        (fun r : Fin k ↦
          pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
            pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc)) h -
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m r * (pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
            pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc))) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  have ha_nn : ∀ r : Fin k, 0 ≤ mixedInc M β q r := fun _ ↦ Real.sqrt_nonneg _
  have hq_mem (t : Fin (k + 1)) : q t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq0.trans (hq (Fin.zero_le t)), (hq (Fin.le_last t)).trans hq1⟩
  have ha_sq (r : Fin k) :
      mixedInc M β q r ^ 2 =
        pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
          pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc) := by
    have hnn : 0 ≤ pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
        pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc) := by
      rw [pSpinCovDeriv_trunc_eq_sum, pSpinCovDeriv_trunc_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun s _ ↦ ?_
      rw [← mul_sub]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact pow_le_pow_left₀ (hq_mem r.castSucc).1 (hq (Fin.castSucc_le_succ r)) _
    exact Real.sq_sqrt hnn
  have hb_sq (r : Fin k) :
      mixedRadInc M β q r ^ 2 =
        pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
          pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc) := by
    have hnn : 0 ≤ pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
        pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc) := by
      rw [pSpinCovTheta_trunc_eq_sum, pSpinCovTheta_trunc_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun s _ ↦ ?_
      rw [← mul_sub]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact pow_le_pow_left₀ (hq_mem r.castSucc).1 (hq (Fin.castSucc_le_succ r)) _
    exact Real.sq_sqrt hnn
  have h1 := ruelle_log_ratio_iteratedLim m (mixedInc M β q) hm
    admissibleLeaf_two_cosh admissibleLeaf_one h
  have h2 := ruelle_log_ratio_iteratedLim m (mixedRadInc M β q) hm
    admissibleLeaf_exp admissibleLeaf_one 0
  have hL1 :
      Real.log (cascadeExp m (mixedInc M β q) (fun y ↦ 2 * Real.cosh y) h) -
          Real.log (cascadeExp m (mixedInc M β q) (fun _ ↦ 1) h) =
        parisiCascadeOp m
          (fun r : Fin k ↦
            pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
              pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc)) h := by
    rw [log_cascadeExp_two_cosh_eq_parisiCascadeOp m (mixedInc M β q) hm_nn ha_nn h,
      cascadeExp_one_eq_gen m _ hm_nn h, Real.log_one, sub_zero]
    congr 1
    exact funext ha_sq
  have hL2 :
      Real.log (cascadeExp m (mixedRadInc M β q) Real.exp 0) -
          Real.log (cascadeExp m (mixedRadInc M β q) (fun _ ↦ 1) 0) =
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m r * (pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
            pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc)) := by
    rw [cascadeExp_exp_eq m (mixedRadInc M β q) hm_nn 0, zero_add,
      cascadeExp_one_eq_gen m _ hm_nn 0, Real.log_one, sub_zero, Real.log_exp]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hb_sq r]
  have hsub := iteratedLim_sub h1 h2
  rw [hL1, hL2] at hsub
  refine iteratedLim_congr (fun B hB ↦ ?_) hsub
  have hi1 := integrable_log_ruelleTreeZ m (mixedInc M β q) B admissibleLeaf_two_cosh hB h
  have hi2 := integrable_log_ruelleTreeZ m (mixedInc M β q) B admissibleLeaf_one hB h
  have hi3 := integrable_log_ruelleTreeZ m (mixedRadInc M β q) B admissibleLeaf_exp hB 0
  have hi4 := integrable_log_ruelleTreeZ m (mixedRadInc M β q) B admissibleLeaf_one hB 0
  exact (integral_sub (hi1.sub hi2) (hi3.sub hi4)).symm

lemma exists_posBranching_mixed_ruelle_and_crp_approx_upto (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q)
    (hq0 : 0 ≤ q 0) (hq1 : q (Fin.last k) ≤ 1) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin k → ℕ, PosBranching B ∧
      |(∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) -
        (parisiCascadeOp m
          (fun r : Fin k ↦
            pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
              pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc)) h -
          (1 / 2 : ℝ) * ∑ r : Fin k,
            m r * (pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
              pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc)))| < ε ∧
      ∀ r ∈ Finset.Ico 1 (D + 1), ∀ d : Fin r → Fin r → Fin (k + 1),
        |(∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
              ∂ruelleWeightMeasure k B) -
          crpProb k m Finset.univ d| < ε := by
  classical
  let ι := Option ((r : Finset.Ico 1 (D + 1)) × (Fin r.1 → Fin r.1 → Fin (k + 1)))
  let F : ι → (Fin k → ℕ) → ℝ := fun idx B ↦
    match idx with
    | none =>
      ∫ ω : RuelleState k B,
        ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
            Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
          (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
            Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    | some ⟨r, d⟩ =>
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (r : ℕ)
          ∂ruelleWeightMeasure k B
  let L : ι → ℝ := fun idx ↦
    match idx with
    | none =>
      parisiCascadeOp m
        (fun r : Fin k ↦
          pSpinCovDeriv (pSpinTruncWeights M β) (q r.succ) -
            pSpinCovDeriv (pSpinTruncWeights M β) (q r.castSucc)) h -
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m r * (pSpinCovTheta (pSpinTruncWeights M β) (q r.succ) -
            pSpinCovTheta (pSpinTruncWeights M β) (q r.castSucc))
    | some ⟨_, d⟩ => crpProb k m Finset.univ d
  have hlim : ∀ j : ι, IteratedLim k (F j) (L j) := by
    rintro (rfl | ⟨⟨r, hr⟩, d⟩)
    · exact ruelle_parisi_mixed_iteratedLim M β h hm hq hq0 hq1
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Finset.mem_Ico.mp hr).1)
      subst hn'
      have hS : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      by_cases hd : IsUltrametricOn (Finset.univ : Finset (Fin (n' + 1))) d
      · simpa only [F, L, Finset.card_univ, Fintype.card_fin] using
          ruelle_schwinger_gamma_iteratedLim m hm hS hd
      · have hL0 : L (some ⟨⟨n' + 1, hr⟩, d⟩) = 0 := crpProb_of_not_ultrametric m hd
        rw [hL0]
        refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 0)
        dsimp only [F]
        have hzero (ωW : RuelleWeightState k B) : leafBlockWeight m B ωW Finset.univ d = 0 :=
          leafBlockWeight_eq_zero_of_not_ultrametric m B ωW hd
        simp [hzero]
  obtain ⟨B, hB, herr⟩ := exists_of_iteratedLim_fin_ge (k := k) 1 le_rfl hlim hε
  exact ⟨B, hB, herr none, fun r hr d ↦ herr (some ⟨⟨r, hr⟩, d⟩)⟩

end MixedRuelleIteratedLim

end ProbabilityTheory
