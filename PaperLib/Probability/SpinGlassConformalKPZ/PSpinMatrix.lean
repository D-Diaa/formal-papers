module

public import PaperLib.Probability.SpinGlassConformalKPZ.CavityBridge
public import PaperLib.Probability.SpinGlassConformalKPZ.TruncWeights

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Truncated Mixed $p$-Spin Covariance Matrices and Cavity Polynomial Observables

Establishes Hadamard power PSD closure, covariance matrices `pspinCovMatZ` and `pspinCovMatY`
matching `pSpinCovDeriv (βTrunc K β)` and `pSpinCovTheta (βTrunc K β)`, Tietze-extended continuous
cavity polynomial observables `pspinCavityPolyMap` on `OverlapArray`, and the multinomial
finite-volume cavity bridge `abs_integral_pspinCavityPolyMap_sub_cavity_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix Polynomial InnerProductSpace

namespace ProbabilityTheory

/-! ### Hadamard Powers and Truncated Mixed $p$-Spin Covariance Matrices -/

section HadamardPow

/-- Entrywise Hadamard product `(A ⊙ B)_{ij} = A_{ij} * B_{ij}`. -/
def hadamardMul {n : Type*} (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ A i j * B i j

@[simp]
lemma hadamardMul_apply {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    hadamardMul A B i j = A i j * B i j := rfl

/-- Entrywise Hadamard power `(M^{\odot p})_{ij} = M_{ij}^p`. -/
def hadamardPow {n : Type*} : ℕ → Matrix n n ℝ → Matrix n n ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | p + 1, M => hadamardMul M (hadamardPow p M)

@[simp]
lemma hadamardPow_apply {n : Type*} (p : ℕ) (M : Matrix n n ℝ) (i j : n) :
    hadamardPow p M i j = (M i j) ^ p := by
  induction p with
  | zero => simp [hadamardPow]
  | succ p ih => simp [hadamardPow, ih, pow_succ']

lemma continuous_hadamardPow {n : Type*} (p : ℕ) :
    Continuous (hadamardPow (n := n) p) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have hpow : (fun M : Matrix n n ℝ ↦ hadamardPow p M i j) =
        fun M ↦ (M i j) ^ p := funext fun M ↦ hadamardPow_apply p M i j
    rw [hpow]
    exact ((continuous_apply j).comp (continuous_apply i)).pow p

lemma posSemidef_ones {r : ℕ} :
    (Matrix.of fun _ _ : Fin r ↦ (1 : ℝ)).PosSemidef := by
  have hherm : (Matrix.of fun _ _ : Fin r ↦ (1 : ℝ)).IsHermitian := by
    ext i j; simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  have hdot : star c ⬝ᵥ (Matrix.of fun _ _ : Fin r ↦ (1 : ℝ)) *ᵥ c =
      (∑ i : Fin r, c i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, one_mul, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]
  exact sq_nonneg _

/-- Any Hadamard power `M^{\odot p}` of a PSD matrix `M` is PSD. -/
theorem posSemidef_hadamardPow {r : ℕ} (p : ℕ) {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) : (hadamardPow p M).PosSemidef := by
  induction p with
  | zero => exact posSemidef_ones
  | succ p ih => exact posSemidef_hadamard hM ih

/-- Canonical derivative weights `p β_p^2` for `p = k + 2`, `k < K`. -/
noncomputable def pspinCoeffZ (β : ℕ → ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2

lemma pspinCoeffZ_def (β : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    pspinCoeffZ β K k = ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 := rfl

lemma pspinCoeffZ_nonneg (β : ℕ → ℝ) (K : ℕ) (k : Fin K) : 0 ≤ pspinCoeffZ β K k := by
  dsimp only [pspinCoeffZ]; positivity

/-- Canonical radial weights `(p - 1) β_p^2` for `p = k + 2`, `k < K`. -/
noncomputable def pspinCoeffY (β : ℕ → ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  ((k.1 + 1 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2

lemma pspinCoeffY_def (β : ℕ → ℝ) (K : ℕ) (k : Fin K) :
    pspinCoeffY β K k = ((k.1 + 1 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 := rfl

lemma pspinCoeffY_nonneg (β : ℕ → ℝ) (K : ℕ) (k : Fin K) : 0 ≤ pspinCoeffY β K k := by
  dsimp only [pspinCoeffY]; positivity

/-- Entrywise covariance matrix `∑ k, c k * M_{ij}^{k+1}` for truncated $p$-spin `Z` fields. -/
def pspinCovMatZ {K r : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, c k * (M i j) ^ (k.1 + 1)

@[simp]
lemma pspinCovMatZ_apply {K r : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    pspinCovMatZ c M i j = ∑ k : Fin K, c k * (M i j) ^ (k.1 + 1) := rfl

/-- Entrywise covariance matrix `∑ k, c k * M_{ij}^{k+2}` for truncated $p$-spin `Y` fields. -/
def pspinCovMatY {K r : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, c k * (M i j) ^ (k.1 + 2)

@[simp]
lemma pspinCovMatY_apply {K r : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    pspinCovMatY c M i j = ∑ k : Fin K, c k * (M i j) ^ (k.1 + 2) := rfl

lemma continuous_pspinCovMatZ {K r : ℕ} (c : Fin K → ℝ) :
    Continuous (pspinCovMatZ (r := r) c) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun M : Matrix (Fin r) (Fin r) ℝ ↦ ∑ k : Fin K, c k * M i j ^ (k.1 + 1)
  fun_prop

lemma continuous_pspinCovMatY {K r : ℕ} (c : Fin K → ℝ) :
    Continuous (pspinCovMatY (r := r) c) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun M : Matrix (Fin r) (Fin r) ℝ ↦ ∑ k : Fin K, c k * M i j ^ (k.1 + 2)
  fun_prop

theorem posSemidef_pspinCovMatZ {K r : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef) :
    (pspinCovMatZ c M).PosSemidef := by
  have hherm : (pspinCovMatZ c M).IsHermitian := by
    ext i j
    have hMij : M j i = M i j := by simpa using congr_fun (congr_fun hM.isHermitian i) j
    simp [Matrix.conjTranspose_apply, hMij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hdot : star x ⬝ᵥ (pspinCovMatZ c M) *ᵥ x =
      ∑ k : Fin K, c k * (star x ⬝ᵥ (hadamardPow (k.1 + 1) M) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, pspinCovMatZ_apply, hadamardPow_apply]
    have h1 : ∀ k : Fin K,
        c k * ∑ i : Fin r, x i * ∑ j : Fin r, M i j ^ (k.1 + 1) * x j =
          ∑ i : Fin r, ∑ j : Fin r, c k * (x i * (M i j ^ (k.1 + 1) * x j)) := fun k ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
    simp_rw [h1]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdot]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hc k) ((posSemidef_hadamardPow (k.1 + 1) hM).dotProduct_mulVec_nonneg x)

theorem posSemidef_pspinCovMatY {K r : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef) :
    (pspinCovMatY c M).PosSemidef := by
  have hherm : (pspinCovMatY c M).IsHermitian := by
    ext i j
    have hMij : M j i = M i j := by simpa using congr_fun (congr_fun hM.isHermitian i) j
    simp [Matrix.conjTranspose_apply, hMij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hdot : star x ⬝ᵥ (pspinCovMatY c M) *ᵥ x =
      ∑ k : Fin K, c k * (star x ⬝ᵥ (hadamardPow (k.1 + 2) M) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, pspinCovMatY_apply, hadamardPow_apply]
    have h1 : ∀ k : Fin K,
        c k * ∑ i : Fin r, x i * ∑ j : Fin r, M i j ^ (k.1 + 2) * x j =
          ∑ i : Fin r, ∑ j : Fin r, c k * (x i * (M i j ^ (k.1 + 2) * x j)) := fun k ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
    simp_rw [h1]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdot]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hc k) ((posSemidef_hadamardPow (k.1 + 2) hM).dotProduct_mulVec_nonneg x)

lemma pspinCovMatZ_eq_pSpinCovDeriv {K r : ℕ} (β : ℕ → ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    pspinCovMatZ (pspinCoeffZ β K) M i j = pSpinCovDeriv (βTrunc K β) (M i j) := by
  rw [pspinCovMatZ_apply, pSpinCovDeriv_def]
  have hzero : ∀ k ∉ Finset.range K,
      ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * (M i j) ^ (k + 1) = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  rw [tsum_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk' : k.1 + 2 < K + 2 := by omega
  simp only [pspinCoeffZ, βTrunc_def, hk', ↓reduceIte]

lemma pspinCovMatY_eq_pSpinCovTheta {K r : ℕ} (β : ℕ → ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    pspinCovMatY (pspinCoeffY β K) M i j = pSpinCovTheta (βTrunc K β) (M i j) := by
  rw [pspinCovMatY_apply, pSpinCovTheta_def, pSpinCovDeriv_def, pSpinCovSeries_def]
  have hzero1 : ∀ k ∉ Finset.range K,
      ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * (M i j) ^ (k + 1) = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  have hzero2 : ∀ k ∉ Finset.range K,
      (βTrunc K β (k + 2)) ^ 2 * (M i j) ^ (k + 2) = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk' : k.1 + 2 < K + 2 := by omega
  simp only [pspinCoeffY, βTrunc_def, hk', ↓reduceIte]
  push_cast
  ring

lemma abs_pspinCovMatZ_le {K r : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin r) :
    |pspinCovMatZ c M i j| ≤ ∑ k : Fin K, c k := by
  rw [pspinCovMatZ_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hc k), abs_pow]
  exact mul_le_of_le_one_right (hc k) (pow_le_one₀ (abs_nonneg _) (hM i j))

lemma abs_pspinCovMatY_le {K r : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin r) :
    |pspinCovMatY c M i j| ≤ ∑ k : Fin K, c k := by
  rw [pspinCovMatY_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hc k), abs_pow]
  exact mul_le_of_le_one_right (hc k) (pow_le_one₀ (abs_nonneg _) (hM i j))

end HadamardPow

/-! ### Truncated Mixed $p$-Spin Cavity Polynomial Observables -/

section PSpinCavityPoly

/-- Raw truncated mixed $p$-spin cavity polynomial observable on `OverlapArray`. -/
noncomputable def pspinCavityPolyRaw {K : ℕ} (cZ cY : Fin K → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) (Q : OverlapArray) : ℝ :=
  (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
    Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
      (pspinCovMatZ cZ (principalMat r Q))) -
  (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
    Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
      (pspinCovMatY cY (principalMat r Q)))

lemma pspinCavityPolyRaw_def {K : ℕ} (cZ cY : Fin K → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) (Q : OverlapArray) :
    pspinCavityPolyRaw cZ cY h L Pz Py Q =
      (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (pspinCovMatZ cZ (principalMat r Q))) -
      (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (pspinCovMatY cY (principalMat r Q))) := rfl

lemma abs_pspinCavityPolyRaw_le {K : ℕ} (cZ cY : Fin K → ℝ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) (Q : OverlapArray) :
    |pspinCavityPolyRaw cZ cY h L Pz Py Q| ≤ cavityPolyBound h L Pz Py := by
  have hfz : ∀ z, |2 * Real.cosh (satL L z + h)| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm.1])]
    exact hm.2
  have hfy : ∀ y, |Real.exp (satL L y)| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  have h1 : |Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
      Pz.coeff r * gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
        (pspinCovMatZ cZ (principalMat r Q))| ≤
      |Pz.eval 0| + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussProdExpect_le (by fun_prop) (by positivity) hfz r _) (abs_nonneg _)
  have h2 : |Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
      Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
        (pspinCovMatY cY (principalMat r Q))| ≤
      |Py.eval 0| + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        |Py.coeff r| * (Real.exp L) ^ r := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussProdExpect_le (by fun_prop) (Real.exp_pos _).le hfy r _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuousOn_pspinCavityPolyRaw {K : ℕ} {cZ cY : Fin K → ℝ}
    (hcZ : ∀ k, 0 ≤ cZ k) (hcY : ∀ k, 0 ≤ cY k) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) :
    ContinuousOn (pspinCavityPolyRaw cZ cY h L Pz Py) psdOverlapCone := by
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
          (pspinCovMatZ cZ (principalMat r Q))) psdOverlapCone := by
    refine continuousOn_const.add (continuousOn_finsetSum _ fun r _ ↦ continuousOn_const.mul ?_)
    have hcont_g := continuousOn_gaussProdExpect hfz (by positivity) hfz_bdd r
    have hmap : Continuous (fun Q : OverlapArray ↦ pspinCovMatZ cZ (principalMat r Q)) :=
      (continuous_pspinCovMatZ cZ).comp (continuous_principalMat r)
    exact hcont_g.comp hmap.continuousOn fun Q hQ ↦
      posSemidef_pspinCovMatZ hcZ (posSemidef_principalMat hQ)
  have h2 : ContinuousOn (fun Q : OverlapArray ↦ Py.eval 0 +
      ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (pspinCovMatY cY (principalMat r Q))) psdOverlapCone := by
    refine continuousOn_const.add (continuousOn_finsetSum _ fun r _ ↦ continuousOn_const.mul ?_)
    have hcont_g := continuousOn_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r
    have hmap : Continuous (fun Q : OverlapArray ↦ pspinCovMatY cY (principalMat r Q)) :=
      (continuous_pspinCovMatY cY).comp (continuous_principalMat r)
    exact hcont_g.comp hmap.continuousOn fun Q hQ ↦
      posSemidef_pspinCovMatY hcY (posSemidef_principalMat hQ)
  exact h1.sub h2

lemma exists_pspinCavityPolyMap {K : ℕ} (cZ cY : Fin K → ℝ) (h L : ℝ) (Pz Py : ℝ[X]) :
    ∃ F : OverlapArray →ᵇ ℝ,
      (∀ Q, |F Q| ≤ cavityPolyBound h L Pz Py) ∧
      (((∀ k, 0 ≤ cZ k) ∧ (∀ k, 0 ≤ cY k) ∧ 0 ≤ L) →
        ∀ Q ∈ psdOverlapCone, F Q = pspinCavityPolyRaw cZ cY h L Pz Py Q) := by
  by_cases hcond : (∀ k, 0 ≤ cZ k) ∧ (∀ k, 0 ≤ cY k) ∧ 0 ≤ L
  · let M := cavityPolyBound h L Pz Py
    have hM : 0 ≤ M := cavityPolyBound_nonneg h L Pz Py
    let f : psdOverlapCone →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun Q : psdOverlapCone ↦ pspinCavityPolyRaw cZ cY h L Pz Py Q.1)
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pspinCavityPolyRaw hcond.1 hcond.2.1 h hcond.2.2 Pz Py))
        M fun Q ↦ by
          rw [Real.norm_eq_abs]; exact abs_pspinCavityPolyRaw_le cZ cY h hcond.2.2 Pz Py Q.1
    obtain ⟨g, hg_mem, hg_eq⟩ :=
      BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed
        f isClosed_psdOverlapCone (t := Set.Icc (-M) M)
        (fun Q ↦ abs_le.mp (abs_pspinCavityPolyRaw_le cZ cY h hcond.2.2 Pz Py Q.1))
        ⟨0, by linarith, hM⟩
    refine ⟨g, fun Q ↦ abs_le.mpr (hg_mem Q), fun _ Q hQ ↦ ?_⟩
    exact congrFun (congrArg DFunLike.coe hg_eq) ⟨Q, hQ⟩
  · refine ⟨0, fun Q ↦ by simpa using cavityPolyBound_nonneg h L Pz Py,
      fun hc ↦ (hcond hc).elim⟩

/-- Tietze-extended bounded continuous truncated $p$-spin cavity polynomial observable on
`OverlapArray`, agreeing with `pspinCavityPolyRaw` on `psdOverlapCone`. -/
noncomputable def pspinCavityPolyMap {K : ℕ} (cZ cY : Fin K → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) : OverlapArray →ᵇ ℝ :=
  (exists_pspinCavityPolyMap cZ cY h L Pz Py).choose

lemma abs_pspinCavityPolyMap_le {K : ℕ} (cZ cY : Fin K → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) (Q : OverlapArray) :
    |pspinCavityPolyMap cZ cY h L Pz Py Q| ≤ cavityPolyBound h L Pz Py :=
  (exists_pspinCavityPolyMap cZ cY h L Pz Py).choose_spec.1 Q

lemma pspinCavityPolyMap_eq_raw {K : ℕ} {cZ cY : Fin K → ℝ}
    (hcZ : ∀ k, 0 ≤ cZ k) (hcY : ∀ k, 0 ≤ cY k) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) {Q : OverlapArray} (hQ : Q ∈ psdOverlapCone) :
    pspinCavityPolyMap cZ cY h L Pz Py Q = pspinCavityPolyRaw cZ cY h L Pz Py Q :=
  (exists_pspinCavityPolyMap cZ cY h L Pz Py).choose_spec.2 ⟨hcZ, hcY, hL⟩ Q hQ

/-- Uniform continuity of `pspinCavityPolyMap cZ cY h L Pz Py` on `unitPsdOverlapCone` with
respect to the mode weight vectors `(cZ, cY)`. -/
lemma exists_delta_pspinCavityPolyMap_coeff {K : ℕ} {cZ cY : Fin K → ℝ}
    (hcZ : ∀ k, 0 ≤ cZ k) (hcY : ∀ k, 0 ≤ cY k) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Pz Py : ℝ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ cZ' cY' : Fin K → ℝ,
      (∀ k, 0 ≤ cZ' k) → (∀ k, 0 ≤ cY' k) →
      (∑ k : Fin K, |cZ' k - cZ k|) < δ → (∑ k : Fin K, |cY' k - cY k|) < δ →
      ∀ Q ∈ unitPsdOverlapCone,
        |pspinCavityPolyMap cZ' cY' h L Pz Py Q - pspinCavityPolyMap cZ cY h L Pz Py Q| < ε := by
  let D := max Pz.natDegree Py.natDegree
  let Ccoeff : ℝ := 1 + ∑ r ∈ Finset.Ico 1 (D + 1), (|Pz.coeff r| + |Py.coeff r|)
  have hC : 1 ≤ Ccoeff :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  let SZ : ℝ := ∑ k : Fin K, cZ k
  let SY : ℝ := ∑ k : Fin K, cY k
  have hfz : Continuous (fun z ↦ 2 * Real.cosh (satL L z + h)) := by fun_prop
  have hfy : Continuous (fun y ↦ Real.exp (satL L y)) := by fun_prop
  have hfz_bdd : ∀ z, |2 * Real.cosh (satL L z + h)| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm.1])]
    exact hm.2
  have hfy_bdd : ∀ y, |Real.exp (satL L y)| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  have hε' : 0 < ε / (2 * Ccoeff) := by positivity
  have hz_all : ∀ r ∈ Finset.Ico 1 (D + 1), ∃ δr > 0,
      ∀ A B : Matrix (Fin r) (Fin r) ℝ,
        A.PosSemidef → (∀ i j, |A i j| ≤ SZ + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ SZ + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r A -
          gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r B| < ε / (2 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfz (by positivity) hfz_bdd r (SZ + 1) hε'
  have hy_all : ∀ r ∈ Finset.Ico 1 (D + 1), ∃ δr > 0,
      ∀ A B : Matrix (Fin r) (Fin r) ℝ,
        A.PosSemidef → (∀ i j, |A i j| ≤ SY + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ SY + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect (fun y ↦ Real.exp (satL L y)) r A -
          gaussProdExpect (fun y ↦ Real.exp (satL L y)) r B| < ε / (2 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r (SY + 1) hε'
  choose δz hδz_pos hδz using hz_all
  choose δy hδy_pos hδy using hy_all
  let s := Finset.Ico 1 (D + 1)
  by_cases hs_ne : s.attach.Nonempty
  swap
  · refine ⟨1, zero_lt_one, fun cZ' cY' hcZ' hcY' _ _ Q hQ ↦ ?_⟩
    have hQpsd : Q ∈ psdOverlapCone := (mem_unitPsdOverlapCone_iff.mp hQ).1
    rw [pspinCavityPolyMap_eq_raw hcZ' hcY' h hL Pz Py hQpsd,
      pspinCavityPolyMap_eq_raw hcZ hcY h hL Pz Py hQpsd,
      pspinCavityPolyRaw_def, pspinCavityPolyRaw_def]
    have hD0 : D = 0 := by
      by_contra hne
      have hpos : 0 < D := Nat.pos_of_ne_zero hne
      exact hs_ne ⟨⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ hpos⟩⟩,
        Finset.mem_attach _ _⟩
    have hPz0 : Pz.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq hD0)
    have hPy0 : Py.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq hD0)
    simp [hPz0, hPy0, hε]
  let mZ : ℝ := s.attach.inf' hs_ne fun r ↦ δz r.1 r.2
  let mY : ℝ := s.attach.inf' hs_ne fun r ↦ δy r.1 r.2
  have hmZ : 0 < mZ := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδz_pos r.1 r.2
  have hmY : 0 < mY := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδy_pos r.1 r.2
  refine ⟨min 1 (min mZ mY), lt_min zero_lt_one (lt_min hmZ hmY), ?_⟩
  intro cZ' cY' hcZ' hcY' hZ hY Q hQ
  have hQpsd : Q ∈ psdOverlapCone := (mem_unitPsdOverlapCone_iff.mp hQ).1
  rw [pspinCavityPolyMap_eq_raw hcZ' hcY' h hL Pz Py hQpsd,
    pspinCavityPolyMap_eq_raw hcZ hcY h hL Pz Py hQpsd,
    pspinCavityPolyRaw_def, pspinCavityPolyRaw_def]
  have hmZ_le : ∀ r (hr : r ∈ s), mZ ≤ δz r hr := fun r hr ↦
    Finset.inf'_le (fun u : s ↦ δz u.1 u.2) (Finset.mem_attach s ⟨r, hr⟩)
  have hmY_le : ∀ r (hr : r ∈ s), mY ≤ δy r hr := fun r hr ↦
    Finset.inf'_le (fun u : s ↦ δy u.1 u.2) (Finset.mem_attach s ⟨r, hr⟩)
  have hcZ_diff : ∑ k : Fin K, |cZ' k - cZ k| < min 1 mZ :=
    lt_of_lt_of_le hZ (min_le_min le_rfl (min_le_left _ _))
  have hcY_diff : ∑ k : Fin K, |cY' k - cY k| < min 1 mY :=
    lt_of_lt_of_le hY (min_le_min le_rfl (min_le_right _ _))
  have hSZ'_le : ∑ k : Fin K, cZ' k ≤ SZ + 1 := by
    have htri : ∑ k : Fin K, cZ' k - SZ ≤ ∑ k : Fin K, |cZ' k - cZ k| := by
      calc ∑ k : Fin K, cZ' k - SZ = ∑ k : Fin K, (cZ' k - cZ k) := by
            rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ k : Fin K, |cZ' k - cZ k| := Finset.sum_le_sum fun k _ ↦ le_abs_self _
    linarith [hcZ_diff, min_le_left (1 : ℝ) mZ]
  have hSY'_le : ∑ k : Fin K, cY' k ≤ SY + 1 := by
    have htri : ∑ k : Fin K, cY' k - SY ≤ ∑ k : Fin K, |cY' k - cY k| := by
      calc ∑ k : Fin K, cY' k - SY = ∑ k : Fin K, (cY' k - cY k) := by
            rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ k : Fin K, |cY' k - cY k| := Finset.sum_le_sum fun k _ ↦ le_abs_self _
    linarith [hcY_diff, min_le_left (1 : ℝ) mY]
  have hz_diff : |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      (gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (pspinCovMatZ cZ' (principalMat r Q)) -
        gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (pspinCovMatZ cZ (principalMat r Q)))| < ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm : ∀ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        |Pz.coeff r * (gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (pspinCovMatZ cZ' (principalMat r Q)) -
          gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
            (pspinCovMatZ cZ (principalMat r Q)))| ≤
        |Pz.coeff r| * (ε / (2 * Ccoeff)) := fun r hr ↦ by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_left _ _))⟩
      have hA_psd := posSemidef_pspinCovMatZ hcZ' (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_pspinCovMatZ hcZ (posSemidef_principalMat (r := r) hQpsd)
      have hA_bnd (i j : Fin r) : |pspinCovMatZ cZ' (principalMat r Q) i j| ≤ SZ + 1 :=
        (abs_pspinCovMatZ_le hcZ' (abs_principalMat_le r Q) i j).trans hSZ'_le
      have hB_bnd (i j : Fin r) : |pspinCovMatZ cZ (principalMat r Q) i j| ≤ SZ + 1 :=
        (abs_pspinCovMatZ_le hcZ (abs_principalMat_le r Q) i j).trans (by linarith)
      have hAB (i j : Fin r) :
          |pspinCovMatZ cZ' (principalMat r Q) i j -
            pspinCovMatZ cZ (principalMat r Q) i j| < δz r hrs := by
        rw [pspinCovMatZ_apply, pspinCovMatZ_apply, ← Finset.sum_sub_distrib]
        calc |∑ k : Fin K, (cZ' k * principalMat r Q i j ^ (k.1 + 1) -
              cZ k * principalMat r Q i j ^ (k.1 + 1))|
            ≤ ∑ k : Fin K, |cZ' k - cZ k| * |principalMat r Q i j| ^ (k.1 + 1) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              rw [← sub_mul, abs_mul, abs_pow]
          _ ≤ ∑ k : Fin K, |cZ' k - cZ k| * 1 := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_one₀ (abs_nonneg _) (abs_principalMat_le r Q i j)
          _ = ∑ k : Fin K, |cZ' k - cZ k| := by simp
          _ < mZ := lt_of_lt_of_le hcZ_diff (min_le_right _ _)
          _ ≤ δz r hrs := hmZ_le r hrs
      have hdiff_lt := (hδz r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdiff_lt (abs_nonneg _)
    have hsum_le : ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        |Pz.coeff r * (gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
          (pspinCovMatZ cZ' (principalMat r Q)) -
          gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
            (pspinCovMatZ cZ (principalMat r Q)))| ≤
        (∑ r ∈ s, |Pz.coeff r|) * (ε / (2 * Ccoeff)) := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), |Pz.coeff r| * (ε / (2 * Ccoeff)) :=
            Finset.sum_le_sum hterm
        _ = (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), |Pz.coeff r|) * (ε / (2 * Ccoeff)) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ r ∈ s, |Pz.coeff r|) * (ε / (2 * Ccoeff)) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_left _ _)))
              fun _ _ _ ↦ abs_nonneg _) hε'.le
    have hsum_lt : ∑ r ∈ s, |Pz.coeff r| < Ccoeff := by
      calc ∑ r ∈ s, |Pz.coeff r|
          ≤ ∑ r ∈ s, (|Pz.coeff r| + |Py.coeff r|) :=
            Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_right (abs_nonneg _)
        _ < Ccoeff := by linarith
    exact hsum_le.trans_lt ((mul_lt_mul_of_pos_right hsum_lt hε').trans_eq
      (by field_simp [show Ccoeff ≠ 0 by linarith]))
  have hy_diff : |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      (gaussProdExpect (fun y ↦ Real.exp (satL L y)) r (pspinCovMatY cY' (principalMat r Q)) -
        gaussProdExpect (fun y ↦ Real.exp (satL L y)) r (pspinCovMatY cY (principalMat r Q)))| <
      ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm : ∀ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        |Py.coeff r * (gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (pspinCovMatY cY' (principalMat r Q)) -
          gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
            (pspinCovMatY cY (principalMat r Q)))| ≤
        |Py.coeff r| * (ε / (2 * Ccoeff)) := fun r hr ↦ by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_right _ _))⟩
      have hA_psd := posSemidef_pspinCovMatY hcY' (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_pspinCovMatY hcY (posSemidef_principalMat (r := r) hQpsd)
      have hA_bnd (i j : Fin r) : |pspinCovMatY cY' (principalMat r Q) i j| ≤ SY + 1 :=
        (abs_pspinCovMatY_le hcY' (abs_principalMat_le r Q) i j).trans hSY'_le
      have hB_bnd (i j : Fin r) : |pspinCovMatY cY (principalMat r Q) i j| ≤ SY + 1 :=
        (abs_pspinCovMatY_le hcY (abs_principalMat_le r Q) i j).trans (by linarith)
      have hAB (i j : Fin r) :
          |pspinCovMatY cY' (principalMat r Q) i j -
            pspinCovMatY cY (principalMat r Q) i j| < δy r hrs := by
        rw [pspinCovMatY_apply, pspinCovMatY_apply, ← Finset.sum_sub_distrib]
        calc |∑ k : Fin K, (cY' k * principalMat r Q i j ^ (k.1 + 2) -
              cY k * principalMat r Q i j ^ (k.1 + 2))|
            ≤ ∑ k : Fin K, |cY' k - cY k| * |principalMat r Q i j| ^ (k.1 + 2) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              rw [← sub_mul, abs_mul, abs_pow]
          _ ≤ ∑ k : Fin K, |cY' k - cY k| * 1 := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_one₀ (abs_nonneg _) (abs_principalMat_le r Q i j)
          _ = ∑ k : Fin K, |cY' k - cY k| := by simp
          _ < mY := lt_of_lt_of_le hcY_diff (min_le_right _ _)
          _ ≤ δy r hrs := hmY_le r hrs
      have hdiff_lt := (hδy r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdiff_lt (abs_nonneg _)
    have hsum_le : ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        |Py.coeff r * (gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
          (pspinCovMatY cY' (principalMat r Q)) -
          gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
            (pspinCovMatY cY (principalMat r Q)))| ≤
        (∑ r ∈ s, |Py.coeff r|) * (ε / (2 * Ccoeff)) := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), |Py.coeff r| * (ε / (2 * Ccoeff)) :=
            Finset.sum_le_sum hterm
        _ = (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), |Py.coeff r|) * (ε / (2 * Ccoeff)) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ r ∈ s, |Py.coeff r|) * (ε / (2 * Ccoeff)) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_right _ _)))
              fun _ _ _ ↦ abs_nonneg _) hε'.le
    have hsum_lt : ∑ r ∈ s, |Py.coeff r| < Ccoeff := by
      calc ∑ r ∈ s, |Py.coeff r|
          ≤ ∑ r ∈ s, (|Pz.coeff r| + |Py.coeff r|) :=
            Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_left (abs_nonneg _)
        _ < Ccoeff := by linarith
    exact hsum_le.trans_lt ((mul_lt_mul_of_pos_right hsum_lt hε').trans_eq
      (by field_simp [show Ccoeff ≠ 0 by linarith]))
  have hsub : pspinCavityPolyRaw cZ' cY' h L Pz Py Q - pspinCavityPolyRaw cZ cY h L Pz Py Q =
      (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
        (gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
            (pspinCovMatZ cZ' (principalMat r Q)) -
          gaussProdExpect (fun z ↦ 2 * Real.cosh (satL L z + h)) r
            (pspinCovMatZ cZ (principalMat r Q)))) -
      (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
        (gaussProdExpect (fun y ↦ Real.exp (satL L y)) r (pspinCovMatY cY' (principalMat r Q)) -
          gaussProdExpect (fun y ↦ Real.exp (satL L y)) r
            (pspinCovMatY cY (principalMat r Q)))) := by
    dsimp only [pspinCavityPolyRaw]
    have h0 : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun _ _ _ ↦ by ring
    have h1 : ∀ a b c d e f : ℝ, ((a + b) - (c + d)) - ((a + e) - (c + f)) =
        (b - e) - (d - f) := fun _ _ _ _ _ _ ↦ by ring
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change |pspinCavityPolyRaw cZ' cY' h L Pz Py Q - pspinCavityPolyRaw cZ cY h L Pz Py Q| < ε
  rw [hsub]
  exact (abs_sub _ _).trans_lt (by linarith)

end PSpinCavityPoly

/-! ### Multinomial Cavity Bridge for Truncated Mixed $p$-Spin Models -/

section PSpinCavityMultinomial

private lemma integral_pi_fin_sum_dirac' {E S : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype S]
    {μ : Measure E} [IsProbabilityMeasure μ] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (e : S → E)
    (hμ : μ = ∑ s : S, ENNReal.ofReal (w s) • Measure.dirac (e s)) :
    ∀ (r : ℕ) (Ψ : (Fin r → E) → ℝ), Measurable Ψ → (∃ M : ℝ, ∀ x, |Ψ x| ≤ M) →
      ∫ x : Fin r → E, Ψ x ∂(Measure.pi fun _ : Fin r ↦ μ) =
        ∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) * Ψ (fun i ↦ e (τ i))
  | 0, Ψ, _, _ => by
    have huniq : Unique (Fin 0 → S) := Pi.uniqueOfIsEmpty _
    have huniv : (Finset.univ : Finset (Fin 0 → S)) = {default} := Finset.univ_unique
    have hconst : ∀ x : Fin 0 → E, Ψ x = Ψ default := fun x ↦ by
      congr 1; exact Subsingleton.elim x default
    simp_rw [hconst]
    rw [integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
      one_smul, huniv, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
  | r + 1, Ψ, hΨm, ⟨M, hΨM⟩ => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).symm
    rw [← hmp.integral_comp']
    have hprod_eq : (∫ p : E × (Fin r → E),
        Ψ (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))) =
        ∫ x₀ : E,
          (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := by
      have hcons_m : Measurable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2)) :=
        hΨm.comp (Measurable.of_eval fun i ↦ by
          refine Fin.cases measurable_fst (fun j ↦ ?_) i
          exact (measurable_pi_apply j).comp measurable_snd)
      have hint_prod : Integrable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2))
          (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
        Integrable.of_bound hcons_m.aestronglyMeasurable M
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨM _)
      exact integral_prod _ hint_prod
    have hcons_meas (x₀ : E) : Measurable (fun x' : Fin r → E ↦ Ψ (Fin.cons x₀ x')) :=
      hΨm.comp (Measurable.of_eval fun i ↦ by
        refine Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    have hih (x₀ : E) :
        (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) =
          ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i))) :=
      integral_pi_fin_sum_dirac' hw e hμ r _ (hcons_meas x₀) ⟨M, fun x' ↦ hΨM _⟩
    have hstep1 :
        (∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ) =
          ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := by
      rw [hμ, ← Measure.sum_fintype, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
        tsum_fintype]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw s₀)]
    calc ∫ p : E × (Fin r → E), Ψ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0).symm p)
          ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))
        = ∫ p : E × (Fin r → E), Ψ (Fin.cons p.1 p.2)
            ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := by
          refine integral_congr_ae (.of_forall fun p ↦ congrArg Ψ ?_)
          ext i
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      _ = ∫ x₀ : E, (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x')
            ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := hprod_eq
      _ = ∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ := by
          refine integral_congr_ae (.of_forall fun x₀ ↦ hih x₀)
      _ = ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := hstep1
      _ = ∑ τ : Fin (r + 1) → S,
            (∏ i : Fin (r + 1), w (τ i)) * Ψ (fun i ↦ e (τ i)) := by
          let eqv : (Fin (r + 1) → S) ≃ (S × (Fin r → S)) :=
            ⟨fun τ ↦ (τ 0, Fin.tail τ), fun p ↦ Fin.cons p.1 p.2,
              fun τ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
              fun p ↦ by ext <;> simp⟩
          symm
          rw [Fintype.sum_equiv eqv _ (fun p : S × (Fin r → S) ↦
            (w p.1 * ∏ i : Fin r, w (p.2 i)) * Ψ (Fin.cons (e p.1) (fun i ↦ e (p.2 i))))
            (fun τ ↦ ?_), Fintype.sum_prod_type]
          · refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ ↦ by rw [mul_assoc]
          · rw [Fin.prod_univ_succ]
            congr 2
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma gramMat_posSemidef' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℕ} (u : Fin r → Metric.closedBall (0 : H) 1) :
    (Matrix.of fun i j : Fin r ↦ ⟪(u i : H), (u j : H)⟫_ℝ).PosSemidef := by
  have hherm : (Matrix.of fun i j : Fin r ↦ ⟪(u i : H), (u j : H)⟫_ℝ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  have hnorm : star c ⬝ᵥ (Matrix.of fun i j : Fin r ↦ ⟪(u i : H), (u j : H)⟫_ℝ) *ᵥ c =
      ‖∑ i : Fin r, c i • (u i : H)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hnorm]; exact sq_nonneg _

private lemma continuous_gramMat' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℕ) :
    Continuous (fun u : Fin r → Metric.closedBall (0 : H) 1 ↦
      Matrix.of fun i j : Fin r ↦ ⟪(u i : H), (u j : H)⟫_ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Continuous.inner (continuous_subtype_val.comp (continuous_apply i))
      (continuous_subtype_val.comp (continuous_apply j))

private lemma polynomial_eval_eq_zero_add' {P : ℝ[X]} (x : ℝ) :
    P.eval x = P.eval 0 + ∑ r ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff r * x ^ r := by
  rw [Polynomial.eval_eq_sum_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ P.natDegree), pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero]

private lemma integral_gibbsOverlap_pspinCavityPolyMap
    {Ω Ω' S H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSingletonClass (Metric.closedBall (0 : H) 1)]
    (P : Measure Ω) [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G)
    (e : S → Metric.closedBall (0 : H) 1)
    (w : Ω → S → ℝ) (hw_nn : ∀ ω s, 0 ≤ w ω s) (hw_sum : ∀ ω, ∑ s : S, w ω s = 1)
    (hG_eq : ∀ ω, (G ω : Measure (Metric.closedBall (0 : H) 1)) =
      ∑ s : S, ENNReal.ofReal (w ω s) • Measure.dirac (e s))
    {K : ℕ} {cZ cY : Fin K → ℝ} (hcZ : ∀ k, 0 ≤ cZ k) (hcY : ∀ k, 0 ≤ cY k)
    (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (Pz Py : ℝ[X])
    {Z Y : Ω' → S → ℝ}
    (hZm : ∀ s, Measurable (fun ω' ↦ Z ω' s))
    (hZ : HasGaussianLaw (fun ω' ↦ Z ω') P') (hEZ : ∀ s, ∫ ω', Z ω' s ∂P' = 0)
    (hcovZ : ∀ s t, cov[fun ω' ↦ Z ω' s, fun ω' ↦ Z ω' t; P'] =
      ∑ k : Fin K, cZ k * ⟪(e s : H), (e t : H)⟫_ℝ ^ (k.1 + 1))
    (hYm : ∀ s, Measurable (fun ω' ↦ Y ω' s))
    (hY : HasGaussianLaw (fun ω' ↦ Y ω') P') (hEY : ∀ s, ∫ ω', Y ω' s ∂P' = 0)
    (hcovY : ∀ s t, cov[fun ω' ↦ Y ω' s, fun ω' ↦ Y ω' t; P'] =
      ∑ k : Fin K, cY k * ⟪(e s : H), (e t : H)⟫_ℝ ^ (k.1 + 2)) :
    (∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q ∂(gibbsOverlapLaw P G hG : Measure OverlapArray)) =
      ∫ ω, ((∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P') -
        (∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P')) ∂P := by
  let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
  have hfz : Continuous fz := by fun_prop
  have hfy : Continuous fy := by fun_prop
  have hfz_bdd : ∀ z, |fz z| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm.1])]
    exact hm.2
  have hfy_bdd : ∀ y, |fy y| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  let Ψ : (ℕ → Metric.closedBall (0 : H) 1) → ℝ :=
    fun v ↦ pspinCavityPolyRaw cZ cY h L Pz Py (hilbertOverlapMap v)
  have hmap_eq :
      (∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q
          ∂(gibbsOverlapLaw P G hG : Measure OverlapArray)) =
        ∫ v : ℕ → Metric.closedBall (0 : H) 1, Ψ v
          ∂(gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)) := by
    rw [gibbsOverlapLaw_toMeasure, integral_map measurable_hilbertOverlapMap.aemeasurable
      (pspinCavityPolyMap cZ cY h L Pz Py).continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    exact pspinCavityPolyMap_eq_raw hcZ hcY h hL Pz Py (hilbertOverlapMap_mem_psdOverlapCone v)
  have hΨ_int : Integrable Ψ
      (gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1)) := by
    have hΨ_eq : Ψ = fun v ↦ pspinCavityPolyMap cZ cY h L Pz Py (hilbertOverlapMap v) :=
      funext fun v ↦ (pspinCavityPolyMap_eq_raw hcZ hcY h hL Pz Py
        (hilbertOverlapMap_mem_psdOverlapCone v)).symm
    rw [hΨ_eq]
    exact Integrable.of_bound
      ((pspinCavityPolyMap cZ cY h L Pz Py).continuous.comp
        continuous_hilbertOverlapMap).aestronglyMeasurable
      (cavityPolyBound h L Pz Py)
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact abs_pspinCavityPolyMap_le _ _ _ _ _ _ _)
  have hbind : (∫ v : ℕ → Metric.closedBall (0 : H) 1, Ψ v
        ∂(gibbsReplicaInfiniteLaw P G hG : Measure (ℕ → Metric.closedBall (0 : H) 1))) =
      ∫ ω, (∫ v : ℕ → Metric.closedBall (0 : H) 1, Ψ v
        ∂(Measure.infinitePi
          fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)))) ∂P := by
    rw [gibbsReplicaInfiniteLaw_def]
    exact Measure.integral_bind
      (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable
      (gibbsReplicaInfiniteLaw_def P G hG ▸ hΨ_int)
  have hZ_eval (r : ℕ) (ω : Ω) :
      (∫ v : ℕ → Metric.closedBall (0 : H) 1,
          gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))
          ∂(Measure.infinitePi
            fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)))) =
        ∫ ω', (∑ s : S, w ω s * fz (Z ω' s)) ^ r ∂P' := by
    let Φz : (Fin r → Metric.closedBall (0 : H) 1) → ℝ := fun u ↦
      gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ ⟪(u i : H), (u j : H)⟫_ℝ))
    have hΦz_cont : Continuous Φz :=
      (continuousOn_gaussProdExpect hfz (by positivity) hfz_bdd r).comp_continuous
        ((continuous_pspinCovMatZ cZ).comp (continuous_gramMat' r))
        fun u ↦ posSemidef_pspinCovMatZ hcZ (gramMat_posSemidef' u)
    have hΦz_comp :
        (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))) =
          fun v ↦ Φz (fun i ↦ v i) := funext fun v ↦ by
      congr 2; ext i j
      simp [principalMat_apply, overlapCoord_apply, hilbertOverlapMap_coe_apply]
    have hproj_m :
        Measurable (fun (v : ℕ → Metric.closedBall (0 : H) 1) (i : Fin r) ↦ v i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    rw [hΦz_comp, ← integral_map hproj_m.aemeasurable hΦz_cont.aestronglyMeasurable,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (G ω) r,
      integral_pi_fin_sum_dirac' (hw_nn ω) e (hG_eq ω) r Φz hΦz_cont.measurable
        ⟨(2 * Real.cosh (L + |h|)) ^ r, fun u ↦ abs_gaussProdExpect_le hfz (by positivity)
          hfz_bdd r _⟩]
    have hgauss (τ : Fin r → S) :
        Φz (fun i ↦ e (τ i)) = ∫ ω', (∏ i : Fin r, fz (Z ω' (τ i))) ∂P' := by
      let Lτ : (S → ℝ) →L[ℝ] (Fin r → ℝ) :=
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) (τ i)
      have hX_gauss : HasGaussianLaw (fun ω' i ↦ Z ω' (τ i)) P' := hZ.map_fun Lτ
      have hX_mean (i : Fin r) : ∫ ω', Z ω' (τ i) ∂P' = 0 := hEZ (τ i)
      have hX_cov (i j : Fin r) :
          cov[fun ω' ↦ Z ω' (τ i), fun ω' ↦ Z ω' (τ j); P'] =
            (pspinCovMatZ cZ (Matrix.of fun a b : Fin r ↦
              ⟪(e (τ a) : H), (e (τ b) : H)⟫_ℝ)) i j := by
        simpa [pspinCovMatZ_apply] using hcovZ (τ i) (τ j)
      exact (integral_prod_eq_gaussProdExpect hX_gauss hX_mean
        (posSemidef_pspinCovMatZ hcZ (gramMat_posSemidef' (fun i ↦ e (τ i))))
        hX_cov hfz (by positivity) hfz_bdd).symm
    have hhint (τ : Fin r → S) :
        Integrable
          (fun ω' ↦ (∏ i : Fin r, w ω (τ i)) * ∏ i : Fin r, fz (Z ω' (τ i))) P' := by
      have hm : Measurable
          (fun ω' ↦ (∏ i : Fin r, w ω (τ i)) * ∏ i : Fin r, fz (Z ω' (τ i))) :=
        measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
          hfz.measurable.comp (hZm (τ i)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((∏ i : Fin r, w ω (τ i)) * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ω (τ i))]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ω (τ i))
      rw [Finset.abs_prod]
      calc ∏ i : Fin r, |fz (Z ω' (τ i))|
          ≤ ∏ _i : Fin r, (2 * Real.cosh (L + |h|)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfz_bdd _
        _ = (2 * Real.cosh (L + |h|)) ^ r := by simp
    simp_rw [hgauss, ← integral_const_mul]
    rw [← integral_finsetSum _ fun τ _ ↦ hhint τ]
    refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
    dsimp only
    have hpow : (∑ s : S, w ω s * fz (Z ω' s)) ^ r =
        ∏ _i : Fin r, ∑ s : S, w ω s * fz (Z ω' s) := by simp
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hY_eval (r : ℕ) (ω : Ω) :
      (∫ v : ℕ → Metric.closedBall (0 : H) 1,
          gaussProdExpect fy r (pspinCovMatY cY (principalMat r (hilbertOverlapMap v)))
          ∂(Measure.infinitePi
            fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)))) =
        ∫ ω', (∑ s : S, w ω s * fy (Y ω' s)) ^ r ∂P' := by
    let Φy : (Fin r → Metric.closedBall (0 : H) 1) → ℝ := fun u ↦
      gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ ⟪(u i : H), (u j : H)⟫_ℝ))
    have hΦy_cont : Continuous Φy :=
      (continuousOn_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r).comp_continuous
        ((continuous_pspinCovMatY cY).comp (continuous_gramMat' r))
        fun u ↦ posSemidef_pspinCovMatY hcY (gramMat_posSemidef' u)
    have hΦy_comp :
        (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          gaussProdExpect fy r (pspinCovMatY cY (principalMat r (hilbertOverlapMap v)))) =
          fun v ↦ Φy (fun i ↦ v i) := funext fun v ↦ by
      congr 2; ext i j
      simp [principalMat_apply, overlapCoord_apply, hilbertOverlapMap_coe_apply]
    have hproj_m :
        Measurable (fun (v : ℕ → Metric.closedBall (0 : H) 1) (i : Fin r) ↦ v i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    rw [hΦy_comp, ← integral_map hproj_m.aemeasurable hΦy_cont.aestronglyMeasurable,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (G ω) r,
      integral_pi_fin_sum_dirac' (hw_nn ω) e (hG_eq ω) r Φy hΦy_cont.measurable
        ⟨(Real.exp L) ^ r,
          fun u ↦ abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _⟩]
    have hgauss (τ : Fin r → S) :
        Φy (fun i ↦ e (τ i)) = ∫ ω', (∏ i : Fin r, fy (Y ω' (τ i))) ∂P' := by
      let Lτ : (S → ℝ) →L[ℝ] (Fin r → ℝ) :=
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) (τ i)
      have hX_gauss : HasGaussianLaw (fun ω' i ↦ Y ω' (τ i)) P' := hY.map_fun Lτ
      have hX_mean (i : Fin r) : ∫ ω', Y ω' (τ i) ∂P' = 0 := hEY (τ i)
      have hX_cov (i j : Fin r) :
          cov[fun ω' ↦ Y ω' (τ i), fun ω' ↦ Y ω' (τ j); P'] =
            (pspinCovMatY cY (Matrix.of fun a b : Fin r ↦
              ⟪(e (τ a) : H), (e (τ b) : H)⟫_ℝ)) i j := by
        simpa [pspinCovMatY_apply] using hcovY (τ i) (τ j)
      exact (integral_prod_eq_gaussProdExpect hX_gauss hX_mean
        (posSemidef_pspinCovMatY hcY (gramMat_posSemidef' (fun i ↦ e (τ i))))
        hX_cov hfy (Real.exp_pos _).le hfy_bdd).symm
    have hhint (τ : Fin r → S) :
        Integrable
          (fun ω' ↦ (∏ i : Fin r, w ω (τ i)) * ∏ i : Fin r, fy (Y ω' (τ i))) P' := by
      have hm : Measurable
          (fun ω' ↦ (∏ i : Fin r, w ω (τ i)) * ∏ i : Fin r, fy (Y ω' (τ i))) :=
        measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
          hfy.measurable.comp (hYm (τ i)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((∏ i : Fin r, w ω (τ i)) * (Real.exp L) ^ r) (.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ω (τ i))]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ω (τ i))
      rw [Finset.abs_prod]
      calc ∏ i : Fin r, |fy (Y ω' (τ i))|
          ≤ ∏ _i : Fin r, Real.exp L :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfy_bdd _
        _ = (Real.exp L) ^ r := by simp
    simp_rw [hgauss, ← integral_const_mul]
    rw [← integral_finsetSum _ fun τ _ ↦ hhint τ]
    refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
    dsimp only
    have hpow : (∑ s : S, w ω s * fy (Y ω' s)) ^ r =
        ∏ _i : Fin r, ∑ s : S, w ω s * fy (Y ω' s) := by simp
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hinner (ω : Ω) :
      (∫ v : ℕ → Metric.closedBall (0 : H) 1, Ψ v
          ∂(Measure.infinitePi
            fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)))) =
        (∫ ω', Pz.eval (∑ s : S, w ω s * fz (Z ω' s)) ∂P') -
        (∫ ω', Py.eval (∑ s : S, w ω s * fy (Y ω' s)) ∂P') := by
    let μinf : Measure (ℕ → Metric.closedBall (0 : H) 1) :=
      Measure.infinitePi fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1))
    have hμinf_univ : μinf Set.univ = 1 :=
      (inferInstance : IsProbabilityMeasure (Measure.infinitePi
        fun _ : ℕ ↦ (G ω : Measure (Metric.closedBall (0 : H) 1)))).measure_univ
    have hint_zr (r : ℕ) : Integrable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
        Pz.coeff r *
          gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))) μinf := by
      have hm : Measurable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          Pz.coeff r *
            gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))) := by
        have hcont_g := (continuousOn_gaussProdExpect hfz (by positivity) hfz_bdd r).comp_continuous
          ((continuous_pspinCovMatZ cZ).comp
            ((continuous_principalMat r).comp (continuous_hilbertOverlapMap (H := H))))
          fun v ↦ posSemidef_pspinCovMatZ hcZ
            (posSemidef_principalMat (hilbertOverlapMap_mem_psdOverlapCone v))
        exact measurable_const.mul hcont_g.measurable
      refine Integrable.of_bound hm.aestronglyMeasurable
        (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_gaussProdExpect_le hfz (by positivity) hfz_bdd r _) (abs_nonneg _)
    have hint_yr (r : ℕ) : Integrable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
        Py.coeff r *
          gaussProdExpect fy r (pspinCovMatY cY (principalMat r (hilbertOverlapMap v)))) μinf := by
      have hm : Measurable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          Py.coeff r *
            gaussProdExpect fy r (pspinCovMatY cY (principalMat r (hilbertOverlapMap v)))) := by
        have hcont_g :=
          (continuousOn_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r).comp_continuous
            ((continuous_pspinCovMatY cY).comp
              ((continuous_principalMat r).comp (continuous_hilbertOverlapMap (H := H))))
            fun v ↦ posSemidef_pspinCovMatY hcY
              (posSemidef_principalMat (hilbertOverlapMap_mem_psdOverlapCone v))
        exact measurable_const.mul hcont_g.measurable
      refine Integrable.of_bound hm.aestronglyMeasurable
        (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _) (abs_nonneg _)
    have hΨ_split :
        (∫ v : ℕ → Metric.closedBall (0 : H) 1, Ψ v ∂μinf) =
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            Pz.coeff r * ∫ v, gaussProdExpect fz r
              (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v))) ∂μinf) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            Py.coeff r * ∫ v, gaussProdExpect fy r
              (pspinCovMatY cY (principalMat r (hilbertOverlapMap v))) ∂μinf) := by
      have hz_sum : Integrable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            Pz.coeff r * gaussProdExpect fz r
              (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))) μinf :=
        (integrable_const (Pz.eval 0) (μ := μinf)).add
          (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_zr r)
      have hy_sum : Integrable (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦
          Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            Py.coeff r * gaussProdExpect fy r
              (pspinCovMatY cY (principalMat r (hilbertOverlapMap v)))) μinf :=
        (integrable_const (Py.eval 0) (μ := μinf)).add
          (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_yr r)
      have hz_int :
          (∫ v : ℕ → Metric.closedBall (0 : H) 1, Pz.eval 0 +
              ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r * gaussProdExpect fz r
                (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v))) ∂μinf) =
            Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
              ∫ v, gaussProdExpect fz r
                (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v))) ∂μinf := by
        rw [integral_add (integrable_const (Pz.eval 0) (μ := μinf))
            (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_zr r),
          integral_const, Measure.real_def, hμinf_univ, ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_zr r]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      have hy_int :
          (∫ v : ℕ → Metric.closedBall (0 : H) 1, Py.eval 0 +
              ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r * gaussProdExpect fy r
                (pspinCovMatY cY (principalMat r (hilbertOverlapMap v))) ∂μinf) =
            Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
              ∫ v, gaussProdExpect fy r
                (pspinCovMatY cY (principalMat r (hilbertOverlapMap v))) ∂μinf := by
        rw [integral_add (integrable_const (Py.eval 0) (μ := μinf))
            (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_yr r),
          integral_const, Measure.real_def, hμinf_univ, ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_yr r]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      change (∫ v, ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
          Pz.coeff r * gaussProdExpect fz r
            (pspinCovMatZ cZ (principalMat r (hilbertOverlapMap v)))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
          Py.coeff r * gaussProdExpect fy r
            (pspinCovMatY cY (principalMat r (hilbertOverlapMap v))))) ∂μinf) = _
      rw [integral_sub hz_sum hy_sum, hz_int, hy_int]
    have hZ_pow_int (r : ℕ) :
        Integrable (fun ω' ↦ Pz.coeff r * (∑ s : S, w ω s * fz (Z ω' s)) ^ r) P' := by
      have hm : Measurable (fun ω' ↦ Pz.coeff r * (∑ s : S, w ω s * fz (Z ω' s)) ^ r) :=
        measurable_const.mul ((Finset.measurable_sum Finset.univ fun s _ ↦
          measurable_const.mul (hfz.measurable.comp (hZm s))).pow_const r)
      refine Integrable.of_bound hm.aestronglyMeasurable
        (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
      calc |∑ s : S, w ω s * fz (Z ω' s)|
          ≤ ∑ s : S, |w ω s * fz (Z ω' s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : S, w ω s * (2 * Real.cosh (L + |h|)) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nn ω s)]
            exact mul_le_mul_of_nonneg_left (hfz_bdd _) (hw_nn ω s)
        _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ω, one_mul]
    have hY_pow_int (r : ℕ) :
        Integrable (fun ω' ↦ Py.coeff r * (∑ s : S, w ω s * fy (Y ω' s)) ^ r) P' := by
      have hm : Measurable (fun ω' ↦ Py.coeff r * (∑ s : S, w ω s * fy (Y ω' s)) ^ r) :=
        measurable_const.mul ((Finset.measurable_sum Finset.univ fun s _ ↦
          measurable_const.mul (hfy.measurable.comp (hYm s))).pow_const r)
      refine Integrable.of_bound hm.aestronglyMeasurable
        (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun ω' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
      calc |∑ s : S, w ω s * fy (Y ω' s)|
          ≤ ∑ s : S, |w ω s * fy (Y ω' s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : S, w ω s * Real.exp L := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nn ω s)]
            exact mul_le_mul_of_nonneg_left (hfy_bdd _) (hw_nn ω s)
        _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ω, one_mul]
    rw [hΨ_split]
    dsimp only [μinf]
    simp_rw [hZ_eval _ ω, hY_eval _ ω, ← integral_const_mul,
      ← integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r,
      ← integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r]
    have hZ_const :
        (∫ ω', (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
          Pz.coeff r * (∑ s : S, w ω s * fz (Z ω' s)) ^ r) ∂P') =
          Pz.eval 0 + ∫ ω', (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            Pz.coeff r * (∑ s : S, w ω s * fz (Z ω' s)) ^ r) ∂P' := by
      rw [integral_add (integrable_const (Pz.eval 0) (μ := P'))
          (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r),
        integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul]
    have hY_const :
        (∫ ω', (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
          Py.coeff r * (∑ s : S, w ω s * fy (Y ω' s)) ^ r) ∂P') =
          Py.eval 0 + ∫ ω', (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            Py.coeff r * (∑ s : S, w ω s * fy (Y ω' s)) ^ r) ∂P' := by
      rw [integral_add (integrable_const (Py.eval 0) (μ := P'))
          (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r),
        integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [← hZ_const, ← hY_const]
    congr 1 <;> refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
    · exact (polynomial_eval_eq_zero_add' _).symm
    · exact (polynomial_eval_eq_zero_add' _).symm
  rw [hmap_eq, hbind]
  exact integral_congr_ae (.of_forall fun ω ↦ hinner ω)

/-- Multinomial cavity bridge for truncated mixed $p$-spin models: compares the `gibbsOverlapLaw`
expectation of `pspinCavityPolyMap cZ cY h L Pz Py` with the untruncated annealed log-sum-cosh
minus log-sum-exp cavity difference. -/
theorem abs_integral_pspinCavityPolyMap_sub_cavity_le
    {Ω Ω' S H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSingletonClass (Metric.closedBall (0 : H) 1)]
    (P : Measure Ω) [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (G : Ω → ProbabilityMeasure (Metric.closedBall (0 : H) 1)) (hG : Measurable G)
    (e : S → Metric.closedBall (0 : H) 1)
    (w : Ω → S → ℝ) (hw_nn : ∀ ω s, 0 ≤ w ω s) (hw_sum : ∀ ω, ∑ s : S, w ω s = 1)
    (hw_meas : ∀ s, Measurable (fun ω ↦ w ω s))
    (hG_eq : ∀ ω, (G ω : Measure (Metric.closedBall (0 : H) 1)) =
      ∑ s : S, ENNReal.ofReal (w ω s) • Measure.dirac (e s))
    {K : ℕ} {cZ cY : Fin K → ℝ} (hcZ : ∀ k, 0 ≤ cZ k) (hcY : ∀ k, 0 ≤ cY k)
    (h : ℝ) {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {Z Y : Ω' → S → ℝ}
    (hZm : ∀ s, Measurable (fun ω' ↦ Z ω' s))
    (hZ : HasGaussianLaw (fun ω' ↦ Z ω') P') (hEZ : ∀ s, ∫ ω', Z ω' s ∂P' = 0)
    (hcovZ : ∀ s t, cov[fun ω' ↦ Z ω' s, fun ω' ↦ Z ω' t; P'] =
      ∑ k : Fin K, cZ k * ⟪(e s : H), (e t : H)⟫_ℝ ^ (k.1 + 1))
    (hYm : ∀ s, Measurable (fun ω' ↦ Y ω' s))
    (hY : HasGaussianLaw (fun ω' ↦ Y ω') P') (hEY : ∀ s, ∫ ω', Y ω' s ∂P' = 0)
    (hcovY : ∀ s t, cov[fun ω' ↦ Y ω' s, fun ω' ↦ Y ω' t; P'] =
      ∑ k : Fin K, cY k * ⟪(e s : H), (e t : H)⟫_ℝ ^ (k.1 + 2)) :
    |(∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q ∂(gibbsOverlapLaw P G hG : Measure OverlapArray)) -
      ∫ ω, ((∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P') -
        (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P')) ∂P| ≤
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * ∑ k : Fin K, cZ k) +
        8 * Real.exp (-L / 2 + 9 / 2 * ∑ k : Fin K, cY k) := by
  have he_norm (s : S) : ‖(e s : H)‖ ≤ 1 :=
    (dist_zero_right (e s : H)) ▸ Metric.mem_closedBall.mp (e s).2
  let vZ (s : S) : ℝ := ∑ k : Fin K, cZ k * (‖(e s : H)‖ ^ 2) ^ (k.1 + 1)
  let vY (s : S) : ℝ := ∑ k : Fin K, cY k * (‖(e s : H)‖ ^ 2) ^ (k.1 + 2)
  have hvZ_law (s : S) : P'.map (fun ω' ↦ Z ω' s) = gaussianReal 0 (vZ s).toNNReal := by
    have hlaw := (hZ.eval s).map_eq_gaussianReal
    have hvar : Var[fun ω' ↦ Z ω' s; P'] = vZ s := by
      rw [← covariance_self (hZ.eval s).aemeasurable, hcovZ s s, real_inner_self_eq_norm_sq]
    simpa [hEZ s, hvar] using hlaw
  have hvZ_le (s : S) : vZ s ≤ ∑ k : Fin K, cZ k := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hcZ k) ?_
    refine pow_le_one₀ (sq_nonneg _) ?_
    nlinarith [norm_nonneg (e s : H), he_norm s]
  have hvY_law (s : S) : P'.map (fun ω' ↦ Y ω' s) = gaussianReal 0 (vY s).toNNReal := by
    have hlaw := (hY.eval s).map_eq_gaussianReal
    have hvar : Var[fun ω' ↦ Y ω' s; P'] = vY s := by
      rw [← covariance_self (hY.eval s).aemeasurable, hcovY s s, real_inner_self_eq_norm_sq]
    simpa [hEY s, hvar] using hlaw
  have hvY_le (s : S) : vY s ≤ ∑ k : Fin K, cY k := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hcY k) ?_
    refine pow_le_one₀ (sq_nonneg _) ?_
    nlinarith [norm_nonneg (e s : H), he_norm s]
  let polyFn : Ω → ℝ := fun ω ↦
    (∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P') -
    (∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P')
  let cavFn : Ω → ℝ := fun ω ↦
    (∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P') -
    (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P')
  have hpoly_eq := integral_gibbsOverlap_pspinCavityPolyMap P G hG e w hw_nn hw_sum hG_eq
    hcZ hcY h hL Pz Py hZm hZ hEZ hcovZ hYm hY hEY hcovY
  have hpoly_int : Integrable polyFn P := by
    have hm_pz : Measurable (fun p : Ω × Ω' ↦
        Pz.eval (∑ s : S, w p.1 s * (2 * Real.cosh (satL L (Z p.2 s) + h)))) := by
      have hm_arg : Measurable (fun p : Ω × Ω' ↦
          ∑ s : S, w p.1 s * (2 * Real.cosh (satL L (Z p.2 s) + h))) :=
        Finset.measurable_sum Finset.univ fun s _ ↦
          ((hw_meas s).comp measurable_fst).mul (measurable_const.mul
            (Real.continuous_cosh.measurable.comp
              (((continuous_satL L).measurable.comp ((hZm s).comp measurable_snd)).add
                measurable_const)))
      exact Pz.continuous.measurable.comp hm_arg
    have hm_py : Measurable (fun p : Ω × Ω' ↦
        Py.eval (∑ s : S, w p.1 s * Real.exp (satL L (Y p.2 s)))) := by
      have hm_arg : Measurable (fun p : Ω × Ω' ↦
          ∑ s : S, w p.1 s * Real.exp (satL L (Y p.2 s))) :=
        Finset.measurable_sum Finset.univ fun s _ ↦
          ((hw_meas s).comp measurable_fst).mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp ((hYm s).comp measurable_snd)))
      exact Py.continuous.measurable.comp hm_arg
    have hint_pz : Integrable (fun ω ↦ ∫ ω',
        Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P') P := by
      let Mpz : ℝ := ∑ r ∈ Finset.range (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r
      have hp_int : Integrable (fun p : Ω × Ω' ↦
          Pz.eval (∑ s : S, w p.1 s * (2 * Real.cosh (satL L (Z p.2 s) + h)))) (P.prod P') := by
        refine Integrable.of_bound hm_pz.aestronglyMeasurable Mpz (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ s : S, w p.1 s * (2 * Real.cosh (satL L (Z p.2 s) + h))|
            ≤ ∑ s : S, w p.1 s * (2 * Real.cosh (L + |h|)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (hw_nn p.1 s), abs_of_pos (by positivity)]
              exact mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn p.1 s)
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    have hint_py : Integrable (fun ω ↦ ∫ ω',
        Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P') P := by
      let Mpy : ℝ := ∑ r ∈ Finset.range (Py.natDegree + 1), |Py.coeff r| * (Real.exp L) ^ r
      have hp_int : Integrable (fun p : Ω × Ω' ↦
          Py.eval (∑ s : S, w p.1 s * Real.exp (satL L (Y p.2 s)))) (P.prod P') := by
        refine Integrable.of_bound hm_py.aestronglyMeasurable Mpy (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ s : S, w p.1 s * Real.exp (satL L (Y p.2 s))|
            ≤ ∑ s : S, w p.1 s * Real.exp L := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (hw_nn p.1 s), abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn p.1 s)
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    exact hint_pz.sub hint_py
  have hcav_int : Integrable cavFn P := by
    have hm_z : Measurable (fun p : Ω × Ω' ↦
        Real.log (∑ s : S, w p.1 s * (2 * Real.cosh (Z p.2 s + h)))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
        ((hw_meas s).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp (((hZm s).comp measurable_snd).add
            measurable_const))))
    have hm_y : Measurable (fun p : Ω × Ω' ↦
        Real.log (∑ s : S, w p.1 s * Real.exp (Y p.2 s))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
        ((hw_meas s).comp measurable_fst).mul (Real.continuous_exp.measurable.comp
          ((hYm s).comp measurable_snd)))
    have hint_z_abs (s : S) : Integrable (fun p : Ω × Ω' ↦ |Z p.2 s|) (P.prod P') := by
      have hz_int : Integrable (fun ω' ↦ |Z ω' s|) P' :=
        ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
          ⟨hZm s, hvZ_law s⟩).integrable one_le_two
      exact hz_int.comp_snd P
    have hint_y_abs (s : S) : Integrable (fun p : Ω × Ω' ↦ |Y p.2 s|) (P.prod P') := by
      have hy_int : Integrable (fun ω' ↦ |Y ω' s|) P' :=
        ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
          ⟨hYm s, hvY_law s⟩).integrable one_le_two
      exact hy_int.comp_snd P
    have hpz_int : Integrable (fun p : Ω × Ω' ↦
        Real.log (∑ s : S, w p.1 s * (2 * Real.cosh (Z p.2 s + h)))) (P.prod P') := by
      refine (((integrable_const (Real.log 2)).add (integrable_const |h|)).add
        (integrable_finsetSum Finset.univ fun s _ ↦ hint_z_abs s)).mono'
        hm_z.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hlo : (2 : ℝ) ≤ ∑ s : S, w p.1 s * (2 * Real.cosh (Z p.2 s + h)) := by
        calc (2 : ℝ) = ∑ s : S, w p.1 s * 2 := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (by linarith [Real.one_le_cosh (Z p.2 s + h)]) (hw_nn p.1 s)
      have hhi : ∑ s : S, w p.1 s * (2 * Real.cosh (Z p.2 s + h)) ≤
          2 * Real.exp (|h| + ∑ t : S, |Z p.2 t|) := by
        calc _ ≤ ∑ s : S, w p.1 s * (2 * Real.exp (|h| + ∑ t : S, |Z p.2 t|)) := by
              refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p.1 s)
              have hc : Real.cosh (Z p.2 s + h) ≤ Real.exp |Z p.2 s + h| := by
                rw [Real.cosh_eq]
                linarith [Real.exp_le_exp.mpr (le_abs_self (Z p.2 s + h)),
                  Real.exp_le_exp.mpr (neg_le_abs (Z p.2 s + h))]
              have habs : |Z p.2 s + h| ≤ |h| + ∑ t : S, |Z p.2 t| := by
                calc |Z p.2 s + h| ≤ |Z p.2 s| + |h| := abs_add_le _ _
                  _ ≤ (∑ t : S, |Z p.2 t|) + |h| :=
                    add_le_add_left (Finset.single_le_sum (fun t _ ↦ abs_nonneg (Z p.2 t))
                      (Finset.mem_univ s)) _
                  _ = |h| + ∑ t : S, |Z p.2 t| := add_comm _ _
              exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
          _ = 2 * Real.exp (|h| + ∑ t : S, |Z p.2 t|) := by
            rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hsum_nn : 0 ≤ ∑ t : S, |Z p.2 t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      constructor
      · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
      · have h1 := Real.log_le_log (by linarith) hhi
        rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
        linarith
    have hpy_int : Integrable (fun p : Ω × Ω' ↦
        Real.log (∑ s : S, w p.1 s * Real.exp (Y p.2 s))) (P.prod P') := by
      refine (integrable_finsetSum Finset.univ fun s _ ↦ hint_y_abs s).mono'
        hm_y.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hlo : Real.exp (-∑ t : S, |Y p.2 t|) ≤ ∑ s : S, w p.1 s * Real.exp (Y p.2 s) := by
        calc Real.exp (-∑ t : S, |Y p.2 t|)
            = ∑ s : S, w p.1 s * Real.exp (-∑ t : S, |Y p.2 t|) := by
              rw [← Finset.sum_mul, hw_sum p.1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have h1 := neg_abs_le (Y p.2 s)
              have h2 := Finset.single_le_sum (fun t _ ↦ abs_nonneg (Y p.2 t)) (Finset.mem_univ s)
              linarith)) (hw_nn p.1 s)
      have hhi : ∑ s : S, w p.1 s * Real.exp (Y p.2 s) ≤ Real.exp (∑ t : S, |Y p.2 t|) := by
        calc _ ≤ ∑ s : S, w p.1 s * Real.exp (∑ t : S, |Y p.2 t|) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                ((le_abs_self _).trans (Finset.single_le_sum (fun t _ ↦ abs_nonneg (Y p.2 t))
                  (Finset.mem_univ s)))) (hw_nn p.1 s)
          _ = Real.exp (∑ t : S, |Y p.2 t|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
      · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
    exact hpz_int.integral_prod_left.sub hpy_int.integral_prod_left
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * ∑ k : Fin K, cZ k) +
    8 * Real.exp (-L / 2 + 9 / 2 * ∑ k : Fin K, cY k)
  have hpt (ω : Ω) : ‖polyFn ω - cavFn ω‖ ≤ err := by
    rw [Real.norm_eq_abs]
    have hZ_poly : |∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P' -
        ∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P'| ≤ εz := by
      let f1 : Ω' → ℝ := fun ω' ↦
        Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h)))
      let f2 : Ω' → ℝ := fun ω' ↦
        Real.log (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h)))
      have hm1 : Measurable f1 := Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ
        fun s _ ↦ measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
          (((continuous_satL L).measurable.comp (hZm s)).add measurable_const))))
      have hm2 : Measurable f2 := Real.measurable_log.comp (Finset.measurable_sum Finset.univ
        fun s _ ↦ measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
          (((continuous_satL L).measurable.comp (hZm s)).add measurable_const))))
      have harg_mem (ω' : Ω') : (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∈
          Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)) := by
        constructor
        · calc (2 : ℝ) = ∑ s : S, w ω s * 2 := by rw [← Finset.sum_mul, hw_sum ω, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h (Z ω' s)).1 (hw_nn ω s)
        · calc _ ≤ ∑ s : S, w ω s * (2 * Real.cosh (L + |h|)) := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h (Z ω' s)).2 (hw_nn ω s)
            _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ω, one_mul]
      have hbd1 : Integrable f1 P' := Integrable.of_bound hm1.aestronglyMeasurable
          (∑ r ∈ Finset.range (Pz.natDegree + 1), |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r)
          (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs]; dsimp only [f1]; rw [Polynomial.eval_eq_sum_range]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [(harg_mem ω').1] :
              0 ≤ ∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h)))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(harg_mem ω').1])
              (harg_mem ω').2 r) (abs_nonneg _))
      have hbd2 : Integrable f2 P' := Integrable.of_bound hm2.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|))) (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hl1 := Real.log_le_log zero_lt_two (harg_mem ω').1
            have hl2 := Real.log_le_log (by linarith [(harg_mem ω').1]) (harg_mem ω').2
            exact ⟨by linarith [hl2], hl2⟩)
      calc |∫ ω', f1 ω' ∂P' - ∫ ω', f2 ω' ∂P'|
          = ‖∫ ω', (f1 ω' - f2 ω') ∂P'‖ := by rw [integral_sub hbd1 hbd2, Real.norm_eq_abs]
        _ ≤ ∫ ω', ‖f1 ω' - f2 ω'‖ ∂P' := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω', εz ∂P' := integral_mono (hbd1.sub hbd2).norm (integrable_const _) fun ω' ↦ by
            rw [Real.norm_eq_abs]; exact (hPz _ (harg_mem ω')).le
        _ = εz := by rw [integral_const, probReal_univ, one_smul]
    have hY_poly : |∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P' -
        ∫ ω', Real.log (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P'| ≤ εy := by
      let f1 : Ω' → ℝ := fun ω' ↦ Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s)))
      let f2 : Ω' → ℝ := fun ω' ↦ Real.log (∑ s : S, w ω s * Real.exp (satL L (Y ω' s)))
      have hm1 : Measurable f1 := Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ
        fun s _ ↦ measurable_const.mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp (hYm s))))
      have hm2 : Measurable f2 := Real.measurable_log.comp (Finset.measurable_sum Finset.univ
        fun s _ ↦ measurable_const.mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp (hYm s))))
      have harg_mem (ω' : Ω') : (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∈
          Set.Icc (Real.exp (-L)) (Real.exp L) := by
        constructor
        · calc Real.exp (-L) = ∑ s : S, w ω s * Real.exp (-L) := by
                rw [← Finset.sum_mul, hw_sum ω, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL (Y ω' s)).1 (hw_nn ω s)
        · calc _ ≤ ∑ s : S, w ω s * Real.exp L := Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL (Y ω' s)).2 (hw_nn ω s)
            _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ω, one_mul]
      have hbd1 : Integrable f1 P' := Integrable.of_bound hm1.aestronglyMeasurable
          (∑ r ∈ Finset.range (Py.natDegree + 1), |Py.coeff r| * (Real.exp L) ^ r)
          (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs]; dsimp only [f1]; rw [Polynomial.eval_eq_sum_range]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            rw [abs_mul, abs_pow,
              abs_of_nonneg ((Real.exp_pos (-L)).le.trans (harg_mem ω').1)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              ((Real.exp_pos _).le.trans (harg_mem ω').1) (harg_mem ω').2 r) (abs_nonneg _))
      have hbd2 : Integrable f2 P' := Integrable.of_bound hm2.aestronglyMeasurable L
          (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hl1 := Real.log_le_log (Real.exp_pos _) (harg_mem ω').1
            have hl2 := Real.log_le_log ((Real.exp_pos _).trans_le (harg_mem ω').1)
              (harg_mem ω').2
            rw [Real.log_exp] at hl1 hl2
            exact ⟨hl1, hl2⟩)
      calc |∫ ω', f1 ω' ∂P' - ∫ ω', f2 ω' ∂P'|
          = ‖∫ ω', (f1 ω' - f2 ω') ∂P'‖ := by rw [integral_sub hbd1 hbd2, Real.norm_eq_abs]
        _ ≤ ∫ ω', ‖f1 ω' - f2 ω'‖ ∂P' := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω', εy ∂P' := integral_mono (hbd1.sub hbd2).norm (integrable_const _) fun ω' ↦ by
            rw [Real.norm_eq_abs]; exact (hPy _ (harg_mem ω')).le
        _ = εy := by rw [integral_const, probReal_univ, one_smul]
    have hZ_sat := abs_integral_log_sum_two_cosh_sub_satL (w ω) (hw_nn ω) (hw_sum ω) h hL
      (v := vZ) (V := ∑ k : Fin K, cZ k) hvZ_le (Finset.sum_nonneg fun k _ ↦ hcZ k) hZm hvZ_law
    have hY_sat := abs_integral_log_sum_exp_sub_satL (w ω) (hw_nn ω) (hw_sum ω) hL
      (v := vY) (V := ∑ k : Fin K, cY k) hvY_le (Finset.sum_nonneg fun k _ ↦ hcY k) hYm hvY_law
    have hZ_tot : |∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P' -
        ∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P'| ≤
        εz + 4 * Real.exp (|h| - L / 2 + 9 / 8 * ∑ k : Fin K, cZ k) := by
      have htri := abs_sub_le
        (∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P')
        (∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P')
        (∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P')
      rw [abs_sub_comm (∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P')]
        at hZ_sat
      linarith
    have hY_tot : |∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P' -
        ∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P'| ≤
        εy + 8 * Real.exp (-L / 2 + 9 / 2 * ∑ k : Fin K, cY k) := by
      have htri := abs_sub_le
        (∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P')
        (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P')
        (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P')
      rw [abs_sub_comm (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P')] at hY_sat
      linarith
    have hsplit : polyFn ω - cavFn ω =
        ((∫ ω', Pz.eval (∑ s : S, w ω s * (2 * Real.cosh (satL L (Z ω' s) + h))) ∂P') -
          (∫ ω', Real.log (∑ s : S, w ω s * (2 * Real.cosh (Z ω' s + h))) ∂P')) -
        ((∫ ω', Py.eval (∑ s : S, w ω s * Real.exp (satL L (Y ω' s))) ∂P') -
          (∫ ω', Real.log (∑ s : S, w ω s * Real.exp (Y ω' s)) ∂P')) := by
      dsimp only [polyFn, cavFn]; ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [hpoly_eq]
  change |∫ ω, polyFn ω ∂P - ∫ ω, cavFn ω ∂P| ≤ err
  calc |∫ ω, polyFn ω ∂P - ∫ ω, cavFn ω ∂P|
      = ‖∫ ω, (polyFn ω - cavFn ω) ∂P‖ := by rw [integral_sub hpoly_int hcav_int, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖polyFn ω - cavFn ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, err ∂P := integral_mono (hpoly_int.sub hcav_int).norm (integrable_const _) hpt
    _ = err := by rw [integral_const, probReal_univ, one_smul]

end PSpinCavityMultinomial

end ProbabilityTheory
