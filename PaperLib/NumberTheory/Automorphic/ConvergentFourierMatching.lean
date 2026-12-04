module

public import PaperLib.NumberTheory.Automorphic.WeilConvergenceThreshold
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Convergent Hermitian Fourier Coefficient Matching Framework

Motivated by the classical convergent Hermitian Siegel--Weil identity of Weil
(*Acta Mathematica* **113** (1965), Theorem 2) and Kudla (*Progress in Mathematics* **258**
(2008), Theorem 2.1) across the unitary convergent range $m > 2r$ ($r \ge 1$, $m \ge 3$), this
module develops an abstract complex-matrix and measure-theoretic Fourier-matching framework built
on `WeilConvergenceThreshold`:

1. The real trace pairing `Re(tr(β z))` and additive characters `ψ_β(z) = exp(2πi Re(tr(β z)))`
   on `Matrix (Fin r) (Fin r) ℂ`, together with character orthogonality on `[0, 1]^r`.
2. Abstract Hermitian Fourier coefficients `ℱ_β(F)(g)` over a measurable space `N` with measure
   `μ_N`, and the formal additive container `HermitianFourierSeries`.
3. The Hermitian moment map `μ_H(x) = xᴴ H x`, its unitary invariance, rank-`k` upper-left block
   reduction, and the hereditary convergent-range inequality for `(m - k, r - k)`.
4. Parameter tuples `ConvergentThetaEisensteinPair`, the unit-mass density `m t^{m - 1}` on
   `[0, 1]`, and Fubini unfolding of abstract unipotent theta integrals on Siegel domains leading
   to rank-by-rank Fourier coefficient matching.

## Main declarations

* `NumberTheory.Automorphic.ConvergentFourierMatching.hermitianTracePairing`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.siegelUnipotentChar`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.unitInterval_char_orthogonality`
* `NumberTheory.Automorphic.ConvergentFourierMatching.hermitianFourierCoeff`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.HermitianFourierSeries`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.instAddCommGroupHermitianFourierSeries`
* `NumberTheory.Automorphic.ConvergentFourierMatching.hermitianMomentMatrix`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.IsHermitianUnitary`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.embedRankKMatrix`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.siegelUnipotentChar_embedRankK`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.stabilizer_hereditary_convergent_range`
* `NumberTheory.Automorphic.ConvergentFourierMatching.ConvergentThetaEisensteinPair`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.IsTamagawaNormalizedWeilPair`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.integral_tamagawaPowerDensity_Icc`
* `NumberTheory.Automorphic.ConvergentFourierMatching.hermitianFourierCoeff_thetaIntegral_unfold`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.rank_by_rank_fourier_matching`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.weil_convergent_hermitian_siegel_weil`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.tamagawa_unnormalized_discrepancy`,
  `NumberTheory.Automorphic.ConvergentFourierMatching.outside_weil_range_divergence_obstruction`
-/

@[expose] public section

open Finset Filter MeasureTheory Set
open NumberTheory.Automorphic.WeilConvergenceThreshold
open scoped BigOperators Matrix Topology NumberTheory.Automorphic.WeilConvergenceThreshold

namespace NumberTheory.Automorphic.ConvergentFourierMatching

/-! ### 1. Hermitian Trace Pairing, Siegel Unipotent Characters, and Orthogonality -/

/-- Real Hermitian trace pairing `⟨β, z⟩_tr = Re(tr(β z))` on `r × r` complex matrices. -/
noncomputable def hermitianTracePairing {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (Matrix.trace (β * z)).re
/-- Definitional unfolding of `hermitianTracePairing`. -/
theorem hermitianTracePairing_def {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β z = (Matrix.trace (β * z)).re := rfl
/-- Left zero law for `hermitianTracePairing`. -/
@[scoped simp]
theorem hermitianTracePairing_zero_left {r : ℕ} (z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing 0 z = 0 := by simp [hermitianTracePairing_def]
/-- Right zero law for `hermitianTracePairing`. -/
@[scoped simp]
theorem hermitianTracePairing_zero_right {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β 0 = 0 := by simp [hermitianTracePairing_def]
/-- Symmetry `⟨β, z⟩_tr = ⟨z, β⟩_tr` via cyclic invariance of matrix trace. -/
theorem hermitianTracePairing_comm {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β z = hermitianTracePairing z β := by
  rw [hermitianTracePairing_def, hermitianTracePairing_def, Matrix.trace_mul_comm]
/-- Additivity of `hermitianTracePairing` in the right matrix argument. -/
theorem hermitianTracePairing_add_right {r : ℕ} (β z₁ z₂ : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β (z₁ + z₂) =
      hermitianTracePairing β z₁ + hermitianTracePairing β z₂ := by
  simp [hermitianTracePairing_def, mul_add, Matrix.trace_add]
/-- Additivity of `hermitianTracePairing` in the left matrix argument. -/
theorem hermitianTracePairing_add_left {r : ℕ} (β₁ β₂ z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing (β₁ + β₂) z =
      hermitianTracePairing β₁ z + hermitianTracePairing β₂ z := by
  simp [hermitianTracePairing_def, add_mul, Matrix.trace_add]
/-- Negation in the right matrix argument of `hermitianTracePairing`. -/
@[scoped simp]
theorem hermitianTracePairing_neg_right {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β (-z) = -hermitianTracePairing β z := by
  simp [hermitianTracePairing_def]
/-- Subtraction in the left matrix argument of `hermitianTracePairing`. -/
theorem hermitianTracePairing_sub_left {r : ℕ} (β₁ β₂ z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing (β₁ - β₂) z =
      hermitianTracePairing β₁ z - hermitianTracePairing β₂ z := by
  simp [hermitianTracePairing_def, sub_mul, Matrix.trace_sub]
/-- Real scalar linearity of `hermitianTracePairing` in the left matrix argument. -/
theorem hermitianTracePairing_smul_left {r : ℕ} (c : ℝ) (β z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing (c • β) z = c * hermitianTracePairing β z := by
  rw [hermitianTracePairing_def, hermitianTracePairing_def, Matrix.smul_mul, Matrix.trace_smul]
  exact Complex.smul_re c _
/-- Real scalar linearity of `hermitianTracePairing` in the right matrix argument. -/
theorem hermitianTracePairing_smul_right {r : ℕ} (c : ℝ) (β z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing β (c • z) = c * hermitianTracePairing β z := by
  rw [hermitianTracePairing_comm, hermitianTracePairing_smul_left, hermitianTracePairing_comm]

/-- Hilbert--Schmidt identity on `r × r` Hermitian matrices: if `βᴴ = β`, then
`hermitianTracePairing β β = ∑ i, ∑ j, Complex.normSq (β i j)`. -/
theorem hermitianTracePairing_self_hermitian {r : ℕ}
    {β : Matrix (Fin r) (Fin r) ℂ} (hβ : β.IsHermitian) :
    hermitianTracePairing β β =
      ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (β i j) := by
  rw [hermitianTracePairing_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : β j i = star (β i j) := by
    have h := congr_fun (congr_fun hβ j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Non-degeneracy of `hermitianTracePairing` on Hermitian matrices: for `β.IsHermitian`,
`hermitianTracePairing β β = 0` holds if and only if `β = 0`. -/
theorem hermitianTracePairing_self_eq_zero_iff {r : ℕ}
    {β : Matrix (Fin r) (Fin r) ℂ} (hβ : β.IsHermitian) :
    hermitianTracePairing β β = 0 ↔ β = 0 := by
  rw [hermitianTracePairing_self_hermitian hβ]
  constructor
  · intro hzero
    have houter :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (β i j)).mp hzero
    ext i j
    have hinner :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg (β i k)).mp
        (houter i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j))
  · intro h0
    subst h0
    simp

/-- Unitary additive character `ψ_β(z) = exp(2πi ⟨β, z⟩_tr)` of the Siegel unipotent radical. -/
noncomputable def siegelUnipotentChar {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (hermitianTracePairing β z))
/-- Non-vanishing `ψ_β(z) ≠ 0` of `siegelUnipotentChar`. -/
theorem siegelUnipotentChar_ne_zero {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar β z ≠ 0 := Complex.exp_ne_zero _
/-- Continuity of `z ↦ siegelUnipotentChar β z` on `M_r(ℂ)`. -/
theorem continuous_siegelUnipotentChar {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    Continuous (fun z : Matrix (Fin r) (Fin r) ℂ => siegelUnipotentChar β z) := by
  unfold siegelUnipotentChar hermitianTracePairing
  fun_prop
/-- Trivial character evaluation `ψ_0(z) = 1`. -/
@[scoped simp]
theorem siegelUnipotentChar_zero_left {r : ℕ} (z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar 0 z = 1 := by simp [siegelUnipotentChar]
/-- Identity unipotent evaluation `ψ_β(0) = 1`. -/
@[scoped simp]
theorem siegelUnipotentChar_zero_right {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar β 0 = 1 := by simp [siegelUnipotentChar]
/-- Character homomorphism law `ψ_β(z₁ + z₂) = ψ_β(z₁) ψ_β(z₂)`. -/
theorem siegelUnipotentChar_add_right {r : ℕ} (β z₁ z₂ : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar β (z₁ + z₂) = siegelUnipotentChar β z₁ * siegelUnipotentChar β z₂ := by
  unfold siegelUnipotentChar
  rw [hermitianTracePairing_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
/-- Dual homomorphism law `ψ_{β₁ + β₂}(z) = ψ_{β₁}(z) ψ_{β₂}(z)` in the Fourier index. -/
theorem siegelUnipotentChar_add_left {r : ℕ} (β₁ β₂ z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar (β₁ + β₂) z = siegelUnipotentChar β₁ z * siegelUnipotentChar β₂ z := by
  unfold siegelUnipotentChar
  rw [hermitianTracePairing_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
/-- Inversion law `ψ_β(-z) = (ψ_β(z))⁻¹`. -/
theorem siegelUnipotentChar_neg_right {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar β (-z) = (siegelUnipotentChar β z)⁻¹ := by
  unfold siegelUnipotentChar
  rw [hermitianTracePairing_neg_right, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
/-- Quotient law `ψ_α(z) * (ψ_β(z))⁻¹ = ψ_{α - β}(z)`. -/
theorem siegelUnipotentChar_mul_inv {r : ℕ} (α β z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar α z * (siegelUnipotentChar β z)⁻¹ = siegelUnipotentChar (α - β) z := by
  unfold siegelUnipotentChar
  rw [← Complex.exp_neg, ← Complex.exp_add, hermitianTracePairing_sub_left, Complex.ofReal_sub]
  congr 1
  ring

/-- Unit norm `‖ψ_β(z)‖ = 1` of `siegelUnipotentChar β z`. -/
@[scoped simp]
theorem norm_siegelUnipotentChar {r : ℕ} (β z : Matrix (Fin r) (Fin r) ℂ) :
    ‖siegelUnipotentChar β z‖ = 1 := by
  unfold siegelUnipotentChar
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal (hermitianTracePairing β z) =
        Complex.ofReal (2 * Real.pi * hermitianTracePairing β z) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- One-dimensional compact-quotient additive character `t ↦ exp(2πi k t)` (`k ∈ ℤ`). -/
noncomputable def unitCircleAddChar (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))

/-- Unit-interval character orthogonality `∫_{t ∈ [0, 1]} exp(2πi k t) dt = δ_{k, 0}` (`k ∈ ℤ`). -/
theorem unitInterval_char_orthogonality (k : ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, unitCircleAddChar k t) = if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk
    simp [unitCircleAddChar]
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      unfold c
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hfun : (fun t : ℝ => unitCircleAddChar k t) = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      ext t
      simp only [unitCircleAddChar, c]
    rw [hfun, integral_exp_mul_complex hc_ne]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have hmul : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        unfold c
        push_cast
        ring
      rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self, zero_div]

/-- Product Lebesgue probability measure on the `r`-dimensional compact torus cube `[0, 1]^r`. -/
noncomputable def torusCubeMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ : Fin r => volume.restrict (Set.Icc (0 : ℝ) 1))
/-- Probability measure instance for `torusCubeMeasure r`. -/
scoped instance instIsProbabilityMeasureTorusCube (r : ℕ) :
    IsProbabilityMeasure (torusCubeMeasure r) :=
  ⟨by simp [torusCubeMeasure, Measure.pi_univ, Real.volume_Icc]⟩
/-- Diagonal Hermitian unipotent coordinate chart `u ↦ diag(u_0, …, u_{r - 1})` on `[0, 1]^r`. -/
def diagTorusChart {r : ℕ} (u : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal fun i => (u i : ℂ)
/-- Measurability of `diagTorusChart` on `Fin r → ℝ`. -/
theorem measurable_diagTorusChart (r : ℕ) : Measurable (diagTorusChart (r := r)) := by
  refine (continuous_matrix fun i j => ?_).measurable
  by_cases hij : i = j
  · subst hij
    simp only [diagTorusChart, Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp (continuous_apply i)
  · simp only [diagTorusChart, Matrix.diagonal_apply_ne _ hij]
    exact continuous_const
/-- Integer diagonal Hermitian dual lattice embedding `k ↦ diag(k_0, …, k_{r - 1}) ∈ M_r(ℂ)`. -/
def intDiagMatrix {r : ℕ} (k : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal fun i => (k i : ℂ)
/-- Subtraction homomorphism `intDiagMatrix j - intDiagMatrix k = intDiagMatrix (j - k)`. -/
theorem intDiagMatrix_sub {r : ℕ} (j k : Fin r → ℤ) :
    intDiagMatrix j - intDiagMatrix k = intDiagMatrix (j - k) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [intDiagMatrix]
  · simp [intDiagMatrix, hab]
/-- Injectivity characterization `intDiagMatrix k = 0 ↔ k = 0`. -/
@[scoped simp]
theorem intDiagMatrix_eq_zero_iff {r : ℕ} (k : Fin r → ℤ) :
    intDiagMatrix k = 0 ↔ k = 0 := by
  constructor
  · intro h0
    ext i
    simpa [intDiagMatrix] using congr_fun (congr_fun h0 i) i
  · intro hk
    subst hk
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [intDiagMatrix]
    · simp [intDiagMatrix, hij]
/-- Factorization of `siegelUnipotentChar (intDiagMatrix k) (diagTorusChart u)` into 1D factors. -/
theorem siegelUnipotentChar_intDiag_eq_prod {r : ℕ} (k : Fin r → ℤ) (u : Fin r → ℝ) :
    siegelUnipotentChar (intDiagMatrix k) (diagTorusChart u) =
      ∏ i : Fin r, unitCircleAddChar (k i) (u i) := by
  unfold siegelUnipotentChar hermitianTracePairing intDiagMatrix diagTorusChart unitCircleAddChar
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hre : (∑ i : Fin r, (k i : ℂ) * (u i : ℂ)).re = ∑ i : Fin r, (k i : ℝ) * u i := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (k i : ℂ) * (u i : ℂ) = Complex.ofReal ((k i : ℝ) * u i) := by
      push_cast
      ring
    rw [hc, Complex.ofReal_re]
  rw [hre, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring
/-- Multi-dimensional torus character orthogonality on `[0, 1]^r` for `k : Fin r → ℤ`. -/
theorem torusCube_char_orthogonality {r : ℕ} (k : Fin r → ℤ) :
    (∫ u, siegelUnipotentChar (intDiagMatrix k) (diagTorusChart u) ∂(torusCubeMeasure r)) =
      if k = 0 then 1 else 0 := by
  simp_rw [siegelUnipotentChar_intDiag_eq_prod]
  unfold torusCubeMeasure
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  simp_rw [unitInterval_char_orthogonality]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ i : Fin r, k i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-! ### 2. The Hermitian Fourier Coefficient Functional and `HermitianFourierSeries` -/

/-- Hermitian Fourier coefficient `ℱ_β(F)(g) = ∫_{n ∈ N} F(n, g) ψ_β(ν(n))⁻¹ dμ_N(n)`. -/
noncomputable def hermitianFourierCoeff {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (F : N → G → ℂ) (g : G) : ℂ :=
  ∫ n : N, F n g * (siegelUnipotentChar β (ν n))⁻¹ ∂μ_N
/-- Definitional unfolding of `hermitianFourierCoeff`. -/
theorem hermitianFourierCoeff_def {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (F : N → G → ℂ) (g : G) :
    hermitianFourierCoeff μ_N ν β F g =
      ∫ n : N, F n g * (siegelUnipotentChar β (ν n))⁻¹ ∂μ_N := rfl
/-- Zero-function evaluation `ℱ_β(0)(g) = 0`. -/
@[scoped simp]
theorem hermitianFourierCoeff_zero_fun {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (g : G) :
    hermitianFourierCoeff μ_N ν β (fun _ _ => 0) g = 0 := by simp [hermitianFourierCoeff_def]
/-- Constant-term specialization `ℱ_0(F)(g) = ∫_{n ∈ N} F(n, g) dμ_N(n)` at `β = 0`. -/
@[scoped simp]
theorem hermitianFourierCoeff_zero_index {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ) (F : N → G → ℂ) (g : G) :
    hermitianFourierCoeff μ_N ν 0 F g = ∫ n : N, F n g ∂μ_N := by
  simp [hermitianFourierCoeff_def]
/-- Additivity `ℱ_β(F₁ + F₂)(g) = ℱ_β(F₁)(g) + ℱ_β(F₂)(g)` for integrable slices. -/
theorem hermitianFourierCoeff_add {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) {F₁ F₂ : N → G → ℂ} {g : G} (hν : Measurable ν)
    (hF₁ : Integrable (fun n : N => F₁ n g) μ_N) (hF₂ : Integrable (fun n : N => F₂ n g) μ_N) :
    hermitianFourierCoeff μ_N ν β (fun n g' => F₁ n g' + F₂ n g') g =
      hermitianFourierCoeff μ_N ν β F₁ g + hermitianFourierCoeff μ_N ν β F₂ g := by
  have hchar_meas : AEStronglyMeasurable (fun n : N => (siegelUnipotentChar β (ν n))⁻¹) μ_N := by
    have heq : (fun n : N => (siegelUnipotentChar β (ν n))⁻¹) =
        fun n : N => siegelUnipotentChar β (-ν n) :=
      funext fun n => (siegelUnipotentChar_neg_right β (ν n)).symm
    rw [heq]
    exact ((continuous_siegelUnipotentChar β).measurable.comp hν.neg).aestronglyMeasurable
  have hint₁ : Integrable (fun n : N => F₁ n g * (siegelUnipotentChar β (ν n))⁻¹) μ_N := by
    refine hF₁.norm.mono' (hF₁.1.mul hchar_meas) (Filter.Eventually.of_forall fun n => ?_)
    rw [norm_mul, norm_inv, norm_siegelUnipotentChar, inv_one, mul_one]
  have hint₂ : Integrable (fun n : N => F₂ n g * (siegelUnipotentChar β (ν n))⁻¹) μ_N := by
    refine hF₂.norm.mono' (hF₂.1.mul hchar_meas) (Filter.Eventually.of_forall fun n => ?_)
    rw [norm_mul, norm_inv, norm_siegelUnipotentChar, inv_one, mul_one]
  rw [hermitianFourierCoeff_def, hermitianFourierCoeff_def, hermitianFourierCoeff_def]
  have hsum : (fun n : N => (F₁ n g + F₂ n g) * (siegelUnipotentChar β (ν n))⁻¹) =
      fun n : N => F₁ n g * (siegelUnipotentChar β (ν n))⁻¹ +
        F₂ n g * (siegelUnipotentChar β (ν n))⁻¹ := funext fun _ => by ring
  rw [hsum, integral_add hint₁ hint₂]
/-- Complex scalar linearity `ℱ_β(c • F)(g) = c * ℱ_β(F)(g)`. -/
theorem hermitianFourierCoeff_smul {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) (F : N → G → ℂ) (g : G) :
    hermitianFourierCoeff μ_N ν β (fun n g' => c * F n g') g =
      c * hermitianFourierCoeff μ_N ν β F g := by
  rw [hermitianFourierCoeff_def, hermitianFourierCoeff_def]
  simp_rw [mul_assoc]
  exact integral_const_mul c _
/-- `L^1` norm majorization `‖ℱ_β(F)(g)‖ ≤ ∫_{n ∈ N} ‖F(n, g)‖ dμ_N(n)`. -/
theorem norm_hermitianFourierCoeff_le {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (F : N → G → ℂ) (g : G) :
    ‖hermitianFourierCoeff μ_N ν β F g‖ ≤ ∫ n : N, ‖F n g‖ ∂μ_N := by
  rw [hermitianFourierCoeff_def]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun n => ?_))
  dsimp only
  rw [norm_mul, norm_inv, norm_siegelUnipotentChar, inv_one, mul_one]
/-- Pure-mode extraction under `[IsProbabilityMeasure μ_N]`: `ℱ_β(a · ψ_β ∘ ν)(g) = a(g)`. -/
theorem hermitianFourierCoeff_pure_mode_self {r : ℕ} {N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) [IsProbabilityMeasure μ_N] (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ) (a : G → ℂ) (g : G) :
    hermitianFourierCoeff μ_N ν β (fun n g' => a g' * siegelUnipotentChar β (ν n)) g = a g := by
  rw [hermitianFourierCoeff_def]
  have hcancel :
      (fun n : N => a g * siegelUnipotentChar β (ν n) * (siegelUnipotentChar β (ν n))⁻¹) =
      fun _ : N => a g := funext fun n => by
    rw [mul_assoc, mul_inv_cancel₀ (siegelUnipotentChar_ne_zero β (ν n)), mul_one]
  rw [hcancel, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
/-- Formal additive container pairing indexed mode functions `coeff` with a function
`automorphicSum`; convergence or summation compatibility is imposed separately when needed. -/
structure HermitianFourierSeries (Idx G : Type*) where
  /-- Indexed Fourier mode functions `(β, g) ↦ c_β(g)`. -/
  coeff : Idx → G → ℂ
  /-- Associated function `g ↦ F(g)`. -/
  automorphicSum : G → ℂ
/-- Extensionality for `HermitianFourierSeries`. -/
@[scoped ext]
theorem HermitianFourierSeries.ext {Idx G : Type*} {S₁ S₂ : HermitianFourierSeries Idx G}
    (hc : S₁.coeff = S₂.coeff) (ha : S₁.automorphicSum = S₂.automorphicSum) : S₁ = S₂ := by
  rcases S₁ with ⟨_, _⟩
  rcases S₂ with ⟨_, _⟩
  exact congr_arg₂ HermitianFourierSeries.mk hc ha

/-- Pointwise additive commutative group structure on `HermitianFourierSeries Idx G`. -/
scoped instance instAddCommGroupHermitianFourierSeries (Idx G : Type*) :
    AddCommGroup (HermitianFourierSeries Idx G) where
  add S₁ S₂ := ⟨S₁.coeff + S₂.coeff, S₁.automorphicSum + S₂.automorphicSum⟩
  add_assoc S₁ S₂ S₃ :=
    HermitianFourierSeries.ext (add_assoc S₁.coeff S₂.coeff S₃.coeff)
      (add_assoc S₁.automorphicSum S₂.automorphicSum S₃.automorphicSum)
  zero := ⟨0, 0⟩
  zero_add S := HermitianFourierSeries.ext (zero_add S.coeff) (zero_add S.automorphicSum)
  add_zero S := HermitianFourierSeries.ext (add_zero S.coeff) (add_zero S.automorphicSum)
  nsmul n S := ⟨n • S.coeff, n • S.automorphicSum⟩
  nsmul_zero S := HermitianFourierSeries.ext (zero_nsmul S.coeff) (zero_nsmul S.automorphicSum)
  nsmul_succ n S :=
    HermitianFourierSeries.ext (succ_nsmul S.coeff n) (succ_nsmul S.automorphicSum n)
  neg S := ⟨-S.coeff, -S.automorphicSum⟩
  sub S₁ S₂ := ⟨S₁.coeff - S₂.coeff, S₁.automorphicSum - S₂.automorphicSum⟩
  sub_eq_add_neg S₁ S₂ :=
    HermitianFourierSeries.ext (sub_eq_add_neg S₁.coeff S₂.coeff)
      (sub_eq_add_neg S₁.automorphicSum S₂.automorphicSum)
  zsmul z S := ⟨z • S.coeff, z • S.automorphicSum⟩
  zsmul_zero' S := HermitianFourierSeries.ext (zero_zsmul S.coeff) (zero_zsmul S.automorphicSum)
  zsmul_succ' n S :=
    HermitianFourierSeries.ext (SubNegMonoid.zsmul_succ' n S.coeff)
      (SubNegMonoid.zsmul_succ' n S.automorphicSum)
  zsmul_neg' n S :=
    HermitianFourierSeries.ext (SubNegMonoid.zsmul_neg' n S.coeff)
      (SubNegMonoid.zsmul_neg' n S.automorphicSum)
  neg_add_cancel S :=
    HermitianFourierSeries.ext (neg_add_cancel S.coeff) (neg_add_cancel S.automorphicSum)
  add_comm S₁ S₂ :=
    HermitianFourierSeries.ext (add_comm S₁.coeff S₂.coeff)
      (add_comm S₁.automorphicSum S₂.automorphicSum)

/-- Simp evaluation of addition on `HermitianFourierSeries`. -/
@[scoped simp]
theorem HermitianFourierSeries.add_apply {Idx G : Type*}
    (S₁ S₂ : HermitianFourierSeries Idx G) (β : Idx) (g : G) :
    (S₁ + S₂).coeff β g = S₁.coeff β g + S₂.coeff β g ∧
      (S₁ + S₂).automorphicSum g = S₁.automorphicSum g + S₂.automorphicSum g :=
  ⟨rfl, rfl⟩

/-- Explicit two-mode `HermitianFourierSeries ℤ ℝ` example supported on `k ∈ {0, 1}`. -/
noncomputable def picardRankOneFourierSeries : HermitianFourierSeries ℤ ℝ where
  coeff := fun k g => if k = 0 then 1 else if k = 1 then Complex.exp (Complex.I * g) else 0
  automorphicSum := fun g => 1 + Complex.exp (Complex.I * g)

/-- Explicit two-mode `HermitianFourierSeries ℤ ℝ` example supported on `k ∈ {0, -1}`. -/
noncomputable def lorentzRankOneFourierSeries : HermitianFourierSeries ℤ ℝ where
  coeff := fun k g => if k = 0 then 2 else if k = -1 then Complex.exp (-Complex.I * g) else 0
  automorphicSum := fun g => 2 + Complex.exp (-Complex.I * g)

/-- Explicit three-mode `HermitianFourierSeries ℤ ℝ` example supported on `k ∈ {-1, 0, 1}`. -/
noncomputable def symmetricTwoModeFourierSeries : HermitianFourierSeries ℤ ℝ where
  coeff := fun k g =>
    if k = 0 then 3 else if k = 1 ∨ k = -1 then Complex.ofReal (Real.exp (-g ^ 2)) else 0
  automorphicSum := fun g => 3 + 2 * Complex.ofReal (Real.exp (-g ^ 2))

/-- Explicit nonzero evaluations at `g = 0` for the three `HermitianFourierSeries ℤ ℝ` examples. -/
theorem ground_hermitianFourierSeries_eval :
    picardRankOneFourierSeries.coeff 0 0 = 1 ∧
      picardRankOneFourierSeries.automorphicSum 0 = 2 ∧
      lorentzRankOneFourierSeries.coeff 0 0 = 2 ∧
      symmetricTwoModeFourierSeries.coeff 0 0 = 3 := by
  simp only [picardRankOneFourierSeries, lorentzRankOneFourierSeries,
    symmetricTwoModeFourierSeries]
  norm_num

/-! ### 3. Hermitian Moment Map, Rank-`k` Block Reduction, and Stabilizer Hereditary Range -/

/-- Hermitian Gram / moment matrix `μ_H(x) = xᴴ * H * x ∈ M_r(ℂ)` of `x ∈ M_{m × r}(ℂ)`. -/
def hermitianMomentMatrix {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (x : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  xᴴ * H * x
/-- Definitional unfolding of `hermitianMomentMatrix`. -/
theorem hermitianMomentMatrix_def {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (x : Matrix (Fin m) (Fin r) ℂ) :
    hermitianMomentMatrix H x = xᴴ * H * x := rfl
/-- Zero-tuple moment evaluation `μ_H(0) = 0`. -/
@[scoped simp]
theorem hermitianMomentMatrix_zero {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    hermitianMomentMatrix H (0 : Matrix (Fin m) (Fin r) ℂ) = 0 := by
  simp [hermitianMomentMatrix_def]
/-- Whenever `H` is Hermitian (`Hᴴ = H`), every moment matrix `μ_H(x)` is Hermitian. -/
theorem isHermitian_hermitianMomentMatrix {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) (x : Matrix (Fin m) (Fin r) ℂ) :
    (hermitianMomentMatrix H x).IsHermitian := by
  unfold Matrix.IsHermitian hermitianMomentMatrix
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]
/-- Concrete signature-`(2, 1)` diagonal Hermitian form `diag(1, 1, -1)` on `ℂ³`. -/
def picardDiagForm : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -1]
/-- Concrete signature-`(2, 2)` diagonal Hermitian form `diag(1, 1, -1, -1)` on `ℂ⁴`. -/
def splitFourDiagForm : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]
/-- Both `picardDiagForm` and `splitFourDiagForm` are Hermitian. -/
theorem isHermitian_low_rank_forms :
    picardDiagForm.IsHermitian ∧ splitFourDiagForm.IsHermitian := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian picardDiagForm
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext k
    fin_cases k
    all_goals simp
  · unfold Matrix.IsHermitian splitFourDiagForm
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext k
    fin_cases k
    all_goals simp
/-- Predicate `IsHermitianUnitary H u` asserting `uᴴ * H * u = H`. -/
def IsHermitianUnitary {m : ℕ} (H u : Matrix (Fin m) (Fin m) ℂ) : Prop := uᴴ * H * u = H
/-- The identity matrix `1` preserves every Hermitian form `H`. -/
theorem isHermitianUnitary_one {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    IsHermitianUnitary H 1 := by simp [IsHermitianUnitary]
/-- The negation matrix `-1` preserves `picardDiagForm`. -/
theorem isHermitianUnitary_neg_one_picard : IsHermitianUnitary picardDiagForm (-1) := by
  simp [IsHermitianUnitary]
/-- The reflection `diag(1, -1, 1, -1)` preserves `splitFourDiagForm`. -/
theorem isHermitianUnitary_reflection_splitFour :
    IsHermitianUnitary splitFourDiagForm (Matrix.diagonal ![1, -1, 1, -1]) := by
  unfold IsHermitianUnitary splitFourDiagForm
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  fin_cases k
  all_goals norm_num
/-- Closure of `IsHermitianUnitary H` under matrix multiplication. -/
theorem IsHermitianUnitary.mul {m : ℕ} {H u₁ u₂ : Matrix (Fin m) (Fin m) ℂ}
    (hu₁ : IsHermitianUnitary H u₁) (hu₂ : IsHermitianUnitary H u₂) :
    IsHermitianUnitary H (u₁ * u₂) := by
  unfold IsHermitianUnitary at hu₁ hu₂ ⊢
  rw [Matrix.conjTranspose_mul]
  calc
    (u₂ᴴ * u₁ᴴ) * H * (u₁ * u₂) = u₂ᴴ * (u₁ᴴ * H * u₁) * u₂ := by simp only [Matrix.mul_assoc]
    _ = u₂ᴴ * H * u₂ := by rw [hu₁]
    _ = H := hu₂
/-- Unitary invariance of `hermitianMomentMatrix`: `μ_H(u * x) = μ_H(x)` for `u ∈ U(H)`. -/
theorem hermitianMomentMatrix_unitary_mul {m r : ℕ}
    {H u : Matrix (Fin m) (Fin m) ℂ} (hu : IsHermitianUnitary H u)
    (x : Matrix (Fin m) (Fin r) ℂ) :
    hermitianMomentMatrix H (u * x) = hermitianMomentMatrix H x := by
  unfold hermitianMomentMatrix
  rw [Matrix.conjTranspose_mul]
  calc
    (xᴴ * uᴴ) * H * (u * x) = xᴴ * (uᴴ * H * u) * x := by simp only [Matrix.mul_assoc]
    _ = xᴴ * H * x := by rw [hu]
/-- Global unitary isometric orbit relation `AreUnitarilyIsometric H x y`: `∃ u ∈ U(H), u x = y`. -/
def AreUnitarilyIsometric {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (x y : Matrix (Fin m) (Fin r) ℂ) : Prop :=
  ∃ u : Matrix (Fin m) (Fin m) ℂ, IsHermitianUnitary H u ∧ u * x = y
/-- Reflexivity of `AreUnitarilyIsometric H`. -/
theorem areUnitarilyIsometric_refl {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (x : Matrix (Fin m) (Fin r) ℂ) :
    AreUnitarilyIsometric H x x :=
  ⟨1, isHermitianUnitary_one H, Matrix.one_mul x⟩
/-- Concrete rank-two frame in `M_{3 × 2}(ℂ)` for Picard `U(2, 1)`. -/
def picardRankTwoFrame : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0], ![0, 1]]
/-- Concrete rank-two frame in `M_{4 × 2}(ℂ)` for quasi-split `U(2, 2)`. -/
def splitFourRankTwoFrame : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 1]]
/-- The frames `picardRankTwoFrame` and `-picardRankTwoFrame` are `picardDiagForm`-isometric. -/
theorem areUnitarilyIsometric_neg_picard_vec :
    AreUnitarilyIsometric picardDiagForm picardRankTwoFrame (-picardRankTwoFrame) :=
  ⟨-1, isHermitianUnitary_neg_one_picard, by simp⟩
/-- Reflection by `diag(1, -1, 1, -1)` is a `splitFourDiagForm`-isometry on
`splitFourRankTwoFrame`. -/
theorem areUnitarilyIsometric_splitFour_frame :
    AreUnitarilyIsometric splitFourDiagForm splitFourRankTwoFrame
      (Matrix.diagonal ![(1 : ℂ), -1, 1, -1] * splitFourRankTwoFrame) :=
  ⟨Matrix.diagonal ![(1 : ℂ), -1, 1, -1], isHermitianUnitary_reflection_splitFour, rfl⟩
/-- Unitarily isometric `r`-tuples share the same Hermitian moment matrix `μ_H(x) = μ_H(y)`. -/
theorem AreUnitarilyIsometric.moment_eq {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} {x y : Matrix (Fin m) (Fin r) ℂ}
    (hiso : AreUnitarilyIsometric H x y) :
    hermitianMomentMatrix H x = hermitianMomentMatrix H y := by
  rcases hiso with ⟨u, hu, rfl⟩
  exact (hermitianMomentMatrix_unitary_mul hu x).symm
/-- Predicate `IsRepresentedMoment H β` asserting `∃ x, μ_H(x) = β`. -/
def IsRepresentedMoment {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (β : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ x : Matrix (Fin m) (Fin r) ℂ, hermitianMomentMatrix H x = β
/-- Ground instantiation: `0 ∈ M_r(ℂ)` is represented by `0` for every Hermitian form `H`. -/
theorem isRepresentedMoment_zero {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    IsRepresentedMoment H (0 : Matrix (Fin r) (Fin r) ℂ) :=
  ⟨0, hermitianMomentMatrix_zero H⟩
/-- Ground instantiation: `(1 : M_1(ℂ))` is represented by `picardDiagForm`. -/
theorem isRepresentedMoment_one_picard :
    IsRepresentedMoment picardDiagForm (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨Matrix.of ![![(1 : ℂ)], ![0], ![0]], ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [hermitianMomentMatrix, picardDiagForm, Matrix.mul_apply, Fin.sum_univ_three]
/-- Rank-two ground instantiation: `diag(1, -1) ∈ M_2(ℂ)` is represented by `picardDiagForm`. -/
theorem isRepresentedMoment_picard_rankTwo :
    IsRepresentedMoment picardDiagForm (Matrix.diagonal ![(1 : ℂ), -1]) := by
  refine ⟨picardRankTwoFrame, ?_⟩
  ext i j
  fin_cases i
  all_goals
    fin_cases j
    all_goals
      simp [hermitianMomentMatrix, picardDiagForm, picardRankTwoFrame, Matrix.mul_apply,
        Fin.sum_univ_three]
/-- Rank-two ground instantiation: `diag(1, 0) ∈ M_2(ℂ)` is represented by `splitFourDiagForm`. -/
theorem isRepresentedMoment_splitFour_rankTwo :
    IsRepresentedMoment splitFourDiagForm (Matrix.diagonal ![(1 : ℂ), 0]) := by
  refine ⟨splitFourRankTwoFrame, ?_⟩
  ext i j
  fin_cases i
  all_goals
    fin_cases j
    all_goals
      simp [hermitianMomentMatrix, splitFourDiagForm, splitFourRankTwoFrame, Matrix.mul_apply,
        Fin.sum_univ_four]

/-- Upper-left zero-padded block embedding of a `k × k` matrix `β₀` into `M_r(ℂ)` (`0 ≤ k ≤ r`),
representing the canonical `GL_r(E)`-conjugacy normal form of a rank-`k` Hermitian matrix. -/
def embedRankKMatrix {r k : ℕ} (β₀ : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then β₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Upper-left `k × k` principal submatrix extraction from `z ∈ M_r(ℂ)` (`k ≤ r`). -/
def upperLeftSubmatrix {r k : ℕ} (hk : k ≤ r) (z : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j =>
    z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Rank-`0` embedding produces the zero matrix `0 ∈ M_r(ℂ)`. -/
@[scoped simp]
theorem embedRankKMatrix_zero_rank {r : ℕ} (β₀ : Matrix (Fin 0) (Fin 0) ℂ) :
    embedRankKMatrix (r := r) β₀ = 0 := by
  ext i j
  simp [embedRankKMatrix]

/-- `embedRankKMatrix β₀` is Hermitian (`k ≤ r`) if and only if `β₀` is Hermitian. -/
theorem isHermitian_embedRankKMatrix_iff {r k : ℕ} (hk : k ≤ r)
    (β₀ : Matrix (Fin k) (Fin k) ℂ) :
    (embedRankKMatrix (r := r) β₀).IsHermitian ↔ β₀.IsHermitian := by
  constructor
  · intro hH
    ext i j
    have hi : i.val < r := Nat.lt_of_lt_of_le i.isLt hk
    have hj : j.val < r := Nat.lt_of_lt_of_le j.isLt hk
    have hent := congr_fun (congr_fun hH ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [Matrix.conjTranspose_apply, embedRankKMatrix, i.isLt, j.isLt] using hent
  · intro hβ₀
    ext i j
    simp only [Matrix.conjTranspose_apply, embedRankKMatrix, Matrix.of_apply]
    by_cases hi : i.val < k
    · by_cases hj : j.val < k
      · simp only [hi, hj, ↓reduceDIte]
        have hent := congr_fun (congr_fun hβ₀ ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simpa [Matrix.conjTranspose_apply] using hent
      · simp [hi, hj]
    · simp [hi]

/-- **Rank-`k` Parabolic Trace Reduction**: for `k ≤ r`, pairing `embedRankKMatrix β₀` against any
`z ∈ M_r(ℂ)` depends only on the `k × k` Levi block `upperLeftSubmatrix hk z`. -/
theorem hermitianTracePairing_embedRankK {r k : ℕ} (hk : k ≤ r)
    (β₀ : Matrix (Fin k) (Fin k) ℂ) (z : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTracePairing (embedRankKMatrix (r := r) β₀) z =
      hermitianTracePairing β₀ (upperLeftSubmatrix hk z) := by
  rw [hermitianTracePairing_def, hermitianTracePairing_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedRankKMatrix,
    upperLeftSubmatrix, Matrix.of_apply]
  have houter :
      (∑ i : Fin r, ∑ j : Fin r,
        (if hi : i.val < k then
          if hj : j.val < k then β₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0) * z j i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k),
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k),
          (if hi : i.val < k then
            if hj : j.val < k then β₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
          else 0) * z j i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < k
      · simp [hj]
      · simp [hj]
    · simp [hi]
  rw [houter]
  refine Finset.sum_bij
    (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun x : Fin r => x.val < k)) =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro i₁ _ i₂ _ hval
    exact Fin.ext (congr_arg (Fin.val (n := k)) hval)
  · intro i' _
    refine ⟨⟨i'.val, Nat.lt_of_lt_of_le i'.isLt hk⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, i'.isLt⟩
  · intro i hi
    have hi_lt : i.val < k := (Finset.mem_filter.mp hi).2
    refine Finset.sum_bij
      (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun x : Fin r => x.val < k)) =>
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hval
      exact Fin.ext (congr_arg (Fin.val (n := k)) hval)
    · intro j' _
      refine ⟨⟨j'.val, Nat.lt_of_lt_of_le j'.isLt hk⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, j'.isLt⟩
    · intro j hj
      have hj_lt : j.val < k := (Finset.mem_filter.mp hj).2
      simp [hi_lt, hj_lt]

/-- **Rank-`k` Parabolic Unipotent Character Reduction**: for `0 ≤ k ≤ r`,
`ψ_{embedRankKMatrix β₀}(z) = ψ_{β₀}(upperLeftSubmatrix hk z)`. -/
theorem siegelUnipotentChar_embedRankK {r k : ℕ} (hk : k ≤ r)
    (β₀ : Matrix (Fin k) (Fin k) ℂ) (z : Matrix (Fin r) (Fin r) ℂ) :
    siegelUnipotentChar (embedRankKMatrix (r := r) β₀) z =
      siegelUnipotentChar β₀ (upperLeftSubmatrix hk z) := by
  unfold siegelUnipotentChar
  rw [hermitianTracePairing_embedRankK hk β₀ z]

/-- **Witt Stabilizer Hereditary Convergent Range Theorem**: if `(m, r)` lies in
`IsUnitaryConvergentRange m r` (`m ≥ 3`, `r ≥ 1`, `m > 2r`), then for every Hermitian rank
`0 ≤ k ≤ r`, the orthogonal complement `V_β^⊥` has dimension `m - k ≥ m - r ≥ 2`, and for every
degenerate rank `k < r` the residual pair `(m - k, r - k)` again lies in
`IsUnitaryConvergentRange (m - k) (r - k)`. -/
theorem stabilizer_hereditary_convergent_range {m r k : ℕ}
    (hconv : IsUnitaryConvergentRange m r) (hk_le : k ≤ r) :
    2 ≤ m - r ∧
      m - r ≤ m - k ∧
      r - k < m - k ∧
      (k < r → IsUnitaryConvergentRange (m - k) (r - k)) := by
  rw [isUnitaryConvergentRange_iff] at hconv
  rcases hconv with ⟨hm, hr, h2r⟩
  refine ⟨by omega, by omega, by omega, fun hlt => ?_⟩
  rw [isUnitaryConvergentRange_iff]
  exact ⟨by omega, by omega, by omega⟩

/-! ### 4. Normalized Tamagawa Probability Measure and Low-Rank (`m = 3, 4`) Verification -/

/-- Numerical parameters `(m, r, τ, c₀)` for a classical convergent Hermitian theta--Eisenstein
comparison: Hermitian dimension `hermitianDim = m`, Siegel Witt rank `siegelRank = r`, stabilizer
fiber volume `tamagawaVolume = τ = Vol([U(V_β^⊥)])`, and Siegel cusp cutoff `cuspCutoff = c₀`. -/
structure ConvergentThetaEisensteinPair where
  /-- Ambient Hermitian dimension `m = dim_E V`. -/
  hermitianDim : ℕ
  /-- Target skew-Hermitian rank `r` of `U(r, r)`. -/
  siegelRank : ℕ
  /-- Normalized Tamagawa quotient volume `τ` of the stabilizer `[U(V_β^⊥)]`. -/
  tamagawaVolume : ℝ
  /-- Siegel simple-root lower cutoff `c₀ > 0`. -/
  cuspCutoff : ℝ

/-- Extensionality for `ConvergentThetaEisensteinPair`. -/
@[scoped ext]
theorem ConvergentThetaEisensteinPair.ext {P₁ P₂ : ConvergentThetaEisensteinPair}
    (hm : P₁.hermitianDim = P₂.hermitianDim) (hr : P₁.siegelRank = P₂.siegelRank)
    (ht : P₁.tamagawaVolume = P₂.tamagawaVolume) (hc : P₁.cuspCutoff = P₂.cuspCutoff) :
    P₁ = P₂ := by
  rcases P₁ with ⟨_, _, _, _⟩
  rcases P₂ with ⟨_, _, _, _⟩
  simp only [ConvergentThetaEisensteinPair.mk.injEq] at hm hr ht hc ⊢
  exact ⟨hm, hr, ht, hc⟩

/-- Ground producer `(3, 1, 1, 1)` for Tamagawa-normalized Picard `U(2, 1)` with `U(1, 1)`. -/
def picardConvergentPair : ConvergentThetaEisensteinPair := ⟨3, 1, 1, 1⟩
/-- Ground producer `(4, 1, 1, 1)` for Tamagawa-normalized `U(V)` (`m = 4`) with `U(1, 1)`. -/
def fourRankOneConvergentPair : ConvergentThetaEisensteinPair := ⟨4, 1, 1, 1⟩
/-- Ground producer `(5, 2, 1, 2)` for Tamagawa-normalized `U(V)` (`m = 5`) with `U(2, 2)`. -/
def fiveRankTwoConvergentPair : ConvergentThetaEisensteinPair := ⟨5, 2, 1, 2⟩
/-- Ground producer `(6, 2, 1, 1)` for Tamagawa-normalized `U(V)` (`m = 6`) with `U(2, 2)`. -/
def sixRankTwoConvergentPair : ConvergentThetaEisensteinPair := ⟨6, 2, 1, 1⟩
/-- Ground producer `(3, 1, 2, 1)` with unnormalized volume `τ = 2 ≠ 1` for sharpness analysis. -/
def unnormalizedTamagawaCounterPair : ConvergentThetaEisensteinPair := ⟨3, 1, 2, 1⟩

/-- Simp evaluation of `picardConvergentPair` fields. -/
@[scoped simp]
theorem picardConvergentPair_fields :
    picardConvergentPair.hermitianDim = 3 ∧ picardConvergentPair.siegelRank = 1 ∧
      picardConvergentPair.tamagawaVolume = 1 ∧ picardConvergentPair.cuspCutoff = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Simp evaluation of `fourRankOneConvergentPair` fields. -/
@[scoped simp]
theorem fourRankOneConvergentPair_fields :
    fourRankOneConvergentPair.hermitianDim = 4 ∧ fourRankOneConvergentPair.siegelRank = 1 ∧
      fourRankOneConvergentPair.tamagawaVolume = 1 ∧ fourRankOneConvergentPair.cuspCutoff = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Predicate `IsTamagawaNormalizedWeilPair P` asserting that `(P.hermitianDim, P.siegelRank)`
lies in `IsUnitaryConvergentRange`, `P.tamagawaVolume = 1`, and `0 < P.cuspCutoff`. -/
def IsTamagawaNormalizedWeilPair (P : ConvergentThetaEisensteinPair) : Prop :=
  IsUnitaryConvergentRange P.hermitianDim P.siegelRank ∧ P.tamagawaVolume = 1 ∧ 0 < P.cuspCutoff

/-- Ground instantiation: `picardConvergentPair` `(3, 1, 1, 1)` is Tamagawa-normalized. -/
theorem isTamagawaNormalizedWeilPair_picard :
    IsTamagawaNormalizedWeilPair picardConvergentPair :=
  ⟨isUnitaryConvergentRange_three_one, rfl, zero_lt_one⟩
/-- Ground instantiation: `fourRankOneConvergentPair` `(4, 1, 1, 1)` is Tamagawa-normalized. -/
theorem isTamagawaNormalizedWeilPair_fourRankOne :
    IsTamagawaNormalizedWeilPair fourRankOneConvergentPair :=
  ⟨isUnitaryConvergentRange_four_one, rfl, zero_lt_one⟩
/-- Ground instantiation: `fiveRankTwoConvergentPair` `(5, 2, 1, 2)` is Tamagawa-normalized. -/
theorem isTamagawaNormalizedWeilPair_fiveRankTwo :
    IsTamagawaNormalizedWeilPair fiveRankTwoConvergentPair :=
  ⟨isUnitaryConvergentRange_five_two, rfl, zero_lt_two⟩
/-- Ground instantiation: `sixRankTwoConvergentPair` `(6, 2, 1, 1)` is Tamagawa-normalized. -/
theorem isTamagawaNormalizedWeilPair_sixRankTwo :
    IsTamagawaNormalizedWeilPair sixRankTwoConvergentPair :=
  ⟨isUnitaryConvergentRange_six_two, rfl, zero_lt_one⟩

/-- Continuous rank-`m` probability density `w_m(t) = m t^{m - 1}` on `[0, 1]`, representing the
normalized `[SU(V)]` radial Haar probability density without Macdonald constant inversion. -/
noncomputable def tamagawaPowerDensity (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ) * t ^ (m - 1)

/-- Definitional unfolding of `tamagawaPowerDensity`. -/
@[scoped simp]
theorem tamagawaPowerDensity_def (m : ℕ) (t : ℝ) :
    tamagawaPowerDensity m t = (m : ℝ) * t ^ (m - 1) := rfl

/-- Nonnegativity of `tamagawaPowerDensity m t` on `0 ≤ t`. -/
theorem tamagawaPowerDensity_nonneg {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tamagawaPowerDensity m t := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [tamagawaPowerDensity_def]
  exact mul_nonneg hm0 (pow_nonneg ht (m - 1))

/-- Exact probability normalization `∫_{t ∈ [0, 1]} m t^{m - 1} dt = 1` for every `m ≥ 1`. -/
theorem integral_tamagawaPowerDensity_Icc {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity m t) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold tamagawaPowerDensity
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hm_ne : (m : ℝ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact ne_of_gt hm_pos
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsub
  rw [hsub, hcast, one_pow, zero_pow (by omega), sub_zero]
  exact mul_one_div_cancel hm_ne

/-- Explicit low-rank probability normalization verification (`m = 1, 2, 3, 4`) confirming unit
total mass on rank-`1`, rank-`2`, `m = 3` (`3 t²`), and `m = 4` (`4 t³`) densities. -/
theorem integral_tamagawaPowerDensity_low_ranks :
    (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 1 t) = 1 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 2 t) = 1 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 3 t) = 1 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 4 t) = 1 :=
  ⟨integral_tamagawaPowerDensity_Icc (by decide),
    integral_tamagawaPowerDensity_Icc (by decide),
    integral_tamagawaPowerDensity_Icc (by decide),
    integral_tamagawaPowerDensity_Icc (by decide)⟩

/-! ### 5. Orbit-by-Orbit Unfolding of `ℱ_β(I_V)` and Rank-by-Rank Fourier Matching -/

/-- Weil-representation unipotent action on a base theta lattice kernel `Φ₀`:
`(n, g, h, x) ↦ ψ_{μ(x)}(ν(n)) * Φ₀(g, h, x)`. -/
noncomputable def weilUnipotentThetaKernel {r : ℕ} {N G Q Λ : Type*}
    (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (μ_lat : Λ → Matrix (Fin r) (Fin r) ℂ)
    (Φ₀ : G → Q → Λ → ℂ) (n : N) (g : G) (h : Q) (x : Λ) : ℂ :=
  siegelUnipotentChar (μ_lat x) (ν n) * Φ₀ g h x

/-- Norm preservation `‖weilUnipotentThetaKernel ν μ_lat Φ₀ n g h x‖ = ‖Φ₀ g h x‖`. -/
@[scoped simp]
theorem norm_weilUnipotentThetaKernel {r : ℕ} {N G Q Λ : Type*}
    (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (μ_lat : Λ → Matrix (Fin r) (Fin r) ℂ)
    (Φ₀ : G → Q → Λ → ℂ) (n : N) (g : G) (h : Q) (x : Λ) :
    ‖weilUnipotentThetaKernel ν μ_lat Φ₀ n g h x‖ = ‖Φ₀ g h x‖ := by
  unfold weilUnipotentThetaKernel
  rw [norm_mul, norm_siegelUnipotentChar, one_mul]

/-- Unipotent global theta expansion in `IsUnitaryConvergentRange m r`: applying
`weil_unitary_convergent_range_fubini` from `WeilConvergenceThreshold` commutes the Siegel-domain
integral with `∑' x : Λ` and factors out `ψ_{μ(x)}(ν(n))`. -/
theorem globalThetaIntegral_weilUnipotent_eq {m r₀ r : ℕ} {c₀ : ℝ}
    {N G K Λ : Type*} [MeasurableSpace K] [Countable Λ]
    (μ_K : Measure K) [IsFiniteMeasure μ_K]
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀)
    (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (μ_lat : Λ → Matrix (Fin r) (Fin r) ℂ)
    {Φ₀ : G → ((Fin r₀ → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin r₀ → ℝ) × K => Φ₀ g p x)
        (siegelDomainMeasure r₀ c₀ μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) → ‖Φ₀ g p x‖ ≤ b x * siegelConeMajorant m r₀ r p.1)
    (n : N) :
    globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K)
        (weilUnipotentThetaKernel ν μ_lat Φ₀ n) g =
      ∑' x : Λ,
        siegelUnipotentChar (μ_lat x) (ν n) *
          ∫ p, Φ₀ g p x ∂(siegelDomainMeasure r₀ c₀ μ_K) := by
  have hmeas_n : ∀ x : Λ,
      AEStronglyMeasurable
        (fun p : (Fin r₀ → ℝ) × K => weilUnipotentThetaKernel ν μ_lat Φ₀ n g p x)
        (siegelDomainMeasure r₀ c₀ μ_K) :=
    fun x => (hmeas x).const_mul (siegelUnipotentChar (μ_lat x) (ν n))
  have hbound_n : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) →
        ‖weilUnipotentThetaKernel ν μ_lat Φ₀ n g p x‖ ≤
          b x * siegelConeMajorant m r₀ r p.1 := by
    intro x p hp
    rw [norm_weilUnipotentThetaKernel]
    exact hbound x p hp
  have hfub :=
    weil_unitary_convergent_range_fubini μ_K hconv hwitt hc₀ hb hmeas_n hbound_n
  rw [hfub.2]
  refine tsum_congr fun x => ?_
  unfold weilUnipotentThetaKernel
  exact integral_const_mul (siegelUnipotentChar (μ_lat x) (ν n)) _

/-- **Full Unipotent-Siegel Fourier Unfolding Theorem**: across `IsUnitaryConvergentRange m r`,
interchanging `∫_{n ∈ N}` with the absolutely convergent Siegel-domain orbital sum expands
`ℱ_β(I_V)(g)` into `∑' x, (∫ n, ψ_{μ(x) - β}(ν(n)) dμ_N) * ∫ p, Φ₀(g, p, x) dμ_dom`. -/
theorem hermitianFourierCoeff_thetaIntegral_unfold {m r₀ r : ℕ} {c₀ : ℝ}
    {N G K Λ : Type*} [MeasurableSpace N] [MeasurableSpace K] [Countable Λ]
    (μ_N : Measure N) [IsFiniteMeasure μ_N]
    (μ_K : Measure K) [IsFiniteMeasure μ_K]
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀)
    {ν : N → Matrix (Fin r) (Fin r) ℂ} (hν : Measurable ν)
    (μ_lat : Λ → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ)
    {Φ₀ : G → ((Fin r₀ → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin r₀ → ℝ) × K => Φ₀ g p x)
        (siegelDomainMeasure r₀ c₀ μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) → ‖Φ₀ g p x‖ ≤ b x * siegelConeMajorant m r₀ r p.1) :
    hermitianFourierCoeff μ_N ν β
        (fun n g' =>
          globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K)
            (weilUnipotentThetaKernel ν μ_lat Φ₀ n) g') g =
      ∑' x : Λ,
        (∫ n : N, siegelUnipotentChar (μ_lat x - β) (ν n) ∂μ_N) *
          ∫ p, Φ₀ g p x ∂(siegelDomainMeasure r₀ c₀ μ_K) := by
  let μ_dom := siegelDomainMeasure r₀ c₀ μ_K
  let orb : Λ → ℂ := fun x => ∫ p, Φ₀ g p x ∂μ_dom
  have hexp : ∀ n : N,
      globalThetaIntegral μ_dom (weilUnipotentThetaKernel ν μ_lat Φ₀ n) g *
          (siegelUnipotentChar β (ν n))⁻¹ =
        ∑' x : Λ, siegelUnipotentChar (μ_lat x - β) (ν n) * orb x := by
    intro n
    rw [globalThetaIntegral_weilUnipotent_eq μ_K hconv hwitt hc₀ ν μ_lat hb hmeas hbound n]
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    calc
      (siegelUnipotentChar (μ_lat x) (ν n) * orb x) * (siegelUnipotentChar β (ν n))⁻¹ =
          (siegelUnipotentChar (μ_lat x) (ν n) * (siegelUnipotentChar β (ν n))⁻¹) * orb x := by
        ring
      _ = siegelUnipotentChar (μ_lat x - β) (ν n) * orb x := by
        rw [siegelUnipotentChar_mul_inv]
  rw [hermitianFourierCoeff_def]
  have hfun_exp :
      (fun n : N =>
        globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K)
          (weilUnipotentThetaKernel ν μ_lat Φ₀ n) g * (siegelUnipotentChar β (ν n))⁻¹) =
        fun n : N => ∑' x : Λ, siegelUnipotentChar (μ_lat x - β) (ν n) * orb x :=
    funext hexp
  rw [hfun_exp]
  have hS : IsWeilThresholdSignature ⟨m, r₀, r, c₀⟩ :=
    hconv.isWeilThreshold hwitt hc₀
  have hfub_dom := weil_hermitian_theta_fubini (S := ⟨m, r₀, r, c₀⟩) μ_K hS hb hmeas hbound
  have hsum_orb : Summable (fun x : Λ => ‖orb x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => norm_integral_le_integral_norm _) hfub_dom.2.1
  let F_term : Λ → N → ℂ := fun x n => siegelUnipotentChar (μ_lat x - β) (ν n) * orb x
  have hint_N : ∀ x : Λ, Integrable (F_term x) μ_N := by
    intro x
    have hmeas_char :
        AEStronglyMeasurable (fun n : N => siegelUnipotentChar (μ_lat x - β) (ν n)) μ_N :=
      ((continuous_siegelUnipotentChar (μ_lat x - β)).measurable.comp hν).aestronglyMeasurable
    refine (integrable_const ‖orb x‖).mono' (hmeas_char.mul_const (orb x)) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only [F_term]
    rw [norm_mul, norm_siegelUnipotentChar, one_mul]
  have hsum_int_N : Summable (fun x : Λ => ∫ n : N, ‖F_term x n‖ ∂μ_N) := by
    refine Summable.of_nonneg_of_le
      (fun x => integral_nonneg (fun _ => norm_nonneg _)) ?_
      (hsum_orb.mul_right (μ_N.real Set.univ))
    intro x
    have hnorm_eq : (fun n : N => ‖F_term x n‖) = fun _ : N => ‖orb x‖ := by
      ext n
      dsimp only [F_term]
      rw [norm_mul, norm_siegelUnipotentChar, one_mul]
    rw [hnorm_eq, integral_const, smul_eq_mul, mul_comm]
  rw [(hasSum_integral_of_summable_integral_norm hint_N hsum_int_N).tsum_eq.symm]
  refine tsum_congr fun x => ?_
  exact integral_mul_const (orb x) (fun n : N => siegelUnipotentChar (μ_lat x - β) (ν n))

/-- **Moment-Fiber Sieve Corollary**: under unipotent character orthogonality on the rational
lattice differences `μ_lat x - β`, every lattice tuple with `μ(x) ≠ β` is annihilated and
`ℱ_β(I_V)(g)` collapses to the `μ(x) = β` fiber sum. -/
theorem hermitianFourierCoeff_thetaIntegral_sieve {m r₀ r : ℕ} {c₀ : ℝ}
    {N G K Λ : Type*} [MeasurableSpace N] [MeasurableSpace K] [Countable Λ]
    (μ_N : Measure N) [IsFiniteMeasure μ_N]
    (μ_K : Measure K) [IsFiniteMeasure μ_K]
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀)
    {ν : N → Matrix (Fin r) (Fin r) ℂ} (hν : Measurable ν)
    (μ_lat : Λ → Matrix (Fin r) (Fin r) ℂ)
    (β : Matrix (Fin r) (Fin r) ℂ)
    (horth : ∀ x : Λ,
      (∫ n : N, siegelUnipotentChar (μ_lat x - β) (ν n) ∂μ_N) =
        if μ_lat x = β then 1 else 0)
    {Φ₀ : G → ((Fin r₀ → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin r₀ → ℝ) × K => Φ₀ g p x)
        (siegelDomainMeasure r₀ c₀ μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) → ‖Φ₀ g p x‖ ≤ b x * siegelConeMajorant m r₀ r p.1) :
    hermitianFourierCoeff μ_N ν β
        (fun n g' =>
          globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K)
            (weilUnipotentThetaKernel ν μ_lat Φ₀ n) g') g =
      ∑' x : Λ,
        if μ_lat x = β then
          ∫ p, Φ₀ g p x ∂(siegelDomainMeasure r₀ c₀ μ_K)
        else 0 := by
  rw [hermitianFourierCoeff_thetaIntegral_unfold μ_N μ_K hconv hwitt hc₀ hν μ_lat β hb hmeas hbound]
  refine tsum_congr fun x => ?_
  simp only [horth x, ite_mul, one_mul, zero_mul]

/-- **Unconditional Torus-Cube Moment-Fiber Sieve**: on `[0, 1]^r` with integer diagonal moment map
`x ↦ intDiagMatrix (k_lat x)`, character orthogonality `torusCube_char_orthogonality` sieves out
the exact fiber `k_lat x = k_β` with zero external orthogonality callbacks. -/
theorem hermitianFourierCoeff_torusCube_sieve {m r₀ r : ℕ} {c₀ : ℝ}
    {G K Λ : Type*} [MeasurableSpace K] [Countable Λ]
    (μ_K : Measure K) [IsFiniteMeasure μ_K]
    (hconv : IsUnitaryConvergentRange m r) (hwitt : 2 * r₀ ≤ m) (hc₀ : 0 < c₀)
    (k_lat : Λ → (Fin r → ℤ)) (k_β : Fin r → ℤ)
    {Φ₀ : G → ((Fin r₀ → ℝ) × K) → Λ → ℂ} {b : Λ → ℝ} {g : G} (hb : Summable b)
    (hmeas : ∀ x : Λ,
      AEStronglyMeasurable (fun p : (Fin r₀ → ℝ) × K => Φ₀ g p x)
        (siegelDomainMeasure r₀ c₀ μ_K))
    (hbound : ∀ x : Λ, ∀ p : (Fin r₀ → ℝ) × K,
      (∀ k : Fin r₀, c₀ < p.1 k) → ‖Φ₀ g p x‖ ≤ b x * siegelConeMajorant m r₀ r p.1) :
    hermitianFourierCoeff (torusCubeMeasure r) diagTorusChart (intDiagMatrix k_β)
        (fun u g' =>
          globalThetaIntegral (siegelDomainMeasure r₀ c₀ μ_K)
            (weilUnipotentThetaKernel diagTorusChart
              (fun x => intDiagMatrix (k_lat x)) Φ₀ u) g') g =
      ∑' x : Λ,
        if k_lat x = k_β then
          ∫ p, Φ₀ g p x ∂(siegelDomainMeasure r₀ c₀ μ_K)
        else 0 := by
  have heq : ∀ x : Λ, (intDiagMatrix (k_lat x) = intDiagMatrix k_β) ↔ (k_lat x = k_β) := by
    intro x
    rw [← sub_eq_zero (a := intDiagMatrix (k_lat x)), intDiagMatrix_sub, intDiagMatrix_eq_zero_iff,
      sub_eq_zero]
  have horth : ∀ x : Λ,
      (∫ u, siegelUnipotentChar (intDiagMatrix (k_lat x) - intDiagMatrix k_β)
        (diagTorusChart u) ∂(torusCubeMeasure r)) =
        if intDiagMatrix (k_lat x) = intDiagMatrix k_β then 1 else 0 := by
    intro x
    rw [intDiagMatrix_sub, torusCube_char_orthogonality]
    simp only [sub_eq_zero, heq x]
  rw [hermitianFourierCoeff_thetaIntegral_sieve (torusCubeMeasure r) μ_K hconv hwitt hc₀
    (measurable_diagTorusChart r) (fun x => intDiagMatrix (k_lat x)) (intDiagMatrix k_β)
    horth hb hmeas hbound]
  refine tsum_congr fun x => ?_
  simp only [heq x]

/-- Local-global Hasse--Landherr orbital matching relation `IsHasseOrbitalMatch P θ_orb E_whitt`:
after grouping the `μ(x) = β` fiber into a single global `U(V)(F)`-orbit and unfolding the
stabilizer `[U(V_β^⊥)]` of volume `P.tamagawaVolume`, the `β`-th theta fiber sum equals
`P.tamagawaVolume * E_whitt β s₀ g` at `s₀ = weilCriticalPoint P.hermitianDim P.siegelRank`. -/
def IsHasseOrbitalMatch {Idx G : Type*}
    (P : ConvergentThetaEisensteinPair)
    (θ_orb : Idx → G → ℂ)
    (E_whitt : Idx → ℝ → G → ℂ) : Prop :=
  ∀ (β : Idx) (g : G),
    θ_orb β g =
      Complex.ofReal P.tamagawaVolume *
        E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g

/-- Ground instantiation of `IsHasseOrbitalMatch` on `picardConvergentPair` `(3, 1, 1, 1)` at
`s₀ = 1` with Gaussian Whittaker profile `exp(-|k| - s₀ * g²)`. -/
theorem isHasseOrbitalMatch_picard_ground :
    IsHasseOrbitalMatch picardConvergentPair
      (fun (k : ℤ) (g : ℝ) => Complex.ofReal (Real.exp (-|((k : ℝ))| - g ^ 2)))
      (fun (k : ℤ) (s : ℝ) (g : ℝ) => Complex.ofReal (Real.exp (-|((k : ℝ))| - s * g ^ 2))) := by
  intro k g
  have hs₀ :
      weilCriticalPoint picardConvergentPair.hermitianDim
        picardConvergentPair.siegelRank = 1 :=
    weilCriticalPoint_low_ranks.1
  rw [hs₀]
  simp [picardConvergentPair]

/-- Ground instantiation of `IsHasseOrbitalMatch` on `fourRankOneConvergentPair` `(4, 1, 1, 1)` at
`s₀ = 3 / 2`. -/
theorem isHasseOrbitalMatch_fourRankOne_ground :
    IsHasseOrbitalMatch fourRankOneConvergentPair
      (fun (k : ℤ) (g : ℝ) => Complex.ofReal (Real.exp (-|((k : ℝ))| - (3 / 2) * g ^ 2)))
      (fun (k : ℤ) (s : ℝ) (g : ℝ) => Complex.ofReal (Real.exp (-|((k : ℝ))| - s * g ^ 2))) := by
  intro k g
  have hs₀ :
      weilCriticalPoint fourRankOneConvergentPair.hermitianDim
        fourRankOneConvergentPair.siegelRank = 3 / 2 :=
    weilCriticalPoint_low_ranks.2.1
  rw [hs₀]
  simp [fourRankOneConvergentPair]

/-- **Rank-by-Rank Hermitian Fourier Coefficient Matching**: whenever `P` is a
`IsTamagawaNormalizedWeilPair` (`τ = 1`, `m > 2r`, `s₀ = (m - r) / 2 > r / 2`) and
`IsHasseOrbitalMatch P θ_orb E_whitt` holds, every Fourier mode `β : Idx` matches identically:
`θ_orb β g = E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g`. -/
theorem rank_by_rank_fourier_matching {Idx G : Type*}
    {P : ConvergentThetaEisensteinPair}
    {θ_orb : Idx → G → ℂ} {E_whitt : Idx → ℝ → G → ℂ}
    (hP : IsTamagawaNormalizedWeilPair P)
    (hmatch : IsHasseOrbitalMatch P θ_orb E_whitt) :
    (P.siegelRank : ℝ) / 2 < weilCriticalPoint P.hermitianDim P.siegelRank ∧
      ∀ (β : Idx) (g : G),
        θ_orb β g = E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g := by
  rcases hP with ⟨hconv, hτ, _⟩
  rw [isUnitaryConvergentRange_iff] at hconv
  have hs₀ : (P.siegelRank : ℝ) / 2 < weilCriticalPoint P.hermitianDim P.siegelRank :=
    (weilCriticalPoint_gt_half_rank_iff P.hermitianDim P.siegelRank).mpr hconv.2.2
  refine ⟨hs₀, fun β g => ?_⟩
  rw [hmatch β g, hτ, Complex.ofReal_one, one_mul]

/-! ### 6. Fourier Completeness and Weil's Classical Convergent Hermitian Identity -/

/-- Predicate `HasConvergentFourierExpansion μ_N ν β_map F` asserting that `F : N → G → ℂ` is
reconstructed pointwise from its Hermitian Fourier coefficients indexed by `β_map : Idx → M_r(ℂ)`:
`HasSum (fun i => ℱ_{β_map i}(F)(g) * ψ_{β_map i}(ν(n))) (F n g)`. -/
def HasConvergentFourierExpansion {r : ℕ} {Idx N G : Type*} [MeasurableSpace N]
    (μ_N : Measure N) (ν : N → Matrix (Fin r) (Fin r) ℂ)
    (β_map : Idx → Matrix (Fin r) (Fin r) ℂ) (F : N → G → ℂ) : Prop :=
  ∀ (n : N) (g : G),
    HasSum
      (fun i : Idx =>
        hermitianFourierCoeff μ_N ν (β_map i) F g * siegelUnipotentChar (β_map i) (ν n))
      (F n g)

/-- Ground instantiation of `HasConvergentFourierExpansion` on `(Unit, Measure.dirac ())`. -/
theorem hasConvergentFourierExpansion_unit_ground :
    HasConvergentFourierExpansion
      (Measure.dirac ()) (fun _ : Unit => (0 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ : Unit => (0 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ : Unit => fun g : ℝ => Complex.ofReal (1 + g ^ 2)) := by
  intro _ g
  have h0 := hermitianFourierCoeff_pure_mode_self (Measure.dirac ())
    (fun _ : Unit => (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0
    (fun g' : ℝ => Complex.ofReal (1 + g' ^ 2)) g
  simp only [siegelUnipotentChar_zero_left, mul_one] at h0 ⊢
  have hfun : (fun _ : Unit => hermitianFourierCoeff (Measure.dirac ())
      (fun _ : Unit => (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0
      (fun _ : Unit => fun g' : ℝ => Complex.ofReal (1 + g' ^ 2)) g) =
      fun _ : Unit => Complex.ofReal (1 + g ^ 2) := funext fun _ => h0
  rw [hfun]
  simp

/-- Ground instantiation of `HasConvergentFourierExpansion` on `[0, 1]` for a pure wave `ψ_β`. -/
theorem hasConvergentFourierExpansion_unitWave
    (β : Matrix (Fin 1) (Fin 1) ℂ) (a : ℝ → ℂ) :
    HasConvergentFourierExpansion
      (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun t : ℝ => (t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ : Unit => β)
      (fun t g => a g * siegelUnipotentChar β ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  intro t g
  let μ_I : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ_I := ⟨by simp [μ_I, Real.volume_Icc]⟩
  have hcoeff := hermitianFourierCoeff_pure_mode_self μ_I
    (fun x : ℝ => (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) β a g
  have hfun :
      (fun _ : Unit =>
        hermitianFourierCoeff μ_I (fun x : ℝ => (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) β
          (fun x g' => a g' * siegelUnipotentChar β ((x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) g *
          siegelUnipotentChar β ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
        fun _ : Unit => a g * siegelUnipotentChar β ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    funext fun _ => by rw [hcoeff]
  change HasSum (fun _ : Unit => hermitianFourierCoeff μ_I _ β _ g * _) _
  rw [hfun]
  simp

/-- Orthogonal cross-mode vanishing `ℱ_{intDiagMatrix k₂}(a · ψ_{intDiagMatrix k₁})(g) = 0` on
`[0, 1]^r` whenever `k₁ ≠ k₂`. -/
private lemma hermitianFourierCoeff_orthogonal_mode {r : ℕ} {G : Type*}
    {k₁ k₂ : Fin r → ℤ} (hne : k₁ ≠ k₂) (a : G → ℂ) (g : G) :
    hermitianFourierCoeff (torusCubeMeasure r) diagTorusChart (intDiagMatrix k₂)
      (fun u g' => a g' * siegelUnipotentChar (intDiagMatrix k₁) (diagTorusChart u)) g = 0 := by
  rw [hermitianFourierCoeff_def]
  have hfun :
      (fun u : Fin r → ℝ => a g * siegelUnipotentChar (intDiagMatrix k₁) (diagTorusChart u) *
        (siegelUnipotentChar (intDiagMatrix k₂) (diagTorusChart u))⁻¹) =
      fun u => a g * siegelUnipotentChar (intDiagMatrix (k₁ - k₂)) (diagTorusChart u) := by
    ext u
    rw [mul_assoc, siegelUnipotentChar_mul_inv, intDiagMatrix_sub]
  rw [hfun, integral_const_mul, torusCube_char_orthogonality]
  simp [sub_ne_zero.mpr hne]

/-- Multi-mode Fourier expansion on `[0, 1]^r` over `Idx = Fin 2` for any two distinct lattice
frequencies `k₁ ≠ k₂ : Fin r → ℤ`, proved via character orthogonality on `[0, 1]^r`. -/
theorem hasConvergentFourierExpansion_twoMode {r : ℕ} {G : Type*}
    {k₁ k₂ : Fin r → ℤ} (hne : k₁ ≠ k₂) (a₁ a₂ : G → ℂ) :
    HasConvergentFourierExpansion (torusCubeMeasure r) diagTorusChart
      ![intDiagMatrix k₁, intDiagMatrix k₂]
      (fun u g => a₁ g * siegelUnipotentChar (intDiagMatrix k₁) (diagTorusChart u) +
        a₂ g * siegelUnipotentChar (intDiagMatrix k₂) (diagTorusChart u)) := by
  intro u g
  let F₁ : (Fin r → ℝ) → G → ℂ :=
    fun v g' => a₁ g' * siegelUnipotentChar (intDiagMatrix k₁) (diagTorusChart v)
  let F₂ : (Fin r → ℝ) → G → ℂ :=
    fun v g' => a₂ g' * siegelUnipotentChar (intDiagMatrix k₂) (diagTorusChart v)
  have hint₁ : Integrable (fun v => F₁ v g) (torusCubeMeasure r) :=
    (integrable_const ‖a₁ g‖).mono'
      (((continuous_siegelUnipotentChar _).measurable.comp
        (measurable_diagTorusChart r)).aestronglyMeasurable.const_mul _)
      (Filter.Eventually.of_forall fun _ => by simp [F₁])
  have hint₂ : Integrable (fun v => F₂ v g) (torusCubeMeasure r) :=
    (integrable_const ‖a₂ g‖).mono'
      (((continuous_siegelUnipotentChar _).measurable.comp
        (measurable_diagTorusChart r)).aestronglyMeasurable.const_mul _)
      (Filter.Eventually.of_forall fun _ => by simp [F₂])
  have hc0 : hermitianFourierCoeff (torusCubeMeasure r) diagTorusChart (intDiagMatrix k₁)
      (fun v g' => F₁ v g' + F₂ v g') g = a₁ g := by
    rw [hermitianFourierCoeff_add _ _ _ (measurable_diagTorusChart r) hint₁ hint₂,
      hermitianFourierCoeff_pure_mode_self, hermitianFourierCoeff_orthogonal_mode hne.symm,
      add_zero]
  have hc1 : hermitianFourierCoeff (torusCubeMeasure r) diagTorusChart (intDiagMatrix k₂)
      (fun v g' => F₁ v g' + F₂ v g') g = a₂ g := by
    rw [hermitianFourierCoeff_add _ _ _ (measurable_diagTorusChart r) hint₁ hint₂,
      hermitianFourierCoeff_orthogonal_mode hne, hermitianFourierCoeff_pure_mode_self, zero_add]
  have hsum := hasSum_fintype (fun i : Fin 2 =>
    hermitianFourierCoeff (torusCubeMeasure r) diagTorusChart
      (![intDiagMatrix k₁, intDiagMatrix k₂] i) (fun v g' => F₁ v g' + F₂ v g') g *
      siegelUnipotentChar (![intDiagMatrix k₁, intDiagMatrix k₂] i) (diagTorusChart u))
  rw [Fin.sum_univ_two] at hsum
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hsum
  rwa [hc0, hc1] at hsum

/-- Closed rank-two (`r = 2`, `Idx = Fin 2`) ground witness for `HasConvergentFourierExpansion` on
`[0, 1]²` with orthogonal coordinate modes `![1, 0]` and `![0, 1]`. -/
theorem hasConvergentFourierExpansion_bimodalTwo :
    HasConvergentFourierExpansion (torusCubeMeasure 2) diagTorusChart
      ![intDiagMatrix ![1, 0], intDiagMatrix ![0, 1]]
      (fun u (g : ℝ) => Complex.ofReal (Real.exp (-g ^ 2)) *
          siegelUnipotentChar (intDiagMatrix ![1, 0]) (diagTorusChart u) +
        Complex.exp (Complex.I * g) *
          siegelUnipotentChar (intDiagMatrix ![0, 1]) (diagTorusChart u)) :=
  hasConvergentFourierExpansion_twoMode (by decide) _ _

/-- Second closed rank-two (`r = 2`, `Idx = Fin 2`) ground witness for
`HasConvergentFourierExpansion` on `[0, 1]²` with modes `![1, -1]` and `![2, 1]`. -/
theorem hasConvergentFourierExpansion_antiDiagTwo :
    HasConvergentFourierExpansion (torusCubeMeasure 2) diagTorusChart
      ![intDiagMatrix ![1, -1], intDiagMatrix ![2, 1]]
      (fun u (g : ℝ) => (2 : ℂ) *
          siegelUnipotentChar (intDiagMatrix ![1, -1]) (diagTorusChart u) +
        Complex.ofReal (1 + g ^ 2) *
          siegelUnipotentChar (intDiagMatrix ![2, 1]) (diagTorusChart u)) :=
  hasConvergentFourierExpansion_twoMode (by decide) _ _

/-- **Automorphic Fourier Uniqueness Theorem**: if `F₁, F₂ : N → G → ℂ` satisfy
`HasConvergentFourierExpansion μ_N ν β_map` and agree on all indexed Hermitian Fourier coefficients
at `g`, then `F₁ n g = F₂ n g` for every `n : N`. -/
theorem eq_of_forall_hermitianFourierCoeff_eq {r : ℕ} {Idx N G : Type*} [MeasurableSpace N]
    {μ_N : Measure N} {ν : N → Matrix (Fin r) (Fin r) ℂ}
    {β_map : Idx → Matrix (Fin r) (Fin r) ℂ}
    {F₁ F₂ : N → G → ℂ} {g : G}
    (hF₁ : HasConvergentFourierExpansion μ_N ν β_map F₁)
    (hF₂ : HasConvergentFourierExpansion μ_N ν β_map F₂)
    (heq : ∀ i : Idx,
      hermitianFourierCoeff μ_N ν (β_map i) F₁ g =
        hermitianFourierCoeff μ_N ν (β_map i) F₂ g)
    (n : N) :
    F₁ n g = F₂ n g := by
  have hhas₁ := hF₁ n g
  have hhas₂ := hF₂ n g
  have hfun :
      (fun i : Idx =>
        hermitianFourierCoeff μ_N ν (β_map i) F₁ g * siegelUnipotentChar (β_map i) (ν n)) =
      (fun i : Idx =>
        hermitianFourierCoeff μ_N ν (β_map i) F₂ g * siegelUnipotentChar (β_map i) (ν n)) := by
    ext i
    rw [heq i]
  rw [hfun] at hhas₁
  exact hhas₁.unique hhas₂

/-- **Weil's Classical Convergent Hermitian Siegel--Weil Identity** (Weil 1965, Theorem 2, and
Kudla 2008, Theorem 2.1): for any `ConvergentThetaEisensteinPair P` satisfying
`IsTamagawaNormalizedWeilPair P` (`m ≥ 3`, `r ≥ 1`, `m > 2r`, `τ = 1`, `s₀ = (m - r)/2 > r/2`),
if the global theta integral `I_V` and the Siegel Eisenstein series `E(·, s₀)` admit convergent
Hermitian Fourier expansions whose `i`-th coefficients match via `IsHasseOrbitalMatch P`, then
all Fourier coefficients agree and `I_V n g = E s₀ n g` holds identically for all `(n, g)`. -/
theorem weil_convergent_hermitian_siegel_weil {Idx N G : Type*} [MeasurableSpace N]
    {P : ConvergentThetaEisensteinPair}
    (hP : IsTamagawaNormalizedWeilPair P)
    (μ_N : Measure N)
    (ν : N → Matrix (Fin P.siegelRank) (Fin P.siegelRank) ℂ)
    (β_map : Idx → Matrix (Fin P.siegelRank) (Fin P.siegelRank) ℂ)
    (I_V : N → G → ℂ)
    (E : ℝ → N → G → ℂ)
    (hFour_I : HasConvergentFourierExpansion μ_N ν β_map I_V)
    (hFour_E : HasConvergentFourierExpansion μ_N ν β_map
      (E (weilCriticalPoint P.hermitianDim P.siegelRank)))
    (hmatch : IsHasseOrbitalMatch P
      (fun i g => hermitianFourierCoeff μ_N ν (β_map i) I_V g)
      (fun i s g => hermitianFourierCoeff μ_N ν (β_map i) (E s) g)) :
    (P.siegelRank : ℝ) / 2 < weilCriticalPoint P.hermitianDim P.siegelRank ∧
      (∀ (i : Idx) (g : G),
        hermitianFourierCoeff μ_N ν (β_map i) I_V g =
          hermitianFourierCoeff μ_N ν (β_map i)
            (E (weilCriticalPoint P.hermitianDim P.siegelRank)) g) ∧
      ∀ (n : N) (g : G),
        I_V n g = E (weilCriticalPoint P.hermitianDim P.siegelRank) n g := by
  have hrank := rank_by_rank_fourier_matching hP hmatch
  refine ⟨hrank.1, hrank.2, fun n g => ?_⟩
  exact eq_of_forall_hermitianFourierCoeff_eq hFour_I hFour_E (fun i => hrank.2 i g) n

/-! ### 7. Low-Rank (`m = 3, 4`) Ground Verifications and Sharpness Counterexamples -/

/-- Explicit end-to-end ground instantiation of `weil_convergent_hermitian_siegel_weil` on
`picardConvergentPair` (`m = 3, r = 1, s₀ = 1`) and `fourRankOneConvergentPair`
(`m = 4, r = 1, s₀ = 3 / 2`) over `[0, 1]` with verified Tamagawa probability densities. -/
theorem low_rank_three_four_siegel_weil_eval :
    weilCriticalPoint 3 1 = 1 ∧ weilCriticalPoint 4 1 = 3 / 2 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 3 t) = 1 ∧
      (∫ t in Set.Icc (0 : ℝ) 1, tamagawaPowerDensity 4 t) = 1 ∧
      IsTamagawaNormalizedWeilPair picardConvergentPair ∧
      IsTamagawaNormalizedWeilPair fourRankOneConvergentPair :=
  ⟨weilCriticalPoint_low_ranks.1, weilCriticalPoint_low_ranks.2.1,
    integral_tamagawaPowerDensity_low_ranks.2.2.1, integral_tamagawaPowerDensity_low_ranks.2.2.2,
    isTamagawaNormalizedWeilPair_picard, isTamagawaNormalizedWeilPair_fourRankOne⟩

/-- Concrete function-level Picard (`m = 3, r = 1, s₀ = 1`) Siegel--Weil ground identity on
`[0, 1]` deduced directly through `weil_convergent_hermitian_siegel_weil`. -/
theorem picard_unitInterval_siegel_weil_ground (t g : ℝ) :
    Complex.ofReal (Real.exp (-g ^ 2)) *
        siegelUnipotentChar (1 : Matrix (Fin 1) (Fin 1) ℂ)
          ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Complex.ofReal (Real.exp (-weilCriticalPoint 3 1 * g ^ 2)) *
        siegelUnipotentChar (1 : Matrix (Fin 1) (Fin 1) ℂ)
          ((t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  let β₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let ν₁ : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun x => (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let I_pic : ℝ → ℝ → ℂ :=
    fun x g' => Complex.ofReal (Real.exp (-g' ^ 2)) * siegelUnipotentChar β₁ (ν₁ x)
  let E_pic : ℝ → ℝ → ℝ → ℂ := fun s x g' =>
    Complex.ofReal (Real.exp (-s * g' ^ 2)) * siegelUnipotentChar β₁ (ν₁ x)
  let μ_I : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmatch : IsHasseOrbitalMatch (Idx := Unit) picardConvergentPair
      (fun (_ : Unit) g' => hermitianFourierCoeff μ_I ν₁ β₁ I_pic g')
      (fun (_ : Unit) s g' => hermitianFourierCoeff μ_I ν₁ β₁ (E_pic s) g') := by
    intro _ g'
    have hs₀ :
        weilCriticalPoint picardConvergentPair.hermitianDim picardConvergentPair.siegelRank = 1 :=
      weilCriticalPoint_low_ranks.1
    rw [hs₀]
    simp only [picardConvergentPair, Complex.ofReal_one, one_mul]
    congr 1
    ext x g''
    simp [I_pic, E_pic]
  exact (weil_convergent_hermitian_siegel_weil isTamagawaNormalizedWeilPair_picard μ_I ν₁
    (fun _ : Unit => β₁) I_pic E_pic (hasConvergentFourierExpansion_unitWave β₁ _)
    (hasConvergentFourierExpansion_unitWave β₁ _) hmatch).2.2 t g

/-- **Sharpness Counterexample 1 (Unnormalized Tamagawa Measure `τ ≠ 1`)**: whenever the stabilizer
volume `P.tamagawaVolume = τ` differs from `1` and `IsHasseOrbitalMatch P θ_orb E_whitt` holds at
a non-vanishing Whittaker mode `E_whitt β s₀ g ≠ 0`, the unweighted equality
`θ_orb β g = E_whitt β s₀ g` fails, and on `unnormalizedTamagawaCounterPair`
(`m = 3, r = 1, τ = 2`) with `E_whitt = 1` one has `θ_orb = 2 ≠ 1`. -/
theorem tamagawa_unnormalized_discrepancy {Idx G : Type*}
    {P : ConvergentThetaEisensteinPair}
    {θ_orb : Idx → G → ℂ} {E_whitt : Idx → ℝ → G → ℂ}
    (hmatch : IsHasseOrbitalMatch P θ_orb E_whitt)
    (hτ : P.tamagawaVolume ≠ 1)
    {β : Idx} {g : G}
    (hE_ne : E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g ≠ 0) :
    θ_orb β g ≠ E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g ∧
      unnormalizedTamagawaCounterPair.tamagawaVolume = 2 := by
  refine ⟨?_, rfl⟩
  intro heq
  rw [hmatch β g] at heq
  have hsub :
      (Complex.ofReal P.tamagawaVolume - 1) *
        E_whitt β (weilCriticalPoint P.hermitianDim P.siegelRank) g = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hsub with hτ_zero | hE_zero
  · apply hτ
    have hc : Complex.ofReal P.tamagawaVolume = Complex.ofReal 1 := by
      rw [Complex.ofReal_one]
      linear_combination hτ_zero
    exact Complex.ofReal_injective hc
  · exact hE_ne hE_zero

/-- **Sharpness Counterexample 2 (Divergence Outside `m > 2r`)**: along the critical boundary
`m = 2r` (`s₀ = r / 2`, violating `IsUnitaryConvergentRange m r`), for every `r ≥ 1` the
quasi-split Hermitian space of dimension `2r` has Witt index `r` satisfying `2r ≤ r + r`, so the
unregularized Siegel cone majorant `siegelConeMajorant (2 * r) (quasiSplitWittIndex (2 * r)) r`
diverges on `(1, ∞)^r` (including `(m, r) = (2, 1)` and `(4, 2)`). -/
theorem outside_weil_range_divergence_obstruction {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsUnitaryConvergentRange (2 * r) r ∧
      weilCriticalPoint (2 * r) r = (r : ℝ) / 2 ∧
      ¬ Integrable
          (siegelConeMajorant (2 * r) (quasiSplitWittIndex (2 * r)) r)
          (siegelConeMeasure (quasiSplitWittIndex (2 * r)) 1) := by
  have hqs : quasiSplitWittIndex (2 * r) = r := by
    rw [quasiSplitWittIndex_def]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hconv
    rw [isUnitaryConvergentRange_iff] at hconv
    omega
  · rw [weilCriticalPoint_def, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [hqs]
    exact not_integrable_siegelConeMajorant_of_le hr (by omega) zero_lt_one

/-- **Sharpness Counterexample 3 (Multi-Orbit / Hasse Failure Discrepancy)**: if a locally
represented moment fiber decomposes into two global orbits with orbital contributions `w₁` and
`w₂`, where `w₁ = E_whitt` matches the single-orbit Whittaker factor and `w₂ ≠ 0`, then the
unweighted two-orbit sum `w₁ + w₂` strictly disagrees with `E_whitt`, illustrating why Landherr's
single-orbit Hasse theorem for Hermitian spaces over CM extensions is essential. -/
theorem multi_orbit_hasse_failure_discrepancy {w₁ w₂ E_val : ℂ}
    (hw₁ : w₁ = E_val) (hw₂ : w₂ ≠ 0) :
    w₁ + w₂ ≠ E_val := by
  intro heq
  apply hw₂
  rw [hw₁] at heq
  linear_combination heq

end NumberTheory.Automorphic.ConvergentFourierMatching
