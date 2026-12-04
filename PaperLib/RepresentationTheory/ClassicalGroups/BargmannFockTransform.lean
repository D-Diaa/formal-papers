module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Bargmann-Fock Unitary Transform of the Oscillatory Representation
This module develops the Bargmann-Segal-Shale-Weil unitary equivalence mapping the real
configuration realization on $\mathbb{R}^N$ onto the Gaussian-weighted holomorphic Fock inner
product structure on $\mathbb{C}^N$ for general dimension $N = m \cdot r \ge 2$, together with
the embedding $\mathrm{U}(N) \hookrightarrow \mathrm{Sp}(2N, \mathbb{R})$, homogeneous polynomial
degree intertwining, unitary dual pair $\mathrm{U}(m) \times \mathrm{U}(r)$ tensor factorizations,
and sharpness counterexamples.
## References
* A. Weil (1964), *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111**, 143-211.
* G. Lion and M. Vergne (1980), *The Weil Representation, Maslov Index and Theta Series*,
  Progress in Mathematics **6**, Birkhäuser, Part I, Sections 1.6-1.7.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Matrix Real ENNReal

namespace ClassicalGroups.BargmannFockTransform

private theorem integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem integral_sum_finset {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private theorem integral_sum_mul_orth {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s₁ s₂ : Finset ι) (c₁ c₂ : ι → ℂ) (ψ χ : ι → α → ℂ) (w : ι → ℂ)
    (hint : ∀ d e, Integrable (fun x ↦ ψ d x * χ e x) μ)
    (horth : ∀ d e, (∫ x, ψ d x * χ e x ∂μ) = if d = e then w d else 0) :
    (∫ x, (∑ d ∈ s₁, c₁ d * ψ d x) * (∑ e ∈ s₂, c₂ e * χ e x) ∂μ) =
      ∑ d ∈ s₁, if d ∈ s₂ then c₁ d * c₂ d * w d else 0 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum,
    show ∀ (d e : ι) (x : α), (c₁ d * ψ d x) * (c₂ e * χ e x) = (c₁ d * c₂ e) * (ψ d x * χ e x)
      from fun _ _ _ ↦ by ring]
  rw [integral_sum_finset s₁ (fun d _ ↦ integrable_sum_finset s₂ fun e _ ↦ (hint d e).const_mul _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_sum_finset s₂ (fun e _ ↦ (hint d e).const_mul _)]
  simp_rw [integral_const_mul, horth]
  by_cases hd2 : d ∈ s₂
  · rw [ite_eq_left hd2, Finset.sum_eq_single d
      (fun e _ hed ↦ by rw [ite_eq_right hed.symm, mul_zero]) (fun hn ↦ False.elim (hn hd2)),
      ite_eq_left rfl, mul_assoc]
  · rw [ite_eq_right hd2]
    exact Finset.sum_eq_zero fun e he ↦ by
      rw [ite_eq_right (fun h : d = e ↦ hd2 (h ▸ he)), mul_zero]
private theorem complex_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa using integral_ofReal (𝕜 := ℂ) (f := f) (μ := μ)
private theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]
private theorem sqrt_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private theorem sqrt_two_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt zero_le_two
private theorem sqrt_sigma_pi_cancel {σ : ℝ} (hσ : 0 < σ) :
    (Real.sqrt (σ / Real.pi) : ℂ) * (Real.sqrt (Real.pi / σ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hσ.le Real.pi_pos.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [show σ / Real.pi * (Real.pi / σ) = 1 by field_simp, Real.sqrt_one, Complex.ofReal_one]
private theorem deg_eq_sum_univ {N : ℕ} (α : Fin N →₀ ℕ) : α.degree = ∑ i : Fin N, α i := by
  change (∑ i ∈ α.support, α i) = ∑ i : Fin N, α i
  exact Finset.sum_subset (Finset.subset_univ α.support) fun i _ hi ↦
    Finsupp.notMem_support_iff.mp hi

/-! ### Gaussian Densities, Ground Wavefunctions, and Unit-Integral Normalization -/
section GaussianNormalization
/-- Positive-width 1D real Gaussian density $g_\sigma(x) = \sqrt{\sigma/\pi} e^{-\sigma x^2}$. -/
noncomputable def realGaussianDensity1D (σ x : ℝ) : ℝ :=
  Real.sqrt (σ / Real.pi) * Real.exp (-σ * x ^ 2)
/-- Positive-width 2D planar Gaussian density on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarGaussianDensity (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (σ / Real.pi) * Real.exp (-σ * (p.1 ^ 2 + p.2 ^ 2))
/-- Positive-width $N$-dimensional real configuration Gaussian density on $\mathbb{R}^N$. -/
noncomputable def configGaussianDensity (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (σ / Real.pi) ^ N * Real.exp (-σ * ∑ j : Fin N, x j ^ 2)
/-- Positive-width 1D complex Fock Gaussian weight on $\mathbb{C}$. -/
noncomputable def fockGaussianWeight1D (σ : ℝ) (z : ℂ) : ℝ :=
  (σ / Real.pi) * Real.exp (-σ * Complex.normSq z)
/-- Positive-width $N$-dimensional complex Fock Gaussian weight on $\mathbb{C}^N$. -/
noncomputable def fockGaussianWeight (N : ℕ) (σ : ℝ) (z : Fin N → ℂ) : ℝ :=
  (σ / Real.pi) ^ N * Real.exp (-σ * ∑ j : Fin N, Complex.normSq (z j))
/-- Ground-state 1D Schrödinger harmonic-oscillator wavefunction on $\mathbb{R}$. -/
noncomputable def schrodingerVacuum1D (σ x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (σ / Real.pi)) * Real.exp (-(σ / 2) * x ^ 2)
/-- Ground-state $N$-dimensional Schrödinger wavefunction on $\mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def schrodingerVacuum (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (σ / Real.pi)) ^ N * Real.exp (-(σ / 2) * ∑ j : Fin N, x j ^ 2)
/-- Coordinatewise product factorization of `configGaussianDensity`. -/
@[scoped simp] theorem configGaussianDensity_eq_prod (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) :
    configGaussianDensity N σ x = ∏ j : Fin N, realGaussianDensity1D σ (x j) := by
  simp only [configGaussianDensity, realGaussianDensity1D, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]
/-- Coordinatewise product factorization of `fockGaussianWeight`. -/
@[scoped simp] theorem fockGaussianWeight_eq_prod (N : ℕ) (σ : ℝ) (z : Fin N → ℂ) :
    fockGaussianWeight N σ z = ∏ j : Fin N, fockGaussianWeight1D σ (z j) := by
  simp only [fockGaussianWeight, fockGaussianWeight1D, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]
/-- Coordinatewise product factorization of `schrodingerVacuum`. -/
@[scoped simp] theorem schrodingerVacuum_eq_prod (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) :
    schrodingerVacuum N σ x = ∏ j : Fin N, schrodingerVacuum1D σ (x j) := by
  simp only [schrodingerVacuum, schrodingerVacuum1D, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]
private theorem schrodingerVacuum1D_sq_eq (σ x : ℝ) :
    schrodingerVacuum1D σ x ^ 2 = realGaussianDensity1D σ x := by
  rw [schrodingerVacuum1D, realGaussianDensity1D, mul_pow,
    Real.sq_sqrt (Real.sqrt_nonneg (σ / Real.pi)), ← Real.exp_nat_mul]
  congr 2
  ring
/-- Exact unit Lebesgue integral of the 1D Gaussian density for $\sigma > 0$. -/
theorem integral_realGaussianDensity1D {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, realGaussianDensity1D σ x) = 1 := by
  unfold realGaussianDensity1D
  rw [integral_const_mul, integral_gaussian σ]
  exact_mod_cast sqrt_sigma_pi_cancel hσ
/-- Exact unit Lebesgue integral of the 2D planar Gaussian density on $\mathbb{R}^2$. -/
theorem integral_planarGaussianDensity {σ : ℝ} (hσ : 0 < σ) :
    (∫ p : ℝ × ℝ, planarGaussianDensity σ p) = 1 := by
  simp_rw [show ∀ p : ℝ × ℝ, planarGaussianDensity σ p =
      realGaussianDensity1D σ p.1 * realGaussianDensity1D σ p.2 from fun p ↦ by
    unfold planarGaussianDensity realGaussianDensity1D
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg hσ.le Real.pi_pos.le), ← Real.exp_add]
    congr 2
    ring]
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_realGaussianDensity1D hσ, mul_one]
/-- Exact unit Lebesgue integral of the 1D complex Fock Gaussian weight on $\mathbb{C}$. -/
theorem integral_fockGaussianWeight1D {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : ℂ, fockGaussianWeight1D σ z) = 1 := by
  rw [← integral_planarGaussianDensity hσ, ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [planarGaussianDensity, fockGaussianWeight1D, Complex.normSq_apply, pow_two]
/-- Exact unit Lebesgue integral of the $N$-dimensional real configuration Gaussian density. -/
theorem integral_configGaussianDensity (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Fin N → ℝ, configGaussianDensity N σ x) = 1 := by
  simp_rw [configGaussianDensity_eq_prod]
  rw [MeasureTheory.volume_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun _ y ↦ realGaussianDensity1D σ y)]
  simp [integral_realGaussianDensity1D hσ]
/-- Explicit unit-integral specialization of `configGaussianDensity` in dimension $N = 2$. -/
theorem integral_configGaussianDensity_dim_two {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Fin 2 → ℝ, configGaussianDensity 2 σ x) = 1 := integral_configGaussianDensity 2 hσ
/-- Exact unit Lebesgue integral of the $N$-dimensional complex Fock Gaussian weight. -/
theorem integral_fockGaussianWeight (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : Fin N → ℂ, fockGaussianWeight N σ z) = 1 := by
  simp_rw [fockGaussianWeight_eq_prod]
  rw [MeasureTheory.volume_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun _ w ↦ fockGaussianWeight1D σ w)]
  simp [integral_fockGaussianWeight1D hσ]
/-- Explicit unit-integral specialization of `fockGaussianWeight` in rank $N = 2$. -/
theorem integral_fockGaussianWeight_dim_two {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : Fin 2 → ℂ, fockGaussianWeight 2 σ z) = 1 := integral_fockGaussianWeight 2 hσ
/-- Unit $L^2(\mathbb{R})$ norm-square normalization of the 1D Schrödinger ground state. -/
theorem integral_schrodingerVacuum1D_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, schrodingerVacuum1D σ x ^ 2) = 1 := by
  simp_rw [schrodingerVacuum1D_sq_eq σ]
  exact integral_realGaussianDensity1D hσ
/-- Unit $L^2(\mathbb{R}^N)$ norm-square normalization of the Schrödinger ground state. -/
theorem integral_schrodingerVacuum_sq (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Fin N → ℝ, schrodingerVacuum N σ x ^ 2) = 1 := by
  simp_rw [schrodingerVacuum_eq_prod, ← Finset.prod_pow, schrodingerVacuum1D_sq_eq,
    ← configGaussianDensity_eq_prod]
  exact integral_configGaussianDensity N hσ
/-- Explicit unit $L^2(\mathbb{R}^2)$ norm-square normalization in dimension $N = 2$. -/
theorem integral_schrodingerVacuum_sq_dim_two {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Fin 2 → ℝ, schrodingerVacuum 2 σ x ^ 2) = 1 := integral_schrodingerVacuum_sq 2 hσ
end GaussianNormalization

/-! ### Multi-Index Fock Monomials, Factorial Norms, and Gaussian Orthogonality -/
section FockMonomialBasis
/-- Total degree $|\alpha|$ of a multi-index $\alpha : \mathrm{Fin}\,N \to \mathbb{N}$. -/
def multiDegree {N : ℕ} (α : Fin N → ℕ) : ℕ := ∑ j : Fin N, α j
/-- Multi-index factorial $\alpha! = \prod_{j=0}^{N-1} (\alpha_j)!$. -/
def multiFactorial {N : ℕ} (α : Fin N → ℕ) : ℕ := ∏ j : Fin N, (α j).factorial
/-- Squared Bargmann-Fock norm $\alpha! / \sigma^{|\alpha|}$ of the monomial $z^\alpha$. -/
noncomputable def fockNormSq {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) : ℝ :=
  (multiFactorial α : ℝ) / σ ^ multiDegree α
/-- Bargmann-Fock norm $(\alpha! / \sigma^{|\alpha|})^{1/2}$ of the monomial $z^\alpha$. -/
noncomputable def fockBasisNorm {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) : ℝ := Real.sqrt (fockNormSq σ α)
/-- Holomorphic multi-index monomial $z^\alpha = \prod_{j=0}^{N-1} z_j^{\alpha_j}$. -/
def complexMonomial {N : ℕ} (α : Fin N → ℕ) (z : Fin N → ℂ) : ℂ := ∏ j : Fin N, z j ^ α j
/-- Normalized Bargmann-Fock basis function $e_{\sigma,\alpha}(z)$ on $\mathbb{C}^N$. -/
noncomputable def fockOrthonormalBasis {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) (z : Fin N → ℂ) : ℂ :=
  ((fockBasisNorm σ α : ℂ))⁻¹ * complexMonomial α z
/-- Algebraic polynomial representative of $e_{\sigma,\alpha}$ on $\mathbb{C}^N$. -/
noncomputable def fockBasisPoly {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) : MvPolynomial (Fin N) ℂ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (((fockBasisNorm σ α : ℂ))⁻¹)
/-- Gaussian-weighted Fock Hermitian inner product on multivariate holomorphic polynomials. -/
noncomputable def fockPolyInner {N : ℕ} (σ : ℝ) (P Q : MvPolynomial (Fin N) ℂ) : ℂ :=
  ∫ z : Fin N → ℂ,
    star (MvPolynomial.eval z P) * MvPolynomial.eval z Q * (fockGaussianWeight N σ z : ℂ)
private theorem fockNormSq_pos {N : ℕ} (α : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < fockNormSq σ α :=
  div_pos (Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)))
    (pow_pos hσ (multiDegree α))
/-- Strict positivity of `fockBasisNorm` for $\sigma > 0$. -/
theorem fockBasisNorm_pos {N : ℕ} (α : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < fockBasisNorm σ α :=
  Real.sqrt_pos.mpr (fockNormSq_pos α hσ)
/-- Unfolding of `fockNormSq` in terms of `multiFactorial` and `multiDegree`. -/
@[scoped simp] theorem fockNormSq_eq_div {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) :
    fockNormSq σ α = (multiFactorial α : ℝ) / σ ^ multiDegree α := rfl
private theorem fockNormSq_eq_prod {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) :
    fockNormSq σ α = ∏ j : Fin N, ((α j).factorial : ℝ) / σ ^ α j := by
  unfold fockNormSq multiFactorial multiDegree
  rw [Finset.prod_div_distrib, Nat.cast_prod, Finset.prod_pow_eq_pow_sum]
/-- Evaluation of `fockBasisPoly` at $z \in \mathbb{C}^N$ equals `fockOrthonormalBasis`. -/
@[scoped simp] theorem eval_fockBasisPoly {N : ℕ} (σ : ℝ) (α : Fin N → ℕ) (z : Fin N → ℂ) :
    MvPolynomial.eval z (fockBasisPoly σ α) = fockOrthonormalBasis σ α z := by
  unfold fockBasisPoly fockOrthonormalBasis complexMonomial
  rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun j _ ↦ pow_zero (z j))]
  rfl
private theorem radial_gaussian_moment (a : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ r : ℝ in Ioi (0 : ℝ), 2 * r ^ (2 * a + 1) * Real.exp (-σ * r ^ 2)) =
      (a.factorial : ℝ) / σ ^ (a + 1) := by
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ a * Real.exp (-(σ * y))) (p := (2 : ℝ)) zero_lt_two
  rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi a hσ] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, ← pow_mul,
    neg_mul]
  ring
private theorem angular_cexp_integral_eq_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hmC : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt (x := θ)
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
      convert (h0.const_mul (m : ℂ)).mul_const Complex.I using 1
      ring
    simpa [hmC] using (h1.cexp.div_const ((m : ℂ) * Complex.I))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi),
    show Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) from by
        rw [Complex.ofReal_neg, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨m, by ring⟩, sub_self]
private theorem integral_conj_pow_mul_pow_fockGaussianWeight1D (a b : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : ℂ, star (z ^ a) * z ^ b * (fockGaussianWeight1D σ z : ℂ)) =
      if a = b then (a.factorial : ℂ) / (σ : ℂ) ^ a else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (star (Complex.polarCoord.symm p ^ a) *
        Complex.polarCoord.symm p ^ b * (fockGaussianWeight1D σ (Complex.polarCoord.symm p) : ℂ)))
      (fun p : ℝ × ℝ ↦ (((σ / Real.pi) * p.1 ^ (a + b + 1) * Real.exp (-σ * p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun ⟨r, θ⟩ hp ↦ by
    have hp_eq : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hconj : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by simp
    dsimp only
    rw [Complex.real_smul, fockGaussianWeight1D, Complex.normSq_eq_norm_sq,
      Complex.norm_polarCoord_symm, abs_of_pos hp.1, hp_eq, mul_pow, mul_pow, star_mul', star_pow,
      star_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, hconj]
    have hexp : Complex.exp ((a : ℂ) * -((θ : ℂ) * Complex.I)) *
        Complex.exp ((b : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    trans (((σ / Real.pi * Real.exp (-σ * r ^ 2) : ℝ) : ℂ) *
        ((r : ℂ) * (r : ℂ) ^ a * (r : ℂ) ^ b)) *
        (Complex.exp ((a : ℂ) * -((θ : ℂ) * Complex.I)) *
          Complex.exp ((b : ℂ) * ((θ : ℂ) * Complex.I)))
    · ring
    · rw [hexp]
      congr 1
      push_cast
      rw [pow_add, pow_one]
      ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul
      (fun r : ℝ ↦ (((σ / Real.pi) * r ^ (a + b + 1) * Real.exp (-σ * r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, sub_self, Int.cast_zero]
    simp only [zero_mul, Complex.exp_zero, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), Complex.real_smul, mul_one]
    rw [complex_integral_ofReal]
    simp_rw [show ∀ x : ℝ, σ / Real.pi * x ^ (2 * a + 1) * Real.exp (-σ * x ^ 2) =
      (σ / (2 * Real.pi)) * (2 * x ^ (2 * a + 1) * Real.exp (-σ * x ^ 2)) from fun x ↦ by ring]
    rw [integral_const_mul, radial_gaussian_moment a hσ, pow_succ]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp
  · rw [ite_eq_right hab, angular_cexp_integral_eq_zero (sub_ne_zero.mpr (by omega)), mul_zero]
private theorem integrable_conj_pow_mul_pow_fockGaussianWeight1D (a b : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℂ ↦ star (z ^ a) * z ^ b * (fockGaussianWeight1D σ z : ℂ)) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (a + b) * Real.exp (-σ * x ^ 2)) volume := by
    simp_rw [show ∀ x : ℝ, (1 + x ^ 2) ^ (a + b) * Real.exp (-σ * x ^ 2) =
      ∑ m ∈ Finset.range (a + b + 1), (Nat.choose (a + b) m : ℝ) *
        (x ^ (2 * m) * Real.exp (-σ * x ^ 2)) from fun x ↦ by
      rw [add_comm 1 (x ^ 2), add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, ← pow_mul]
      ring]
    refine integrable_sum_finset _ fun m _ ↦ ?_
    have hrpow := integrable_rpow_mul_exp_neg_mul_sq hσ (s := ((2 * m : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)])
    simp_rw [Real.rpow_natCast] at hrpow
    exact hrpow.const_mul _
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (σ / Real.pi) *
      (((1 + p.1 ^ 2) ^ (a + b) * Real.exp (-σ * p.1 ^ 2)) *
        ((1 + p.2 ^ 2) ^ (a + b) * Real.exp (-σ * p.2 ^ 2)))) volume := by
    rw [Measure.volume_eq_prod]
    exact (h1.mul_prod h1).const_mul (σ / Real.pi)
  refine ((Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod).mono'
      (Continuous.aestronglyMeasurable (by
        unfold fockGaussianWeight1D
        fun_prop)) (Filter.Eventually.of_forall fun z ↦ ?_)
  have hle : ‖z‖ ≤ (1 + z.re ^ 2) * (1 + z.im ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re * z.im)]
  dsimp only [Function.comp_apply, Complex.measurableEquivRealProd_apply]
  rw [norm_mul, norm_mul, norm_star, norm_pow, norm_pow, Complex.norm_real, fockGaussianWeight1D,
    Real.norm_of_nonneg (mul_nonneg (div_nonneg hσ.le Real.pi_pos.le) (Real.exp_pos _).le),
    ← pow_add, Complex.normSq_apply,
    show -σ * (z.re * z.re + z.im * z.im) = -σ * z.re ^ 2 + -σ * z.im ^ 2 by ring, Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hle (a + b))
    (by positivity)) (le_of_eq ?_)
  rw [mul_pow]
  ring
private theorem integrable_complexMonomial_inner (N : ℕ) (α β : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : Fin N → ℂ ↦
      star (complexMonomial α z) * complexMonomial β z * (fockGaussianWeight N σ z : ℂ))
      volume := by
  simp_rw [complexMonomial, fockGaussianWeight_eq_prod, Complex.ofReal_prod, star_prod,
    ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fin_nat_prod (𝕜 := ℂ) (μ := fun _ : Fin N ↦ (volume : Measure ℂ))
    (fun j ↦ integrable_conj_pow_mul_pow_fockGaussianWeight1D (α j) (β j) hσ)
/-- Multi-index complex Gaussian monomial inner product across general rank $N$. -/
theorem integral_complexMonomial_inner (N : ℕ) (α β : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : Fin N → ℂ, star (complexMonomial α z) * complexMonomial β z *
      (fockGaussianWeight N σ z : ℂ)) = if α = β then (fockNormSq σ α : ℂ) else 0 := by
  simp_rw [complexMonomial, fockGaussianWeight_eq_prod, Complex.ofReal_prod, star_prod,
    ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun j w ↦ star (w ^ α j) * w ^ β j * (fockGaussianWeight1D σ w : ℂ))]
  simp_rw [integral_conj_pow_mul_pow_fockGaussianWeight1D _ _ hσ]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [ite_true, fockNormSq_eq_prod σ α, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    rfl
  · rw [ite_eq_right hαβ]
    rcases Function.ne_iff.mp hαβ with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
/-- Exact Lebesgue integral orthonormality of $\{e_{\sigma,\alpha}\}$ on $\mathbb{C}^N$. -/
theorem integral_fockOrthonormalBasis_inner (N : ℕ) (α β : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : Fin N → ℂ, star (fockOrthonormalBasis σ α z) * fockOrthonormalBasis σ β z *
      (fockGaussianWeight N σ z : ℂ)) = if α = β then 1 else 0 := by
  simp_rw [show ∀ z : Fin N → ℂ, star (fockOrthonormalBasis σ α z) * fockOrthonormalBasis σ β z *
      (fockGaussianWeight N σ z : ℂ) = (((fockBasisNorm σ α : ℂ))⁻¹ * ((fockBasisNorm σ β : ℂ))⁻¹) *
        (star (complexMonomial α z) * complexMonomial β z * (fockGaussianWeight N σ z : ℂ))
    from fun z ↦ by
      unfold fockOrthonormalBasis
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring]
  rw [integral_const_mul, integral_complexMonomial_inner N α β hσ]
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_inv,
      show (fockBasisNorm σ α : ℂ) * (fockBasisNorm σ α : ℂ) = (fockNormSq σ α : ℂ) from by
        norm_cast
        exact Real.mul_self_sqrt (fockNormSq_pos α hσ).le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (fockNormSq_pos α hσ).ne')]
  · rw [ite_eq_right hαβ, ite_eq_right hαβ, mul_zero]
private theorem eval_monomial_eq_complexMonomial {N : ℕ} (d : Fin N →₀ ℕ) (c : ℂ)
    (z : Fin N → ℂ) : MvPolynomial.eval z (MvPolynomial.monomial d c) =
      c * complexMonomial (Finsupp.equivFunOnFinite d) z := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun j _ ↦ pow_zero (z j))]
  rfl
/-- Algebraic Fischer-Fock expansion of the Gaussian-weighted polynomial inner product. -/
theorem fockPolyInner_eq_sum_coeff (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (P Q : MvPolynomial (Fin N) ℂ) :
    fockPolyInner σ P Q = ∑ d ∈ P.support, star (P.coeff d) * Q.coeff d *
      (fockNormSq σ (Finsupp.equivFunOnFinite d) : ℂ) := by
  unfold fockPolyInner
  have hexp (R : MvPolynomial (Fin N) ℂ) (z : Fin N → ℂ) : MvPolynomial.eval z R =
      ∑ d ∈ R.support, R.coeff d * complexMonomial (Finsupp.equivFunOnFinite d) z := by
    conv_lhs => rw [R.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ eval_monomial_eq_complexMonomial d (R.coeff d) z
  simp_rw [show ∀ z : Fin N → ℂ,
      star (MvPolynomial.eval z P) * MvPolynomial.eval z Q * (fockGaussianWeight N σ z : ℂ) =
        (∑ d ∈ P.support, star (P.coeff d) *
          star (complexMonomial (Finsupp.equivFunOnFinite d) z)) *
          (∑ e ∈ Q.support, Q.coeff e *
            (complexMonomial (Finsupp.equivFunOnFinite e) z * (fockGaussianWeight N σ z : ℂ)))
    from fun z ↦ by
      rw [hexp P z, hexp Q z, star_sum, mul_assoc]
      refine congrArg₂ (· * · : ℂ → ℂ → ℂ) ?_ ?_
      · exact Finset.sum_congr rfl fun d _ ↦ by rw [star_mul', mul_comm]
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ by ring]
  rw [integral_sum_mul_orth P.support Q.support (fun d ↦ star (P.coeff d)) (fun e ↦ Q.coeff e)
    (fun d z ↦ star (complexMonomial (Finsupp.equivFunOnFinite d) z))
    (fun e z ↦ complexMonomial (Finsupp.equivFunOnFinite e) z * (fockGaussianWeight N σ z : ℂ))
    (fun d ↦ (fockNormSq σ (Finsupp.equivFunOnFinite d) : ℂ))
    (fun d e ↦ by simpa [mul_assoc] using integrable_complexMonomial_inner N _ _ hσ)
    (fun d e ↦ by
      simp_rw [← mul_assoc, integral_complexMonomial_inner N _ _ hσ,
        EmbeddingLike.apply_eq_iff_eq])]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hdQ : d ∈ Q.support
  · exact ite_eq_left hdQ
  · rw [ite_eq_right hdQ, MvPolynomial.notMem_support_iff.mp hdQ, mul_zero, zero_mul]
end FockMonomialBasis

/-! ### Bargmann-Segal Integral Kernel, Reproducing Kernel, and Unitary Equivalence -/
section BargmannSegalEquivalence
/-- Scaled 1D Hermite orthonormal mode on $L^2(\mathbb{R})$. -/
noncomputable def scaledHermite1D (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt σ) * TauCeti.hermiteFunction n (Real.sqrt σ * x)
/-- Multi-index scaled Hermite orthonormal basis on $\mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def scaledHermiteBasis (N : ℕ) (σ : ℝ) (α : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ j : Fin N, scaledHermite1D σ (α j) (x j)
/-- 1D Bargmann-Segal integral kernel $A_{\sigma,1}(z,x)$ on $\mathbb{C} \times \mathbb{R}$. -/
noncomputable def bargmannKernel1D (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (Real.sqrt (σ / Real.pi)) : ℂ) *
    Complex.exp (-((σ : ℂ) / 2) * z ^ 2 + (Real.sqrt 2 * σ : ℂ) * z * (x : ℂ) -
      ((σ : ℂ) / 2) * (x : ℂ) ^ 2)
/-- $N$-dimensional Bargmann-Segal integral kernel $A_\sigma(z,x)$. -/
noncomputable def bargmannKernel (N : ℕ) (σ : ℝ) (z : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∏ j : Fin N, bargmannKernel1D σ (z j) (x j)
/-- $N$-dimensional Bargmann-Segal integral transform $(\mathcal{B}_\sigma f)(z)$. -/
noncomputable def bargmannTransform (N : ℕ) (σ : ℝ) (f : (Fin N → ℝ) → ℂ) (z : Fin N → ℂ) : ℂ :=
  ∫ x : Fin N → ℝ, bargmannKernel N σ z x * f x
/-- Holomorphic Bargmann-Fock reproducing kernel $K_\sigma(z,w)$. -/
noncomputable def fockReproducingKernel (N : ℕ) (σ : ℝ) (z w : Fin N → ℂ) : ℂ :=
  Complex.exp ((σ : ℂ) * ∑ j : Fin N, star (w j) * z j)
/-- Configuration coherent vector $\Phi_{\sigma,w}(x)$ on $\mathbb{R}^N$. -/
noncomputable def schrodingerCoherentVec (N : ℕ) (σ : ℝ) (w : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  star (bargmannKernel N σ w x)
/-- Inverse Bargmann-Segal polynomial map onto finite scaled-Hermite combinations. -/
noncomputable def bargmannInversePoly {N : ℕ} (σ : ℝ) (P : MvPolynomial (Fin N) ℂ)
    (x : Fin N → ℝ) : ℂ :=
  ∑ d ∈ P.support, P.coeff d * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) *
    (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite d) x : ℂ)
private theorem scaledHermite1D_zero_eq (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    scaledHermite1D σ 0 x = schrodingerVacuum1D σ x := by
  unfold scaledHermite1D schrodingerVacuum1D
  rw [TauCeti.hermiteFunction_zero, mul_pow, Real.sq_sqrt hσ, Real.sqrt_div hσ,
    Real.sqrt_div (Real.sqrt_nonneg σ)]
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  field_simp
private theorem integral_scaledHermite1D_mul (m n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, scaledHermite1D σ m x * scaledHermite1D σ n x) = if m = n then 1 else 0 := by
  simp_rw [show ∀ x : ℝ, scaledHermite1D σ m x * scaledHermite1D σ n x =
      Real.sqrt σ * (TauCeti.hermiteFunction m (Real.sqrt σ * x) *
        TauCeti.hermiteFunction n (Real.sqrt σ * x)) from fun x ↦ by
    unfold scaledHermite1D
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (Real.sqrt_nonneg σ)]]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ TauCeti.hermiteFunction m u * TauCeti.hermiteFunction n u) (Real.sqrt σ),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m n, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hσ)), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hσ).ne', one_mul]
/-- Multi-index $L^2(\mathbb{R}^N)$ Lebesgue integral orthonormality of `scaledHermiteBasis`. -/
theorem integral_scaledHermiteBasis_mul (N : ℕ) (α β : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Fin N → ℝ, scaledHermiteBasis N σ α x * scaledHermiteBasis N σ β x) =
      if α = β then 1 else 0 := by
  simp_rw [scaledHermiteBasis, ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun j y ↦ scaledHermite1D σ (α j) y * scaledHermite1D σ (β j) y)]
  simp_rw [integral_scaledHermite1D_mul _ _ hσ]
  by_cases hαβ : α = β
  · subst hαβ
    simp
  · rw [ite_eq_right hαβ]
    rcases Function.ne_iff.mp hαβ with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
private theorem cpow_half_pi_div_pos {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le)]
  push_cast
  rfl
private theorem bargmannTransform1D_coh {σ : ℝ} (hσ : 0 < σ) (z w : ℂ) :
    (∫ y : ℝ, bargmannKernel1D σ z y * star (bargmannKernel1D σ w y)) =
      Complex.exp ((σ : ℂ) * (star w * z)) := by
  simp_rw [show ∀ y : ℝ, bargmannKernel1D σ z y * star (bargmannKernel1D σ w y) =
      (Real.sqrt (σ / Real.pi) : ℂ) * Complex.exp (-(σ : ℂ) * (y : ℂ) ^ 2 +
        ((Real.sqrt 2 * σ : ℂ) * (z + star w)) * (y : ℂ) +
        (-((σ : ℂ) / 2) * (z ^ 2 + star w ^ 2))) from fun y ↦ by
    unfold bargmannKernel1D
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, mul_mul_mul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Complex.exp_add]
    congr 2
    simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_pow, map_ofNat,
      Complex.conj_ofReal]
    ring]
  have hb : (-(σ : ℂ)).re < 0 := by simp [hσ]
  rw [integral_const_mul, integral_cexp_quadratic hb, neg_neg, cpow_half_pi_div_pos hσ]
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [show -((σ : ℂ) / 2) * (z ^ 2 + star w ^ 2) -
      ((Real.sqrt 2 * σ : ℂ) * (z + star w)) ^ 2 / (4 * -(σ : ℂ)) = (σ : ℂ) * (star w * z) from by
    rw [mul_pow, mul_pow, sqrt_two_sq_complex]
    field_simp
    ring, ← mul_assoc, sqrt_sigma_pi_cancel hσ, one_mul]
/-- Pointwise conjugate relation between `schrodingerCoherentVec` and `bargmannKernel`. -/
@[scoped simp] theorem schrodingerCoherentVec_apply (N : ℕ) (σ : ℝ) (w : Fin N → ℂ)
    (x : Fin N → ℝ) : schrodingerCoherentVec N σ w x = star (bargmannKernel N σ w x) := rfl
/-- Exact Bargmann-Segal transport of the coherent state $\Phi_{\sigma,w}$ to $K_\sigma(z,w)$. -/
theorem bargmannTransform_schrodingerCoherentVec (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (w z : Fin N → ℂ) :
    bargmannTransform N σ (schrodingerCoherentVec N σ w) z = fockReproducingKernel N σ z w := by
  unfold bargmannTransform schrodingerCoherentVec fockReproducingKernel
  simp_rw [bargmannKernel, star_prod, ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun j y ↦ bargmannKernel1D σ (z j) y * star (bargmannKernel1D σ (w j) y)),
    Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ bargmannTransform1D_coh hσ (z j) (w j)
/-- Exact Bargmann-Segal transport of the $N$-dimensional Schrödinger vacuum state to $1$. -/
theorem bargmannTransform_schrodingerVacuum (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (z : Fin N → ℂ) :
    bargmannTransform N σ (fun x ↦ (schrodingerVacuum N σ x : ℂ)) z = 1 := by
  have hcoh : (fun x : Fin N → ℝ ↦ (schrodingerVacuum N σ x : ℂ)) =
      schrodingerCoherentVec N σ 0 := funext fun x ↦ by
    simp only [schrodingerVacuum_eq_prod, schrodingerCoherentVec, bargmannKernel,
      Complex.ofReal_prod, star_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold schrodingerVacuum1D bargmannKernel1D
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, Complex.ofReal_mul,
      Complex.ofReal_exp]
    congr 2
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hcoh, bargmannTransform_schrodingerCoherentVec N hσ 0 z]
  simp [fockReproducingKernel]
private theorem integrable_bargmannKernel1D_one_mul_hermite (w : ℂ) (n : ℕ) :
    Integrable (fun u : ℝ ↦ bargmannKernel1D 1 w u * (TauCeti.hermiteFunction n u : ℂ)) volume := by
  have hmem : MemLp (fun u : ℝ ↦ bargmannKernel1D 1 w u) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by
      unfold bargmannKernel1D
      fun_prop))]
    simp_rw [show ∀ u : ℝ, ‖bargmannKernel1D 1 w u‖ ^ 2 =
        (Real.sqrt (1 / Real.pi) * Real.exp (-(w ^ 2).re + 2 * w.re ^ 2)) *
          Real.exp (-1 * (u - Real.sqrt 2 * w.re) ^ 2) from fun u ↦ by
      unfold bargmannKernel1D
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
        mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
      symm
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      have hre : (-(((1 : ℝ) : ℂ) / 2) * w ^ 2 + (Real.sqrt 2 * (1 : ℝ) : ℂ) * w * (u : ℂ) -
          (((1 : ℝ) : ℂ) / 2) * (u : ℂ) ^ 2).re =
          -(w ^ 2).re / 2 + Real.sqrt 2 * w.re * u - u ^ 2 / 2 := by
        simp [pow_two, Complex.mul_re]
        ring
      rw [hre]
      linear_combination -w.re ^ 2 * Real.sq_sqrt zero_le_two]
    exact ((integrable_exp_neg_mul_sq one_pos).comp_sub_right (Real.sqrt 2 * w.re)).const_mul _
  exact hmem.integrable_mul (TauCeti.memLp_two_hermiteFunction n).ofReal
private theorem bargmannTransform1D_one_hermiteFunction (n : ℕ) (w : ℂ) :
    (∫ u : ℝ, bargmannKernel1D 1 w u * (TauCeti.hermiteFunction n u : ℂ)) =
      ((Real.sqrt (n.factorial : ℝ) : ℂ))⁻¹ * w ^ n := by
  induction n with
  | zero =>
    simp_rw [show ∀ u : ℝ, (TauCeti.hermiteFunction 0 u : ℂ) = star (bargmannKernel1D 1 0 u)
      from fun u ↦ by
        rw [show TauCeti.hermiteFunction 0 u = schrodingerVacuum1D 1 u from by
          simpa [scaledHermite1D] using scaledHermite1D_zero_eq u zero_le_one]
        unfold schrodingerVacuum1D bargmannKernel1D
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2
        simp [Complex.conj_ofReal, map_ofNat]]
    simpa using bargmannTransform1D_coh one_pos w 0
  | succ n ih =>
    have hderiv (u : ℝ) :
        HasDerivAt (fun t : ℝ ↦ bargmannKernel1D 1 w t * (TauCeti.hermiteFunction n t : ℂ))
          ((Real.sqrt 2 : ℂ) * w * (bargmannKernel1D 1 w u * (TauCeti.hermiteFunction n u : ℂ)) -
            (Real.sqrt (2 * ((n : ℝ) + 1)) : ℂ) *
              (bargmannKernel1D 1 w u * (TauCeti.hermiteFunction (n + 1) u : ℂ))) u := by
      have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (((2 * u : ℝ) : ℂ)) u := by
        simpa [Complex.ofReal_pow] using (hasDerivAt_pow 2 u).ofReal_comp
      have hquad : HasDerivAt
          (fun t : ℝ ↦ -(((1 : ℝ) : ℂ) / 2) * w ^ 2 +
            (Real.sqrt 2 * (1 : ℝ) : ℂ) * w * (t : ℂ) - (((1 : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)
          ((Real.sqrt 2 : ℂ) * w - (u : ℂ)) u := by
        convert ((ht.const_mul ((Real.sqrt 2 * (1 : ℝ) : ℂ) * w)).const_add
          (-(((1 : ℝ) : ℂ) / 2) * w ^ 2)).sub (hsq.const_mul (((1 : ℝ) : ℂ) / 2)) using 1
        push_cast
        ring
      have hA : HasDerivAt (fun t : ℝ ↦ bargmannKernel1D 1 w t)
          (((Real.sqrt 2 : ℂ) * w - (u : ℂ)) * bargmannKernel1D 1 w u) u := by
        unfold bargmannKernel1D
        convert hquad.cexp.const_mul (Real.sqrt (Real.sqrt (1 / Real.pi)) : ℂ) using 1
        push_cast
        ring
      have hcre := congrArg (Complex.ofReal : ℝ → ℂ) (TauCeti.mul_sub_deriv_hermiteFunction n u)
      push_cast at hcre
      have hψ := (TauCeti.hasDerivAt_hermiteFunction n u).differentiableAt.hasDerivAt.ofReal_comp
      convert hA.mul hψ
        using 1
      rw [show ((deriv (TauCeti.hermiteFunction n) u : ℝ) : ℂ) =
          (u : ℂ) * (TauCeti.hermiteFunction n u : ℂ) -
            (Real.sqrt (2 * ((n : ℝ) + 1)) : ℂ) * (TauCeti.hermiteFunction (n + 1) u : ℂ)
        from by linear_combination -hcre]
      ring
    have hint1 := (integrable_bargmannKernel1D_one_mul_hermite w n).const_mul
      ((Real.sqrt 2 : ℂ) * w)
    have hint2 := (integrable_bargmannKernel1D_one_mul_hermite w (n + 1)).const_mul
      (Real.sqrt (2 * ((n : ℝ) + 1)) : ℂ)
    have hzero := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      (hint1.sub hint2) (integrable_bargmannKernel1D_one_mul_hermite w n)
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul, ih] at hzero
    have hpos2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos2).ne')
    rw [show (Real.sqrt (2 * ((n : ℝ) + 1)) : ℂ) *
        (∫ u : ℝ, bargmannKernel1D 1 w u * (TauCeti.hermiteFunction (n + 1) u : ℂ)) =
        (Real.sqrt 2 : ℂ) * w * (((Real.sqrt (n.factorial : ℝ) : ℂ))⁻¹ * w ^ n)
      from by linear_combination -hzero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Real.sqrt_mul zero_le_two, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n + 1)]
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsn1 : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsn : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
    push_cast
    rw [pow_succ]
    field_simp
private theorem bargmannKernel1D_mul_scaledHermite1D_eq {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (z : ℂ) (x : ℝ) : bargmannKernel1D σ z x * (scaledHermite1D σ n x : ℂ) =
      (Real.sqrt σ : ℂ) * (bargmannKernel1D 1 ((Real.sqrt σ : ℂ) * z) (Real.sqrt σ * x) *
        (TauCeti.hermiteFunction n (Real.sqrt σ * x) : ℂ)) := by
  unfold bargmannKernel1D scaledHermite1D
  have h1 : Real.sqrt (Real.sqrt (σ / Real.pi)) * Real.sqrt (Real.sqrt σ) =
      Real.sqrt σ * Real.sqrt (Real.sqrt (1 / Real.pi)) := by
    rw [show σ / Real.pi = σ * (1 / Real.pi) by ring, Real.sqrt_mul hσ.le,
      Real.sqrt_mul (Real.sqrt_nonneg σ), mul_right_comm, Real.mul_self_sqrt (Real.sqrt_nonneg σ)]
  have hsq : (Real.sqrt σ : ℂ) ^ 2 = (σ : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hσ.le
  rw [Complex.ofReal_mul, show -((σ : ℂ) / 2) * z ^ 2 + (Real.sqrt 2 * σ : ℂ) * z * (x : ℂ) -
      ((σ : ℂ) / 2) * (x : ℂ) ^ 2 = -(((1 : ℝ) : ℂ) / 2) * ((Real.sqrt σ : ℂ) * z) ^ 2 +
        (Real.sqrt 2 * (1 : ℝ) : ℂ) * ((Real.sqrt σ : ℂ) * z) * ((Real.sqrt σ * x : ℝ) : ℂ) -
        (((1 : ℝ) : ℂ) / 2) * ((Real.sqrt σ * x : ℝ) : ℂ) ^ 2 from by
    push_cast
    linear_combination (-(1 : ℂ) / 2 * z ^ 2 + (Real.sqrt 2 : ℂ) * z * (x : ℂ) -
      (1 : ℂ) / 2 * (x : ℂ) ^ 2) * hsq.symm,
    mul_mul_mul_comm, ← Complex.ofReal_mul, h1, Complex.ofReal_mul]
  ring
/-- One-dimensional Bargmann-Segal transport of the scaled Hermite mode $\psi_{\sigma,n}$. -/
theorem bargmannTransform1D_scaledHermite1D (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    (∫ x : ℝ, bargmannKernel1D σ z x * (scaledHermite1D σ n x : ℂ)) =
      ((Real.sqrt ((n.factorial : ℝ) / σ ^ n) : ℂ))⁻¹ * z ^ n := by
  simp_rw [bargmannKernel1D_mul_scaledHermite1D_eq hσ n z]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ bargmannKernel1D 1 ((Real.sqrt σ : ℂ) * z) u *
      (TauCeti.hermiteFunction n u : ℂ)) (Real.sqrt σ),
    bargmannTransform1D_one_hermiteFunction n ((Real.sqrt σ : ℂ) * z), Complex.real_smul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hσ)), Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ).ne'), one_mul,
    mul_pow, Real.sqrt_div (Nat.cast_nonneg n.factorial), sqrt_pow_eq hσ.le n]
  have hsn : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  have hsσ : (Real.sqrt σ : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ).ne')
  push_cast
  field_simp
/-- Multi-index Bargmann-Segal transport mapping $\Psi_{\sigma,\alpha}$ to $e_{\sigma,\alpha}$. -/
theorem bargmannTransform_scaledHermiteBasis (N : ℕ) (α : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ)
    (z : Fin N → ℂ) : bargmannTransform N σ (fun x ↦ (scaledHermiteBasis N σ α x : ℂ)) z =
      fockOrthonormalBasis σ α z := by
  unfold bargmannTransform
  simp_rw [bargmannKernel, scaledHermiteBasis, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun j y ↦ bargmannKernel1D σ (z j) y * (scaledHermite1D σ (α j) y : ℂ))]
  simp_rw [bargmannTransform1D_scaledHermite1D _ hσ]
  unfold fockOrthonormalBasis fockBasisNorm complexMonomial
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, fockNormSq_eq_prod σ α,
    sqrt_prod_eq Finset.univ _ (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_pos hσ _).le),
    Complex.ofReal_prod]
private theorem integrable_bargmannKernel_mul_scaledHermiteBasis (N : ℕ) (α : Fin N → ℕ)
    {σ : ℝ} (hσ : 0 < σ) (z : Fin N → ℂ) :
    Integrable (fun x : Fin N → ℝ ↦ bargmannKernel N σ z x * (scaledHermiteBasis N σ α x : ℂ))
      volume := by
  simp_rw [bargmannKernel, scaledHermiteBasis, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [MeasureTheory.volume_pi]
  refine MeasureTheory.Integrable.fin_nat_prod (𝕜 := ℂ) (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
    (f := fun j y ↦ bargmannKernel1D σ (z j) y * (scaledHermite1D σ (α j) y : ℂ)) fun j ↦ ?_
  simp_rw [bargmannKernel1D_mul_scaledHermite1D_eq hσ (α j) (z j)]
  exact ((integrable_bargmannKernel1D_one_mul_hermite
    ((Real.sqrt σ : ℂ) * z j) (α j)).comp_mul_left' (Real.sqrt_pos.mpr hσ).ne').const_mul _
/-- Left-right inversion identity $\mathcal{B}_\sigma(\mathcal{B}_\sigma^{-1} P)(z) = P(z)$. -/
theorem bargmannTransform_bargmannInversePoly (N : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (P : MvPolynomial (Fin N) ℂ) (z : Fin N → ℂ) :
    bargmannTransform N σ (bargmannInversePoly σ P) z = MvPolynomial.eval z P := by
  unfold bargmannTransform bargmannInversePoly
  simp_rw [Finset.mul_sum, show ∀ (d : Fin N →₀ ℕ) (x : Fin N → ℝ),
    bargmannKernel N σ z x * (P.coeff d * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) *
      (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite d) x : ℂ)) =
    (P.coeff d * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ)) *
      (bargmannKernel N σ z x * (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite d) x : ℂ))
    from fun _ _ ↦ by ring]
  rw [integral_sum_finset P.support (fun d _ ↦
    (integrable_bargmannKernel_mul_scaledHermiteBasis N _ hσ z).const_mul _)]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul]
  have hb := bargmannTransform_scaledHermiteBasis N (Finsupp.equivFunOnFinite d) hσ z
  unfold bargmannTransform fockOrthonormalBasis at hb
  rw [hb, eval_monomial_eq_complexMonomial]
  have hne : (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fockBasisNorm_pos _ hσ).ne'
  field_simp
private theorem integrable_scaledHermiteBasis_mul (N : ℕ) (α β : Fin N → ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : Fin N → ℝ ↦
      (scaledHermiteBasis N σ α x : ℂ) * (scaledHermiteBasis N σ β x : ℂ)) volume := by
  simp_rw [scaledHermiteBasis, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Complex.ofReal_mul]
  rw [MeasureTheory.volume_pi]
  refine MeasureTheory.Integrable.fin_nat_prod (𝕜 := ℂ) (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
    (f := fun j y ↦ ((scaledHermite1D σ (α j) y * scaledHermite1D σ (β j) y : ℝ) : ℂ)) fun j ↦ ?_
  have hmem (k : ℕ) : MemLp (fun y : ℝ ↦ TauCeti.hermiteFunction k (Real.sqrt σ * y)) 2 volume := by
    have hcont : Continuous (fun y : ℝ ↦ TauCeti.hermiteFunction k (Real.sqrt σ * y)) :=
      (TauCeti.continuous_hermiteFunction k).comp (by fun_prop)
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    exact ((memLp_two_iff_integrable_sq
      (TauCeti.continuous_hermiteFunction k).aestronglyMeasurable).mp
        (TauCeti.memLp_two_hermiteFunction k)).comp_mul_left' (Real.sqrt_pos.mpr hσ).ne'
  exact ((hmem (α j)).const_mul (Real.sqrt (Real.sqrt σ)) |>.integrable_mul
    ((hmem (β j)).const_mul (Real.sqrt (Real.sqrt σ)))).ofReal
/-- Isometric Parseval equivalence equating the $L^2(\mathbb{R}^N)$ and Fock inner products. -/
theorem bargmann_parseval_mvPolynomial (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (P Q : MvPolynomial (Fin N) ℂ) :
    (∫ x : Fin N → ℝ, star (bargmannInversePoly σ P x) * bargmannInversePoly σ Q x) =
      fockPolyInner σ P Q := by
  rw [fockPolyInner_eq_sum_coeff N hσ P Q]
  simp_rw [show ∀ x : Fin N → ℝ, star (bargmannInversePoly σ P x) =
      ∑ d ∈ P.support, (star (P.coeff d) * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ)) *
        (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite d) x : ℂ) from fun x ↦ by
    unfold bargmannInversePoly
    simp [star_sum, Complex.conj_ofReal]]
  unfold bargmannInversePoly
  rw [integral_sum_mul_orth P.support Q.support
    (fun d ↦ star (P.coeff d) * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ))
    (fun e ↦ Q.coeff e * (fockBasisNorm σ (Finsupp.equivFunOnFinite e) : ℂ))
    (fun d x ↦ (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite d) x : ℂ))
    (fun e x ↦ (scaledHermiteBasis N σ (Finsupp.equivFunOnFinite e) x : ℂ)) (fun _ ↦ 1)
    (fun d e ↦ integrable_scaledHermiteBasis_mul N _ _ hσ)
    (fun d e ↦ by
      simp_rw [← Complex.ofReal_mul]
      rw [complex_integral_ofReal, integral_scaledHermiteBasis_mul N _ _ hσ]
      by_cases hde : d = e
      · subst hde
        simp
      · rw [ite_eq_right (fun h ↦ hde (Finsupp.equivFunOnFinite.injective h)),
          ite_eq_right hde, Complex.ofReal_zero])]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hdQ : d ∈ Q.support
  · rw [ite_eq_left hdQ, mul_one,
      show star (P.coeff d) * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) *
        (Q.coeff d * (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ)) =
        star (P.coeff d) * Q.coeff d * ((fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) *
          (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ)) by ring,
      show (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) *
        (fockBasisNorm σ (Finsupp.equivFunOnFinite d) : ℂ) =
        (fockNormSq σ (Finsupp.equivFunOnFinite d) : ℂ) from by
          norm_cast
          exact Real.mul_self_sqrt (fockNormSq_pos _ hσ).le]
  · rw [ite_eq_right hdQ, MvPolynomial.notMem_support_iff.mp hdQ, mul_zero, zero_mul]
end BargmannSegalEquivalence

/-! ### Compact Unitary Subgroup and Homogeneous Degree Intertwining -/
section UnitarySubgroupIntertwining
/-- Real and imaginary $N \times N$ matrix block pair representing $g = A + i B$. -/
structure RealImagBlock (N : ℕ) where
  /-- Real part $A \in M_N(\mathbb{R})$. -/
  realBlock : Matrix (Fin N) (Fin N) ℝ
  /-- Imaginary part $B \in M_N(\mathbb{R})$. -/
  imagBlock : Matrix (Fin N) (Fin N) ℝ
/-- Extensionality for `RealImagBlock`. -/
@[scoped ext] theorem realImagBlock_ext {N : ℕ} {B₁ B₂ : RealImagBlock N}
    (hr : B₁.realBlock = B₂.realBlock) (hi : B₁.imagBlock = B₂.imagBlock) : B₁ = B₂ := by
  rcases B₁ with ⟨a₁, b₁⟩
  rcases B₂ with ⟨a₂, b₂⟩
  simp_all
/-- First ground producer of `RealImagBlock` in rank $2$: diagonal $(3/5, 4/5)$ block pair. -/
noncomputable def pythagoreanDiagBlock : RealImagBlock 2 where
  realBlock := Matrix.of fun i j ↦ if i = j then (if i = 0 then (3 / 5 : ℝ) else 4 / 5) else 0
  imagBlock := Matrix.of fun i j ↦ if i = j then (if i = 0 then (4 / 5 : ℝ) else -(3 / 5)) else 0
/-- Second ground producer of `RealImagBlock` in rank $2$: skew-off-diagonal $(4/5)$ block pair. -/
noncomputable def pythagoreanSkewBlock : RealImagBlock 2 where
  realBlock := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (4 / 5 : ℝ) else if i = 1 ∧ j = 0 then -(4 / 5) else 0
  imagBlock := Matrix.of fun i j ↦ if i = j then (if i = 0 then (3 / 5 : ℝ) else -(3 / 5)) else 0
/-- Real-block unitarity condition characterizing $A + i B \in \mathrm{U}(N)$. -/
def IsUnitaryBlock {N : ℕ} (B : RealImagBlock N) : Prop :=
  B.realBlockᵀ * B.realBlock + B.imagBlockᵀ * B.imagBlock = 1 ∧
    B.realBlockᵀ * B.imagBlock = B.imagBlockᵀ * B.realBlock
/-- Scoped characterization of `IsUnitaryBlock`. -/
@[scoped simp] theorem isUnitaryBlock_iff {N : ℕ} (B : RealImagBlock N) :
    IsUnitaryBlock B ↔ B.realBlockᵀ * B.realBlock + B.imagBlockᵀ * B.imagBlock = 1 ∧
      B.realBlockᵀ * B.imagBlock = B.imagBlockᵀ * B.realBlock := Iff.rfl
private theorem mat2_eq_iff (M L : Matrix (Fin 2) (Fin 2) ℝ) :
    M = L ↔ M 0 0 = L 0 0 ∧ M 0 1 = L 0 1 ∧ M 1 0 = L 1 0 ∧ M 1 1 = L 1 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  · subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i
    · interval_cases j
      · exact h00
      · exact h01
    · interval_cases j
      · exact h10
      · exact h11
/-- Standalone rank-$2$ unitarity verification for `pythagoreanDiagBlock`. -/
theorem isUnitaryBlock_pythagoreanDiagBlock : IsUnitaryBlock pythagoreanDiagBlock := by
  rw [isUnitaryBlock_iff, mat2_eq_iff, mat2_eq_iff]
  norm_num [pythagoreanDiagBlock, Matrix.mul_apply, Fin.sum_univ_two]
/-- Standalone rank-$2$ unitarity verification for `pythagoreanSkewBlock`. -/
theorem isUnitaryBlock_pythagoreanSkewBlock : IsUnitaryBlock pythagoreanSkewBlock := by
  rw [isUnitaryBlock_iff, mat2_eq_iff, mat2_eq_iff]
  norm_num [pythagoreanSkewBlock, Matrix.mul_apply, Fin.sum_univ_two]
/-- Reconstructs the complex $N \times N$ matrix $A + i B$ from a `RealImagBlock`. -/
def toComplexMatrix {N : ℕ} (B : RealImagBlock N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ⟨B.realBlock i j, B.imagBlock i j⟩
/-- Embeds a `RealImagBlock` as the $2N \times 2N$ real symplectic block matrix. -/
def toSymplecticMatrix {N : ℕ} (B : RealImagBlock N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks B.realBlock (-B.imagBlock) B.imagBlock B.realBlock
/-- Compatibility of `toSymplecticMatrix` with `Matrix.realify` of `toComplexMatrix`. -/
@[scoped simp] theorem toSymplecticMatrix_eq_realify {N : ℕ} (B : RealImagBlock N) :
    toSymplecticMatrix B = (toComplexMatrix B).realify := by
  ext (i | i) (j | j)
  · simp [toSymplecticMatrix, toComplexMatrix]
  · simp [toSymplecticMatrix, toComplexMatrix]
  · simp [toSymplecticMatrix, toComplexMatrix]
  · simp [toSymplecticMatrix, toComplexMatrix]
/-- Equivalence of `IsUnitaryBlock`, unitary membership, and real symplectic membership. -/
theorem isUnitaryBlock_iff_mem_unitary_and_symplectic {N : ℕ} (B : RealImagBlock N) :
    IsUnitaryBlock B ↔ toComplexMatrix B ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      toSymplecticMatrix B ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [toSymplecticMatrix_eq_realify, Matrix.realify_mem_symplecticGroup_iff, and_self,
    ← Matrix.realify_mem_orthogonalGroup_iff, ← toSymplecticMatrix_eq_realify,
    Matrix.mem_orthogonalGroup_iff', toSymplecticMatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_neg, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj, isUnitaryBlock_iff]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2, neg_add_cancel], by rw [h2, neg_add_cancel],
    by rw [add_comm, h1]⟩, fun ⟨h1, _, h3, _⟩ ↦ ⟨h1, ?_⟩⟩
  exact eq_of_sub_eq_zero (by rwa [add_comm, ← sub_eq_add_neg] at h3)
/-- Canonical group embedding $\mathrm{U}(N) \hookrightarrow \mathrm{Sp}(2N, \mathbb{R})$. -/
noncomputable def unitaryToSymplecticHom (N : ℕ) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.symplecticGroup (Fin N) ℝ where
  toFun g := ⟨(g : Matrix (Fin N) (Fin N) ℂ).realify,
    Matrix.realify_mem_symplecticGroup_iff.mpr g.2⟩
  map_one' := Subtype.ext Matrix.realify_one
  map_mul' g h := Subtype.ext (Matrix.realify_mul g.1 h.1)
/-- Injectivity of the unitary-to-symplectic block embedding `unitaryToSymplecticHom`. -/
theorem unitaryToSymplecticHom_injective (N : ℕ) :
    Function.Injective (unitaryToSymplecticHom N) := fun _ _ h ↦
  Subtype.ext (Matrix.realify_injective (congrArg Subtype.val h))
/-- Standard skew-symmetric bilinear form $\Omega_N$ on $\mathbb{R}^{2N}$. -/
def stdSymplecticForm (N : ℕ) (u v : Fin N ⊕ Fin N → ℝ) : ℝ := u ⬝ᵥ (Matrix.J (Fin N) ℝ *ᵥ v)
/-- Squared Euclidean phase norm $u \cdot u$ on $\mathbb{R}^{2N}$. -/
def realPhaseNormSq (N : ℕ) (u : Fin N ⊕ Fin N → ℝ) : ℝ := u ⬝ᵥ u
/-- Exact preservation of $\Omega_N$ by embedded $\mathrm{U}(N)$ elements. -/
theorem stdSymplecticForm_unitaryToSymplectic (N : ℕ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (u v : Fin N ⊕ Fin N → ℝ) :
    stdSymplecticForm N ((unitaryToSymplecticHom N g : Matrix _ _ ℝ) *ᵥ u)
      ((unitaryToSymplecticHom N g : Matrix _ _ ℝ) *ᵥ v) = stdSymplecticForm N u v := by
  unfold stdSymplecticForm unitaryToSymplecticHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have hstar_mem := Matrix.realify_mem_symplecticGroup_iff.mpr (star g).2
  rw [SymplecticGroup.mem_iff] at hstar_mem
  have hsymp : ((g : Matrix (Fin N) (Fin N) ℂ).realify)ᵀ * Matrix.J (Fin N) ℝ *
      (g : Matrix (Fin N) (Fin N) ℂ).realify = Matrix.J (Fin N) ℝ := by
    simpa [← Matrix.realify_conjTranspose, ← Matrix.star_eq_conjTranspose] using hstar_mem
  rw [show (g : Matrix (Fin N) (Fin N) ℂ).realify *ᵥ u =
      u ᵥ* ((g : Matrix (Fin N) (Fin N) ℂ).realify)ᵀ by
    simpa using Matrix.mulVec_transpose ((g : Matrix (Fin N) (Fin N) ℂ).realify)ᵀ u,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    hsymp, ← Matrix.dotProduct_mulVec]
/-- Exact preservation of the real phase Euclidean norm squared by $\mathrm{U}(N)$. -/
theorem realPhaseNormSq_unitaryToSymplectic (N : ℕ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (u : Fin N ⊕ Fin N → ℝ) : realPhaseNormSq N ((unitaryToSymplecticHom N g : Matrix _ _ ℝ) *ᵥ u) =
      realPhaseNormSq N u := by
  unfold realPhaseNormSq unitaryToSymplecticHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have horth := Matrix.realify_mem_orthogonalGroup_iff.mpr g.2
  rw [Matrix.mem_orthogonalGroup_iff'] at horth
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
/-- Every unitary matrix $g \in \mathrm{U}(N)$ has non-zero complex determinant. -/
theorem det_unitary_ne_zero {N : ℕ} (g : Matrix.unitaryGroup (Fin N) ℂ) :
    (g : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 := fun hdet ↦ by
  have hmul := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp g.2)
  rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at hmul
  exact zero_ne_one hmul
/-- Bargmann unitary action $(U_{g,k_0} F)(z) = (\det g)^{k_0} F(g^* z)$ on $\mathbb{C}^N$. -/
noncomputable def bargmannUnitaryAct {N : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : ℂ :=
  ((g : Matrix (Fin N) (Fin N) ℂ).det ^ k₀) * F ((star (g : Matrix (Fin N) (Fin N) ℂ)) *ᵥ z)
/-- Identity law for `bargmannUnitaryAct`. -/
@[scoped simp] theorem bargmannUnitaryAct_one {N : ℕ} (k₀ : ℤ) (F : (Fin N → ℂ) → ℂ)
    (z : Fin N → ℂ) : bargmannUnitaryAct k₀ 1 F z = F z := by simp [bargmannUnitaryAct]
/-- Left group action law $U_{g h, k_0} = U_{g, k_0} \circ U_{h, k_0}$ for `bargmannUnitaryAct`. -/
theorem bargmannUnitaryAct_mul {N : ℕ} (k₀ : ℤ) (g h : Matrix.unitaryGroup (Fin N) ℂ)
    (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : bargmannUnitaryAct k₀ (g * h) F z =
      bargmannUnitaryAct k₀ g (bargmannUnitaryAct k₀ h F) z := by
  unfold bargmannUnitaryAct
  simp only [Submonoid.coe_mul, Matrix.det_mul, mul_zpow, star_mul, Matrix.mulVec_mulVec]
  ring
/-- Linear-variable substitution algebra endomorphism $P(z) \mapsto P(M z)$ on polynomials. -/
noncomputable def polyLinearSubst {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
  MvPolynomial.aeval fun i : Fin N ↦ ∑ j : Fin N, MvPolynomial.C (M i j) * MvPolynomial.X j
/-- Algebraic Bargmann action $(U_{g,k_0} P)(z) = (\det g)^{k_0} P(g^* z)$ on polynomials. -/
noncomputable def unitaryPolyAct {N : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) : MvPolynomial (Fin N) ℂ :=
  ((g : Matrix (Fin N) (Fin N) ℂ).det ^ k₀) •
    polyLinearSubst (star (g : Matrix (Fin N) (Fin N) ℂ)) P
/-- Pointwise evaluation of `polyLinearSubst` as linear coordinate substitution. -/
@[scoped simp] theorem eval_polyLinearSubst {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) (z : Fin N → ℂ) :
    MvPolynomial.eval z (polyLinearSubst M P) = MvPolynomial.eval (M *ᵥ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyLinearSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, polyLinearSubst, MvPolynomial.aeval_X, map_sum,
      MvPolynomial.eval_X]
    simp [Matrix.mulVec, dotProduct]
/-- Exact evaluation compatibility between `unitaryPolyAct` and `bargmannUnitaryAct`. -/
@[scoped simp] theorem eval_unitaryPolyAct {N : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) (z : Fin N → ℂ) : MvPolynomial.eval z (unitaryPolyAct k₀ g P) =
      bargmannUnitaryAct k₀ g (fun w ↦ MvPolynomial.eval w P) z := by
  unfold unitaryPolyAct bargmannUnitaryAct
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_polyLinearSubst]
private theorem polyLinearSubst_mul {N : ℕ} (M L : Matrix (Fin N) (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) :
    polyLinearSubst (M * L) P = polyLinearSubst L (polyLinearSubst M P) := by
  suffices h : polyLinearSubst (M * L) = (polyLinearSubst L).comp (polyLinearSubst M) from
    AlgHom.congr_fun h P
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polyLinearSubst, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
    map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
/-- Group action law `unitaryPolyAct k₀ (g * h) P = unitaryPolyAct k₀ g (unitaryPolyAct k₀ h P)`. -/
theorem unitaryPolyAct_mul {N : ℕ} (k₀ : ℤ) (g h : Matrix.unitaryGroup (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) :
    unitaryPolyAct k₀ (g * h) P = unitaryPolyAct k₀ g (unitaryPolyAct k₀ h P) := by
  unfold unitaryPolyAct
  simp only [Submonoid.coe_mul, Matrix.det_mul, mul_zpow, star_mul, polyLinearSubst_mul,
    map_smul, smul_smul]
private theorem isHomogeneous_polyLinearSubst {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous d) :
    (polyLinearSubst M P).IsHomogeneous d := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  have hlin (i : Fin N) : (∑ j : Fin N, MvPolynomial.C (M i j) * MvPolynomial.X j) ∈
      MvPolynomial.homogeneousSubmodule (Fin N) ℂ 1 :=
    Submodule.sum_mem _ fun j _ ↦ (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr <| by
      simpa using (MvPolynomial.isHomogeneous_C (Fin N) (M i j)).mul
        (MvPolynomial.isHomogeneous_X ℂ j)
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr ?_
  have hdeg : α.degree = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hα (hP.coeff_eq_zero hne)
  rw [show polyLinearSubst M (MvPolynomial.monomial α (P.coeff α)) = MvPolynomial.C (P.coeff α) *
      ∏ i : Fin N, (∑ j : Fin N, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ α i by
    unfold polyLinearSubst
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ pow_zero _)]]
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ _ α fun i _ ↦ by
    simpa using (MvPolynomial.mem_homogeneousSubmodule 1 _ |>.mp (hlin i)).pow (α i)
  rw [← deg_eq_sum_univ α, hdeg] at hp
  simpa using (MvPolynomial.isHomogeneous_C (Fin N) (P.coeff α)).mul hp
/-- The compact unitary subgroup $\mathrm{U}(N)$ preserves homogeneous polynomial degree $d$. -/
theorem isHomogeneous_unitaryPolyAct {N d : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P.IsHomogeneous d) :
    (unitaryPolyAct k₀ g P).IsHomogeneous d := by
  unfold unitaryPolyAct
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  exact Submodule.smul_mem _ _
    ((MvPolynomial.mem_homogeneousSubmodule d _).mpr (isHomogeneous_polyLinearSubst _ hP))
/-- Holomorphic Euler degree / number operator $\sum_{j=0}^{N-1} z_j \partial_{z_j}$. -/
noncomputable def eulerDegreeOp (N : ℕ) : MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ :=
  ∑ j : Fin N, (LinearMap.mulLeft ℂ (MvPolynomial.X j)).comp (MvPolynomial.pderiv j).toLinearMap
/-- Fock harmonic-oscillator operator $\sum_{j=0}^{N-1} z_j \partial_{z_j} + \frac{N}{2} I$. -/
noncomputable def fockOscillatorOp (N : ℕ) :
    MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ where
  toFun P := eulerDegreeOp N P + ((N : ℂ) / 2) • P
  map_add' P Q := by rw [map_add, smul_add, add_add_add_comm]
  map_smul' c P := by rw [map_smul, smul_comm ((N : ℂ) / 2) c P, smul_add, RingHom.id_apply]
/-- Monomial eigenvalue formula `eulerDegreeOp N (monomial α c) = α.degree • monomial α c`. -/
@[scoped simp] theorem eulerDegreeOp_monomial {N : ℕ} (α : Fin N →₀ ℕ) (c : ℂ) :
    eulerDegreeOp N (MvPolynomial.monomial α c) = (α.degree : ℂ) • MvPolynomial.monomial α c := by
  unfold eulerDegreeOp
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    Derivation.coeFn_coe, LinearMap.mulLeft_apply, MvPolynomial.X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, ← deg_eq_sum_univ α, Nat.cast_smul_eq_nsmul ℂ]
/-- Homogeneous degree-$d$ polynomials are `eulerDegreeOp N` eigenvectors of eigenvalue $d$. -/
theorem eulerDegreeOp_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous d) : eulerDegreeOp N P = (d : ℂ) • P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hα (hP.coeff_eq_zero hne)
  rw [eulerDegreeOp_monomial, hdeg]
/-- Every degree-$d$ homogeneous polynomial has Fock harmonic-oscillator energy $d + N / 2$. -/
theorem fockOscillatorOp_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous d) : fockOscillatorOp N P = ((d : ℂ) + (N : ℂ) / 2) • P := by
  change eulerDegreeOp N P + ((N : ℂ) / 2) • P = ((d : ℂ) + (N : ℂ) / 2) • P
  rw [eulerDegreeOp_of_isHomogeneous hP, add_smul]
/-- Exact commutation of `unitaryPolyAct` with the Euler degree operator `eulerDegreeOp`. -/
theorem eulerDegreeOp_comm_unitaryPolyAct {N : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) :
    eulerDegreeOp N (unitaryPolyAct k₀ g P) = unitaryPolyAct k₀ g (eulerDegreeOp N P) := by
  unfold unitaryPolyAct
  rw [LinearMap.map_smul]
  congr 1
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hhom : (MvPolynomial.monomial α (P.coeff α)).IsHomogeneous α.degree :=
    MvPolynomial.isHomogeneous_monomial (P.coeff α) rfl
  rw [eulerDegreeOp_of_isHomogeneous (isHomogeneous_polyLinearSubst _ hhom),
    eulerDegreeOp_monomial, map_smul]
/-- Exact commutation of `unitaryPolyAct` with the Fock energy operator `fockOscillatorOp`. -/
theorem fockOscillatorOp_comm_unitaryPolyAct {N : ℕ} (k₀ : ℤ) (g : Matrix.unitaryGroup (Fin N) ℂ)
    (P : MvPolynomial (Fin N) ℂ) :
    fockOscillatorOp N (unitaryPolyAct k₀ g P) = unitaryPolyAct k₀ g (fockOscillatorOp N P) := by
  change eulerDegreeOp N (unitaryPolyAct k₀ g P) + ((N : ℂ) / 2) • unitaryPolyAct k₀ g P =
    unitaryPolyAct k₀ g (eulerDegreeOp N P + ((N : ℂ) / 2) • P)
  rw [eulerDegreeOp_comm_unitaryPolyAct]
  unfold unitaryPolyAct
  rw [map_add, map_smul, smul_add, smul_comm ((N : ℂ) / 2)]
/-- Scaled 1D Schrödinger harmonic-oscillator expression on $\mathbb{R}$. -/
noncomputable def schrodingerOscillator1D (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * σ)) * (-deriv (deriv f) x + σ ^ 2 * x ^ 2 * f x)
/-- Scaled 1D Schrödinger eigenvalue $(n + 1/2)$ on `scaledHermite1D σ n` for $\sigma > 0$. -/
theorem schrodingerOscillator1D_scaledHermite1D (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    schrodingerOscillator1D σ (scaledHermite1D σ n) x =
      ((n : ℝ) + 1 / 2) * scaledHermite1D σ n x := by
  unfold schrodingerOscillator1D scaledHermite1D
  rw [deriv_const_mul_field', deriv_const_mul_field']
  dsimp only
  rw [TauCeti.deriv_deriv_hermiteFunction_comp_mul, mul_pow, Real.sq_sqrt hσ.le]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp
  ring
end UnitarySubgroupIntertwining

/-! ### Unitary Dual Pair Tensor Factorization -/
section UnitaryDualPair
/-- Grading record for a unitary dual pair $(\mathrm{U}(m), \mathrm{U}(r))$ at scale $\sigma$. -/
structure DualPairGrading where
  /-- Left unitary rank $m$. -/
  leftRank : ℕ
  /-- Right unitary rank $r$. -/
  rightRank : ℕ
  /-- Positive Bargmann-Fock Gaussian width $\sigma$. -/
  gaussianScale : ℝ
  /-- Integer determinant twist exponent $k_0$. -/
  detExponent : ℤ
/-- Extensionality for `DualPairGrading`. -/
@[scoped ext] theorem dualPairGrading_ext {G₁ G₂ : DualPairGrading}
    (hl : G₁.leftRank = G₂.leftRank) (hr : G₁.rightRank = G₂.rightRank)
    (hs : G₁.gaussianScale = G₂.gaussianScale) (hd : G₁.detExponent = G₂.detExponent) :
    G₁ = G₂ := by
  rcases G₁ with ⟨l₁, r₁, s₁, d₁⟩
  rcases G₂ with ⟨l₂, r₂, s₂, d₂⟩
  simp_all
/-- First closed ground producer of `DualPairGrading` ($m = 2, r = 4, \sigma = 1/2, k_0 = 5$). -/
noncomputable def unitDualPairGrading : DualPairGrading := ⟨2, 4, (1 / 2 : ℝ), 5⟩
/-- Second closed ground producer of `DualPairGrading` ($m = 3, r = 2, \sigma = \pi, k_0 = -1$). -/
noncomputable def weilDualPairGrading : DualPairGrading := ⟨3, 2, Real.pi, -1⟩
/-- Non-degenerate unitary dual pair condition $m \ge 2$, $r \ge 1$, and $\sigma > 0$. -/
def IsWellScaledDualPair (G : DualPairGrading) : Prop :=
  2 ≤ G.leftRank ∧ 1 ≤ G.rightRank ∧ 0 < G.gaussianScale
/-- Scoped characterization of `IsWellScaledDualPair`. -/
@[scoped simp] theorem isWellScaledDualPair_iff (G : DualPairGrading) :
    IsWellScaledDualPair G ↔ 2 ≤ G.leftRank ∧ 1 ≤ G.rightRank ∧ 0 < G.gaussianScale := Iff.rfl
/-- Standalone verification that `unitDualPairGrading` satisfies `IsWellScaledDualPair`. -/
theorem isWellScaledDualPair_unit : IsWellScaledDualPair unitDualPairGrading := by
  rw [isWellScaledDualPair_iff]
  exact ⟨by norm_num [unitDualPairGrading], by norm_num [unitDualPairGrading],
    by norm_num [unitDualPairGrading]⟩
/-- Standalone verification that `weilDualPairGrading` satisfies `IsWellScaledDualPair`. -/
theorem isWellScaledDualPair_weil : IsWellScaledDualPair weilDualPairGrading := by
  rw [isWellScaledDualPair_iff]
  exact ⟨by norm_num [weilDualPairGrading], by norm_num [weilDualPairGrading], Real.pi_pos⟩
/-- Total complex rank $N = m \cdot r$ of a `DualPairGrading`. -/
def dualPairTotalRank (G : DualPairGrading) : ℕ := G.leftRank * G.rightRank
/-- Scoped product formula for `dualPairTotalRank`. -/
@[scoped simp] theorem dualPairTotalRank_eq (G : DualPairGrading) :
    dualPairTotalRank G = G.leftRank * G.rightRank := rfl
/-- Every well-scaled unitary dual pair has total rank $N = m \cdot r \ge 2$. -/
theorem two_le_dualPairTotalRank {G : DualPairGrading} (hG : IsWellScaledDualPair G) :
    2 ≤ dualPairTotalRank G := by
  rcases hG with ⟨hm, hr, _⟩
  exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul hm hr)
/-- Tensor / Kronecker product matrix $A \otimes B \in M_{m r}(\mathbb{C})$. -/
def kroneckerMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin (m * r)) (Fin (m * r)) ℂ :=
  Matrix.of fun p q ↦ A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
/-- Identity preservation for `kroneckerMatrix`. -/
@[scoped simp] theorem kroneckerMatrix_one (m r : ℕ) :
    kroneckerMatrix (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  ext p q
  simp only [kroneckerMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [ite_eq_right hpq]
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · rw [ite_eq_left h1, ite_eq_right (fun h ↦
        hpq (finProdFinEquiv.symm.injective (Prod.ext h1 h))), mul_zero]
    · rw [ite_eq_right h1, zero_mul]
/-- Multiplicativity of `kroneckerMatrix`. -/
theorem kroneckerMatrix_mul {m r : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ)
    (B₁ B₂ : Matrix (Fin r) (Fin r) ℂ) :
    kroneckerMatrix (A₁ * A₂) (B₁ * B₂) = kroneckerMatrix A₁ B₁ * kroneckerMatrix A₂ B₂ := by
  ext p q
  simp only [kroneckerMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  ring
/-- Conjugate-transpose compatibility of `kroneckerMatrix`. -/
@[scoped simp] theorem kroneckerMatrix_star {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin r) (Fin r) ℂ) :
    star (kroneckerMatrix A B) = kroneckerMatrix (star A) (star B) := by
  ext p q
  simp only [kroneckerMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_mul']
/-- Tensor-product group homomorphism $\mathrm{U}(m) \times \mathrm{U}(r) \to \mathrm{U}(m r)$. -/
def dualPairUnitaryHom (m r : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin r) ℂ →*
      Matrix.unitaryGroup (Fin (m * r)) ℂ where
  toFun gh := ⟨kroneckerMatrix gh.1.1 gh.2.1, by
    rw [Matrix.mem_unitaryGroup_iff', kroneckerMatrix_star, ← kroneckerMatrix_mul,
      Matrix.mem_unitaryGroup_iff'.mp gh.1.2, Matrix.mem_unitaryGroup_iff'.mp gh.2.2,
      kroneckerMatrix_one]⟩
  map_one' := Subtype.ext (kroneckerMatrix_one m r)
  map_mul' g h := Subtype.ext (kroneckerMatrix_mul g.1.1 h.1.1 g.2.1 h.2.1)
/-- Canonical unitary dual pair embedding into $\mathrm{Sp}(2 m r, \mathbb{R})$. -/
noncomputable def dualPairSymplecticHom (m r : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin r) ℂ →*
      Matrix.symplecticGroup (Fin (m * r)) ℝ :=
  (unitaryToSymplecticHom (m * r)).comp (dualPairUnitaryHom m r)
/-- Factorization and $\Omega_{m r}$-invariance of `dualPairSymplecticHom`. -/
theorem stdSymplecticForm_dualPairSymplecticHom (m r : ℕ)
    (gh : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin r) ℂ)
    (u v : Fin (m * r) ⊕ Fin (m * r) → ℝ) :
    dualPairSymplecticHom m r gh = unitaryToSymplecticHom (m * r) (dualPairUnitaryHom m r gh) ∧
      stdSymplecticForm (m * r) ((dualPairSymplecticHom m r gh : Matrix _ _ ℝ) *ᵥ u)
        ((dualPairSymplecticHom m r gh : Matrix _ _ ℝ) *ᵥ v) = stdSymplecticForm (m * r) u v :=
  ⟨rfl, stdSymplecticForm_unitaryToSymplectic (m * r) (dualPairUnitaryHom m r gh) u v⟩
/-- Graded Bargmann polynomial action attached to a `DualPairGrading` record $G$. -/
noncomputable def dualPairGradingAct (G : DualPairGrading)
    (g₁ : Matrix.unitaryGroup (Fin G.leftRank) ℂ) (g₂ : Matrix.unitaryGroup (Fin G.rightRank) ℂ)
    (P : MvPolynomial (Fin (dualPairTotalRank G)) ℂ) : MvPolynomial (Fin (dualPairTotalRank G)) ℂ :=
  unitaryPolyAct G.detExponent (dualPairUnitaryHom G.leftRank G.rightRank (g₁, g₂)) P
/-- Gaussian-weighted Fock polynomial inner product attached to a `DualPairGrading` record $G$. -/
noncomputable def dualPairGradingInner (G : DualPairGrading)
    (P Q : MvPolynomial (Fin (dualPairTotalRank G)) ℂ) : ℂ := fockPolyInner G.gaussianScale P Q
/-- Mutual commutativity, homogeneous degree preservation, and unit vacuum norm for dual pairs. -/
theorem dualPairGrading_comm_and_homogeneous {G : DualPairGrading} {d : ℕ}
    (hG : IsWellScaledDualPair G) (g₁ : Matrix.unitaryGroup (Fin G.leftRank) ℂ)
    (g₂ : Matrix.unitaryGroup (Fin G.rightRank) ℂ)
    {P : MvPolynomial (Fin (dualPairTotalRank G)) ℂ} (hP : P.IsHomogeneous d) :
    dualPairGradingAct G g₁ 1 (dualPairGradingAct G 1 g₂ P) =
      dualPairGradingAct G 1 g₂ (dualPairGradingAct G g₁ 1 P) ∧
      (dualPairGradingAct G g₁ g₂ P).IsHomogeneous d ∧ dualPairGradingInner G 1 1 = 1 := by
  refine ⟨?_, isHomogeneous_unitaryPolyAct G.detExponent _ hP, ?_⟩
  · clear hP
    revert P
    dsimp only [dualPairGradingAct, dualPairTotalRank]
    intro P
    rw [← unitaryPolyAct_mul, ← unitaryPolyAct_mul, ← map_mul, ← map_mul,
      show ((g₁, (1 : Matrix.unitaryGroup (Fin G.rightRank) ℂ)) :
        Matrix.unitaryGroup (Fin G.leftRank) ℂ × Matrix.unitaryGroup (Fin G.rightRank) ℂ) *
        (1, g₂) = (1, g₂) * (g₁, 1) from Prod.ext (by simp) (by simp)]
  · unfold dualPairGradingInner fockPolyInner
    simp only [map_one, star_one, one_mul]
    rw [complex_integral_ofReal, integral_fockGaussianWeight (dualPairTotalRank G) hG.2.2,
      Complex.ofReal_one]
/-- Row-$i$ partial Euler operator on $m \times r$ matrix polynomials. -/
noncomputable def rowEulerOp (m r : ℕ) (i : Fin m) :
    MvPolynomial (Fin (m * r)) ℂ →ₗ[ℂ] MvPolynomial (Fin (m * r)) ℂ :=
  ∑ a : Fin r, (LinearMap.mulLeft ℂ (MvPolynomial.X (finProdFinEquiv (i, a)))).comp
    (MvPolynomial.pderiv (finProdFinEquiv (i, a))).toLinearMap
/-- Sum of the $m$ row Euler operators equals the total Euler degree operator. -/
theorem sum_rowEulerOp_eq_eulerDegreeOp (m r : ℕ) :
    (∑ i : Fin m, rowEulerOp m r i) = eulerDegreeOp (m * r) := by
  apply LinearMap.ext
  intro P
  simp only [rowEulerOp, eulerDegreeOp, LinearMap.sum_apply]
  rw [← Fintype.sum_prod_type fun p : Fin m × Fin r ↦
    ((LinearMap.mulLeft ℂ (MvPolynomial.X (finProdFinEquiv p))).comp
      (MvPolynomial.pderiv (finProdFinEquiv p)).toLinearMap) P]
  exact Equiv.sum_comp finProdFinEquiv fun k ↦
    ((LinearMap.mulLeft ℂ (MvPolynomial.X k)).comp (MvPolynomial.pderiv k).toLinearMap) P
end UnitaryDualPair

/-! ### Sharpness Counterexamples: Mismatched Gaussian Width and Squeezed Dilations -/
section SharpnessCounterexamples
/-- Gaussian norm-square of a $\sigma$-normalized degree-$1$ Fock vector at width $\sigma'$. -/
theorem fockBasis_normSq_mismatched_width {N : ℕ} {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (i : Fin N) : (∫ z : Fin N → ℂ, star (fockOrthonormalBasis σ (Pi.single i 1) z) *
      fockOrthonormalBasis σ (Pi.single i 1) z * (fockGaussianWeight N σ' z : ℂ)) =
      (σ : ℂ) / (σ' : ℂ) := by
  simp_rw [show ∀ z : Fin N → ℂ,
      star (fockOrthonormalBasis σ (Pi.single i 1) z) *
        fockOrthonormalBasis σ (Pi.single i 1) z * (fockGaussianWeight N σ' z : ℂ) =
        (((fockBasisNorm σ (Pi.single i 1) : ℂ))⁻¹ * ((fockBasisNorm σ (Pi.single i 1) : ℂ))⁻¹) *
          (star (complexMonomial (Pi.single i 1) z) * complexMonomial (Pi.single i 1) z *
            (fockGaussianWeight N σ' z : ℂ)) from fun z ↦ by
    unfold fockOrthonormalBasis
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    ring]
  have hfac : multiFactorial (Pi.single i 1 : Fin N → ℕ) = 1 := by
    unfold multiFactorial
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp
    · rw [Pi.single_eq_of_ne hji]
      rfl
  have hns (s : ℝ) : fockNormSq s (Pi.single i 1) = 1 / s := by
    unfold fockNormSq multiDegree
    rw [hfac, Fintype.sum_eq_single i (fun j hji ↦ Pi.single_eq_of_ne hji 1), Pi.single_eq_same,
      Nat.cast_one, pow_one]
  rw [integral_const_mul, integral_complexMonomial_inner N _ _ hσ', ite_eq_left rfl, ← mul_inv,
    show (fockBasisNorm σ (Pi.single i 1) : ℂ) * (fockBasisNorm σ (Pi.single i 1) : ℂ) =
      1 / (σ : ℂ) from by
        unfold fockBasisNorm
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (fockNormSq_pos _ hσ).le, hns σ]
        push_cast
        rfl, hns σ']
  push_cast
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hσ'C : (σ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ'.ne'
  field_simp
/-- Sharpness of Gaussian width: in rank $N \ge 2$, $\sigma' \neq \sigma$ breaks unit Fock norm. -/
theorem fockBasis_normSq_mismatched_width_ne_one {N : ℕ} (hN : 2 ≤ N) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') (hne : σ' ≠ σ) :
    ∃ i : Fin N, (∫ z : Fin N → ℂ, star (fockOrthonormalBasis σ (Pi.single i 1) z) *
      fockOrthonormalBasis σ (Pi.single i 1) z * (fockGaussianWeight N σ' z : ℂ)) ≠ 1 := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [fockBasis_normSq_mismatched_width hσ hσ']
  intro heq
  have hσ'C : (σ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ'.ne'
  exact hne (Complex.ofReal_inj.mp ((div_eq_one_iff_eq hσ'C).mp heq).symm)
/-- Real symplectic dilation matrix $\mathrm{diag}(t I_N, t^{-1} I_N) \in M_{2N}(\mathbb{R})$. -/
noncomputable def symplecticDilation (N : ℕ) (t : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.fromBlocks (t • 1) 0 0 (t⁻¹ • 1)
/-- Non-zero dilations $\mathrm{diag}(t I_N, t^{-1} I_N)$ lie in $\mathrm{Sp}(2N,\mathbb{R})$. -/
theorem symplecticDilation_mem_symplecticGroup (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    symplecticDilation N t ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [SymplecticGroup.mem_iff, symplecticDilation, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_smul, smul_smul, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht]
/-- For $N \ge 2$, $t > 0$, $t \neq 1$, `symplecticDilation N t` lies outside $\mathrm{U}(N)$. -/
theorem symplecticDilation_not_mem_range_unitary {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : 0 < t) (hne : t ≠ 1) :
    (⟨symplecticDilation N t, symplecticDilation_mem_symplecticGroup N ht.ne'⟩ :
      Matrix.symplecticGroup (Fin N) ℝ) ∉ Set.range (unitaryToSymplecticHom N) := by
  rintro ⟨g, hg⟩
  have hmat := congrArg Subtype.val hg
  have h1 := congr_fun₂ hmat (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)
  have h2 := congr_fun₂ hmat (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩)
  simp only [unitaryToSymplecticHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, symplecticDilation,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h1 h2
  have hsq : t * t = 1 := (congrArg (t * ·) (h1.symm.trans h2)).trans (mul_inv_cancel₀ ht.ne')
  exact hne (by nlinarith)
/-- Unitary metaplectic dilation $(M_t f)(x) = t^{N/2} f(t x)$ on $\mathbb{R}^N \to \mathbb{C}$. -/
noncomputable def metaplecticDilationVec (N : ℕ) (t : ℝ) (f : (Fin N → ℝ) → ℂ)
    (x : Fin N → ℝ) : ℂ := ((Real.sqrt t : ℂ) ^ N) * f (fun j ↦ t * x j)
/-- Squeezed-state Bargmann-Segal image of the dilated Schrödinger vacuum for $\sigma, t > 0$. -/
theorem bargmannTransform_metaplecticDilation_vacuum (N : ℕ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (z : Fin N → ℂ) : bargmannTransform N σ
      (metaplecticDilationVec N t (fun x ↦ (schrodingerVacuum N σ x : ℂ))) z =
      ((Real.sqrt (2 * t / (1 + t ^ 2)) : ℂ) ^ N) *
        Complex.exp ((((σ * (1 - t ^ 2)) / (2 * (1 + t ^ 2)) : ℝ) : ℂ) * ∑ j : Fin N, z j ^ 2) := by
  unfold bargmannTransform metaplecticDilationVec
  simp_rw [show ∀ x : Fin N → ℝ, bargmannKernel N σ z x *
      (((Real.sqrt t : ℂ) ^ N) * (schrodingerVacuum N σ (fun j ↦ t * x j) : ℂ)) =
      ∏ j : Fin N, ((Real.sqrt t : ℂ) *
        (bargmannKernel1D σ (z j) (x j) * (schrodingerVacuum1D σ (t * x j) : ℂ))) from fun x ↦ by
    simp only [bargmannKernel, schrodingerVacuum_eq_prod, Complex.ofReal_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fin_nat_prod_eq_prod
    (fun j y ↦ (Real.sqrt t : ℂ) *
      (bargmannKernel1D σ (z j) y * (schrodingerVacuum1D σ (t * y) : ℂ))),
    Finset.mul_sum, Complex.exp_sum, show ((Real.sqrt (2 * t / (1 + t ^ 2)) : ℂ) ^ N) =
      ∏ j : Fin N, (Real.sqrt (2 * t / (1 + t ^ 2)) : ℂ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ y : ℝ, (Real.sqrt t : ℂ) *
      (bargmannKernel1D σ (z j) y * (schrodingerVacuum1D σ (t * y) : ℂ)) =
      (Real.sqrt t * Real.sqrt (σ / Real.pi) : ℂ) *
        Complex.exp (-(((σ * (1 + t ^ 2) / 2 : ℝ) : ℂ)) * (y : ℂ) ^ 2 +
          ((Real.sqrt 2 * σ : ℂ) * z j) * (y : ℂ) + (-((σ : ℂ) / 2) * z j ^ 2)) from fun y ↦ by
    unfold bargmannKernel1D schrodingerVacuum1D
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Real.sqrt_nonneg _), ← mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring]
  have ha_pos : 0 < σ * (1 + t ^ 2) / 2 := by positivity
  have hb : (-(((σ * (1 + t ^ 2) / 2 : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
    exact ha_pos
  rw [integral_const_mul, integral_cexp_quadratic hb, neg_neg, cpow_half_pi_div_pos ha_pos]
  have hpref : (Real.sqrt t * Real.sqrt (σ / Real.pi) : ℂ) *
      (Real.sqrt (Real.pi / (σ * (1 + t ^ 2) / 2)) : ℂ) =
      (Real.sqrt (2 * t / (1 + t ^ 2)) : ℂ) := by
    norm_cast
    rw [← Real.sqrt_mul ht.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hσ0 : σ ≠ 0 := hσ.ne'
    have ht1 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have htC : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show -((σ : ℂ) / 2) * z j ^ 2 -
      ((Real.sqrt 2 * σ : ℂ) * z j) ^ 2 / (4 * -(((σ * (1 + t ^ 2) / 2 : ℝ) : ℂ))) =
      (((σ * (1 - t ^ 2)) / (2 * (1 + t ^ 2)) : ℝ) : ℂ) * z j ^ 2 from by
    rw [mul_pow, mul_pow, sqrt_two_sq_complex]
    push_cast at htC ⊢
    field_simp
    ring, ← mul_assoc, hpref]
/-- Non-unitary symplectic dilations ($t > 0, t \neq 1$) do NOT preserve homogeneous degree $0$. -/
theorem metaplecticDilation_vacuum_breaks_degree_zero {N : ℕ} (hN : 2 ≤ N) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hne : t ≠ 1) : ¬ ∃ P : MvPolynomial (Fin N) ℂ, P.IsHomogeneous 0 ∧
      ∀ z : Fin N → ℂ, bargmannTransform N σ
        (metaplecticDilationVec N t (fun x ↦ (schrodingerVacuum N σ x : ℂ))) z =
        MvPolynomial.eval z P := by
  rintro ⟨P, hP0, heval⟩
  have hd0 (d : Fin N →₀ ℕ) (hd : d ∈ P.support) : d = 0 := Finsupp.ext fun j ↦ by
    have hdeg : d.degree = 0 := by
      by_contra hne_d
      exact MvPolynomial.mem_support_iff.mp hd (hP0.coeff_eq_zero hne_d)
    rw [deg_eq_sum_univ d, Finset.sum_eq_zero_iff] at hdeg
    exact hdeg j (Finset.mem_univ j)
  have hconst (z : Fin N → ℂ) : MvPolynomial.eval z P = P.coeff 0 := by
    conv_lhs => rw [P.as_sum, map_sum]
    by_cases h0 : (0 : Fin N →₀ ℕ) ∈ P.support
    · rw [Finset.sum_eq_single 0 (fun d hd hd0' ↦ False.elim (hd0' (hd0 d hd)))
        (fun hn ↦ False.elim (hn h0))]
      simp
    · rw [MvPolynomial.notMem_support_iff.mp h0]
      exact Finset.sum_eq_zero fun d hd ↦ False.elim (h0 (hd0 d hd ▸ hd))
  have heq := ((heval (fun j ↦ if j = ⟨0, by omega⟩ then (1 : ℂ) else 0)).trans
    (hconst _)).trans ((heval 0).trans (hconst 0)).symm
  rw [bargmannTransform_metaplecticDilation_vacuum N hσ ht,
    bargmannTransform_metaplecticDilation_vacuum N hσ ht,
    show (∑ j : Fin N, (0 : Fin N → ℂ) j ^ 2) = 0 by simp,
    show (∑ j : Fin N, (if j = (⟨0, by omega⟩ : Fin N) then (1 : ℂ) else 0) ^ 2) = 1 from by
      rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin N)
        (fun j hji ↦ by rw [ite_eq_right hji, zero_pow two_ne_zero])]
      simp, mul_zero, Complex.exp_zero, mul_one, mul_one] at heq
  have hpref_ne : ((Real.sqrt (2 * t / (1 + t ^ 2)) : ℂ) ^ N) ≠ 0 :=
    pow_ne_zero N (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hexp_eq : Complex.exp ((((σ * (1 - t ^ 2)) / (2 * (1 + t ^ 2)) : ℝ) : ℂ)) = 1 :=
    mul_left_cancel₀ hpref_ne (by rw [heq, mul_one])
  have hnorm : ‖Complex.exp ((((σ * (1 - t ^ 2)) / (2 * (1 + t ^ 2)) : ℝ) : ℂ))‖ = ‖(1 : ℂ)‖ :=
    congrArg norm hexp_eq
  simp only [Complex.norm_exp, Complex.ofReal_re, norm_one, Real.exp_eq_one_iff] at hnorm
  have hnum : σ * (1 - t ^ 2) = 0 := (div_eq_zero_iff.mp hnorm).resolve_right (by positivity)
  have ht2 : 1 - t ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_left hσ.ne'
  exact hne (by nlinarith)
end SharpnessCounterexamples
end ClassicalGroups.BargmannFockTransform
