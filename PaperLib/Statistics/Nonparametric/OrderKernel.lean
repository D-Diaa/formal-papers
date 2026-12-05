module

public import PaperLib.Analysis.Calculus.MultiIndexDeriv
public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.Data.Finset.MultiIndexTaylor
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Calculus.MultiIndexRemainder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multivariate Kernels of Order $\ell$, Moments, Rescaling, and Local Polynomial Bias

Multivariate smoothing kernels of order $\ell \in \mathbb{N}$ on `EuclideanSpace ℝ (Fin d)`:
1. `IsMvKernel`, `IsOrderKernel`, order monotonicity, $\ell = 1$ equivalence, evenness at order
   $2$, and `MultiIndex.taylorBasis` moments (`\label{def:stat-mv-kernel}`,
   `\label{prop:stat-order-kernel-api}`).
2. Moments, norms, Gram matrices, and bandwidth rescaling
   (`\label{def:stat-kernel-moments-scaled}`, `\label{prop:stat-kernel-scaling-gram}`).
3. `localPolyBias` and Hölder remainder bounds (`\label{def:stat-local-poly-bias}`,
   `\label{thm:stat-local-poly-bias-bound}`).
4. Explicit $d = 2$ witness `prodEpanechnikov2D` (`\label{prop:stat-prod-epanechnikov-2d}`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace ProbabilityTheory

variable {d : ℕ}

/-! ### 1. Multivariate Kernels of Order `ℓ` -/

section OrderKernelDef

/-- A multivariate smoothing kernel on `EuclideanSpace ℝ (Fin d)` is measurable, integrable,
and integrates to $1$. -/
def IsMvKernel (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1

/-- Definitional equality for `ProbabilityTheory.IsMvKernel`. -/
theorem isMvKernel_def (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMvKernel K = (Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1) := by rfl

/-- Characterization of `ProbabilityTheory.IsMvKernel`. -/
@[simp, grind =] theorem isMvKernel_iff {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMvKernel K ↔ Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1 := by rfl

/-- Every multivariate smoothing kernel is Borel measurable. -/
theorem IsMvKernel.measurable {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvKernel K) :
    Measurable K := hK.1

/-- Every multivariate smoothing kernel is Lebesgue integrable. -/
theorem IsMvKernel.integrable {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvKernel K) :
    Integrable K volume := hK.2.1

/-- Every multivariate smoothing kernel has total Lebesgue integral $1$. -/
theorem IsMvKernel.integral_eq_one {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvKernel K) :
    ∫ ν, K ν = 1 := hK.2.2

/-- Reflecting a multivariate smoothing kernel across the origin preserves `IsMvKernel`. -/
theorem IsMvKernel.comp_neg {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvKernel K) :
    IsMvKernel (fun ν ↦ K (-ν)) :=
  ⟨hK.measurable.comp measurable_neg, hK.integrable.comp_neg,
    (integral_neg_eq_self K volume).trans hK.integral_eq_one⟩

/-- A multivariate smoothing kernel has order $\ell$ if it satisfies `IsMvKernel` and all
monomial moments of total degree $1 \le |\alpha| \le \ell - 1$ are integrable and vanish. -/
def IsOrderKernel (ℓ : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsMvKernel K ∧ ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
    Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
      ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0

/-- Definitional equality for `ProbabilityTheory.IsOrderKernel`. -/
theorem isOrderKernel_def (ℓ : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOrderKernel ℓ K = (IsMvKernel K ∧ ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
      Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
        ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsOrderKernel`. -/
@[simp, grind =] theorem isOrderKernel_iff {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsOrderKernel ℓ K ↔ (Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1) ∧
      ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
        Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
          ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0 := by
  rw [isOrderKernel_def, isMvKernel_def]

/-- At order $\ell = 1$, `IsOrderKernel 1 K` is equivalent to `IsMvKernel K`. -/
theorem isOrderKernel_one_iff {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsOrderKernel 1 K ↔ IsMvKernel K := ⟨And.left, fun hK ↦ ⟨hK, fun _ _ hle ↦ by omega⟩⟩

/-- Extracting `IsMvKernel` from `IsOrderKernel`. -/
theorem IsOrderKernel.isMvKernel {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsOrderKernel ℓ K) : IsMvKernel K := hK.1

/-- Extracting integrability of monomial moments of degree $1 \le |\alpha| \le \ell - 1$. -/
theorem IsOrderKernel.integrable_mul_monomial {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsOrderKernel ℓ K) {α : MultiIndex d} (h1 : 1 ≤ α.degree) (hle : α.degree + 1 ≤ ℓ) :
    Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume := (hK.2 α h1 hle).1

/-- Extracting vanishing of monomial moments of degree $1 \le |\alpha| \le \ell - 1$. -/
theorem IsOrderKernel.integral_mul_monomial_eq_zero {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsOrderKernel ℓ K) {α : MultiIndex d} (h1 : 1 ≤ α.degree) (hle : α.degree + 1 ≤ ℓ) :
    ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0 := (hK.2 α h1 hle).2

/-- Monotonicity of `IsOrderKernel` in the kernel order $\ell$. -/
theorem IsOrderKernel.mono {ℓ₁ ℓ₂ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : ℓ₁ ≤ ℓ₂) (hK : IsOrderKernel ℓ₂ K) : IsOrderKernel ℓ₁ K :=
  ⟨hK.1, fun α h1 hle ↦ hK.2 α h1 (hle.trans hℓ)⟩

private lemma nonzero_degree_of_ne_zero {p : ℕ} {m : Fin (Nat.choose (d + p) p)}
    (hm : m ≠ ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩) :
    1 ≤ (MultiIndex.equivLexDegreeLe d p m).1.degree :=
  Nat.pos_of_ne_zero (mt MultiIndex.degree_eq_zero_iff.mp fun h0 ↦ hm <| by
    apply (MultiIndex.equivLexDegreeLe d p).injective; ext : 1
    exact h0.trans (MultiIndex.equivLexDegreeLe_zero d p).symm)

private lemma mul_taylorBasis_eq_div {p : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin (Nat.choose (d + p) p)) : (fun ν ↦ K ν * MultiIndex.taylorBasis p ν m) = fun ν ↦
      (K ν * MultiIndex.monomial ν.ofLp (MultiIndex.equivLexDegreeLe d p m).1) /
        ((MultiIndex.equivLexDegreeLe d p m).1.factorial : ℝ) :=
  funext fun ν ↦ by rw [MultiIndex.taylorBasis_apply, mul_div_assoc]

/-- Coordinatewise integrability of `K ν * MultiIndex.taylorBasis p ν m` for $\ell \ge p + 1$. -/
theorem IsOrderKernel.integrable_mul_taylorBasis_apply {p ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hpℓ : p + 1 ≤ ℓ) (hK : IsOrderKernel ℓ K)
    (m : Fin (Nat.choose (d + p) p)) :
    Integrable (fun ν ↦ K ν * MultiIndex.taylorBasis p ν m) volume := by
  by_cases hm : m = ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩
  · subst hm; simpa only [MultiIndex.taylorBasis_apply_zero, mul_one] using hK.1.integrable
  · exact mul_taylorBasis_eq_div K m ▸ (hK.integrable_mul_monomial (nonzero_degree_of_ne_zero hm)
      ((Nat.add_le_add_right (MultiIndex.equivLexDegreeLe d p m).2 1).trans hpℓ)).div_const _

/-- Coordinatewise moment integral of `K ν * MultiIndex.taylorBasis p ν m` for
$\ell \ge p + 1$. -/
theorem IsOrderKernel.integral_mul_taylorBasis_apply {p ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hpℓ : p + 1 ≤ ℓ) (hK : IsOrderKernel ℓ K)
    (m : Fin (Nat.choose (d + p) p)) : ∫ ν, K ν * MultiIndex.taylorBasis p ν m =
      if m = ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ then 1 else 0 := by
  by_cases hm : m = ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩
  · subst hm; simp [hK.isMvKernel.integral_eq_one]
  · simp only [hm, ↓reduceIte]
    rw [mul_taylorBasis_eq_div, integral_div, hK.integral_mul_monomial_eq_zero
      (nonzero_degree_of_ne_zero hm)
      ((Nat.add_le_add_right (MultiIndex.equivLexDegreeLe d p m).2 1).trans hpℓ), zero_div]

private lemma smul_taylorBasis_eq_sum {p : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) : K ν • MultiIndex.taylorBasis p ν =
      ∑ m : Fin (Nat.choose (d + p) p),
        (K ν * MultiIndex.taylorBasis p ν m) • EuclideanSpace.single m (1 : ℝ) := by
  ext j; simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single j (fun _ _ hm ↦ by simp [hm.symm]) (by simp)]; simp

/-- Integrability of `K ν • MultiIndex.taylorBasis p ν` for kernels of order $\ell \ge p + 1$. -/
theorem IsOrderKernel.integrable_smul_taylorBasis {p ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hpℓ : p + 1 ≤ ℓ) (hK : IsOrderKernel ℓ K) :
    Integrable (fun ν ↦ K ν • MultiIndex.taylorBasis p ν) volume :=
  (funext (smul_taylorBasis_eq_sum K)) ▸ integrable_finsetSum _ fun m _ ↦
    (hK.integrable_mul_taylorBasis_apply hpℓ m).smul_const _

/-- For a kernel $K$ of order $\ell \ge p + 1$, $\int K(\nu) Q_p(\nu)\,d\nu = e_0$. -/
theorem IsOrderKernel.integral_taylorBasis {p ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hpℓ : p + 1 ≤ ℓ) (hK : IsOrderKernel ℓ K) :
    ∫ ν, K ν • MultiIndex.taylorBasis p ν =
      EuclideanSpace.single ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ 1 := by
  rw [funext (smul_taylorBasis_eq_sum K), integral_finsetSum _ fun m _ ↦
    (hK.integrable_mul_taylorBasis_apply hpℓ m).smul_const _]
  simp_rw [integral_smul_const, hK.integral_mul_taylorBasis_apply hpℓ]
  rw [Finset.sum_eq_single ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩
    (fun _ _ hm ↦ by simp [hm]) (by simp)]; simp

/-- Any origin-symmetric (`K (-ν) = K ν`) multivariate kernel with integrable degree-$1$ monomial
moments is a kernel of order $2$. -/
theorem isOrderKernel_two_of_even {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMvKernel K) (heven : ∀ ν, K (-ν) = K ν) (hK1 : ∀ α : MultiIndex d, α.degree = 1 →
      Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume) : IsOrderKernel 2 K := by
  refine ⟨hK, fun α h1 hle ↦ ⟨hK1 α (by omega), ?_⟩⟩
  have hneg : ∫ ν, K ν * MultiIndex.monomial ν.ofLp α =
      -(∫ ν, K ν * MultiIndex.monomial ν.ofLp α) := by
    nth_rw 1 [← integral_neg_eq_self (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume]
    rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    simp only [heven, show (-ν).ofLp = (-1 : ℝ) • ν.ofLp from by ext; simp,
      MultiIndex.monomial_smul, show α.degree = 1 by omega, pow_one, neg_one_mul, mul_neg]
  linarith

end OrderKernelDef

/-! ### 2. Kernel Norms, Moments, and Rescaled Local Polynomial Quantities -/

section KernelMomentsAndRescaling

/-- The $L^t$-type integral $R_t(K) := \int_{\mathbb{R}^d} |K(\nu)|^t\, d\nu$. -/
noncomputable def kernelAbsPowIntegral (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, |K ν| ^ t

/-- Definitional equality for `ProbabilityTheory.kernelAbsPowIntegral`. -/
theorem kernelAbsPowIntegral_def (t : ℝ) :
    kernelAbsPowIntegral (d := d) t = fun K ↦ ∫ ν, |K ν| ^ t := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelAbsPowIntegral`. -/
@[simp, grind =] theorem kernelAbsPowIntegral_apply (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelAbsPowIntegral t K = ∫ ν, |K ν| ^ t := by rfl

/-- `ProbabilityTheory.kernelAbsPowIntegral` is everywhere nonnegative. -/
theorem kernelAbsPowIntegral_nonneg (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelAbsPowIntegral t K := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) t

/-- The squared $L^2$ norm $R_2(K) := \int_{\mathbb{R}^d} K(\nu)^2\, d\nu$ of a kernel $K$. -/
noncomputable def kernelSqNorm (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ ν, K ν ^ 2

/-- Definitional equality for `ProbabilityTheory.kernelSqNorm`. -/
theorem kernelSqNorm_def : kernelSqNorm (d := d) = fun K ↦ ∫ ν, K ν ^ 2 := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelSqNorm`. -/
@[simp, grind =] theorem kernelSqNorm_apply (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelSqNorm K = ∫ ν, K ν ^ 2 := by rfl

/-- `ProbabilityTheory.kernelSqNorm` is everywhere nonnegative. -/
theorem kernelSqNorm_nonneg (K : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ kernelSqNorm K :=
  integral_nonneg fun ν ↦ sq_nonneg (K ν)

/-- At $t = 2$, `ProbabilityTheory.kernelAbsPowIntegral 2 K` equals `kernelSqNorm K`. -/
theorem kernelAbsPowIntegral_two_eq_kernelSqNorm (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelAbsPowIntegral 2 K = kernelSqNorm K := by simp

/-- The kernel Taylor moment vector $u(K) := \int_{\mathbb{R}^d} K(\nu) Q_p(\nu)\, d\nu$. -/
noncomputable def kernelMomentVec (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) := ∫ ν, K ν • MultiIndex.taylorBasis p ν

/-- Definitional equality for `ProbabilityTheory.kernelMomentVec`. -/
theorem kernelMomentVec_def (p : ℕ) : kernelMomentVec (d := d) p =
    fun K ↦ ∫ ν, K ν • MultiIndex.taylorBasis p ν := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelMomentVec`. -/
@[simp, grind =] theorem kernelMomentVec_apply (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelMomentVec p K = ∫ ν, K ν • MultiIndex.taylorBasis p ν := by rfl

/-- Coordinatewise integral identity for `ProbabilityTheory.kernelMomentVec`. -/
theorem kernelMomentVec_apply_coord (p : ℕ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable (fun ν ↦ K ν • MultiIndex.taylorBasis p ν) volume)
    (m : Fin (Nat.choose (d + p) p)) :
    kernelMomentVec p K m = ∫ ν, K ν * MultiIndex.taylorBasis p ν m := by
  simpa [kernelMomentVec_apply] using ((PiLp.proj (𝕜 := ℝ) 2 _ m).integral_comp_comm hK).symm

/-- For a kernel $K$ of order $\ell \ge p + 1$, `kernelMomentVec p K` equals $e_0$. -/
theorem IsOrderKernel.kernelMomentVec_eq_single_zero {p ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hpℓ : p + 1 ≤ ℓ) (hK : IsOrderKernel ℓ K) :
    kernelMomentVec p K = EuclideanSpace.single ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ 1 :=
  (kernelMomentVec_apply p K).trans (hK.integral_taylorBasis hpℓ)

/-- The kernel Gram matrix $s_t(K)_{i,j} := \int K(\nu)^t Q_p(\nu)_i Q_p(\nu)_j\, d\nu$. -/
noncomputable def orderKernelGramMatrix (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin (Nat.choose (d + p) p)) (Fin (Nat.choose (d + p) p)) ℝ :=
  Matrix.of fun i j ↦ ∫ ν, K ν ^ t * MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j

/-- Definitional equality for `ProbabilityTheory.orderKernelGramMatrix`. -/
theorem orderKernelGramMatrix_def (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    orderKernelGramMatrix p t K = Matrix.of fun i j ↦
      ∫ ν, K ν ^ t * MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j := by rfl

/-- Entrywise evaluation formula for `ProbabilityTheory.orderKernelGramMatrix`. -/
@[grind =] theorem orderKernelGramMatrix_apply (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin (Nat.choose (d + p) p)) : orderKernelGramMatrix p t K i j =
      ∫ ν, K ν ^ t * MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j := by rfl

/-- Symmetry of `ProbabilityTheory.orderKernelGramMatrix`. -/
theorem orderKernelGramMatrix_symm (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    (orderKernelGramMatrix p t K).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, orderKernelGramMatrix_apply]
  exact integral_congr_ae (ae_of_all _ fun ν ↦ by ring)

private lemma sum_mul_basis_sq {n : ℕ} (c : ℝ) (x b : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, x i * (c * b i * b j * x j)) =
      c * (∑ i : Fin n, x i * b i) ^ 2 := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `orderKernelGramMatrix` when entries are integrable and
`0 ≤ K ν ^ t` everywhere. -/
theorem orderKernelGramMatrix_posSemidef (p t : ℕ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : ∀ i j : Fin (Nat.choose (d + p) p), Integrable (fun ν ↦ K ν ^ t *
      MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j) volume)
    (hKt : ∀ ν, 0 ≤ K ν ^ t) : (orderKernelGramMatrix p t K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (orderKernelGramMatrix_symm p t K), fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, orderKernelGramMatrix_apply]
  have hmul (i) : x i * ∑ j, (∫ ν, K ν ^ t * MultiIndex.taylorBasis p ν i *
        MultiIndex.taylorBasis p ν j) * x j = ∫ ν, ∑ j, x i * (K ν ^ t *
          MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j * x j) := by
    simp_rw [Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ ((hInt i j).mul_const (x j)).const_mul (x i)]
  simp_rw [hmul, ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hInt i j).mul_const (x j)).const_mul (x i)]
  refine integral_nonneg fun ν ↦ ?_
  rw [sum_mul_basis_sq (K ν ^ t) x (fun i ↦ MultiIndex.taylorBasis p ν i)]
  exact mul_nonneg (hKt ν) (sq_nonneg _)

/-- Positive semidefiniteness of `orderKernelGramMatrix p t K` for nonnegative kernels
$K \ge 0$. -/
theorem orderKernelGramMatrix_posSemidef_of_nonneg (p t : ℕ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : ∀ i j : Fin (Nat.choose (d + p) p), Integrable (fun ν ↦ K ν ^ t *
      MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j) volume)
    (hK : ∀ ν, 0 ≤ K ν) : (orderKernelGramMatrix p t K).PosSemidef :=
  orderKernelGramMatrix_posSemidef p t hInt fun ν ↦ pow_nonneg (hK ν) t

/-- Positive semidefiniteness of `orderKernelGramMatrix p t K` for even exponents $t$. -/
theorem orderKernelGramMatrix_posSemidef_of_even {p t : ℕ} (ht : Even t)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hInt : ∀ i j : Fin (Nat.choose (d + p) p), Integrable
      (fun ν ↦ K ν ^ t * MultiIndex.taylorBasis p ν i * MultiIndex.taylorBasis p ν j) volume) :
    (orderKernelGramMatrix p t K).PosSemidef :=
  orderKernelGramMatrix_posSemidef p t hInt fun ν ↦ ht.pow_nonneg (K ν)

/-- The $\ell_q$ radial moment $\int_{\mathbb{R}^d} K(\nu) \|\nu\|_q^\beta\, d\nu$. -/
noncomputable def kernelLpMoment (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, K ν * Convex.lpNorm q ν ^ β

/-- Definitional equality for `ProbabilityTheory.kernelLpMoment`. -/
theorem kernelLpMoment_def (β : ℝ) (q : ℝ≥0∞) :
    kernelLpMoment (d := d) β q = fun K ↦ ∫ ν, K ν * Convex.lpNorm q ν ^ β := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelLpMoment`. -/
@[simp, grind =] theorem kernelLpMoment_apply (β : ℝ) (q : ℝ≥0∞)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelLpMoment β q K = ∫ ν, K ν * Convex.lpNorm q ν ^ β := by rfl

/-- The coordinatewise power moment $\int K(\nu) \sum_r |\nu_r|^\beta\, d\nu$. -/
noncomputable def kernelCoordPowMoment (β : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, K ν * ∑ r : Fin d, |ν r| ^ β

/-- Definitional equality for `ProbabilityTheory.kernelCoordPowMoment`. -/
theorem kernelCoordPowMoment_def (β : ℝ) :
    kernelCoordPowMoment (d := d) β = fun K ↦ ∫ ν, K ν * ∑ r : Fin d, |ν r| ^ β := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelCoordPowMoment`. -/
@[simp, grind =] theorem kernelCoordPowMoment_apply (β : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelCoordPowMoment β K = ∫ ν, K ν * ∑ r : Fin d, |ν r| ^ β := by rfl

/-- The mixed absolute Hölder moment $\int |K(\nu)| \|\nu\|_1^k \|\nu\|_q^{\beta - k}\, d\nu$
with $k = \lceil \beta \rceil - 1$. -/
noncomputable def kernelAbsLpMoment (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, |K ν| * Convex.lpNorm 1 ν ^ Real.holderOrder β *
    Convex.lpNorm q ν ^ (β - (Real.holderOrder β : ℝ))

/-- Definitional equality for `ProbabilityTheory.kernelAbsLpMoment`. -/
theorem kernelAbsLpMoment_def (β : ℝ) (q : ℝ≥0∞) : kernelAbsLpMoment (d := d) β q =
    fun K ↦ ∫ ν, |K ν| * Convex.lpNorm 1 ν ^ Real.holderOrder β *
      Convex.lpNorm q ν ^ (β - (Real.holderOrder β : ℝ)) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelAbsLpMoment`. -/
@[simp, grind =] theorem kernelAbsLpMoment_apply (β : ℝ) (q : ℝ≥0∞)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) : kernelAbsLpMoment β q K =
      ∫ ν, |K ν| * (∑ r : Fin d, |ν.ofLp r|) ^ Real.holderOrder β *
        Convex.lpNorm q ν ^ (β - (Real.holderOrder β : ℝ)) := by
  simp only [kernelAbsLpMoment_def, Convex.lpNorm_one_eq]

/-- `ProbabilityTheory.kernelAbsLpMoment` is everywhere nonnegative. -/
theorem kernelAbsLpMoment_nonneg (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelAbsLpMoment β q K := integral_nonneg fun ν ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
  (pow_nonneg (Convex.lpNorm_nonneg 1 ν) _)) (Real.rpow_nonneg (Convex.lpNorm_nonneg q ν) _)

/-- The absolute radial $\ell_q$-norm moment $\int |K(\nu)| \|\nu\|_q^\beta\, d\nu$. -/
noncomputable def kernelRadialNormMoment (β : ℝ) (q : ℝ≥0∞)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ ν, |K ν| * Convex.lpNorm q ν ^ β

/-- Definitional equality for `ProbabilityTheory.kernelRadialNormMoment`. -/
theorem kernelRadialNormMoment_def (β : ℝ) (q : ℝ≥0∞) :
    kernelRadialNormMoment (d := d) β q = fun K ↦ ∫ ν, |K ν| * Convex.lpNorm q ν ^ β := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.kernelRadialNormMoment`. -/
@[simp, grind =] theorem kernelRadialNormMoment_apply (β : ℝ) (q : ℝ≥0∞)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelRadialNormMoment β q K = ∫ ν, |K ν| * Convex.lpNorm q ν ^ β := by rfl

/-- `ProbabilityTheory.kernelRadialNormMoment` is everywhere nonnegative. -/
theorem kernelRadialNormMoment_nonneg (β : ℝ) (q : ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelRadialNormMoment β q K := integral_nonneg fun ν ↦
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Convex.lpNorm_nonneg q ν) _)

/-- Bandwidth-rescaled multivariate kernel $K_h(u) := h^{-d} K(h^{-1} u)$. -/
noncomputable def scaledMvKernel (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ := h ^ (-(d : ℤ)) * K (h⁻¹ • u)

/-- Definitional equality for `ProbabilityTheory.scaledMvKernel`. -/
theorem scaledMvKernel_def (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledMvKernel h K = fun u ↦ h ^ (-(d : ℤ)) * K (h⁻¹ • u) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.scaledMvKernel`. -/
@[simp, grind =] theorem scaledMvKernel_apply (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : scaledMvKernel h K u = (h ^ d)⁻¹ * K (h⁻¹ • u) := by
  simp [scaledMvKernel_def]

/-- Borel measurability of `scaledMvKernel h K` for measurable $K$. -/
theorem measurable_scaledMvKernel {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    (h : ℝ) : Measurable (scaledMvKernel h K) :=
  measurable_const.mul (hK.comp (measurable_id.const_smul h⁻¹))

/-- Lebesgue integrability of `scaledMvKernel h K` for integrable $K$ and $h \ne 0$. -/
theorem integrable_scaledMvKernel {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K volume)
    {h : ℝ} (hh : h ≠ 0) : Integrable (scaledMvKernel h K) volume :=
  (hK.comp_smul (inv_ne_zero hh)).const_mul _

private lemma zpow_neg_natCast_mul_pow_eq_one (d : ℕ) {h : ℝ} (hh : h ≠ 0) :
    h ^ (-(d : ℤ)) * ((h⁻¹ ^ d)⁻¹) = 1 := by
  rw [zpow_neg, zpow_natCast, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero d hh)]

/-- Haar scaling identity for `scaledMvKernel`: $\int K_h(u)\, du = \int K(\nu)\, d\nu$. -/
theorem integral_scaledMvKernel (K : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ u, scaledMvKernel h K u = ∫ ν, K ν := by
  simp only [scaledMvKernel_def, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume K h⁻¹ (hR := inv_nonneg.mpr hh.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    zpow_neg_natCast_mul_pow_eq_one d hh.ne', one_mul]

/-- Change-of-variables identity for `scaledMvKernel` against a vector-valued function $g$. -/
theorem integral_scaledMvKernel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → F)
    {h : ℝ} (hh : 0 < h) : ∫ u, scaledMvKernel h K u • g u = ∫ ν, K ν • g (h • ν) := by
  rw [show (fun u ↦ scaledMvKernel h K u • g u) = fun u ↦ h ^ (-(d : ℤ)) • ((fun ν ↦ K ν •
      g (h • ν)) (h⁻¹ • u)) from funext fun u ↦ by
        simp only [scaledMvKernel_def, smul_inv_smul₀ hh.ne', smul_smul], integral_smul,
    Measure.integral_comp_smul_of_nonneg volume (fun ν ↦ K ν • g (h • ν)) h⁻¹
      (hR := inv_nonneg.mpr hh.le),
    finrank_euclideanSpace_fin, smul_smul, zpow_neg_natCast_mul_pow_eq_one d hh.ne', one_smul]

/-- Change-of-variables identity for `scaledMvKernel` against a real-valued function $g$. -/
theorem integral_scaledMvKernel_mul (K g : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ u, scaledMvKernel h K u * g u = ∫ ν, K ν * g (h • ν) := by
  simpa only [smul_eq_mul] using integral_scaledMvKernel_smul K g hh

/-- Bandwidth rescaling with $h > 0$ preserves `IsMvKernel`. -/
theorem IsMvKernel.scaledMvKernel {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsMvKernel K)
    {h : ℝ} (hh : 0 < h) : IsMvKernel (ProbabilityTheory.scaledMvKernel h K) :=
  ⟨measurable_scaledMvKernel hK.measurable h, integrable_scaledMvKernel hK.integrable hh.ne',
    (integral_scaledMvKernel K hh).trans hK.integral_eq_one⟩

/-- Bandwidth rescaling with $h > 0$ preserves `IsOrderKernel ℓ`. -/
theorem IsOrderKernel.scaledMvKernel {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsOrderKernel ℓ K) {h : ℝ} (hh : 0 < h) :
    IsOrderKernel ℓ (ProbabilityTheory.scaledMvKernel h K) := by
  refine ⟨hK.isMvKernel.scaledMvKernel hh, fun α h1 hle ↦ ⟨?_, ?_⟩⟩
  · have h_eq : (fun u ↦ ProbabilityTheory.scaledMvKernel h K u * MultiIndex.monomial u.ofLp α) =
        fun u ↦ (h ^ (-(d : ℤ)) * h ^ α.degree) * ((fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α)
          (h⁻¹ • u)) := funext fun u ↦ by
      rw [scaledMvKernel_def, show u.ofLp = h • (h⁻¹ • u).ofLp from by
        rw [← WithLp.ofLp_smul, smul_inv_smul₀ hh.ne'], MultiIndex.monomial_smul]; ring
    exact h_eq ▸ ((hK.integrable_mul_monomial h1 hle).comp_smul (inv_ne_zero hh.ne')).const_mul _
  · rw [integral_scaledMvKernel_mul K (fun u ↦ MultiIndex.monomial u.ofLp α) hh,
      show (fun ν ↦ K ν * MultiIndex.monomial (h • ν).ofLp α) = fun ν ↦ h ^ α.degree *
        (K ν * MultiIndex.monomial ν.ofLp α) from funext fun ν ↦ by
        rw [WithLp.ofLp_smul, MultiIndex.monomial_smul]; ring,
      integral_const_mul, hK.integral_mul_monomial_eq_zero h1 hle, mul_zero]

/-- Rescaling identity for the squared $L^2$ norm: $R_2(K_h) = h^{-d} R_2(K)$ for $h > 0$. -/
theorem kernelSqNorm_scaledMvKernel (K : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) :
    kernelSqNorm (scaledMvKernel h K) = h ^ (-(d : ℤ)) * kernelSqNorm K := by
  rw [kernelSqNorm_apply, kernelSqNorm_apply, show (fun u ↦ scaledMvKernel h K u ^ 2) =
      fun u ↦ h ^ (-(d : ℤ)) * (h ^ (-(d : ℤ)) * (fun ν ↦ K ν ^ 2) (h⁻¹ • u)) from
      funext fun u ↦ by simp only [scaledMvKernel_def]; ring, integral_const_mul,
    integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun ν ↦ K ν ^ 2) h⁻¹
      (hR := inv_nonneg.mpr hh.le), finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1; rw [← mul_assoc, zpow_neg_natCast_mul_pow_eq_one d hh.ne', one_mul]

/-- Bandwidth-rescaled Taylor basis vector $Q_h(u) := Q_p(h^{-1} u)$. -/
noncomputable def scaledTaylorBasis (p : ℕ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) := MultiIndex.taylorBasis p (h⁻¹ • u)

/-- Definitional equality for `ProbabilityTheory.scaledTaylorBasis`. -/
theorem scaledTaylorBasis_def (p : ℕ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    scaledTaylorBasis p h u = MultiIndex.taylorBasis p (h⁻¹ • u) := by rfl

/-- Coordinate evaluation formula for `ProbabilityTheory.scaledTaylorBasis`. -/
@[grind =] theorem scaledTaylorBasis_apply (p : ℕ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (m : Fin (Nat.choose (d + p) p)) :
    scaledTaylorBasis p h u m = MultiIndex.taylorBasis p (h⁻¹ • u) m := by rfl

/-- Bandwidth-rescaled kernel-weighted basis vector $\iota_h(u) := K_h(u) Q_h(u)$. -/
noncomputable def kernelWeightedBasis (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) :=
  scaledMvKernel h K u • scaledTaylorBasis p h u

/-- Definitional equality for `ProbabilityTheory.kernelWeightedBasis`. -/
theorem kernelWeightedBasis_def (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    kernelWeightedBasis p K h u = scaledMvKernel h K u • scaledTaylorBasis p h u := by rfl

/-- Coordinate evaluation formula for `ProbabilityTheory.kernelWeightedBasis`. -/
@[grind =] theorem kernelWeightedBasis_apply (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) (m : Fin (Nat.choose (d + p) p)) :
    kernelWeightedBasis p K h u m = scaledMvKernel h K u * scaledTaylorBasis p h u m := by rfl

/-- Change-of-variables identity: $\int \iota_h(u)\, du = u(K)$ for $h > 0$. -/
theorem integral_kernelWeightedBasis (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) : ∫ u, kernelWeightedBasis p K h u = kernelMomentVec p K := by
  simpa only [kernelWeightedBasis_def, scaledTaylorBasis_def, inv_smul_smul₀ hh.ne',
    kernelMomentVec_apply] using
      integral_scaledMvKernel_smul K (fun u ↦ MultiIndex.taylorBasis p (h⁻¹ • u)) hh

/-- Bandwidth-rescaled kernel-weighted Gram matrix
$\pi_h^{(t)}(u) := K_h(u)^t Q_h(u) Q_h(u)^\top$. -/
noncomputable def kernelWeightedGram (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (Nat.choose (d + p) p)) (Fin (Nat.choose (d + p) p)) ℝ :=
  scaledMvKernel h K u ^ t •
    Matrix.of fun i j ↦ scaledTaylorBasis p h u i * scaledTaylorBasis p h u j

/-- Definitional equality for `ProbabilityTheory.kernelWeightedGram`. -/
theorem kernelWeightedGram_def (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : kernelWeightedGram p t K h u = scaledMvKernel h K u ^ t •
      Matrix.of fun i j ↦ scaledTaylorBasis p h u i * scaledTaylorBasis p h u j := by rfl

/-- Entrywise evaluation formula for `ProbabilityTheory.kernelWeightedGram`. -/
@[grind =] theorem kernelWeightedGram_apply (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i j : Fin (Nat.choose (d + p) p)) :
    kernelWeightedGram p t K h u i j =
      scaledMvKernel h K u ^ t * (scaledTaylorBasis p h u i * scaledTaylorBasis p h u j) := by rfl

/-- Symmetry of `ProbabilityTheory.kernelWeightedGram`. -/
theorem kernelWeightedGram_symm (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : (kernelWeightedGram p t K h u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, kernelWeightedGram_apply, mul_comm]

/-- Positive semidefiniteness of `kernelWeightedGram` whenever `0 ≤ scaledMvKernel h K u ^ t`. -/
theorem kernelWeightedGram_posSemidef (p t : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) (hKt : 0 ≤ scaledMvKernel h K u ^ t) :
    (kernelWeightedGram p t K h u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [kernelWeightedGram_apply, mul_comm], fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, kernelWeightedGram_apply, Finset.mul_sum]
  simp_rw [← mul_assoc (scaledMvKernel h K u ^ t), sum_mul_basis_sq]
  exact mul_nonneg hKt (sq_nonneg _)

/-- Positive semidefiniteness of `kernelWeightedGram p t K h u` for $K \ge 0$ and $h \ge 0$. -/
theorem kernelWeightedGram_posSemidef_of_nonneg (p t : ℕ) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ ν, 0 ≤ K ν) {h : ℝ} (hh : 0 ≤ h) (u : EuclideanSpace ℝ (Fin d)) :
    (kernelWeightedGram p t K h u).PosSemidef := kernelWeightedGram_posSemidef p t K h u
  (pow_nonneg (by rw [scaledMvKernel_def]; exact mul_nonneg (zpow_nonneg hh _) (hK _)) t)

/-- Positive semidefiniteness of `kernelWeightedGram p t K h u` for even exponents $t$. -/
theorem kernelWeightedGram_posSemidef_of_even {p t : ℕ} (ht : Even t)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (kernelWeightedGram p t K h u).PosSemidef :=
  kernelWeightedGram_posSemidef p t K h u (ht.pow_nonneg _)

/-- Entrywise integral of `kernelWeightedGram p 1 K h u` equals `orderKernelGramMatrix p 1 K`. -/
theorem integral_kernelWeightedGram_one_apply (p : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (i j : Fin (Nat.choose (d + p) p)) :
    ∫ u, kernelWeightedGram p 1 K h u i j = orderKernelGramMatrix p 1 K i j := by
  simp_rw [kernelWeightedGram_apply, pow_one, scaledTaylorBasis_apply]
  rw [integral_scaledMvKernel_mul K _ hh]
  simp only [inv_smul_smul₀ hh.ne', pow_one, mul_assoc, orderKernelGramMatrix_apply]

end KernelMomentsAndRescaling

/-! ### 3. Local Polynomial Remainder Bias Function `localPolyBias` -/

section LocalPolyBias

/-- Rescaled local polynomial Taylor remainder bias functional $h^{-\beta^*} B(f)(x_0)$. -/
noncomputable def localPolyBias (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h βstar : ℝ) : ℝ :=
  if Real.holderOrder βstar = 0 then h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀)
  else h ^ ((Real.holderOrder βstar : ℝ) - βstar) *
    ∑ α ∈ MultiIndex.degreeEqFinset d (Real.holderOrder βstar),
      ((Real.holderOrder βstar : ℝ) / (α.factorial : ℝ)) *
        ∫ ν, K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (Real.holderOrder βstar - 1) * (MultiIndex.partialDerivAlpha α f
            (x₀ + (t * h) • ν) - MultiIndex.partialDerivAlpha α f x₀)

/-- Definitional equality for `ProbabilityTheory.localPolyBias`. -/
theorem localPolyBias_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h βstar : ℝ) : localPolyBias f x₀ K h βstar =
      if Real.holderOrder βstar = 0 then h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀)
      else h ^ ((Real.holderOrder βstar : ℝ) - βstar) * ∑ α ∈ MultiIndex.degreeEqFinset d
        (Real.holderOrder βstar), ((Real.holderOrder βstar : ℝ) / (α.factorial : ℝ)) * ∫ ν,
          K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, (1 - t) ^
            (Real.holderOrder βstar - 1) * (MultiIndex.partialDerivAlpha α f (x₀ + (t * h) • ν) -
              MultiIndex.partialDerivAlpha α f x₀) := by rfl

/-- Evaluation formula for `ProbabilityTheory.localPolyBias`. -/
@[simp, grind =] theorem localPolyBias_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h βstar : ℝ) :
    localPolyBias f x₀ K h βstar =
      if Real.holderOrder βstar = 0 then h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀)
      else h ^ ((Real.holderOrder βstar : ℝ) - βstar) * ∑ α ∈ MultiIndex.degreeEqFinset d
        (Real.holderOrder βstar), ((Real.holderOrder βstar : ℝ) / (α.factorial : ℝ)) * ∫ ν,
          K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, (1 - t) ^
            (Real.holderOrder βstar - 1) * (MultiIndex.partialDerivAlpha α f (x₀ + (t * h) • ν) -
              MultiIndex.partialDerivAlpha α f x₀) := by rfl

/-- Evaluation of `localPolyBias` when `Real.holderOrder βstar = 0`. -/
theorem localPolyBias_of_holderOrder_eq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) {h βstar : ℝ}
    (hk : Real.holderOrder βstar = 0) : localPolyBias f x₀ K h βstar =
      h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀) := by simp [localPolyBias_apply, hk]

/-- Evaluation of `localPolyBias` when `Real.holderOrder βstar ≠ 0`. -/
theorem localPolyBias_of_holderOrder_ne_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) {h βstar : ℝ}
    (hk : Real.holderOrder βstar ≠ 0) : localPolyBias f x₀ K h βstar =
      h ^ ((Real.holderOrder βstar : ℝ) - βstar) * ∑ α ∈ MultiIndex.degreeEqFinset d
        (Real.holderOrder βstar), ((Real.holderOrder βstar : ℝ) / (α.factorial : ℝ)) * ∫ ν,
          K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, (1 - t) ^
            (Real.holderOrder βstar - 1) * (MultiIndex.partialDerivAlpha α f (x₀ + (t * h) • ν) -
              MultiIndex.partialDerivAlpha α f x₀) := by simp [localPolyBias_apply, hk]

private lemma lpNorm_smul_sub_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (x₀ ν : EuclideanSpace ℝ (Fin d))
    (hν : Convex.lpNorm q ν ≤ 1) {t h : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : 0 < h) :
    Convex.lpNorm q ((x₀ + (t * h) • ν) - x₀) ≤ h := by
  rw [add_sub_cancel_left, Convex.lpNorm_smul hq, abs_of_nonneg (mul_nonneg ht0 hh.le)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ht1 hh.le) hν (Convex.lpNorm_nonneg q ν)
    (mul_nonneg zero_le_one hh.le)).trans_eq (by ring)

private lemma integrable_and_abs_integral_le_of_support {q : ℝ≥0∞} (hq : 1 ≤ q)
    {K g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hK_int : Integrable K volume)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hg_cont : ContinuousOn g {ν | Convex.lpNorm q ν ≤ 1})
    (hg_bd : ∀ ν, Convex.lpNorm q ν ≤ 1 → |g ν| ≤ C) :
    Integrable (fun ν ↦ K ν * g ν) volume ∧ |∫ ν, K ν * g ν| ≤ C * kernelAbsPowIntegral 1 K := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {ν | Convex.lpNorm q ν ≤ 1}
  have hB₁ : MeasurableSet B₁ := have : Fact (1 ≤ q) := ⟨hq⟩; (isClosed_Iic.preimage
    (continuous_norm.comp ((PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp 2 _)))
    ).measurableSet
  have h_eq : (fun ν ↦ K ν * g ν) = fun ν ↦ K ν * B₁.indicator g ν := funext fun ν ↦ by
    by_cases hν : ν ∈ B₁
    · rw [Set.indicator_of_mem hν]
    · rw [Set.indicator_of_notMem hν, hK_supp ν hν, zero_mul, zero_mul]
  have h_pt (ν) : ‖K ν * g ν‖ ≤ C * |K ν| := by
    rw [Real.norm_eq_abs, abs_mul]; by_cases hν : ν ∈ B₁
    · exact (mul_le_mul_of_nonneg_left (hg_bd ν hν) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · rw [hK_supp ν hν, abs_zero, zero_mul]; exact mul_nonneg hC le_rfl
  have h_main : Integrable (fun ν ↦ K ν * g ν) volume := (hK_int.abs.const_mul C).mono' (h_eq ▸
    hK_int.aestronglyMeasurable.mul ((aestronglyMeasurable_indicator_iff hB₁).mpr
      (hg_cont.aestronglyMeasurable hB₁))) (ae_of_all _ h_pt)
  refine ⟨h_main, (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    ((integral_mono h_main.norm (hK_int.abs.const_mul C) h_pt).trans_eq ?_))⟩
  simp [integral_const_mul, kernelAbsPowIntegral_apply]

private noncomputable def remTermCore (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (α : MultiIndex d) : EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦
  K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) *
    (MultiIndex.partialDerivAlpha α f (x₀ + (t * h) • ν) - MultiIndex.partialDerivAlpha α f x₀)

private lemma integrable_remTerm {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h βstar L : ℝ}
    {q : ℝ≥0∞} (hk : 1 ≤ k) (hsub : 0 ≤ βstar - (k : ℝ)) (hL : 0 ≤ L) (hh : 0 < h)
    (hq : 1 ≤ q) (hK_int : Integrable K volume)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (k : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = k → ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
      |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f x₀| ≤
        L * Convex.lpNorm q (x - x₀) ^ (βstar - (k : ℝ))) {α : MultiIndex d} (hα : α.degree = k) :
    Integrable (remTermCore k f x₀ K h α) volume ∧ |∫ ν, remTermCore k f x₀ K h α ν| ≤
      (L * h ^ (βstar - (k : ℝ)) / (k : ℝ)) * kernelAbsPowIntegral 1 K := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {ν | Convex.lpNorm q ν ≤ 1}
  let bound : ℝ := L * h ^ (βstar - (k : ℝ))
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun ν t ↦ (1 - t) ^ (k - 1) *
    (MultiIndex.partialDerivAlpha α f (x₀ + (t * h) • ν) - MultiIndex.partialDerivAlpha α f x₀)
  have hF_c (ν) (hν : ν ∈ B₁) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousAt (MultiIndex.partialDerivAlpha α f) (x₀ + (t * h) • ν) :=
    (MultiIndex.ContDiffAt.partialDerivAlpha (hf_cd _ (lpNorm_smul_sub_add_le hq x₀ ν hν ht.1
      ht.2 hh)) α (by rw [hα, zero_add])).continuousAt
  have hF_t (ν) (hν : ν ∈ B₁) : ContinuousOn (F ν) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    ((Continuous.continuousAt (by fun_prop) : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ (k - 1)) t).mul
      (((hF_c ν hν t ht).comp (f := fun s : ℝ ↦ x₀ + (s * h) • ν) (by fun_prop)).sub
        continuousAt_const)).continuousWithinAt
  have hF_bd (ν) (hν : ν ∈ B₁) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖F ν t‖ ≤ (1 - t) ^ (k - 1) * bound := by
    have hx := lpNorm_smul_sub_add_le hq x₀ ν hν ht.1 ht.2 hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    exact mul_le_mul_of_nonneg_left ((hf_hol α hα _ hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) hx hsub) hL))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have h01 : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 :=
    Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioc_subset_Icc_self
  have hI_c : ContinuousOn (fun ν ↦ ∫ t in (0 : ℝ)..1, F ν t) B₁ := fun ν₀ hν₀ ↦
    intervalIntegral.continuousWithinAt_of_dominated_interval (F := F)
      (bound := fun t ↦ (1 - t) ^ (k - 1) * bound)
      (by filter_upwards [self_mem_nhdsWithin] with ν hν; rw [Set.uIoc_of_le zero_le_one]
          exact ((hF_t ν hν).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (eventually_nhdsWithin_of_forall fun ν hν ↦ ae_of_all _ fun t ht ↦ hF_bd ν hν t (h01 ht))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (ae_of_all _ fun t ht ↦
        (continuousAt_const.mul (((hF_c ν₀ hν₀ t (h01 ht)).comp
          (f := fun ν : EuclideanSpace ℝ (Fin d) ↦ x₀ + (t * h) • ν) (by fun_prop)).sub
          continuousAt_const)).continuousWithinAt)
  have hle : (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * bound) = bound / (k : ℝ) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (· ^ (k - 1)) 1
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow] at h1
    rw [intervalIntegral.integral_mul_const, h1, show ((k - 1 : ℕ) : ℝ) + 1 = k by
      exact_mod_cast Nat.sub_add_cancel hk, one_div, div_eq_mul_inv, mul_comm bound]
  have hres := integrable_and_abs_integral_le_of_support hq (C := bound / (k : ℝ))
    (div_nonneg (mul_nonneg hL (Real.rpow_nonneg hh.le _)) (Nat.cast_nonneg k)) hK_int hK_supp
    ((MultiIndex.contDiff_monomial_euclideanSpace α (n := (0 : ℕ))).continuous.continuousOn.mul
      hI_c) fun ν hν ↦ by
      have hI_bd : |∫ t in (0 : ℝ)..1, F ν t| ≤ bound / (k : ℝ) := by
        rw [← Real.norm_eq_abs, ← hle]
        exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
          (intervalIntegral.integral_mono_on zero_le_one
            ((hF_t ν hν).norm.intervalIntegrable_of_Icc zero_le_one)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (hF_bd ν hν))
      have hmon : |MultiIndex.monomial ν.ofLp α| ≤ 1 := by
        rw [MultiIndex.monomial_def, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _)
            ((Convex.abs_apply_le_lpNorm (zero_lt_one.trans_le hq) ν r).trans hν)
      exact (abs_mul _ _).trans_le ((mul_le_mul hmon hI_bd (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  exact (show remTermCore k f x₀ K h α = fun ν ↦
      K ν * (MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, F ν t) from
      funext fun ν ↦ by simp only [remTermCore, F, mul_assoc]) ▸ hres

/-- **Hölder remainder bound for `localPolyBias`**:
$|h^{-\beta^*} B(f)(x_0)| \le L d^k R_1(K) / k!$ with $k = \lceil \beta^* \rceil - 1$. -/
theorem abs_localPolyBias_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {h βstar L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < βstar) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hK_int : Integrable K volume) (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (Real.holderOrder βstar : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder βstar →
      ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f x₀| ≤
          L * Convex.lpNorm q (x - x₀) ^ (βstar - (Real.holderOrder βstar : ℝ))) :
    |localPolyBias f x₀ K h βstar| ≤ L * (d : ℝ) ^ Real.holderOrder βstar *
      kernelAbsPowIntegral 1 K / ((Real.holderOrder βstar).factorial : ℝ) := by
  by_cases hk0 : Real.holderOrder βstar = 0
  · rw [localPolyBias_of_holderOrder_eq_zero f x₀ K hk0, hk0, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hh (-βstar))]
    have hx (ν) (hν : Convex.lpNorm q ν ≤ 1) : Convex.lpNorm q ((x₀ + h • ν) - x₀) ≤ h := by
      simpa only [one_mul] using lpNorm_smul_sub_add_le hq x₀ ν hν zero_le_one le_rfl hh
    have hbd := (integrable_and_abs_integral_le_of_support hq (g := fun ν ↦ f (x₀ + h • ν) - f x₀)
      (C := L * h ^ βstar) (mul_nonneg hL (Real.rpow_nonneg hh.le _)) hK_int hK_supp
      (fun ν hν ↦ (((hk0 ▸ hf_cd _ (hx ν hν) : ContDiffAt ℝ (0 : ℕ) f _).continuousAt.comp
        (f := fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + h • u) (by fun_prop)).sub
          continuousAt_const).continuousWithinAt)
      fun ν hν ↦ (show |f (x₀ + h • ν) - f x₀| ≤ L * Convex.lpNorm q ((x₀ + h • ν) - x₀) ^ βstar
        by simpa only [hk0, MultiIndex.partialDerivAlpha_zero, Nat.cast_zero, sub_zero] using
          hf_hol 0 (by rw [MultiIndex.degree_zero, hk0]) _ (hx ν hν)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) (hx ν hν) hβ.le)
          hL)).2
    exact (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hh.le _)).trans_eq (by
      rw [mul_comm L, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hh]; simp)
  · set k : ℕ := Real.holderOrder βstar
    have hterm : ∀ α ∈ MultiIndex.degreeEqFinset d k,
        |((k : ℝ) / (α.factorial : ℝ)) * ∫ ν, remTermCore k f x₀ K h α ν| ≤
          (α.factorial : ℝ)⁻¹ * (L * h ^ (βstar - (k : ℝ)) * kernelAbsPowIntegral 1 K) := by
      intro α hα; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (integrable_remTerm (Nat.pos_of_ne_zero hk0)
        (Real.sub_holderOrder_pos hβ).le hL hh hq hK_int hK_supp hf_cd hf_hol
        (MultiIndex.mem_degreeEqFinset_iff.mp hα)).2 (div_nonneg (Nat.cast_nonneg k)
        (Nat.cast_nonneg _))).trans_eq (by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0; field_simp [hk_ne])
    rw [localPolyBias_of_holderOrder_ne_zero f x₀ K hk0, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hh ((k : ℝ) - βstar))]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)) (Real.rpow_nonneg hh.le _)).trans_eq ?_
    rw [← Finset.sum_mul, MultiIndex.sum_inv_factorial_degreeEq d k, show h ^ ((k : ℝ) - βstar) *
        ((d : ℝ) ^ k / (k.factorial : ℝ) * (L * h ^ (βstar - (k : ℝ)) *
          kernelAbsPowIntegral 1 K)) = (h ^ ((k : ℝ) - βstar) * h ^ (βstar - (k : ℝ))) *
        (L * (d : ℝ) ^ k * kernelAbsPowIntegral 1 K / (k.factorial : ℝ)) by ring,
      ← Real.rpow_add hh, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]

/-- **Taylor integral remainder bridge for order kernels**:
when $K$ has order $\ell \ge k + 1$ ($k = \lceil \beta^* \rceil - 1$) and vanishes outside the
unit $\ell_q$-ball, $h^{-\beta^*} \int K(\nu)(f(x_0 + h\nu) - f(x_0))\, d\nu =
\mathrm{localPolyBias}(f, x_0, K, h, \beta^*)$. -/
theorem integral_mul_sub_eq_localPolyBias {ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {h βstar L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < βstar) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder βstar + 1 ≤ ℓ) (hK_ord : IsOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (Real.holderOrder βstar : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder βstar →
      ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f x₀| ≤
          L * Convex.lpNorm q (x - x₀) ^ (βstar - (Real.holderOrder βstar : ℝ))) :
    h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀) = localPolyBias f x₀ K h βstar := by
  by_cases hk0 : Real.holderOrder βstar = 0
  · rw [localPolyBias_of_holderOrder_eq_zero f x₀ K hk0]
  · set k : ℕ := Real.holderOrder βstar; have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let S_poly := (MultiIndex.degreeLeFinset d k).filter fun α : MultiIndex d ↦ 1 ≤ α.degree
    let pTerm : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ := fun α ν ↦
      ((α.factorial : ℝ)⁻¹ * h ^ α.degree * MultiIndex.partialDerivAlpha α f x₀) *
        (K ν * MultiIndex.monomial ν.ofLp α)
    let rTerm : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ := fun α ν ↦
      ((k : ℝ) / (α.factorial : ℝ) * h ^ k) * remTermCore k f x₀ K h α ν
    have hdeg {α} (hα : α ∈ S_poly) : 1 ≤ α.degree ∧ α.degree + 1 ≤ ℓ :=
      ⟨(Finset.mem_filter.mp hα).2, (Nat.add_le_add_right
        (MultiIndex.mem_degreeLeFinset_iff.mp (Finset.mem_filter.mp hα).1) 1).trans hkℓ⟩
    have hp_int (α) (hα : α ∈ S_poly) : Integrable (pTerm α) volume :=
      (hK_ord.integrable_mul_monomial (hdeg hα).1 (hdeg hα).2).const_mul _
    have hr_int (α) (hα : α ∈ MultiIndex.degreeEqFinset d k) : Integrable (rTerm α) volume :=
      (integrable_remTerm hk_pos (Real.sub_holderOrder_pos hβ).le hL hh hq
        hK_ord.isMvKernel.integrable hK_supp hf_cd hf_hol
        (MultiIndex.mem_degreeEqFinset_iff.mp hα)).1.const_mul _
    have h_pt : (fun ν ↦ K ν * (f (x₀ + h • ν) - f x₀)) = fun ν ↦
        (∑ α ∈ S_poly, pTerm α ν) + ∑ α ∈ MultiIndex.degreeEqFinset d k, rTerm α ν := by
      ext ν; by_cases hν : Convex.lpNorm q ν ≤ 1
      · rw [MultiIndex.taylor_integral_multiIndex_real hk_pos fun t ht ↦ by
          rw [smul_smul]; exact hf_cd _ (lpNorm_smul_sub_add_le hq x₀ ν hν ht.1 ht.2 hh),
          mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun α _ ↦ by
            simp only [pTerm, WithLp.ofLp_smul, MultiIndex.monomial_smul]; ring
        · exact Finset.sum_congr rfl fun α hα ↦ by
            simp only [rTerm, remTermCore, WithLp.ofLp_smul, MultiIndex.monomial_smul,
              MultiIndex.mem_degreeEqFinset_iff.mp hα, smul_smul]; ring
      · simp [pTerm, rTerm, remTermCore, hK_supp ν hν]
    rw [h_pt, integral_add (integrable_finsetSum _ hp_int) (integrable_finsetSum _ hr_int),
      integral_finsetSum _ hp_int, integral_finsetSum _ hr_int, Finset.sum_eq_zero fun α hα ↦ by
        simp only [pTerm, integral_const_mul, hK_ord.integral_mul_monomial_eq_zero (hdeg hα).1
          (hdeg hα).2, mul_zero], zero_add, Finset.sum_congr rfl (fun α _ ↦ show
        (∫ ν, rTerm α ν) = h ^ k * (((k : ℝ) / (α.factorial : ℝ)) *
          ∫ ν, remTermCore k f x₀ K h α ν) by dsimp only [rTerm]; rw [integral_const_mul]; ring),
      ← Finset.mul_sum, ← mul_assoc, localPolyBias_of_holderOrder_ne_zero f x₀ K hk0]
    congr 1; rw [← Real.rpow_natCast h k, ← Real.rpow_add hh, neg_add_eq_sub]

/-- Combining `integral_mul_sub_eq_localPolyBias` and `abs_localPolyBias_le` yields the
$h^{-\beta^*}$ convolution bias estimate for kernels of order $\ell \ge \lceil \beta^* \rceil$. -/
theorem abs_integral_mul_sub_le_of_isOrderKernel {ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {h βstar L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < βstar) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder βstar + 1 ≤ ℓ) (hK_ord : IsOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (Real.holderOrder βstar : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder βstar →
      ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
        |MultiIndex.partialDerivAlpha α f x - MultiIndex.partialDerivAlpha α f x₀| ≤
          L * Convex.lpNorm q (x - x₀) ^ (βstar - (Real.holderOrder βstar : ℝ))) :
    |h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀)| ≤
      L * (d : ℝ) ^ Real.holderOrder βstar * kernelAbsPowIntegral 1 K /
        ((Real.holderOrder βstar).factorial : ℝ) := by
  rw [integral_mul_sub_eq_localPolyBias hβ hL hh hq hkℓ hK_ord hK_supp hf_cd hf_hol]
  exact abs_localPolyBias_le hβ hL hh hq hK_ord.isMvKernel.integrable hK_supp hf_cd hf_hol

end LocalPolyBias

/-! ### 4. Concrete `d = 2` Higher-Order Kernel Witness -/

section Witness2D

private noncomputable def epan1D (u : ℝ) : ℝ := if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0

private lemma epan1D_eq_indicator (u : ℝ) : epan1D u =
    (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦ (3 / 4 : ℝ) * (1 - s ^ 2)) u := by
  simp only [epan1D, Set.indicator_apply, Set.mem_Icc, abs_le]

private lemma integrable_epan1D_mul_pow (m : ℕ) :
    Integrable (fun u : ℝ ↦ epan1D u * u ^ m) volume :=
  (show (fun u : ℝ ↦ epan1D u * u ^ m) = (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦
      (3 / 4 : ℝ) * (1 - s ^ 2) * s ^ m) from funext fun u ↦ by
      rw [epan1D_eq_indicator]; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]) ▸
    (by fun_prop : Continuous fun s : ℝ ↦
      (3 / 4 : ℝ) * (1 - s ^ 2) * s ^ m).integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integral_Icc_neg_one_one (g : ℝ → ℝ) :
    ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator g u = ∫ t in (-1 : ℝ)..1, g t := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma ci_Icc {g : ℝ → ℝ} (hg : Continuous g := by fun_prop) :
    IntervalIntegrable g volume (-1) 1 := hg.intervalIntegrable (-1) 1

private lemma integral_epan1D : ∫ u : ℝ, epan1D u = 1 := by
  rw [funext epan1D_eq_indicator, integral_Icc_neg_one_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ci_Icc) (ci_Icc), intervalIntegral.integral_const,
    integral_pow]; norm_num

private lemma integral_epan1D_sq : ∫ u : ℝ, epan1D u ^ 2 = 3 / 5 := by
  rw [show (fun u : ℝ ↦ epan1D u ^ 2) = (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦
      ((9 / 16 : ℝ) - (9 / 8 : ℝ) * s ^ 2) + (9 / 16 : ℝ) * s ^ 4) from funext fun u ↦ by
      rw [epan1D_eq_indicator]; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]; ring,
    integral_Icc_neg_one_one, intervalIntegral.integral_add (ci_Icc) (ci_Icc),
    intervalIntegral.integral_sub (ci_Icc) (ci_Icc), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]; norm_num

private noncomputable def equivEucTwoProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private lemma measurePreserving_equivEucTwoProd :
    MeasurePreserving equivEucTwoProd volume ((volume : Measure ℝ).prod volume) :=
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  by simpa only [Measure.volume_eq_prod, equivEucTwoProd, MeasurableEquiv.coe_trans] using
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp h1

private lemma integrable_prod2D {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁ volume)
    (h₂ : Integrable g₂ volume) :
    Integrable (fun ν : EuclideanSpace ℝ (Fin 2) ↦ g₁ (ν 0) * g₂ (ν 1)) volume :=
  (measurePreserving_equivEucTwoProd.integrable_comp
    (h₁.mul_prod h₂).aestronglyMeasurable).mpr (h₁.mul_prod h₂)

private lemma integral_prod2D (g₁ g₂ : ℝ → ℝ) :
    ∫ ν : EuclideanSpace ℝ (Fin 2), g₁ (ν 0) * g₂ (ν 1) = (∫ u : ℝ, g₁ u) * (∫ v : ℝ, g₂ v) := by
  change ∫ ν : EuclideanSpace ℝ (Fin 2), (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (equivEucTwoProd ν) = _
  rw [measurePreserving_equivEucTwoProd.integral_comp' (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2),
    integral_prod_mul]

/-- Explicit compactly supported product Epanechnikov kernel in dimension $2$. -/
noncomputable def prodEpanechnikov2D (ν : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
    (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0)

/-- Definitional equality for `ProbabilityTheory.prodEpanechnikov2D`. -/
theorem prodEpanechnikov2D_def : prodEpanechnikov2D = fun ν : EuclideanSpace ℝ (Fin 2) ↦
    (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
      (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.prodEpanechnikov2D`. -/
@[simp, grind =] theorem prodEpanechnikov2D_apply (ν : EuclideanSpace ℝ (Fin 2)) :
    prodEpanechnikov2D ν = (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
      (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0) := by rfl

/-- Borel measurability of `ProbabilityTheory.prodEpanechnikov2D`. -/
theorem measurable_prodEpanechnikov2D : Measurable prodEpanechnikov2D := by
  have hm : Measurable epan1D := (funext epan1D_eq_indicator) ▸
    (by fun_prop : Continuous fun s : ℝ ↦ (3 / 4 : ℝ) * (1 - s ^ 2)).measurable.indicator
      measurableSet_Icc
  exact (hm.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
    (hm.comp (PiLp.continuous_apply 2 _ 1).measurable)

/-- Nonnegativity of `ProbabilityTheory.prodEpanechnikov2D`. -/
theorem prodEpanechnikov2D_nonneg (ν : EuclideanSpace ℝ (Fin 2)) : 0 ≤ prodEpanechnikov2D ν :=
  have hn (u : ℝ) : 0 ≤ epan1D u := by
    rw [epan1D]; split_ifs with hu; exacts [by nlinarith [abs_le.mp hu], le_rfl]
  mul_nonneg (hn (ν 0)) (hn (ν 1))

/-- Compact unit $\ell_\infty$-ball support property of `ProbabilityTheory.prodEpanechnikov2D`. -/
theorem prodEpanechnikov2D_eq_zero_of_lpNorm_top_gt {ν : EuclideanSpace ℝ (Fin 2)}
    (hν : ¬ Convex.lpNorm ⊤ ν ≤ 1) : prodEpanechnikov2D ν = 0 := by
  rw [Convex.lpNorm_top_eq] at hν
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, 1 < |ν i| := by by_contra! hall; exact hν (ciSup_le hall)
  fin_cases i <;> simp [(by simpa using hi : 1 < |ν _|).not_ge]

/-- The 2D product Epanechnikov kernel is a multivariate kernel of order $2$. -/
theorem isOrderKernel_prodEpanechnikov2D : IsOrderKernel 2 prodEpanechnikov2D := by
  have h0 : Integrable epan1D volume := by simpa using integrable_epan1D_mul_pow 0
  refine isOrderKernel_two_of_even ⟨measurable_prodEpanechnikov2D, integrable_prod2D h0 h0,
    (integral_prod2D epan1D epan1D).trans (by rw [integral_epan1D, mul_one])⟩
    (fun ν ↦ by simp) fun α _ ↦ ?_
  rw [show (fun ν : EuclideanSpace ℝ (Fin 2) ↦
      prodEpanechnikov2D ν * MultiIndex.monomial ν.ofLp α) = fun ν ↦ (epan1D (ν 0) * ν 0 ^ α 0) *
      (epan1D (ν 1) * ν 1 ^ α 1) from funext fun ν ↦ by
    rw [MultiIndex.monomial_def, Fin.prod_univ_two]
    change (epan1D (ν 0) * epan1D (ν 1)) * (ν 0 ^ α 0 * ν 1 ^ α 1) = _; ring]
  exact integrable_prod2D (integrable_epan1D_mul_pow (α 0)) (integrable_epan1D_mul_pow (α 1))

/-- Exact squared $L^2$ norm of `prodEpanechnikov2D`: $R_2(K) = (3/5)^2$. -/
theorem kernelSqNorm_prodEpanechnikov2D : kernelSqNorm prodEpanechnikov2D = (3 / 5 : ℝ) ^ 2 := by
  rw [kernelSqNorm_apply, show (fun ν : EuclideanSpace ℝ (Fin 2) ↦ prodEpanechnikov2D ν ^ 2) =
      fun ν ↦ epan1D (ν 0) ^ 2 * epan1D (ν 1) ^ 2 from funext fun ν ↦ mul_pow _ _ _,
    integral_prod2D (fun u ↦ epan1D u ^ 2) (fun v ↦ epan1D v ^ 2), integral_epan1D_sq, sq]

/-- Positivity of `kernelSqNorm prodEpanechnikov2D`. -/
theorem kernelSqNorm_prodEpanechnikov2D_pos : 0 < kernelSqNorm prodEpanechnikov2D := by
  rw [kernelSqNorm_prodEpanechnikov2D]; norm_num

/-- At polynomial degree $p = 1$, `kernelMomentVec 1 prodEpanechnikov2D` equals $e_0$. -/
theorem kernelMomentVec_prodEpanechnikov2D : kernelMomentVec 1 prodEpanechnikov2D =
    EuclideanSpace.single ⟨0, Nat.choose_pos (Nat.le_add_left 1 2)⟩ 1 :=
  isOrderKernel_prodEpanechnikov2D.kernelMomentVec_eq_single_zero (le_refl 2)

end Witness2D

end ProbabilityTheory
