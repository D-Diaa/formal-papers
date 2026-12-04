module

public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.MeasureTheory.Integral.SphereSlice
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Chebyshev–Legendre Tensor-Product Spherical Quadrature on $S^2$

Constructs and verifies the tensor-product Chebyshev–Legendre (CL) spherical quadrature rule on the
Euclidean unit sphere $S^2 \subset \mathbb{R}^3$ built from the $(M + 1)$-point Gauss–Legendre
quadrature rule on $[-1, 1]$ in the polar cosine $\mu \in [-1, 1]$ and the $2(M + 1)$-point
composite midpoint rule on $[0, 2\pi]$ in the azimuthal angle $\theta \in [0, 2\pi)$.

## Main declarations

* **Gauss–Legendre quadrature on `[-1, 1]`**:
  `Quadrature.gaussLegendreNodes`, `Quadrature.gaussLegendreWeights`,
  `Quadrature.gaussLegendreNodes_mem_Ioo`, `Quadrature.gaussLegendreWeights_pos`,
  `Quadrature.gaussLegendre_exact` (exact for polynomials of degree $\le 2M + 1$), low-degree
  moments `Quadrature.sum_gaussLegendreWeights`, `Quadrature.sum_gaussLegendreWeights_mul_node`,
  `Quadrature.sum_gaussLegendreWeights_mul_node_sq`, and `M = 0` sharpness
  `Quadrature.sum_gaussLegendreWeights_mul_node_sq_zero`.
* **Azimuthal composite midpoint rule on `[0, 2π]`**:
  `Quadrature.clAzimuthNode`, complex-exponential geometric sum vanishing
  `Quadrature.sum_exp_int_mul_clAzimuthNode_eq_zero`, trigonometric mode vanishing
  `Quadrature.sum_cos_mul_clAzimuthNode_eq_zero` and
  `Quadrature.sum_sin_mul_clAzimuthNode_eq_zero`, exact monomial integration
  `Quadrature.clAzimuth_monomial_exact` for $a + b < 2N$, odd-degree vanishing
  `Quadrature.clAzimuth_monomial_eq_zero_of_odd` and
  `Quadrature.integral_cos_pow_mul_sin_pow_two_pi_eq_zero_of_odd`, and degree-$2N$ failure witness
  `Quadrature.clAzimuth_cos_sq_one_ne_integral`.
* **Spherical parameterization and surface-integral change of variables on `S²`**:
  `Quadrature.sphericalVec`, `Quadrature.sphericalPoint`,
  `Quadrature.integral_toSphere_eq_iterated`, and
  `Quadrature.integral_toSphere_eq_iterated_of_continuousOn`.
* **Chebyshev–Legendre spherical quadrature rule and normalized average**:
  `Quadrature.chebyshevLegendreRule`, `Quadrature.card_chebyshevLegendreIndex`,
  `Quadrature.isPositive_chebyshevLegendreRule`, `Quadrature.sum_weights_chebyshevLegendreRule`,
  `Quadrature.isExactOfDegree_chebyshevLegendreRule` (exactness of degree $2M + 1 = 2N - 1$),
  `Quadrature.not_isExactOfDegree_chebyshevLegendreRule_two_mul` (counterexample at degree
  $2N = 2(M + 1)$), `Quadrature.clAvg`, and first/second spherical moment identities
  `Quadrature.clAvg_coord_eq_zero`, `Quadrature.clAvg_coord_mul_coord`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### Section 1: Gauss–Legendre quadrature on `[-1, 1]` -/

/-- The `(M + 1)` Gauss–Legendre nodes on `(-1, 1)`, obtained by affine transport `t ↦ 2 * t - 1`
from `gaussLegendreUnitNodes M` on `(0, 1)`. -/
def gaussLegendreNodes (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  2 * gaussLegendreUnitNodes M l - 1

/-- Function-level definitional equation for `Quadrature.gaussLegendreNodes`. -/
theorem gaussLegendreNodes_def (M : ℕ) :
    gaussLegendreNodes M = fun l ↦ 2 * gaussLegendreUnitNodes M l - 1 := rfl

/-- Pointwise evaluation equation for `Quadrature.gaussLegendreNodes`. -/
theorem gaussLegendreNodes_apply (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreNodes M l = 2 * gaussLegendreUnitNodes M l - 1 := rfl

/-- The `(M + 1)` Gauss–Legendre weights on `[-1, 1]`, obtained by scaling
`(gaussLegendreUnitRule M).weights` by the interval length `2`. -/
def gaussLegendreWeights (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  2 * (gaussLegendreUnitRule M).weights l

/-- Function-level definitional equation for `Quadrature.gaussLegendreWeights`. -/
theorem gaussLegendreWeights_def (M : ℕ) :
    gaussLegendreWeights M = fun l ↦ 2 * (gaussLegendreUnitRule M).weights l := rfl

/-- Pointwise evaluation equation for `Quadrature.gaussLegendreWeights`. -/
theorem gaussLegendreWeights_apply (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreWeights M l = 2 * (gaussLegendreUnitRule M).weights l := rfl

/-- The Gauss–Legendre nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gaussLegendreNodes (M : ℕ) : StrictMono (gaussLegendreNodes M) := by
  intro i j hij
  simp only [gaussLegendreNodes_apply]
  linarith [strictMono_gaussLegendreUnitNodes M hij]

/-- The Gauss–Legendre nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_gaussLegendreNodes (M : ℕ) : Function.Injective (gaussLegendreNodes M) :=
  (strictMono_gaussLegendreNodes M).injective

/-- Every Gauss–Legendre node lies in the open interval `(-1, 1)`. -/
theorem gaussLegendreNodes_mem_Ioo (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreNodes M l ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := gaussLegendreUnitNodes_mem_Ioo M l
  rw [gaussLegendreNodes_apply]
  exact ⟨by linarith, by linarith⟩

/-- Every Gauss–Legendre node lies in the closed interval `[-1, 1]`. -/
theorem gaussLegendreNodes_mem_Icc (M : ℕ) (l : Fin (M + 1)) :
    gaussLegendreNodes M l ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreNodes_mem_Ioo M l)

/-- Every Gauss–Legendre weight on `[-1, 1]` is strictly positive. -/
theorem gaussLegendreWeights_pos (M : ℕ) (l : Fin (M + 1)) :
    0 < gaussLegendreWeights M l := by
  rw [gaussLegendreWeights_apply]
  linarith [isPositive_gaussLegendreUnitRule M l]

/-- **Gauss–Legendre polynomial exactness on `[-1, 1]`**: the `(M + 1)`-point Gauss–Legendre rule
integrates every real polynomial of degree at most `2 * M + 1` exactly over `[-1, 1]`. -/
theorem gaussLegendre_exact (M : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * M + 1) :
    ∑ l : Fin (M + 1), gaussLegendreWeights M l * p.eval (gaussLegendreNodes M l) =
      ∫ μ in (-1 : ℝ)..1, p.eval μ := by
  have h := (isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly (-1 : ℝ) 2 hp
  rw [UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum] at h
  simp only [smul_eq_mul, gaussLegendreUnitRule_nodes] at h
  have hsum :
      (∑ l : Fin (M + 1), gaussLegendreWeights M l * p.eval (gaussLegendreNodes M l)) =
        ∑ l : Fin (M + 1),
          2 * ((gaussLegendreUnitRule M).weights l *
            p.eval (-1 + 2 * gaussLegendreUnitNodes M l)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [gaussLegendreWeights_apply, gaussLegendreNodes_apply,
      show 2 * gaussLegendreUnitNodes M l - 1 = -1 + 2 * gaussLegendreUnitNodes M l by ring]
    ring
  rw [hsum, h, show (-1 : ℝ) + 2 = 1 by norm_num]

/-- The `(M + 1)` Gauss–Legendre weights on `[-1, 1]` sum to `2`. -/
theorem sum_gaussLegendreWeights (M : ℕ) :
    ∑ l : Fin (M + 1), gaussLegendreWeights M l = 2 := by
  have h := gaussLegendre_exact M 1 (by simp)
  simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const, sub_neg_eq_add,
    smul_eq_mul] at h
  linarith

/-- First moment of Gauss–Legendre quadrature on `[-1, 1]`: `∑ l, w_l * μ_l = 0`. -/
theorem sum_gaussLegendreWeights_mul_node (M : ℕ) :
    ∑ l : Fin (M + 1), gaussLegendreWeights M l * gaussLegendreNodes M l = 0 := by
  have h := gaussLegendre_exact M Polynomial.X (by simp)
  simpa [integral_id] using h

/-- Second moment of Gauss–Legendre quadrature on `[-1, 1]` for `1 ≤ M`:
`∑ l, w_l * μ_l^2 = 2/3`. -/
theorem sum_gaussLegendreWeights_mul_node_sq {M : ℕ} (hM : 1 ≤ M) :
    ∑ l : Fin (M + 1), gaussLegendreWeights M l * gaussLegendreNodes M l ^ 2 = 2 / 3 := by
  have h := gaussLegendre_exact M (Polynomial.X ^ 2) (by simp; omega)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, integral_pow] at h
  rw [h]
  norm_num

/-- The single node of the `1`-point Gauss–Legendre rule on `[-1, 1]` is `0`. -/
theorem gaussLegendreNodes_zero_zero : gaussLegendreNodes 0 0 = 0 := by
  rw [gaussLegendreNodes_apply, gaussLegendreUnitNodes_zero_zero]
  norm_num

/-- The single weight of the `1`-point Gauss–Legendre rule on `[-1, 1]` is `2`. -/
theorem gaussLegendreWeights_zero_zero : gaussLegendreWeights 0 0 = 2 := by
  rw [gaussLegendreWeights_apply, gaussLegendreUnitRule_zero_weights_zero]
  norm_num

/-- Sharpness at `M = 0`: the `1`-point Gauss–Legendre rule evaluates `μ ↦ μ^2` to `0`. -/
theorem sum_gaussLegendreWeights_mul_node_sq_zero :
    ∑ l : Fin 1, gaussLegendreWeights 0 l * gaussLegendreNodes 0 l ^ 2 = 0 := by
  simp [gaussLegendreNodes_zero_zero]

/-- Sharpness at `M = 0`: the `1`-point Gauss–Legendre rule fails degree-`2` exactness
(`0 ≠ 2 / 3`). -/
theorem sum_gaussLegendreWeights_mul_node_sq_zero_ne :
    ∑ l : Fin 1, gaussLegendreWeights 0 l * gaussLegendreNodes 0 l ^ 2 ≠ 2 / 3 := by
  rw [sum_gaussLegendreWeights_mul_node_sq_zero]
  norm_num

/-! ### Section 2: Azimuthal composite midpoint rule on `[0, 2π]` -/

/-- The `2 * N` composite midpoint nodes on `[0, 2π]` (`0`-indexed `k : Fin (2 * N)`):
`θ_k = (2 * k + 1) * π / (2 * N)`. -/
def clAzimuthNode (N : ℕ) (k : Fin (2 * N)) : ℝ :=
  ((2 * (k.1 : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))

/-- Function-level definitional equation for `Quadrature.clAzimuthNode`. -/
theorem clAzimuthNode_def (N : ℕ) :
    clAzimuthNode N = fun k ↦ ((2 * (k.1 : ℝ) + 1) * Real.pi) / (2 * (N : ℝ)) := rfl

/-- Pointwise evaluation equation for `Quadrature.clAzimuthNode`. -/
theorem clAzimuthNode_apply (N : ℕ) (k : Fin (2 * N)) :
    clAzimuthNode N k = ((2 * (k.1 : ℝ) + 1) * Real.pi) / (2 * (N : ℝ)) := rfl

/-- For `1 ≤ N`, every azimuthal midpoint node lies strictly in `(0, 2π)`. -/
theorem clAzimuthNode_mem_Ioo {N : ℕ} (hN : 1 ≤ N) (k : Fin (2 * N)) :
    clAzimuthNode N k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k.1 : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (k.isLt : k.1 + 1 ≤ 2 * N)
  rw [clAzimuthNode_apply]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Complex exponential midpoint cancellation**: for `1 ≤ N` and any integer frequency `m` not
divisible by `2 * N`, `∑ k : Fin (2 * N), exp (I * m * clAzimuthNode N k) = 0`. -/
theorem sum_exp_int_mul_clAzimuthNode_eq_zero {N : ℕ} (hN : 1 ≤ N) {m : ℤ}
    (hm : ¬ ((2 * (N : ℤ)) ∣ m)) :
    ∑ k : Fin (2 * N), Complex.exp (Complex.I * (m : ℂ) * (clAzimuthNode N k : ℂ)) = 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let z0 : ℂ := Complex.I * (m : ℂ) * Real.pi / (2 * (N : ℂ))
  let w : ℂ := Complex.exp (Complex.I * (m : ℂ) * Real.pi / (N : ℂ))
  have hterm (k : Fin (2 * N)) :
      Complex.exp (Complex.I * (m : ℂ) * (clAzimuthNode N k : ℂ)) = Complex.exp z0 * w ^ k.1 := by
    have hexp :
        Complex.I * (m : ℂ) * (clAzimuthNode N k : ℂ) =
          z0 + (k.1 : ℕ) * (Complex.I * (m : ℂ) * Real.pi / (N : ℂ)) := by
      dsimp only [z0]
      rw [clAzimuthNode_apply]
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul]
  have hw_pow : w ^ (2 * N) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg :
        ((2 * N : ℕ) : ℂ) * (Complex.I * (m : ℂ) * Real.pi / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hw_ne : w ≠ 1 := by
    intro hw1
    rw [Complex.exp_eq_one_iff] at hw1
    obtain ⟨q, hq⟩ := hw1
    have hmul : (m : ℂ) = ((2 * (N : ℤ) * q : ℤ) : ℂ) := by
      have h1 : Complex.I * (m : ℂ) * Real.pi = (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) :=
        (div_eq_iff hNne).mp hq
      push_cast
      have hdiv : (Complex.I * Real.pi) * (m : ℂ) =
          (Complex.I * Real.pi) * (2 * (N : ℂ) * (q : ℂ)) := by
        linear_combination h1
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi) hdiv
    have hint : m = 2 * (N : ℤ) * q := Int.cast_injective hmul
    exact hm ⟨q, hint⟩
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hw_ne, hw_pow,
    sub_self, zero_div, mul_zero]

/-- **Azimuthal cosine midpoint vanishing**: for `1 ≤ N` and `1 ≤ m < 2 * N`,
`∑ k : Fin (2 * N), cos (m * clAzimuthNode N k) = 0`. -/
theorem sum_cos_mul_clAzimuthNode_eq_zero {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m)
    (hm2 : m < 2 * N) :
    ∑ k : Fin (2 * N), Real.cos ((m : ℝ) * clAzimuthNode N k) = 0 := by
  have hm_ndvd : ¬ ((2 * (N : ℤ)) ∣ (m : ℤ)) := by
    intro ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hle : 2 * (N : ℤ) ≤ (m : ℤ) := by nlinarith
    omega
  have hre := congrArg Complex.re
    (sum_exp_int_mul_clAzimuthNode_eq_zero hN hm_ndvd)
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine hre.symm ▸ (Finset.sum_congr rfl fun k _ ↦ ?_).symm
  rw [show Complex.I * ((m : ℤ) : ℂ) * (clAzimuthNode N k : ℂ) =
      (((m : ℝ) * clAzimuthNode N k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- **Azimuthal sine midpoint vanishing**: for `1 ≤ N` and `1 ≤ m < 2 * N`,
`∑ k : Fin (2 * N), sin (m * clAzimuthNode N k) = 0`. -/
theorem sum_sin_mul_clAzimuthNode_eq_zero {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m)
    (hm2 : m < 2 * N) :
    ∑ k : Fin (2 * N), Real.sin ((m : ℝ) * clAzimuthNode N k) = 0 := by
  have hm_ndvd : ¬ ((2 * (N : ℤ)) ∣ (m : ℤ)) := by
    intro ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hle : 2 * (N : ℤ) ≤ (m : ℤ) := by nlinarith
    omega
  have him := congrArg Complex.im
    (sum_exp_int_mul_clAzimuthNode_eq_zero hN hm_ndvd)
  rw [Complex.im_sum, Complex.zero_im] at him
  refine him.symm ▸ (Finset.sum_congr rfl fun k _ ↦ ?_).symm
  rw [show Complex.I * ((m : ℤ) : ℂ) * (clAzimuthNode N k : ℂ) =
      (((m : ℝ) * clAzimuthNode N k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

private lemma complex_cos_pow_mul_sin_pow_expansion (a b : ℕ) (θ : ℝ) :
    ((Real.cos θ ^ a * Real.sin θ ^ b : ℝ) : ℂ) =
      ∑ x ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
        (((a.choose x.1 : ℂ) * (b.choose x.2 : ℂ) * (-1 : ℂ) ^ (b - x.2)) /
          ((2 : ℂ) ^ a * (2 * Complex.I) ^ b)) *
          Complex.exp (Complex.I * ((2 * (x.1 : ℤ) - a + (2 * (x.2 : ℤ) - b) : ℤ) : ℂ) *
            (θ : ℂ)) := by
  have hce (t : ℝ) : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hneg_e : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring, hce (-θ),
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcos : ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [hce θ, hneg_e]
    ring
  have hsin : ((Real.sin θ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) /
        (2 * Complex.I) := by
    rw [hce θ, hneg_e]
    have hi : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hi]
    ring
  have hpow_cos : (Complex.exp (Complex.I * (θ : ℂ)) +
      Complex.exp (-(Complex.I * (θ : ℂ)))) ^ a =
      ∑ j ∈ Finset.range (a + 1), (a.choose j : ℂ) *
        Complex.exp (Complex.I * ((2 * (j : ℤ) - a : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsubC : ((a - j : ℕ) : ℂ) = (a : ℂ) - j := Nat.cast_sub hj_le
    have hexp :
        Complex.exp (Complex.I * (θ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (θ : ℂ))) ^ (a - j) =
          Complex.exp (Complex.I * ((2 * (j : ℤ) - a : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast [hsubC]
      ring
    calc Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (θ : ℂ))) ^ (a - j) * (a.choose j : ℂ)
        = (a.choose j : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (θ : ℂ))) ^ (a - j)) := by ring
      _ = (a.choose j : ℂ) * Complex.exp (Complex.I * ((2 * (j : ℤ) - a : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [hexp]
  have hpow_sin : (Complex.exp (Complex.I * (θ : ℂ)) -
      Complex.exp (-(Complex.I * (θ : ℂ)))) ^ b =
      ∑ l ∈ Finset.range (b + 1), (b.choose l : ℂ) * (-1 : ℂ) ^ (b - l) *
        Complex.exp (Complex.I * ((2 * (l : ℤ) - b : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsubC : ((b - l : ℕ) : ℂ) = (b : ℂ) - l := Nat.cast_sub hl_le
    have hneg : (-Complex.exp (-(Complex.I * (θ : ℂ)))) ^ (b - l) =
        (-1 : ℂ) ^ (b - l) * Complex.exp (-(Complex.I * (θ : ℂ))) ^ (b - l) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hexp :
        Complex.exp (Complex.I * (θ : ℂ)) ^ l *
            Complex.exp (-(Complex.I * (θ : ℂ))) ^ (b - l) =
          Complex.exp (Complex.I * ((2 * (l : ℤ) - b : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast [hsubC]
      ring
    rw [hneg]
    calc Complex.exp (Complex.I * (θ : ℂ)) ^ l *
          ((-1 : ℂ) ^ (b - l) * Complex.exp (-(Complex.I * (θ : ℂ))) ^ (b - l)) *
          (b.choose l : ℂ)
        = (b.choose l : ℂ) * (-1 : ℂ) ^ (b - l) *
            (Complex.exp (Complex.I * (θ : ℂ)) ^ l *
              Complex.exp (-(Complex.I * (θ : ℂ))) ^ (b - l)) := by ring
      _ = (b.choose l : ℂ) * (-1 : ℂ) ^ (b - l) *
            Complex.exp (Complex.I * ((2 * (l : ℤ) - b : ℤ) : ℂ) * (θ : ℂ)) := by rw [hexp]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, hcos, hsin, div_pow, div_pow,
    hpow_cos, hpow_sin, div_mul_div_comm, Finset.sum_mul_sum, Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * ((2 * (x.1 : ℤ) - a : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((2 * (x.2 : ℤ) - b : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp
          (Complex.I * ((2 * (x.1 : ℤ) - a + (2 * (x.2 : ℤ) - b) : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc ↑(a.choose x.1) * Complex.exp (Complex.I * ↑(2 * (x.1 : ℤ) - a) * ↑θ) *
        (↑(b.choose x.2) * (-1) ^ (b - x.2) *
          Complex.exp (Complex.I * ↑(2 * (x.2 : ℤ) - b) * ↑θ)) /
        ((2 : ℂ) ^ a * (2 * Complex.I) ^ b)
      = ((a.choose x.1 : ℂ) * (b.choose x.2 : ℂ) * (-1 : ℂ) ^ (b - x.2)) /
          ((2 : ℂ) ^ a * (2 * Complex.I) ^ b) *
          (Complex.exp (Complex.I * ((2 * (x.1 : ℤ) - a : ℤ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((2 * (x.2 : ℤ) - b : ℤ) : ℂ) * (θ : ℂ))) := by ring
    _ = _ := by rw [hexp]

private lemma integral_exp_I_int_mul_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm_ne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) /
          (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ) * 1) θ := hid.const_mul (Complex.I * (m : ℂ))
      simpa [mul_one, hm_ne] using (hlin.cexp.div_const (Complex.I * (m : ℂ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable _ _)]
    have h2pi :
        Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hm, h2pi]

/-- **Azimuthal composite midpoint exactness on trigonometric monomials**: for `1 ≤ N` and
`a + b < 2 * N`, the `2 * N`-point composite midpoint rule on `[0, 2π]` integrates
`cos θ ^ a * sin θ ^ b` exactly. -/
theorem clAzimuth_monomial_exact {N a b : ℕ} (hN : 1 ≤ N) (hab : a + b < 2 * N) :
    (Real.pi / (N : ℝ)) *
        ∑ k : Fin (2 * N), Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b := by
  apply Complex.ofReal_injective
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  let c : ℕ × ℕ → ℂ := fun x ↦
    ((a.choose x.1 : ℂ) * (b.choose x.2 : ℂ) * (-1 : ℂ) ^ (b - x.2)) /
      ((2 : ℂ) ^ a * (2 * Complex.I) ^ b)
  let freq : ℕ × ℕ → ℤ := fun x ↦ 2 * (x.1 : ℤ) - a + (2 * (x.2 : ℤ) - b)
  let S : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  have hlhs :
      (((Real.pi / (N : ℝ)) * ∑ k : Fin (2 * N),
          Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b : ℝ) : ℂ) =
        ∑ x ∈ S, c x * (((Real.pi / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin (2 * N),
          Complex.exp (Complex.I * (freq x : ℂ) * (clAzimuthNode N k : ℂ))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [complex_cos_pow_mul_sin_pow_expansion a b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c, freq]
    ring
  have hrhs :
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b : ℝ) : ℂ) =
        ∑ x ∈ S, c x * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (freq x : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [complex_cos_pow_mul_sin_pow_expansion a b]
    rw [intervalIntegral.integral_finsetSum fun x _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        c x * Complex.exp (Complex.I * (freq x : ℂ) * (θ : ℂ))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun x _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  congr 1
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  have hj : x.1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
  have hl : x.2 ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
  have hfreq_abs : |freq x| < 2 * (N : ℤ) := by
    have h1 : -(a : ℤ) ≤ 2 * (x.1 : ℤ) - a := by omega
    have h2 : 2 * (x.1 : ℤ) - a ≤ a := by omega
    have h3 : -(b : ℤ) ≤ 2 * (x.2 : ℤ) - b := by omega
    have h4 : 2 * (x.2 : ℤ) - b ≤ b := by omega
    rw [abs_lt]
    dsimp only [freq]
    omega
  by_cases hm0 : freq x = 0
  · simp only [hm0, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp [hNne]
  · have hm_ndvd : ¬ ((2 * (N : ℤ)) ∣ freq x) := by
      rintro ⟨q, hq⟩
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hqn : q ≤ -1 := by nlinarith
        have hle : freq x ≤ -2 * (N : ℤ) := by nlinarith
        linarith [(abs_lt.mp hfreq_abs).1]
      · have hqp : 1 ≤ q := by nlinarith
        have hle : 2 * (N : ℤ) ≤ freq x := by nlinarith
        linarith [(abs_lt.mp hfreq_abs).2]
    rw [sum_exp_int_mul_clAzimuthNode_eq_zero hN hm_ndvd, mul_zero,
      integral_exp_I_int_mul_two_pi]
    simp [hm0]

private lemma mod_twice_involutive (N k : ℕ) (hk : k < 2 * N) :
    ((k + N) % (2 * N) + N) % (2 * N) = k := by
  by_cases hkn : k < N
  · rw [Nat.mod_eq_of_lt (show k + N < 2 * N by omega), add_assoc, ← two_mul,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (k + N) % (2 * N) = k - N := by
      rw [show k + N = (k - N) + 2 * N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show k - N + N = k by omega, Nat.mod_eq_of_lt hk]

/-- **Odd-degree azimuthal quadrature vanishing**: whenever `Odd (a + b)`, the unweighted
azimuthal midpoint sum of `cos θ ^ a * sin θ ^ b` vanishes for every `N : ℕ`. -/
theorem clAzimuth_monomial_eq_zero_of_odd (N : ℕ) {a b : ℕ} (hodd : Odd (a + b)) :
    ∑ k : Fin (2 * N), Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let σ : Equiv.Perm (Fin (2 * N)) :=
      { toFun := fun k ↦ ⟨(k.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩
        invFun := fun k ↦ ⟨(k.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩
        left_inv := fun k ↦ Fin.ext (mod_twice_involutive N k.1 k.isLt)
        right_inv := fun k ↦ Fin.ext (mod_twice_involutive N k.1 k.isLt) }
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hshift (k : Fin (2 * N)) :
        Real.cos (clAzimuthNode N (σ k)) ^ a * Real.sin (clAzimuthNode N (σ k)) ^ b =
          -(Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b) := by
      have hk := k.isLt
      have hangle : clAzimuthNode N (σ k) = clAzimuthNode N k + Real.pi ∨
          clAzimuthNode N (σ k) = clAzimuthNode N k - Real.pi := by
        by_cases hkn : k.1 < N
        · left
          simp only [σ, Equiv.coe_fn_mk, clAzimuthNode_apply]
          rw [Nat.mod_eq_of_lt (by omega)]
          push_cast
          field_simp [hNne]
          ring
        · right
          simp only [σ, Equiv.coe_fn_mk, clAzimuthNode_apply]
          rw [show (k.1 + N) % (2 * N) = k.1 - N by
            rw [show k.1 + N = (k.1 - N) + 2 * N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)],
            Nat.cast_sub (by omega)]
          field_simp [hNne]
          ring
      have hneg_mul :
          (-Real.cos (clAzimuthNode N k)) ^ a * (-Real.sin (clAzimuthNode N k)) ^ b =
            -(Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b) := by
        rw [neg_pow (Real.cos _), neg_pow (Real.sin _)]
        calc ((-1 : ℝ) ^ a * Real.cos (clAzimuthNode N k) ^ a) *
              ((-1 : ℝ) ^ b * Real.sin (clAzimuthNode N k) ^ b)
            = (-1 : ℝ) ^ (a + b) *
                (Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b) := by
              rw [pow_add]; ring
          _ = -(Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b) := by
              rw [hodd.neg_one_pow, neg_one_mul]
      rcases hangle with h | h
      · rw [h, Real.cos_add_pi, Real.sin_add_pi, hneg_mul]
      · rw [h, Real.cos_sub_pi, Real.sin_sub_pi, hneg_mul]
    have hsum := Equiv.sum_comp σ
      (fun k : Fin (2 * N) ↦ Real.cos (clAzimuthNode N k) ^ a * Real.sin (clAzimuthNode N k) ^ b)
    simp_rw [hshift, Finset.sum_neg_distrib] at hsum
    linarith

/-- **Odd-degree azimuthal integral vanishing**: whenever `Odd (a + b)`,
`∫ θ in 0..(2 * π), cos θ ^ a * sin θ ^ b = 0`. -/
theorem integral_cos_pow_mul_sin_pow_two_pi_eq_zero_of_odd {a b : ℕ} (hodd : Odd (a + b)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b = 0 := by
  have h := clAzimuth_monomial_exact (N := a + b + 1) (a := a) (b := b) (by omega) (by omega)
  rw [clAzimuth_monomial_eq_zero_of_odd (a + b + 1) hodd, mul_zero] at h
  exact h.symm

/-- **Sharpness witness at degree `2 * N`**: for `N = 1`, `cos^2 θ` (`a + b = 2 = 2 * N`) is not
integrated exactly by the `2`-point azimuthal midpoint rule (`0 ≠ π`). -/
theorem clAzimuth_cos_sq_one_ne_integral :
    (Real.pi / (1 : ℝ)) *
        ∑ k : Fin (2 * 1), Real.cos (clAzimuthNode 1 k) ^ 2 * Real.sin (clAzimuthNode 1 k) ^ 0 ≠
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 0 := by
  have hlhs :
      (Real.pi / (1 : ℝ)) * ∑ k : Fin (2 * 1),
          Real.cos (clAzimuthNode 1 k) ^ 2 * Real.sin (clAzimuthNode 1 k) ^ 0 = 0 := by
    rw [Fin.sum_univ_two]
    have h0 : Real.cos (clAzimuthNode 1 0) = 0 := by
      rw [clAzimuthNode_apply]
      norm_num [Real.cos_pi_div_two]
    have h1 : Real.cos (clAzimuthNode 1 1) = 0 := by
      rw [clAzimuthNode_apply]
      norm_num
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    simp [h0, h1]
  have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 0 = Real.pi := by
    simp [Real.sin_two_mul]
  rw [hlhs, hrhs]
  exact Real.pi_ne_zero.symm

/-! ### Section 3: Spherical parameterization and change of variables on `S²` -/

/-- Spherical coordinate parameterization in `ℝ³`:
`(√(1 - μ^2) * cos θ, √(1 - μ^2) * sin θ, μ)`. -/
def sphericalVec (θ μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos θ, Real.sqrt (1 - μ ^ 2) * Real.sin θ, μ]

/-- Definitional unfolding of `Quadrature.sphericalVec`. -/
theorem sphericalVec_def (θ μ : ℝ) :
    sphericalVec θ μ =
      WithLp.toLp 2
        ![Real.sqrt (1 - μ ^ 2) * Real.cos θ, Real.sqrt (1 - μ ^ 2) * Real.sin θ, μ] :=
  rfl

@[simp, grind =]
theorem sphericalVec_zero (θ μ : ℝ) :
    sphericalVec θ μ 0 = Real.sqrt (1 - μ ^ 2) * Real.cos θ := rfl

@[simp, grind =]
theorem sphericalVec_one (θ μ : ℝ) :
    sphericalVec θ μ 1 = Real.sqrt (1 - μ ^ 2) * Real.sin θ := rfl

@[simp, grind =]
theorem sphericalVec_two (θ μ : ℝ) : sphericalVec θ μ 2 = μ := rfl

/-- Joint continuity of `(θ, μ) ↦ sphericalVec θ μ`. -/
@[fun_prop]
theorem continuous_sphericalVec : Continuous (fun p : ℝ × ℝ ↦ sphericalVec p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- For `μ ∈ [-1, 1]`, `sphericalVec θ μ` has unit Euclidean norm. -/
theorem norm_sphericalVec {θ μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ‖sphericalVec θ μ‖ = 1 := by
  have h1m : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have hsq : ‖sphericalVec θ μ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, sphericalVec_zero, sphericalVec_one, sphericalVec_two,
      mul_pow, Real.sq_sqrt h1m]
    linear_combination (1 - μ ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- For `μ ∈ [-1, 1]`, `sphericalVec θ μ` lies on the Euclidean unit sphere `S²`. -/
theorem sphericalVec_mem_sphere {θ μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalVec θ μ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp [norm_sphericalVec hμ]

/-- Spherical coordinate parameterization valued on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
for `μ ∈ [-1, 1]`. -/
def sphericalPoint (θ μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphericalVec θ μ, sphericalVec_mem_sphere hμ⟩

/-- Definitional unfolding of `Quadrature.sphericalPoint`. -/
theorem sphericalPoint_def (θ μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalPoint θ μ hμ = ⟨sphericalVec θ μ, sphericalVec_mem_sphere hμ⟩ := rfl

@[simp, grind =]
theorem coe_sphericalPoint (θ μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalPoint θ μ hμ : EuclideanSpace ℝ (Fin 3)) = sphericalVec θ μ := rfl

private lemma toSphere_finTwo_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_one]

private lemma integral_toSphere_finTwo_continuous
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hh : Continuous h) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))
  have hmap : (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map φ =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    have hmp :
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
          volume := by
      simpa using (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
    rw [show φ = TauCeti.circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) from rfl,
      ← Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable
        AddCircle.measurable_mk',
      hmp, AddCircle.volume_eq_smul_haarAddCircle,
      Measure.map_smul _ TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable,
      TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      TauCeti.Probability.uniformSphereMeasure_def, toSphere_finTwo_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hmeas : Measurable φ :=
    TauCeti.circleSphereHomeomorph.continuous.measurable.comp AddCircle.measurable_mk'
  rw [← hmap, integral_map hmeas.aemeasurable (hmap ▸ hh.aestronglyMeasurable),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

private def clampUnit (μ : ℝ) : ℝ := max (-1 : ℝ) (min 1 μ)

private lemma clampUnit_mem_Icc (μ : ℝ) : clampUnit μ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_eq_self {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : clampUnit μ = μ := by
  rw [clampUnit, min_eq_right hμ.2, max_eq_right hμ.1]

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma sphereSlice_circle_eq_sphericalPoint (θ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    MeasureTheory.sphereSlice (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) s =
      sphericalPoint θ (Real.sin s)
        (Set.mem_Icc.mpr ⟨Real.neg_one_le_sin s, Real.sin_le_one s⟩) := by
  have hcos_sqrt : Real.cos s = Real.sqrt (1 - Real.sin s ^ 2) :=
    Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [hs.1]) hs.2
  let η := TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [η, hcos_sqrt] using MeasureTheory.sphereSlice_castSucc η s 0
  · simpa [η, hcos_sqrt] using MeasureTheory.sphereSlice_castSucc η s 1
  · simpa using MeasureTheory.sphereSlice_last η s

private lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (F : ℝ → ℝ → ℝ) (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    (∫ s in a..b, ∫ θ in c..d, F s θ) = ∫ θ in c..d, ∫ s in a..b, F s θ := by
  have hint_cc : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
    have h : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) volume :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) :=
    hint_cc.mono_measure (Measure.prod_mono
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  rw [MeasureTheory.integral_integral_swap hint]
  simp_rw [← intervalIntegral.integral_of_le hab]

private lemma integral_toSphere_eq_iterated_clamp
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hg : Continuous g) :
    ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g Ω ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ μ in (-1 : ℝ)..1,
        g (sphericalPoint θ (clampUnit μ) (clampUnit_mem_Icc μ)) := by
  let φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))
  have hφ_cont : Continuous φ := TauCeti.circleSphereHomeomorph.continuous.comp
    (AddCircle.continuous_mk' (2 * Real.pi))
  have hslice := MeasureTheory.integral_toSphere_fin_succ_of_continuous 1 hg
  have hlat (s : ℝ) :
      Real.cos s * (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          g (MeasureTheory.sphereSlice η s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos s * g (MeasureTheory.sphereSlice (φ θ) s) := by
    have hcs : Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g (MeasureTheory.sphereSlice η s)) := by fun_prop
    rw [integral_toSphere_finTwo_continuous hcs, intervalIntegral.integral_const_mul]
  have hslice' :
      ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          g Ω ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        ∫ s in (-Real.pi / 2)..(Real.pi / 2),
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos s * g (MeasureTheory.sphereSlice (φ θ) s) := by
    rw [hslice]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_eq_mul, pow_one, hlat s]
  have hcontF : Continuous (fun p : ℝ × ℝ ↦
      Real.cos p.1 * g (MeasureTheory.sphereSlice (φ p.2) p.1)) := by fun_prop
  rw [hslice', intervalIntegral_swap_continuous
    (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2) Real.two_pi_pos.le
    (fun s θ ↦ Real.cos s * g (MeasureTheory.sphereSlice (φ θ) s)) hcontF]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hs_eq :
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s * g (MeasureTheory.sphereSlice (φ θ) s)) =
        ∫ s in (-Real.pi / 2)..(Real.pi / 2),
          g (sphericalPoint θ (clampUnit (Real.sin s)) (clampUnit_mem_Icc (Real.sin s))) *
            Real.cos s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hs
    have hpt : MeasureTheory.sphereSlice (φ θ) s =
        sphericalPoint θ (clampUnit (Real.sin s)) (clampUnit_mem_Icc (Real.sin s)) := by
      rw [sphereSlice_circle_eq_sphericalPoint θ hs]
      apply Subtype.ext
      simp [clampUnit_eq_self (Set.mem_Icc.mpr ⟨Real.neg_one_le_sin s, Real.sin_le_one s⟩)]
    rw [hpt, mul_comm]
  rw [hs_eq]
  have hcont_g : Continuous (fun μ : ℝ ↦
      g (sphericalPoint θ (clampUnit μ) (clampUnit_mem_Icc μ))) :=
    hg.comp ((continuous_sphericalVec.comp
      (continuous_const.prodMk continuous_clampUnit)).subtype_mk _)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := -Real.pi / 2) (b := Real.pi / 2)
    (f := Real.sin) (f' := Real.cos)
    (g := fun μ ↦ g (sphericalPoint θ (clampUnit μ) (clampUnit_mem_Icc μ)))
    (fun s _ ↦ Real.hasDerivAt_sin s) Real.continuous_cos.continuousOn hcont_g
  rw [neg_div, Real.sin_neg, Real.sin_pi_div_two] at hsub
  simpa only [Function.comp_apply, neg_div] using hsub

/-- **Spherical change of variables on `S²` (ambient continuous-on form)**: for any function
`g : EuclideanSpace ℝ (Fin 3) → ℝ` continuous on `Metric.sphere 0 1`,
`∫ Ω, g Ω.1 ∂volume.toSphere = ∫ θ in 0..(2 * π), ∫ μ in (-1)..1, g (sphericalVec θ μ)`. -/
theorem integral_toSphere_eq_iterated_of_continuousOn
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g Ω.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ μ in (-1 : ℝ)..1, g (sphericalVec θ μ) := by
  have hg_sph : Continuous (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ g Ω.1) :=
    continuousOn_iff_continuous_domRestrict.mp hg
  rw [integral_toSphere_eq_iterated_clamp hg_sph]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
  rw [coe_sphericalPoint, clampUnit_eq_self hμ]

/-- **Spherical change of variables on `S²` (sphere-function form)**: for any continuous
`g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ`,
`∫ Ω, g Ω ∂volume.toSphere = ∫ θ in 0..(2 * π), ∫ μ in (-1)..1, ...`. -/
theorem integral_toSphere_eq_iterated
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hg : Continuous g) :
    ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g Ω ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ μ in (-1 : ℝ)..1,
        if hμ : μ ∈ Set.Icc (-1 : ℝ) 1 then g (sphericalPoint θ μ hμ) else 0 := by
  rw [integral_toSphere_eq_iterated_clamp hg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
  simp only [hμ, ↓reduceDIte]
  congr 2
  exact clampUnit_eq_self hμ

/-! ### Section 4: Chebyshev–Legendre spherical quadrature rule and normalized average -/

/-- The order-`(M + 1)` Chebyshev–Legendre (CL) tensor-product spherical quadrature rule on `S²`,
combining `2 * (M + 1)` azimuthal midpoint nodes on `[0, 2π)` with `(M + 1)` Gauss–Legendre
nodes on `[-1, 1]`. -/
def chebyshevLegendreRule (M : ℕ) :
    SphericalQuadratureRule (Fin (2 * (M + 1)) × Fin (M + 1)) where
  nodes p := sphericalPoint (clAzimuthNode (M + 1) p.1) (gaussLegendreNodes M p.2)
    (gaussLegendreNodes_mem_Icc M p.2)
  weights p := (Real.pi / ((M : ℝ) + 1)) * gaussLegendreWeights M p.2

/-- Definitional unfolding of `Quadrature.chebyshevLegendreRule`. -/
theorem chebyshevLegendreRule_def (M : ℕ) :
    chebyshevLegendreRule M =
      { nodes := fun p ↦ sphericalPoint (clAzimuthNode (M + 1) p.1) (gaussLegendreNodes M p.2)
          (gaussLegendreNodes_mem_Icc M p.2)
        weights := fun p ↦ (Real.pi / ((M : ℝ) + 1)) * gaussLegendreWeights M p.2 } := rfl

@[simp, grind =]
theorem chebyshevLegendreRule_nodes (M : ℕ) (p : Fin (2 * (M + 1)) × Fin (M + 1)) :
    (chebyshevLegendreRule M).nodes p =
      sphericalPoint (clAzimuthNode (M + 1) p.1) (gaussLegendreNodes M p.2)
        (gaussLegendreNodes_mem_Icc M p.2) := rfl

@[simp, grind =]
theorem chebyshevLegendreRule_weights (M : ℕ) (p : Fin (2 * (M + 1)) × Fin (M + 1)) :
    (chebyshevLegendreRule M).weights p =
      (Real.pi / ((M : ℝ) + 1)) * gaussLegendreWeights M p.2 := rfl

/-- Total number of quadrature points in `chebyshevLegendreRule M` is `2 * (M + 1) ^ 2`. -/
theorem card_chebyshevLegendreIndex (M : ℕ) :
    Fintype.card (Fin (2 * (M + 1)) × Fin (M + 1)) = 2 * (M + 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Every weight of `chebyshevLegendreRule M` is strictly positive. -/
theorem isPositive_chebyshevLegendreRule (M : ℕ) :
    (chebyshevLegendreRule M).IsPositive := by
  rw [SphericalQuadratureRule.isPositive_iff]
  intro p
  rw [chebyshevLegendreRule_weights]
  exact mul_pos (div_pos Real.pi_pos (by positivity)) (gaussLegendreWeights_pos M p.2)

/-- The total weight of `chebyshevLegendreRule M` equals the surface area `4π` of `S²`. -/
theorem sum_weights_chebyshevLegendreRule (M : ℕ) :
    ∑ p : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights p = 4 * Real.pi := by
  rw [Fintype.sum_prod_type]
  simp_rw [chebyshevLegendreRule_weights, ← Finset.mul_sum, sum_gaussLegendreWeights,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hM]
  ring

private lemma cl_monomial_exact (M a b c : ℕ) (hdeg : a + b + c ≤ 2 * M + 1) :
    ∑ q : Fin (2 * (M + 1)) × Fin (M + 1),
        (chebyshevLegendreRule M).weights q *
          (((chebyshevLegendreRule M).nodes q).1 0 ^ a *
            ((chebyshevLegendreRule M).nodes q).1 1 ^ b *
            ((chebyshevLegendreRule M).nodes q).1 2 ^ c) =
      ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Ω.1 0 ^ a * Ω.1 1 ^ b * Ω.1 2 ^ c)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hnode_prod (k : Fin (2 * (M + 1))) (l : Fin (M + 1)) :
      ((chebyshevLegendreRule M).nodes (k, l)).1 0 ^ a *
          ((chebyshevLegendreRule M).nodes (k, l)).1 1 ^ b *
          ((chebyshevLegendreRule M).nodes (k, l)).1 2 ^ c =
        (Real.cos (clAzimuthNode (M + 1) k) ^ a * Real.sin (clAzimuthNode (M + 1) k) ^ b) *
          (Real.sqrt (1 - gaussLegendreNodes M l ^ 2) ^ (a + b) *
            gaussLegendreNodes M l ^ c) := by
    simp only [chebyshevLegendreRule_nodes, coe_sphericalPoint, sphericalVec_zero,
      sphericalVec_one, sphericalVec_two, mul_pow, pow_add]
    ring
  have hlhs :
      (∑ q : Fin (2 * (M + 1)) × Fin (M + 1),
          (chebyshevLegendreRule M).weights q *
            (((chebyshevLegendreRule M).nodes q).1 0 ^ a *
              ((chebyshevLegendreRule M).nodes q).1 1 ^ b *
              ((chebyshevLegendreRule M).nodes q).1 2 ^ c)) =
        ((Real.pi / ((M + 1 : ℕ) : ℝ)) * ∑ k : Fin (2 * (M + 1)),
            Real.cos (clAzimuthNode (M + 1) k) ^ a * Real.sin (clAzimuthNode (M + 1) k) ^ b) *
          ∑ l : Fin (M + 1), gaussLegendreWeights M l *
            (Real.sqrt (1 - gaussLegendreNodes M l ^ 2) ^ (a + b) *
              gaussLegendreNodes M l ^ c) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hnode_prod, chebyshevLegendreRule_weights]
    push_cast
    calc (∑ i : Fin (2 * (M + 1)), ∑ j : Fin (M + 1),
            (Real.pi / ((M : ℝ) + 1) * gaussLegendreWeights M j) *
              (Real.cos (clAzimuthNode (M + 1) i) ^ a * Real.sin (clAzimuthNode (M + 1) i) ^ b *
                (Real.sqrt (1 - gaussLegendreNodes M j ^ 2) ^ (a + b) *
                  gaussLegendreNodes M j ^ c)))
        = (Real.pi / ((M : ℝ) + 1)) * ∑ k : Fin (2 * (M + 1)),
            (Real.cos (clAzimuthNode (M + 1) k) ^ a * Real.sin (clAzimuthNode (M + 1) k) ^ b) *
              ∑ l : Fin (M + 1), gaussLegendreWeights M l *
                (Real.sqrt (1 - gaussLegendreNodes M l ^ 2) ^ (a + b) *
                  gaussLegendreNodes M l ^ c) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hrhs_fn (θ μ : ℝ) :
      (sphericalVec θ μ 0 ^ a * sphericalVec θ μ 1 ^ b * sphericalVec θ μ 2 ^ c) =
        (Real.cos θ ^ a * Real.sin θ ^ b) * (Real.sqrt (1 - μ ^ 2) ^ (a + b) * μ ^ c) := by
    simp only [sphericalVec_zero, sphericalVec_one, sphericalVec_two, mul_pow, pow_add]
    ring
  have hrhs :
      (∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (Ω.1 0 ^ a * Ω.1 1 ^ b * Ω.1 2 ^ c)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ a * Real.sin θ ^ b) *
          ∫ μ in (-1 : ℝ)..1, Real.sqrt (1 - μ ^ 2) ^ (a + b) * μ ^ c := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        x 0 ^ a * x 1 ^ b * x 2 ^ c) := by fun_prop
    rw [integral_toSphere_eq_iterated_of_continuousOn hcont.continuousOn]
    simp_rw [hrhs_fn, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [hlhs, hrhs]
  rcases Nat.even_or_odd (a + b) with ⟨r, hr⟩ | hodd
  · have hr2 : a + b = 2 * r := by omega
    have hazim_lt : a + b < 2 * (M + 1) := by omega
    have hazim := clAzimuth_monomial_exact (Nat.succ_pos M) hazim_lt
    let p : ℝ[X] := (1 - Polynomial.X ^ 2) ^ r * Polynomial.X ^ c
    have hp_deg : p.natDegree ≤ 2 * M + 1 := by
      have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h2 : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ r).natDegree ≤ 2 * r :=
        Polynomial.natDegree_pow_le.trans (by nlinarith)
      have h3 : (Polynomial.X ^ c : ℝ[X]).natDegree ≤ c := Polynomial.natDegree_X_pow_le c
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hpow_sqrt {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
        Real.sqrt (1 - μ ^ 2) ^ (a + b) * μ ^ c = p.eval μ := by
      have h1m : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
      rw [hr2, pow_mul, Real.sq_sqrt h1m]
      simp [p]
    have hgl_lhs :
        (∑ l : Fin (M + 1), gaussLegendreWeights M l *
            (Real.sqrt (1 - gaussLegendreNodes M l ^ 2) ^ (a + b) *
              gaussLegendreNodes M l ^ c)) =
          ∑ l : Fin (M + 1), gaussLegendreWeights M l * p.eval (gaussLegendreNodes M l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [hpow_sqrt (gaussLegendreNodes_mem_Icc M l)]
    have hgl_rhs :
        (∫ μ in (-1 : ℝ)..1, Real.sqrt (1 - μ ^ 2) ^ (a + b) * μ ^ c) =
          ∫ μ in (-1 : ℝ)..1, p.eval μ := by
      refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
      exact hpow_sqrt hμ
    rw [hazim, hgl_lhs, hgl_rhs, gaussLegendre_exact M p hp_deg]
  · rw [clAzimuth_monomial_eq_zero_of_odd (M + 1) hodd, mul_zero, zero_mul,
      integral_cos_pow_mul_sin_pow_two_pi_eq_zero_of_odd hodd, zero_mul]

/-- **Sharp polynomial exactness of the Chebyshev–Legendre rule**: for every `M : ℕ`
(`N = M + 1`), `chebyshevLegendreRule M` integrates every `3`-variable polynomial of total degree
at most `2 * M + 1` (`= 2 * N - 1`) exactly against `volume.toSphere` on `S²`. -/
theorem isExactOfDegree_chebyshevLegendreRule (M : ℕ) :
    (chebyshevLegendreRule M).IsExactOfDegree (2 * M + 1) := by
  rw [SphericalQuadratureRule.isExactOfDegree_iff]
  intro p hp
  have heval (x : EuclideanSpace ℝ (Fin 3)) :
      MvPolynomial.eval x p = ∑ α ∈ p.support, p.coeff α * (x 0 ^ α 0 * x 1 ^ α 1 * x 2 ^ α 2) := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fin.prod_univ_three]
  simp_rw [heval]
  have hint (α : Fin 3 →₀ ℕ) :
      Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          p.coeff α * (Ω.1 0 ^ α 0 * Ω.1 1 ^ α 1 * Ω.1 2 ^ α 2))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (Continuous.integrable_of_hasCompactSupport
      (by
        have hc : ∀ i : Fin 3, Continuous fun Ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            Ω.1 i := fun i ↦
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val
        exact continuous_const.mul ((((hc 0).pow _).mul ((hc 1).pow _)).mul ((hc 2).pow _)))
      (HasCompactSupport.of_compactSpace _))
  rw [integral_finsetSum _ fun α _ ↦ hint α]
  have hlhs :
      (∑ q : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights q *
          ∑ α ∈ p.support, p.coeff α *
            (((chebyshevLegendreRule M).nodes q).1 0 ^ α 0 *
              ((chebyshevLegendreRule M).nodes q).1 1 ^ α 1 *
              ((chebyshevLegendreRule M).nodes q).1 2 ^ α 2)) =
        ∑ α ∈ p.support, p.coeff α *
          ∑ q : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights q *
            (((chebyshevLegendreRule M).nodes q).1 0 ^ α 0 *
              ((chebyshevLegendreRule M).nodes q).1 1 ^ α 1 *
              ((chebyshevLegendreRule M).nodes q).1 2 ^ α 2) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hlt := MvPolynomial.le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hlt
  exact cl_monomial_exact M (α 0) (α 1) (α 2) (hlt.trans hp)

/-- **Refutation of the degree-`2N` claim**: for every `M : ℕ` (`N = M + 1 ≥ 1`),
`chebyshevLegendreRule M` is *not* exact of degree `2 * (M + 1) = 2 * N`, witnessed by
`∏ l : Fin (M + 1), (X 2 - C (gaussLegendreNodes M l)) ^ 2`. -/
theorem not_isExactOfDegree_chebyshevLegendreRule_two_mul (M : ℕ) :
    ¬ (chebyshevLegendreRule M).IsExactOfDegree (2 * (M + 1)) := by
  intro hexact
  rw [SphericalQuadratureRule.isExactOfDegree_iff] at hexact
  let p : MvPolynomial (Fin 3) ℝ :=
    ∏ l : Fin (M + 1), (MvPolynomial.X 2 - MvPolynomial.C (gaussLegendreNodes M l)) ^ 2
  have hp_deg : p.totalDegree ≤ 2 * (M + 1) := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    calc (∑ l : Fin (M + 1),
            ((MvPolynomial.X 2 - MvPolynomial.C (gaussLegendreNodes M l) :
              MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree)
        ≤ ∑ _l : Fin (M + 1), 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
          have h1 : (MvPolynomial.X (2 : Fin 3) -
              MvPolynomial.C (gaussLegendreNodes M l) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X 2).le
          omega
      _ = 2 * (M + 1) := by simp [mul_comm]
  have hzero :
      ∑ q : Fin (2 * (M + 1)) × Fin (M + 1),
          (chebyshevLegendreRule M).weights q *
            MvPolynomial.eval ((chebyshevLegendreRule M).nodes q).1 p = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hev : MvPolynomial.eval ((chebyshevLegendreRule M).nodes q).1 p = 0 := by
      simp only [p, map_prod, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        chebyshevLegendreRule_nodes, coe_sphericalPoint, sphericalVec_two]
      exact Finset.prod_eq_zero (Finset.mem_univ q.2) (by simp)
    rw [hev, mul_zero]
  have hint_pos :
      0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        MvPolynomial.eval u.1 p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ MvPolynomial.eval u.1 p
    have hf_cont : Continuous f := by
      have hc : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 2 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val
      have hfeq : f = fun u ↦ ∏ l : Fin (M + 1), (u.1 2 - gaussLegendreNodes M l) ^ 2 := by
        ext u
        simp [f, p, map_prod, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [hfeq]
      fun_prop
    have hf_nonneg : 0 ≤ f := fun u ↦ by
      simp only [f, p, map_prod, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    let u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 2 1, by simp⟩
    have hu0 : f u0 ≠ 0 := by
      simp only [f, p, map_prod, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero 2 ?_
      have hu02 : u0.1 2 = 1 := by simp [u0]
      rw [hu02, sub_ne_zero]
      exact (gaussLegendreNodes_mem_Ioo M l).2.ne'
    exact hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hf_nonneg hu0
  have hcontra := hexact p hp_deg
  rw [hzero] at hcontra
  linarith

/-- Normalized Chebyshev–Legendre discrete angular average over `S²`:
`(1 / (4π)) * ∑ p, (chebyshevLegendreRule M).weights p * g p`. -/
def clAvg (M : ℕ) (g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∑ p : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights p * g p

/-- Definitional unfolding of `Quadrature.clAvg`. -/
theorem clAvg_def (M : ℕ) (g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M g =
      (1 / (4 * Real.pi)) *
        ∑ p : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights p * g p := rfl

/-- Pointwise evaluation equation for `Quadrature.clAvg`. -/
theorem clAvg_apply (M : ℕ) (g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M g =
      (1 / (4 * Real.pi)) *
        ∑ p : Fin (2 * (M + 1)) × Fin (M + 1), (chebyshevLegendreRule M).weights p * g p := rfl

@[grind =]
theorem clAvg_zero (M : ℕ) : clAvg M (fun _ ↦ 0) = 0 := by
  simp [clAvg_def]

@[simp]
theorem clAvg_const (M : ℕ) (c : ℝ) : clAvg M (fun _ ↦ c) = c := by
  rw [clAvg_def, ← Finset.sum_mul, sum_weights_chebyshevLegendreRule]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Additivity of `Quadrature.clAvg`. -/
theorem clAvg_add (M : ℕ) (f g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M (fun p ↦ f p + g p) = clAvg M f + clAvg M g := by
  simp only [clAvg_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `Quadrature.clAvg`. -/
theorem clAvg_sub (M : ℕ) (f g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M (fun p ↦ f p - g p) = clAvg M f - clAvg M g := by
  simp only [clAvg_def, mul_sub, Finset.sum_sub_distrib]

/-- Negation under `Quadrature.clAvg`. -/
theorem clAvg_neg (M : ℕ) (g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M (fun p ↦ -g p) = -clAvg M g := by
  simp only [clAvg_def, mul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `Quadrature.clAvg`. -/
theorem clAvg_smul (M : ℕ) (c : ℝ) (g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ) :
    clAvg M (fun p ↦ c * g p) = c * clAvg M g := by
  simp only [clAvg_def, show ∀ p, (chebyshevLegendreRule M).weights p * (c * g p) =
    c * ((chebyshevLegendreRule M).weights p * g p) from fun _ ↦ by ring, ← Finset.mul_sum]
  ring

/-- Congruence under `Quadrature.clAvg`. -/
theorem clAvg_congr {M : ℕ} {f g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ}
    (h : ∀ p, f p = g p) : clAvg M f = clAvg M g :=
  congrArg (clAvg M) (funext h)

/-- Nonnegativity of `Quadrature.clAvg`. -/
theorem clAvg_nonneg {M : ℕ} {g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ}
    (hg : ∀ p, 0 ≤ g p) : 0 ≤ clAvg M g := by
  rw [clAvg_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (isPositive_chebyshevLegendreRule M p).le (hg p)

/-- Monotonicity of `Quadrature.clAvg`. -/
theorem clAvg_mono {M : ℕ} {f g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ}
    (hfg : ∀ p, f p ≤ g p) : clAvg M f ≤ clAvg M g := by
  have hnonneg : 0 ≤ clAvg M (fun p ↦ g p - f p) := clAvg_nonneg fun p ↦ sub_nonneg.mpr (hfg p)
  rw [clAvg_sub] at hnonneg
  linarith

/-- Uniform stability bound for `Quadrature.clAvg`. -/
theorem abs_clAvg_le {M : ℕ} {g : Fin (2 * (M + 1)) × Fin (M + 1) → ℝ} {C : ℝ}
    (hg : ∀ p, |g p| ≤ C) : |clAvg M g| ≤ C := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := clAvg_mono (M := M) (f := fun _ ↦ -C) (g := g) fun p ↦ (abs_le.mp (hg p)).1
    rwa [clAvg_const] at h
  · have h := clAvg_mono (M := M) (f := g) (g := fun _ ↦ C) fun p ↦ (abs_le.mp (hg p)).2
    rwa [clAvg_const] at h

/-- Exactness of `clAvg M` on `3`-variable polynomials of total degree at most `2 * M + 1`. -/
theorem clAvg_eval_mvPolynomial_eq_avg_integral (M : ℕ) (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.totalDegree ≤ 2 * M + 1) :
    clAvg M (fun q ↦ MvPolynomial.eval ((chebyshevLegendreRule M).nodes q).1 p) =
      (1 / (4 * Real.pi)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          MvPolynomial.eval u.1 p ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [clAvg_def, isExactOfDegree_chebyshevLegendreRule M p hp]

/-- First coordinate moment under `clAvg M` vanishes for every `M : ℕ`. -/
theorem clAvg_coord_eq_zero (M : ℕ) (i : Fin 3) :
    clAvg M (fun p ↦ ((chebyshevLegendreRule M).nodes p).1 i) = 0 := by
  have h := clAvg_eval_mvPolynomial_eq_avg_integral M (MvPolynomial.X i)
    (by simp [MvPolynomial.totalDegree_X])
  simp only [MvPolynomial.eval_X] at h
  have hint :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u.1 i ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
    have hmon := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd
      (n := 3) (fun j ↦ if j = i then 1 else 0) ⟨i, by simp⟩
    refine Eq.trans ?_ hmon
    congr 1
    funext u
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  rw [h, hint, mul_zero]

/-- Second coordinate moment under `clAvg M` for `1 ≤ M`: `clAvg M (Ω_i Ω_j) = (1/3) δ_{ij}`. -/
theorem clAvg_coord_mul_coord {M : ℕ} (hM : 1 ≤ M) (i j : Fin 3) :
    clAvg M (fun p ↦ ((chebyshevLegendreRule M).nodes p).1 i *
        ((chebyshevLegendreRule M).nodes p).1 j) =
      if i = j then 1 / 3 else 0 := by
  have hdeg : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤
      2 * M + 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
  have h := clAvg_eval_mvPolynomial_eq_avg_integral M (MvPolynomial.X i * MvPolynomial.X j) hdeg
  simp only [map_mul, MvPolynomial.eval_X] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, EuclideanGeometry.integral_coord_sq_toSphere_finThree i]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  · simp only [hij, ↓reduceIte]
    have hint :
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            u.1 i * u.1 j ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
      have hmon := EuclideanGeometry.integral_monomial_toSphere_eq_zero_of_odd (n := 3)
        (fun r ↦ if r = i ∨ r = j then 1 else 0) ⟨i, by simp⟩
      refine Eq.trans ?_ hmon
      congr 1
      funext u
      have hrest :
          ∏ r ∈ (Finset.univ.erase i).erase j, u.1 r ^ (if r = i ∨ r = j then 1 else 0) = 1 :=
        Finset.prod_eq_one fun r hr ↦ by
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hri, hrj]
      have hif_i : (if i = i ∨ i = j then 1 else 0) = 1 := by simp
      have hif_j : (if j = i ∨ j = j then 1 else 0) = 1 := by simp
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        hrest, hif_i, hif_j, pow_one, pow_one, mul_one]
    rw [hint, mul_zero]

/-- Sharpness at `M = 0`: `clAvg 0` evaluates `Ω_2 ^ 2` to `0` (`≠ 1 / 3`). -/
theorem clAvg_zero_coord_two_sq :
    clAvg 0 (fun p ↦ ((chebyshevLegendreRule 0).nodes p).1 2 *
        ((chebyshevLegendreRule 0).nodes p).1 2) = 0 := by
  rw [clAvg_def]
  have h0 :
      ∑ p : Fin (2 * (0 + 1)) × Fin (0 + 1),
          (chebyshevLegendreRule 0).weights p *
            (((chebyshevLegendreRule 0).nodes p).1 2 *
              ((chebyshevLegendreRule 0).nodes p).1 2) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by simp [Fin.eq_zero p.2, gaussLegendreNodes_zero_zero]
  rw [h0, mul_zero]

/-- Sharpness at `M = 0`: `clAvg 0` fails the isotropic second-moment identity (`0 ≠ 1 / 3`). -/
theorem clAvg_zero_coord_two_sq_ne :
    clAvg 0 (fun p ↦ ((chebyshevLegendreRule 0).nodes p).1 2 *
        ((chebyshevLegendreRule 0).nodes p).1 2) ≠ 1 / 3 := by
  rw [clAvg_zero_coord_two_sq]
  norm_num

end Quadrature

end
