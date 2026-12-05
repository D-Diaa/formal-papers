module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# First Lyapunov Coefficient and Planar Normal Form Reduction

Complex and real-coordinate formulas for the first Lyapunov coefficient at a planar Neimark–Sacker
bifurcation point, quadratic and cubic near-identity normal-form conjugacies removing all
non-resonant terms of degrees $2$ and $3$, the algebraic identity $\mathrm{Re}(\bar{\lambda}_0
c_1) = \mathcal{L}$, uniform $O(\|w\|^4)$ value and $O(\|w\|^3)$ derivative remainder estimates
for the polynomial normal-form conjugacy, and concrete non-resonance and Lyapunov witnesses.

## Main declarations

- **First Lyapunov coefficient & real-complex conversion**: `Dynamics.firstLyapunovCoeff`,
  `Dynamics.firstLyapunovCoeff_def`, `Dynamics.firstLyapunovCoeff_zero`,
  `Dynamics.re_conj_inv_neg_conj_sq_mul`, `Dynamics.complexCoeff20`, `Dynamics.complexCoeff11`,
  `Dynamics.complexCoeff02`, `Dynamics.complexCoeff30`, `Dynamics.complexCoeff21`,
  `Dynamics.complexCoeff12`, `Dynamics.complexCoeff03`, `Dynamics.complexCubicPoly`,
  `Dynamics.realCubicPoly_eq_complexCubicPoly_nl`, `Dynamics.realCubicPoly_eq_complexCubicPoly`.
- **Normal-form conjugacy & Lyapunov identity**: `Dynamics.nfH20`, `Dynamics.nfH11`,
  `Dynamics.nfH02`, `Dynamics.nfC30`, `Dynamics.nfC21`, `Dynamics.nfC12`, `Dynamics.nfC03`,
  `Dynamics.nfH30`, `Dynamics.nfH12`, `Dynamics.nfH03`, `Dynamics.nfNormalForm`,
  `Dynamics.nfConjugacy`, `Dynamics.IsNonresonantNormalForm`,
  `Dynamics.isNonresonantNormalForm_of_norm_eq_one`,
  `Dynamics.eventually_isNonresonantNormalForm`, `Dynamics.nfC21_re_eq_firstLyapunovCoeff`,
  `Dynamics.nfC21_div_re_eq_firstLyapunovCoeff`.
- **Residual estimates & differentiability**: `Dynamics.nfNormSum`, `Dynamics.nfResidualBound`,
  `Dynamics.nfResidualBound_def`, `Dynamics.nfResidualBound_nonneg`,
  `Dynamics.nfConjugacy_residual_O4`, `Dynamics.differentiable_nfConjugacy`,
  `Dynamics.differentiable_complexCubicPoly`, `Dynamics.differentiable_nfNormalForm`.
- **Concrete witnesses**: `Dynamics.pythagoreanUnit`, `Dynamics.pythagoreanUnit_def`,
  `Dynamics.isNonresonantNormalForm_pythagorean`,
  `Dynamics.firstLyapunovCoeff_pythagorean_neg`, `Dynamics.not_isNonresonantNormalForm_I`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### 1. First Lyapunov coefficient and real-to-complex cubic Taylor algebra -/

section FirstLyapunov

/-- Complex-coordinate first Lyapunov coefficient $\mathcal{L}$ at a unit-circle multiplier
$\lambda \in S^1 \setminus \{1\}$ with quadratic and resonant cubic Taylor coefficients
$g_{20}, g_{11}, g_{02}, g_{21}$. -/
noncomputable def firstLyapunovCoeff (lam g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) : ℝ :=
  -(((1 - 2 * lam) * (starRingEnd ℂ lam) ^ 2 / (1 - lam)) * g₁₁ * g₂₀).re -
    (1 / 2 : ℝ) * ‖g₁₁‖ ^ 2 - ‖g₀₂‖ ^ 2 + (starRingEnd ℂ lam * g₂₁).re

/-- Definitional expansion of `Dynamics.firstLyapunovCoeff`. -/
theorem firstLyapunovCoeff_def (lam g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) :
    firstLyapunovCoeff lam g₂₀ g₁₁ g₀₂ g₂₁ =
      -(((1 - 2 * lam) * (starRingEnd ℂ lam) ^ 2 / (1 - lam)) * g₁₁ * g₂₀).re -
        (1 / 2 : ℝ) * ‖g₁₁‖ ^ 2 - ‖g₀₂‖ ^ 2 + (starRingEnd ℂ lam * g₂₁).re := rfl

@[simp]
theorem firstLyapunovCoeff_zero (lam : ℂ) : firstLyapunovCoeff lam 0 0 0 0 = 0 := by
  simp [firstLyapunovCoeff]

private lemma mul_conj_eq_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    u * starRingEnd ℂ u = 1 := by
  have hns : (Complex.normSq u : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  simpa [Complex.mul_conj] using hns

/-- Reversal of the resonant cubic real part under local inversion at a unit-circle multiplier
$\lambda_0 \in S^1$: the inverse multiplier $\overline{\lambda_0}$ paired with
$-\overline{\lambda_0}^2 c_1$ negates $\mathrm{Re}(\overline{\lambda_0} c_1)$. -/
theorem re_conj_inv_neg_conj_sq_mul {lam : ℂ} (hnorm : ‖lam‖ = 1) (c₁ : ℂ) :
    (starRingEnd ℂ (starRingEnd ℂ lam) * (-(starRingEnd ℂ lam) ^ 2 * c₁)).re =
      -(starRingEnd ℂ lam * c₁).re := by
  have hmul := mul_conj_eq_one_of_norm_eq_one hnorm
  have hpow : lam * (starRingEnd ℂ lam) ^ 2 = starRingEnd ℂ lam := by
    calc
      lam * (starRingEnd ℂ lam) ^ 2 = (lam * starRingEnd ℂ lam) * starRingEnd ℂ lam := by ring
      _ = starRingEnd ℂ lam := by rw [hmul, one_mul]
  rw [Complex.conj_conj,
    show lam * (-(starRingEnd ℂ lam) ^ 2 * c₁) = -(lam * (starRingEnd ℂ lam) ^ 2) * c₁ by ring,
    hpow, show -(starRingEnd ℂ lam) * c₁ = -(starRingEnd ℂ lam * c₁) by ring, Complex.neg_re]

/-- Complex Taylor coefficient $g_{20} = \frac{1}{2}\partial_{zz}(F + iG)(0)$ from real partials. -/
noncomputable def complexCoeff20 (F_XX F_XY F_YY G_XX G_XY G_YY : ℝ) : ℂ :=
  ((F_XX - F_YY + 2 * G_XY : ℝ) + Complex.I * (G_XX - G_YY - 2 * F_XY : ℝ)) / 8

/-- Definitional expansion of `Dynamics.complexCoeff20`. -/
theorem complexCoeff20_def (F_XX F_XY F_YY G_XX G_XY G_YY : ℝ) :
    complexCoeff20 F_XX F_XY F_YY G_XX G_XY G_YY =
      ((F_XX - F_YY + 2 * G_XY : ℝ) + Complex.I * (G_XX - G_YY - 2 * F_XY : ℝ)) / 8 := rfl

@[simp] theorem complexCoeff20_zero : complexCoeff20 0 0 0 0 0 0 = 0 := by simp [complexCoeff20]

/-- Complex Taylor coefficient $g_{11} = \partial_{z\bar{z}}(F + iG)(0)$ from real partials. -/
noncomputable def complexCoeff11 (F_XX F_YY G_XX G_YY : ℝ) : ℂ :=
  ((F_XX + F_YY : ℝ) + Complex.I * (G_XX + G_YY : ℝ)) / 4

/-- Definitional expansion of `Dynamics.complexCoeff11`. -/
theorem complexCoeff11_def (F_XX F_YY G_XX G_YY : ℝ) :
    complexCoeff11 F_XX F_YY G_XX G_YY =
      ((F_XX + F_YY : ℝ) + Complex.I * (G_XX + G_YY : ℝ)) / 4 := rfl

@[simp] theorem complexCoeff11_zero : complexCoeff11 0 0 0 0 = 0 := by simp [complexCoeff11]

/-- Complex Taylor coefficient $g_{02} = \frac{1}{2}\partial_{\bar{z}\bar{z}}(F + iG)(0)$ from
real partials. -/
noncomputable def complexCoeff02 (F_XX F_XY F_YY G_XX G_XY G_YY : ℝ) : ℂ :=
  ((F_XX - F_YY - 2 * G_XY : ℝ) + Complex.I * (G_XX - G_YY + 2 * F_XY : ℝ)) / 8

/-- Definitional expansion of `Dynamics.complexCoeff02`. -/
theorem complexCoeff02_def (F_XX F_XY F_YY G_XX G_XY G_YY : ℝ) :
    complexCoeff02 F_XX F_XY F_YY G_XX G_XY G_YY =
      ((F_XX - F_YY - 2 * G_XY : ℝ) + Complex.I * (G_XX - G_YY + 2 * F_XY : ℝ)) / 8 := rfl

@[simp] theorem complexCoeff02_zero : complexCoeff02 0 0 0 0 0 0 = 0 := by simp [complexCoeff02]

/-- Complex Taylor coefficient $g_{30} = \frac{1}{6}\partial_{zzz}(F + iG)(0)$ from real
partials. -/
noncomputable def complexCoeff30 (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) : ℂ :=
  ((F_XXX - 3 * F_XYY + 3 * G_XXY - G_YYY : ℝ) +
    Complex.I * (G_XXX - 3 * G_XYY - 3 * F_XXY + F_YYY : ℝ)) / 48

/-- Definitional expansion of `Dynamics.complexCoeff30`. -/
theorem complexCoeff30_def (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) :
    complexCoeff30 F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY =
      ((F_XXX - 3 * F_XYY + 3 * G_XXY - G_YYY : ℝ) +
        Complex.I * (G_XXX - 3 * G_XYY - 3 * F_XXY + F_YYY : ℝ)) / 48 := rfl

@[simp] theorem complexCoeff30_zero : complexCoeff30 0 0 0 0 0 0 0 0 = 0 := by
  simp [complexCoeff30]

/-- Complex Taylor coefficient $g_{21} = \frac{1}{2}\partial_{zz\bar{z}}(F + iG)(0)$ from
real partials. -/
noncomputable def complexCoeff21 (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) : ℂ :=
  ((F_XXX + F_XYY + G_XXY + G_YYY : ℝ) +
    Complex.I * (G_XXX + G_XYY - F_XXY - F_YYY : ℝ)) / 16

/-- Definitional expansion of `Dynamics.complexCoeff21`. -/
theorem complexCoeff21_def (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) :
    complexCoeff21 F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY =
      ((F_XXX + F_XYY + G_XXY + G_YYY : ℝ) +
        Complex.I * (G_XXX + G_XYY - F_XXY - F_YYY : ℝ)) / 16 := rfl

@[simp] theorem complexCoeff21_zero : complexCoeff21 0 0 0 0 0 0 0 0 = 0 := by
  simp [complexCoeff21]

/-- Complex Taylor coefficient $g_{12} = \frac{1}{2}\partial_{z\bar{z}\bar{z}}(F + iG)(0)$ from
real partials. -/
noncomputable def complexCoeff12 (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) : ℂ :=
  ((F_XXX + F_XYY - G_XXY - G_YYY : ℝ) +
    Complex.I * (G_XXX + G_XYY + F_XXY + F_YYY : ℝ)) / 16

/-- Definitional expansion of `Dynamics.complexCoeff12`. -/
theorem complexCoeff12_def (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) :
    complexCoeff12 F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY =
      ((F_XXX + F_XYY - G_XXY - G_YYY : ℝ) +
        Complex.I * (G_XXX + G_XYY + F_XXY + F_YYY : ℝ)) / 16 := rfl

@[simp] theorem complexCoeff12_zero : complexCoeff12 0 0 0 0 0 0 0 0 = 0 := by
  simp [complexCoeff12]

/-- Complex Taylor coefficient $g_{03} = \frac{1}{6}\partial_{\bar{z}\bar{z}\bar{z}}(F + iG)(0)$
from real partials. -/
noncomputable def complexCoeff03 (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) : ℂ :=
  ((F_XXX - 3 * F_XYY - 3 * G_XXY + G_YYY : ℝ) +
    Complex.I * (G_XXX - 3 * G_XYY + 3 * F_XXY - F_YYY : ℝ)) / 48

/-- Definitional expansion of `Dynamics.complexCoeff03`. -/
theorem complexCoeff03_def (F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY : ℝ) :
    complexCoeff03 F_XXX F_XXY F_XYY F_YYY G_XXX G_XXY G_XYY G_YYY =
      ((F_XXX - 3 * F_XYY - 3 * G_XXY + G_YYY : ℝ) +
        Complex.I * (G_XXX - 3 * G_XYY + 3 * F_XXY - F_YYY : ℝ)) / 48 := rfl

@[simp] theorem complexCoeff03_zero : complexCoeff03 0 0 0 0 0 0 0 0 = 0 := by
  simp [complexCoeff03]

/-- Complex cubic Taylor polynomial
$P(z) = \lambda z + g_{20} z^2 + g_{11} z\bar{z} + g_{02}\bar{z}^2 +
g_{30} z^3 + g_{21} z^2\bar{z} + g_{12} z\bar{z}^2 + g_{03}\bar{z}^3$. -/
def complexCubicPoly (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ z : ℂ) : ℂ :=
  lam * z + g₂₀ * z ^ 2 + g₁₁ * z * starRingEnd ℂ z + g₀₂ * (starRingEnd ℂ z) ^ 2 +
    g₃₀ * z ^ 3 + g₂₁ * z ^ 2 * starRingEnd ℂ z + g₁₂ * z * (starRingEnd ℂ z) ^ 2 +
    g₀₃ * (starRingEnd ℂ z) ^ 3

/-- Definitional expansion of `Dynamics.complexCubicPoly`. -/
theorem complexCubicPoly_def (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ z : ℂ) :
    complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ z =
      lam * z + g₂₀ * z ^ 2 + g₁₁ * z * starRingEnd ℂ z + g₀₂ * (starRingEnd ℂ z) ^ 2 +
        g₃₀ * z ^ 3 + g₂₁ * z ^ 2 * starRingEnd ℂ z + g₁₂ * z * (starRingEnd ℂ z) ^ 2 +
        g₀₃ * (starRingEnd ℂ z) ^ 3 := rfl

@[simp] theorem complexCubicPoly_zero (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) :
    complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ 0 = 0 := by simp [complexCubicPoly]

/-- Exact equivalence between the nonlinear quadratic-cubic real polynomial map in $(X, Y)$ and
its Wirtinger complex polynomial expansion in $z = X + iY$ and $\bar{z} = X - iY$. -/
theorem realCubicPoly_eq_complexCubicPoly_nl
    (c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃ d₂₀ d₁₁ d₀₂ d₃₀ d₂₁ d₁₂ d₀₃ X Y : ℝ) :
    ((c₂₀ * X ^ 2 + c₁₁ * X * Y + c₀₂ * Y ^ 2 +
        c₃₀ * X ^ 3 + c₂₁ * X ^ 2 * Y + c₁₂ * X * Y ^ 2 + c₀₃ * Y ^ 3 : ℝ) : ℂ) +
      Complex.I * ((d₂₀ * X ^ 2 + d₁₁ * X * Y + d₀₂ * Y ^ 2 +
        d₃₀ * X ^ 3 + d₂₁ * X ^ 2 * Y + d₁₂ * X * Y ^ 2 + d₀₃ * Y ^ 3 : ℝ) : ℂ) =
      complexCubicPoly 0
        (complexCoeff20 (2 * c₂₀) c₁₁ (2 * c₀₂) (2 * d₂₀) d₁₁ (2 * d₀₂))
        (complexCoeff11 (2 * c₂₀) (2 * c₀₂) (2 * d₂₀) (2 * d₀₂))
        (complexCoeff02 (2 * c₂₀) c₁₁ (2 * c₀₂) (2 * d₂₀) d₁₁ (2 * d₀₂))
        (complexCoeff30 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff21 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff12 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff03 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        ((X : ℂ) + Complex.I * (Y : ℂ)) := by
  have hconj : starRingEnd ℂ ((X : ℂ) + Complex.I * (Y : ℂ)) = (X : ℂ) - Complex.I * (Y : ℂ) := by
    simp [sub_eq_add_neg]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  simp only [complexCubicPoly_def, complexCoeff20_def, complexCoeff11_def, complexCoeff02_def,
    complexCoeff30_def, complexCoeff21_def, complexCoeff12_def, complexCoeff03_def, hconj]
  push_cast; ring_nf; simp only [Complex.I_sq, hI3, hI4]; ring

/-- Exact equivalence between a real cubic polynomial map in normal-form linear coordinates
$(\alpha X - \beta Y + \dots,\; \beta X + \alpha Y + \dots)$ and `complexCubicPoly` at
$\lambda = \alpha + i\beta$ and $z = X + iY$. -/
theorem realCubicPoly_eq_complexCubicPoly
    (α β c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃ d₂₀ d₁₁ d₀₂ d₃₀ d₂₁ d₁₂ d₀₃ X Y : ℝ) :
    ((α * X - β * Y + c₂₀ * X ^ 2 + c₁₁ * X * Y + c₀₂ * Y ^ 2 +
        c₃₀ * X ^ 3 + c₂₁ * X ^ 2 * Y + c₁₂ * X * Y ^ 2 + c₀₃ * Y ^ 3 : ℝ) : ℂ) +
      Complex.I * ((β * X + α * Y + d₂₀ * X ^ 2 + d₁₁ * X * Y + d₀₂ * Y ^ 2 +
        d₃₀ * X ^ 3 + d₂₁ * X ^ 2 * Y + d₁₂ * X * Y ^ 2 + d₀₃ * Y ^ 3 : ℝ) : ℂ) =
      complexCubicPoly ((α : ℂ) + Complex.I * (β : ℂ))
        (complexCoeff20 (2 * c₂₀) c₁₁ (2 * c₀₂) (2 * d₂₀) d₁₁ (2 * d₀₂))
        (complexCoeff11 (2 * c₂₀) (2 * c₀₂) (2 * d₂₀) (2 * d₀₂))
        (complexCoeff02 (2 * c₂₀) c₁₁ (2 * c₀₂) (2 * d₂₀) d₁₁ (2 * d₀₂))
        (complexCoeff30 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff21 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff12 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        (complexCoeff03 (6 * c₃₀) (2 * c₂₁) (2 * c₁₂) (6 * c₀₃)
          (6 * d₃₀) (2 * d₂₁) (2 * d₁₂) (6 * d₀₃))
        ((X : ℂ) + Complex.I * (Y : ℂ)) := by
  have hnl := realCubicPoly_eq_complexCubicPoly_nl c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃
    d₂₀ d₁₁ d₀₂ d₃₀ d₂₁ d₁₂ d₀₃ X Y
  have hlin : (((α * X - β * Y : ℝ) : ℂ) + Complex.I * ((β * X + α * Y : ℝ) : ℂ)) =
      ((α : ℂ) + Complex.I * (β : ℂ)) * ((X : ℂ) + Complex.I * (Y : ℂ)) := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  calc _ = (((α * X - β * Y : ℝ) : ℂ) + Complex.I * ((β * X + α * Y : ℝ) : ℂ)) +
        (((c₂₀ * X ^ 2 + c₁₁ * X * Y + c₀₂ * Y ^ 2 +
          c₃₀ * X ^ 3 + c₂₁ * X ^ 2 * Y + c₁₂ * X * Y ^ 2 + c₀₃ * Y ^ 3 : ℝ) : ℂ) +
        Complex.I * ((d₂₀ * X ^ 2 + d₁₁ * X * Y + d₀₂ * Y ^ 2 +
          d₃₀ * X ^ 3 + d₂₁ * X ^ 2 * Y + d₁₂ * X * Y ^ 2 + d₀₃ * Y ^ 3 : ℝ) : ℂ)) := by
        push_cast; ring
    _ = _ := by rw [hlin, hnl]; simp only [complexCubicPoly_def, zero_mul, zero_add]; ring

end FirstLyapunov

/-! ### 2. Near-identity normal-form conjugacy coefficients and Lyapunov identity -/

section NormalFormCoeffs

/-- Quadratic $w^2$ normal-form conjugacy coefficient $h_{20} = g_{20} / (\lambda^2 - \lambda)$. -/
noncomputable def nfH20 (lam g₂₀ : ℂ) : ℂ := g₂₀ / (lam ^ 2 - lam)

/-- Definitional expansion of `Dynamics.nfH20`. -/
theorem nfH20_def (lam g₂₀ : ℂ) : nfH20 lam g₂₀ = g₂₀ / (lam ^ 2 - lam) := rfl

@[simp] theorem nfH20_zero (lam : ℂ) : nfH20 lam 0 = 0 := by simp [nfH20]

/-- Quadratic $w\bar{w}$ normal-form conjugacy coefficient
$h_{11} = g_{11} / (|\lambda|^2 - \lambda)$. -/
noncomputable def nfH11 (lam g₁₁ : ℂ) : ℂ := g₁₁ / ((‖lam‖ ^ 2 : ℂ) - lam)

/-- Definitional expansion of `Dynamics.nfH11`. -/
theorem nfH11_def (lam g₁₁ : ℂ) : nfH11 lam g₁₁ = g₁₁ / ((‖lam‖ ^ 2 : ℂ) - lam) := rfl

@[simp] theorem nfH11_zero (lam : ℂ) : nfH11 lam 0 = 0 := by simp [nfH11]

/-- Quadratic $\bar{w}^2$ normal-form conjugacy coefficient
$h_{02} = g_{02} / (\bar{\lambda}^2 - \lambda)$. -/
noncomputable def nfH02 (lam g₀₂ : ℂ) : ℂ := g₀₂ / ((starRingEnd ℂ lam) ^ 2 - lam)

/-- Definitional expansion of `Dynamics.nfH02`. -/
theorem nfH02_def (lam g₀₂ : ℂ) : nfH02 lam g₀₂ = g₀₂ / ((starRingEnd ℂ lam) ^ 2 - lam) := rfl

@[simp] theorem nfH02_zero (lam : ℂ) : nfH02 lam 0 = 0 := by simp [nfH02]

/-- Cubic $w^3$ homological right-hand side $2 g_{20} h_{20} + g_{11} \bar{h}_{02} + g_{30}$. -/
noncomputable def nfC30 (lam g₂₀ g₁₁ g₀₂ g₃₀ : ℂ) : ℂ :=
  2 * g₂₀ * nfH20 lam g₂₀ + g₁₁ * starRingEnd ℂ (nfH02 lam g₀₂) + g₃₀

/-- Definitional expansion of `Dynamics.nfC30`. -/
theorem nfC30_def (lam g₂₀ g₁₁ g₀₂ g₃₀ : ℂ) :
    nfC30 lam g₂₀ g₁₁ g₀₂ g₃₀ =
      2 * g₂₀ * nfH20 lam g₂₀ + g₁₁ * starRingEnd ℂ (nfH02 lam g₀₂) + g₃₀ := rfl

@[simp] theorem nfC30_zero (lam : ℂ) : nfC30 lam 0 0 0 0 = 0 := by simp [nfC30]

/-- Resonant cubic normal-form coefficient
$c_{21} = 2 g_{20} h_{11} + g_{11}(\bar{h}_{11} + h_{20}) + 2 g_{02}\bar{h}_{02} + g_{21}$. -/
noncomputable def nfC21 (lam g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) : ℂ :=
  2 * g₂₀ * nfH11 lam g₁₁ + g₁₁ * (starRingEnd ℂ (nfH11 lam g₁₁) + nfH20 lam g₂₀) +
    2 * g₀₂ * starRingEnd ℂ (nfH02 lam g₀₂) + g₂₁

/-- Definitional expansion of `Dynamics.nfC21`. -/
theorem nfC21_def (lam g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) :
    nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ =
      2 * g₂₀ * nfH11 lam g₁₁ + g₁₁ * (starRingEnd ℂ (nfH11 lam g₁₁) + nfH20 lam g₂₀) +
        2 * g₀₂ * starRingEnd ℂ (nfH02 lam g₀₂) + g₂₁ := rfl

@[simp] theorem nfC21_zero (lam : ℂ) : nfC21 lam 0 0 0 0 = 0 := by simp [nfC21]

/-- Cubic $w\bar{w}^2$ homological right-hand side
$2 g_{20} h_{02} + g_{11}(h_{11} + \bar{h}_{20}) + 2 g_{02}\bar{h}_{11} + g_{12}$. -/
noncomputable def nfC12 (lam g₂₀ g₁₁ g₀₂ g₁₂ : ℂ) : ℂ :=
  2 * g₂₀ * nfH02 lam g₀₂ + g₁₁ * (nfH11 lam g₁₁ + starRingEnd ℂ (nfH20 lam g₂₀)) +
    2 * g₀₂ * starRingEnd ℂ (nfH11 lam g₁₁) + g₁₂

/-- Definitional expansion of `Dynamics.nfC12`. -/
theorem nfC12_def (lam g₂₀ g₁₁ g₀₂ g₁₂ : ℂ) :
    nfC12 lam g₂₀ g₁₁ g₀₂ g₁₂ =
      2 * g₂₀ * nfH02 lam g₀₂ + g₁₁ * (nfH11 lam g₁₁ + starRingEnd ℂ (nfH20 lam g₂₀)) +
        2 * g₀₂ * starRingEnd ℂ (nfH11 lam g₁₁) + g₁₂ := rfl

@[simp] theorem nfC12_zero (lam : ℂ) : nfC12 lam 0 0 0 0 = 0 := by simp [nfC12]

/-- Cubic $\bar{w}^3$ homological right-hand side
$g_{11} h_{02} + 2 g_{02}\bar{h}_{20} + g_{03}$. -/
noncomputable def nfC03 (lam g₂₀ g₁₁ g₀₂ g₀₃ : ℂ) : ℂ :=
  g₁₁ * nfH02 lam g₀₂ + 2 * g₀₂ * starRingEnd ℂ (nfH20 lam g₂₀) + g₀₃

/-- Definitional expansion of `Dynamics.nfC03`. -/
theorem nfC03_def (lam g₂₀ g₁₁ g₀₂ g₀₃ : ℂ) :
    nfC03 lam g₂₀ g₁₁ g₀₂ g₀₃ =
      g₁₁ * nfH02 lam g₀₂ + 2 * g₀₂ * starRingEnd ℂ (nfH20 lam g₂₀) + g₀₃ := rfl

@[simp] theorem nfC03_zero (lam : ℂ) : nfC03 lam 0 0 0 0 = 0 := by simp [nfC03]

/-- Cubic $w^3$ normal-form conjugacy coefficient. -/
noncomputable def nfH30 (lam g₂₀ g₁₁ g₀₂ g₃₀ : ℂ) : ℂ :=
  nfC30 lam g₂₀ g₁₁ g₀₂ g₃₀ / (lam ^ 3 - lam)

/-- Definitional expansion of `Dynamics.nfH30`. -/
theorem nfH30_def (lam g₂₀ g₁₁ g₀₂ g₃₀ : ℂ) :
    nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀ = nfC30 lam g₂₀ g₁₁ g₀₂ g₃₀ / (lam ^ 3 - lam) := rfl

@[simp] theorem nfH30_zero (lam : ℂ) : nfH30 lam 0 0 0 0 = 0 := by simp [nfH30]

/-- Cubic $w\bar{w}^2$ normal-form conjugacy coefficient. -/
noncomputable def nfH12 (lam g₂₀ g₁₁ g₀₂ g₁₂ : ℂ) : ℂ :=
  nfC12 lam g₂₀ g₁₁ g₀₂ g₁₂ / ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam)

/-- Definitional expansion of `Dynamics.nfH12`. -/
theorem nfH12_def (lam g₂₀ g₁₁ g₀₂ g₁₂ : ℂ) :
    nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂ =
      nfC12 lam g₂₀ g₁₁ g₀₂ g₁₂ / ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam) := rfl

@[simp] theorem nfH12_zero (lam : ℂ) : nfH12 lam 0 0 0 0 = 0 := by simp [nfH12]

/-- Cubic $\bar{w}^3$ normal-form conjugacy coefficient. -/
noncomputable def nfH03 (lam g₂₀ g₁₁ g₀₂ g₀₃ : ℂ) : ℂ :=
  nfC03 lam g₂₀ g₁₁ g₀₂ g₀₃ / ((starRingEnd ℂ lam) ^ 3 - lam)

/-- Definitional expansion of `Dynamics.nfH03`. -/
theorem nfH03_def (lam g₂₀ g₁₁ g₀₂ g₀₃ : ℂ) :
    nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃ =
      nfC03 lam g₂₀ g₁₁ g₀₂ g₀₃ / ((starRingEnd ℂ lam) ^ 3 - lam) := rfl

@[simp] theorem nfH03_zero (lam : ℂ) : nfH03 lam 0 0 0 0 = 0 := by simp [nfH03]

/-- Truncated cubic normal-form map $N(w) = \lambda w + c_{21} w^2 \bar{w}$. -/
def nfNormalForm (lam c₂₁ w : ℂ) : ℂ := lam * w + c₂₁ * w ^ 2 * starRingEnd ℂ w

/-- Definitional expansion of `Dynamics.nfNormalForm`. -/
theorem nfNormalForm_def (lam c₂₁ w : ℂ) :
    nfNormalForm lam c₂₁ w = lam * w + c₂₁ * w ^ 2 * starRingEnd ℂ w := rfl

@[simp] theorem nfNormalForm_zero (lam c₂₁ : ℂ) : nfNormalForm lam c₂₁ 0 = 0 := by
  simp [nfNormalForm]

/-- Near-identity quadratic-plus-cubic polynomial conjugacy map
$\Phi(w) = w + h_{20} w^2 + h_{11} w\bar{w} + h_{02} \bar{w}^2 +
h_{30} w^3 + h_{12} w\bar{w}^2 + h_{03}\bar{w}^3$. -/
def nfConjugacy (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w : ℂ) : ℂ :=
  w + h₂₀ * w ^ 2 + h₁₁ * w * starRingEnd ℂ w + h₀₂ * (starRingEnd ℂ w) ^ 2 +
    h₃₀ * w ^ 3 + h₁₂ * w * (starRingEnd ℂ w) ^ 2 + h₀₃ * (starRingEnd ℂ w) ^ 3

/-- Definitional expansion of `Dynamics.nfConjugacy`. -/
theorem nfConjugacy_def (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w : ℂ) :
    nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w =
      w + h₂₀ * w ^ 2 + h₁₁ * w * starRingEnd ℂ w + h₀₂ * (starRingEnd ℂ w) ^ 2 +
        h₃₀ * w ^ 3 + h₁₂ * w * (starRingEnd ℂ w) ^ 2 + h₀₃ * (starRingEnd ℂ w) ^ 3 := rfl

@[simp] theorem nfConjugacy_zero (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) :
    nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ 0 = 0 := by simp [nfConjugacy]

/-- Nonvanishing of all six quadratic and cubic homological denominators for the normal-form
conjugacy at multiplier $\lambda \in \mathbb{C}$. -/
def IsNonresonantNormalForm (lam : ℂ) : Prop :=
  lam ^ 2 - lam ≠ 0 ∧ ((‖lam‖ ^ 2 : ℂ) - lam) ≠ 0 ∧ (starRingEnd ℂ lam) ^ 2 - lam ≠ 0 ∧
    lam ^ 3 - lam ≠ 0 ∧ ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam) ≠ 0 ∧
    (starRingEnd ℂ lam) ^ 3 - lam ≠ 0

/-- Definitional expansion of `Dynamics.IsNonresonantNormalForm`. -/
theorem isNonresonantNormalForm_def (lam : ℂ) :
    IsNonresonantNormalForm lam =
      (lam ^ 2 - lam ≠ 0 ∧ ((‖lam‖ ^ 2 : ℂ) - lam) ≠ 0 ∧
        (starRingEnd ℂ lam) ^ 2 - lam ≠ 0 ∧ lam ^ 3 - lam ≠ 0 ∧
        ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam) ≠ 0 ∧
        (starRingEnd ℂ lam) ^ 3 - lam ≠ 0) := rfl

@[simp, grind =] theorem isNonresonantNormalForm_iff {lam : ℂ} :
    IsNonresonantNormalForm lam ↔
      lam ^ 2 - lam ≠ 0 ∧ ((‖lam‖ ^ 2 : ℂ) - lam) ≠ 0 ∧
        (starRingEnd ℂ lam) ^ 2 - lam ≠ 0 ∧ lam ^ 3 - lam ≠ 0 ∧
        ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam) ≠ 0 ∧
        (starRingEnd ℂ lam) ^ 3 - lam ≠ 0 := Iff.rfl

private lemma conj_pow_sub_ne_zero {lam : ℂ} (hmul : lam * starRingEnd ℂ lam = 1) {k : ℕ}
    (hnek : lam ^ (k + 1) ≠ 1) : (starRingEnd ℂ lam) ^ k - lam ≠ 0 := by
  intro heq
  have h0 := congrArg (fun z ↦ lam ^ k * z) heq
  have h1 : lam ^ k * ((starRingEnd ℂ lam) ^ k - lam) = 1 - lam ^ (k + 1) := by
    calc lam ^ k * ((starRingEnd ℂ lam) ^ k - lam) =
          (lam * starRingEnd ℂ lam) ^ k - lam ^ (k + 1) := by ring
      _ = 1 - lam ^ (k + 1) := by rw [hmul, one_pow]
  rw [h1, mul_zero] at h0
  exact hnek (sub_eq_zero.mp h0).symm

/-- Unit-circle multipliers satisfying the strong non-resonance conditions
$\lambda^k \neq 1$ for $k \in \{1, 2, 3, 4\}$ satisfy `IsNonresonantNormalForm`. -/
theorem isNonresonantNormalForm_of_norm_eq_one {lam : ℂ} (hnorm : ‖lam‖ = 1)
    (hne1 : lam ≠ 1) (hne2 : lam ^ 2 ≠ 1) (hne3 : lam ^ 3 ≠ 1) (hne4 : lam ^ 4 ≠ 1) :
    IsNonresonantNormalForm lam := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hmul := mul_conj_eq_one_of_norm_eq_one hnorm
  refine ⟨?_, ?_, conj_pow_sub_ne_zero hmul hne3, ?_, ?_, conj_pow_sub_ne_zero hmul hne4⟩
  · rw [show lam ^ 2 - lam = lam * (lam - 1) by ring]
    exact mul_ne_zero hlam0 (sub_ne_zero.mpr hne1)
  · rw [hnorm]; norm_num; exact sub_ne_zero.mpr hne1.symm
  · rw [show lam ^ 3 - lam = lam * (lam ^ 2 - 1) by ring]
    exact mul_ne_zero hlam0 (sub_ne_zero.mpr hne2)
  · rw [hnorm]; norm_num
    simpa [pow_one] using conj_pow_sub_ne_zero (k := 1) hmul (by simpa using hne2)

/-- Continuity of $\lambda$ at $0$ preserves `IsNonresonantNormalForm` in a neighborhood of $0$
whenever $\lambda(0) \in S^1$ satisfies $\lambda(0)^k \neq 1$ ($1 \le k \le 4$). -/
theorem eventually_isNonresonantNormalForm {lam : ℝ → ℂ} (hcont : ContinuousAt lam 0)
    (hnorm : ‖lam 0‖ = 1) (hne1 : lam 0 ≠ 1) (hne2 : (lam 0) ^ 2 ≠ 1)
    (hne3 : (lam 0) ^ 3 ≠ 1) (hne4 : (lam 0) ^ 4 ≠ 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), IsNonresonantNormalForm (lam ε) := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ :=
    isNonresonantNormalForm_of_norm_eq_one hnorm hne1 hne2 hne3 hne4
  have hconj : ContinuousAt (fun ε ↦ starRingEnd ℂ (lam ε)) 0 :=
    Complex.continuous_conj.continuousAt.comp hcont
  have hnorm2 : ContinuousAt (fun ε ↦ (‖lam ε‖ ^ 2 : ℂ)) 0 := by fun_prop
  filter_upwards [(by fun_prop : ContinuousAt (fun ε ↦ (lam ε) ^ 2 - lam ε) 0).eventually_ne hd1,
    (by fun_prop : ContinuousAt (fun ε ↦ ((‖lam ε‖ ^ 2 : ℂ) - lam ε)) 0).eventually_ne hd2,
    ((hconj.pow 2).sub hcont).eventually_ne hd3,
    (by fun_prop : ContinuousAt (fun ε ↦ (lam ε) ^ 3 - lam ε) 0).eventually_ne hd4,
    ((hnorm2.mul hconj).sub hcont).eventually_ne hd5,
    ((hconj.pow 3).sub hcont).eventually_ne hd6] with ε e1 e2 e3 e4 e5 e6
  exact ⟨e1, e2, e3, e4, e5, e6⟩

private lemma re_one_div_sub_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    (1 / (u - 1)).re = -(1 / 2 : ℝ) := by
  have hmul := mul_conj_eq_one_of_norm_eq_one hu
  have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hconj_sub : starRingEnd ℂ u - 1 ≠ 0 := by
    intro h0; apply hu1; simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp h0)
  have hsum : 1 / (u - 1) + starRingEnd ℂ (1 / (u - 1)) = -1 := by
    rw [map_div₀, map_one, map_sub, map_one]
    have h_eq : 1 / (starRingEnd ℂ u - 1) = u / (1 - u) := by
      field_simp [hconj_sub, sub_ne_zero.mpr hu1.symm]
      calc 1 - u = u * starRingEnd ℂ u - u := by rw [hmul]
        _ = (starRingEnd ℂ u - 1) * u := by ring
    rw [h_eq]; field_simp [hu_sub, sub_ne_zero.mpr hu1.symm]; ring
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at hre; linarith

/-- Fundamental algebraic identity connecting the resonant cubic normal-form coefficient $c_{21}$
to the first Lyapunov coefficient $\mathcal{L}$ at a unit-circle multiplier $\lambda \in S^1$ with
$\lambda \neq 1$ and $\lambda^3 \neq 1$:
$\mathrm{Re}(\bar{\lambda}\, c_{21}) = \mathcal{L}$. -/
theorem nfC21_re_eq_firstLyapunovCoeff {lam : ℂ} (hnorm : ‖lam‖ = 1)
    (hne1 : lam ≠ 1) (hne3 : lam ^ 3 ≠ 1) (g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) :
    (starRingEnd ℂ lam * nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁).re =
      firstLyapunovCoeff lam g₂₀ g₁₁ g₀₂ g₂₁ := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hmul := mul_conj_eq_one_of_norm_eq_one hnorm
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hlam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have h1m_conj : 1 - starRingEnd ℂ lam ≠ 0 := by
    intro h0; apply hne1; simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp h0).symm
  have h2m : lam ^ 2 - starRingEnd ℂ lam ≠ 0 := by
    intro h0; apply hne3
    have := congrArg (fun z ↦ lam * z) h0
    rw [show lam * (lam ^ 2 - starRingEnd ℂ lam) = lam ^ 3 - lam * starRingEnd ℂ lam by ring,
      hmul, mul_zero] at this
    exact sub_eq_zero.mp this
  have hh20 : nfH20 lam g₂₀ = g₂₀ / (lam * (lam - 1)) := by rw [nfH20_def]; congr 1; ring
  have hh11 : nfH11 lam g₁₁ = g₁₁ / (1 - lam) := by rw [nfH11_def, hnorm]; norm_num
  have hh02_conj : starRingEnd ℂ (nfH02 lam g₀₂) =
      starRingEnd ℂ g₀₂ / (lam ^ 2 - starRingEnd ℂ lam) := by
    rw [nfH02_def, map_div₀, map_sub, map_pow, Complex.conj_conj]
  have hh11_conj : starRingEnd ℂ (nfH11 lam g₁₁) =
      starRingEnd ℂ g₁₁ / (1 - starRingEnd ℂ lam) := by rw [hh11, map_div₀, map_sub, map_one]
  have hcoef1 : starRingEnd ℂ lam * (2 / (1 - lam) + 1 / (lam * (lam - 1))) =
      -((1 - 2 * lam) * (starRingEnd ℂ lam) ^ 2 / (1 - lam)) := by
    field_simp [hlam0, h1m, hlam1]
    calc 2 * lam * (lam - 1) + (1 - lam) =
          (lam * starRingEnd ℂ lam) * (2 * lam - 1) * (lam - 1) := by rw [hmul]; ring
      _ = -(starRingEnd ℂ lam * lam * (lam - 1) * (1 - 2 * lam)) := by ring
  have hterm1 : starRingEnd ℂ lam * (2 * g₂₀ * nfH11 lam g₁₁ + g₁₁ * nfH20 lam g₂₀) =
      -(((1 - 2 * lam) * (starRingEnd ℂ lam) ^ 2 / (1 - lam)) * g₁₁ * g₂₀) := by
    rw [hh11, hh20,
      show starRingEnd ℂ lam * (2 * g₂₀ * (g₁₁ / (1 - lam)) + g₁₁ * (g₂₀ / (lam * (lam - 1)))) =
        (starRingEnd ℂ lam * (2 / (1 - lam) + 1 / (lam * (lam - 1)))) * g₁₁ * g₂₀ by ring,
      hcoef1]
    ring
  have hterm2 : (starRingEnd ℂ lam * (g₁₁ * starRingEnd ℂ (nfH11 lam g₁₁))).re =
      -(1 / 2 : ℝ) * ‖g₁₁‖ ^ 2 := by
    rw [hh11_conj]
    have hsplit : starRingEnd ℂ lam * (g₁₁ * (starRingEnd ℂ g₁₁ / (1 - starRingEnd ℂ lam))) =
        (Complex.normSq g₁₁ : ℂ) * (starRingEnd ℂ lam / (1 - starRingEnd ℂ lam)) := by
      rw [← Complex.mul_conj g₁₁]; ring
    have hfrac : starRingEnd ℂ lam / (1 - starRingEnd ℂ lam) = 1 / (lam - 1) := by
      field_simp [h1m_conj, hlam1]
      calc starRingEnd ℂ lam * (lam - 1) = lam * starRingEnd ℂ lam - starRingEnd ℂ lam := by ring
        _ = 1 - starRingEnd ℂ lam := by rw [hmul]
    rw [hsplit, hfrac, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq,
      re_one_div_sub_one_of_norm_eq_one hnorm hne1]; ring
  have hterm3 : (starRingEnd ℂ lam * (2 * g₀₂ * starRingEnd ℂ (nfH02 lam g₀₂))).re =
      -‖g₀₂‖ ^ 2 := by
    rw [hh02_conj]
    have hsplit :
        starRingEnd ℂ lam * (2 * g₀₂ * (starRingEnd ℂ g₀₂ / (lam ^ 2 - starRingEnd ℂ lam))) =
          ((2 * Complex.normSq g₀₂ : ℝ) : ℂ) *
            (starRingEnd ℂ lam / (lam ^ 2 - starRingEnd ℂ lam)) := by
      push_cast; rw [← Complex.mul_conj g₀₂]; ring
    have hfrac : starRingEnd ℂ lam / (lam ^ 2 - starRingEnd ℂ lam) = 1 / (lam ^ 3 - 1) := by
      field_simp [h2m, sub_ne_zero.mpr hne3]
      calc starRingEnd ℂ lam * (lam ^ 3 - 1) =
          (lam * starRingEnd ℂ lam) * lam ^ 2 - starRingEnd ℂ lam := by ring
        _ = lam ^ 2 - starRingEnd ℂ lam := by rw [hmul, one_mul]
    rw [hsplit, hfrac, Complex.re_ofReal_mul,
      re_one_div_sub_one_of_norm_eq_one (by rw [norm_pow, hnorm, one_pow]) hne3,
      Complex.normSq_eq_norm_sq]; ring
  have hexpand : starRingEnd ℂ lam * nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ =
      starRingEnd ℂ lam * (2 * g₂₀ * nfH11 lam g₁₁ + g₁₁ * nfH20 lam g₂₀) +
        starRingEnd ℂ lam * (g₁₁ * starRingEnd ℂ (nfH11 lam g₁₁)) +
        starRingEnd ℂ lam * (2 * g₀₂ * starRingEnd ℂ (nfH02 lam g₀₂)) +
        starRingEnd ℂ lam * g₂₁ := by rw [nfC21_def]; ring
  rw [hexpand, Complex.add_re, Complex.add_re, Complex.add_re, hterm1, Complex.neg_re,
    hterm2, hterm3, firstLyapunovCoeff_def]; ring

/-- Quotient form of `Dynamics.nfC21_re_eq_firstLyapunovCoeff` at $|\lambda| = 1$:
$\mathrm{Re}(c_{21} / \lambda) = \mathcal{L}$. -/
theorem nfC21_div_re_eq_firstLyapunovCoeff {lam : ℂ} (hnorm : ‖lam‖ = 1)
    (hne1 : lam ≠ 1) (hne3 : lam ^ 3 ≠ 1) (g₂₀ g₁₁ g₀₂ g₂₁ : ℂ) :
    (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ / lam).re = firstLyapunovCoeff lam g₂₀ g₁₁ g₀₂ g₂₁ := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hmul := mul_conj_eq_one_of_norm_eq_one hnorm
  have hdiv : nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ / lam =
      starRingEnd ℂ lam * nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ := by
    field_simp [hlam0]
    calc nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ = (lam * starRingEnd ℂ lam) * nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ := by
          rw [hmul, one_mul]
      _ = nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁ * lam * starRingEnd ℂ lam := by ring
  rw [hdiv]; exact nfC21_re_eq_firstLyapunovCoeff hnorm hne1 hne3 g₂₀ g₁₁ g₀₂ g₂₁

end NormalFormCoeffs

/-! ### 3. Polynomial normal-form residual cancellation and $O(\|w\|^4)$ estimates -/

section ResidualEstimates

/-- Combined norm scale $1 + \|\lambda\| + \sum \|g_{ij}\| + \sum \|h_{ij}\| + \|c_{21}\|$. -/
noncomputable def nfNormSum (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) : ℝ :=
  1 + ‖lam‖ + ‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖ +
    ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖ + ‖c₂₁‖

/-- Definitional expansion of `Dynamics.nfNormSum`. -/
theorem nfNormSum_def (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) :
    nfNormSum lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ =
      1 + ‖lam‖ + ‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖ +
        ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖ + ‖c₂₁‖ := rfl

/-- Explicit polynomial upper bound for both the $O(\|w\|^4)$ remainder value and its
$O(\|w\|^3)$ Fréchet derivative on $\|w\| \le 1$. -/
noncomputable def nfResidualBound (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) : ℝ :=
  12000 * (nfNormSum lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁) ^ 4

/-- Definitional expansion of `Dynamics.nfResidualBound`. -/
theorem nfResidualBound_def (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) :
    nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ =
      12000 * (nfNormSum lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁) ^ 4 := rfl

lemma nfResidualBound_nonneg (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) :
    0 ≤ nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ := by
  rw [nfResidualBound_def, nfNormSum]; positivity

private def HasOrderBound (f : ℂ → ℂ) (d : ℕ) (C₀ C₁ : ℝ) : Prop :=
  0 ≤ C₀ ∧ 0 ≤ C₁ ∧ Differentiable ℝ f ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ C₀ * ‖w‖ ^ d ∧ ‖fderiv ℝ f w‖ ≤ C₁ * ‖w‖ ^ (d - 1)

private lemma hasOrderBound_mono_const {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ} (C₀' C₁' : ℝ)
    (hf : HasOrderBound f d C₀ C₁) (h0 : C₀ ≤ C₀') (h1 : C₁ ≤ C₁') :
    HasOrderBound f d C₀' C₁' := by
  refine ⟨hf.1.trans h0, hf.2.1.trans h1, hf.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv, hd⟩ := hf.2.2.2 w hw
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right h0 (pow_nonneg (norm_nonneg w) _)),
    hd.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg w) _))⟩

private lemma hasOrderBound_mono_deg {f : ℂ → ℂ} {d : ℕ} (d' : ℕ) {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) (hdd' : d' ≤ d) : HasOrderBound f d' C₀ C₁ := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv, hd⟩ := hf.2.2.2 w hw
  exact ⟨hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw hdd') hf.1),
    hd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg w) hw (Nat.sub_le_sub_right hdd' 1)) hf.2.1)⟩

private lemma conj_opNorm_le : ‖(Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp

private lemma hasOrderBound_id : HasOrderBound (fun w : ℂ ↦ w) 1 1 1 :=
  ⟨zero_le_one, zero_le_one, differentiable_id, fun _ _ ↦ by simp [fderiv_fun_id]⟩

private lemma hasOrderBound_conj_id : HasOrderBound (fun w : ℂ ↦ starRingEnd ℂ w) 1 1 1 := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv
  have hlin : (fun w : ℂ ↦ starRingEnd ℂ w) = conjL := rfl
  refine ⟨zero_le_one, zero_le_one, hlin ▸ conjL.differentiable, fun w _ ↦ ?_⟩
  simp only [pow_one, one_mul, Nat.sub_self, pow_zero, Complex.norm_conj]
  rw [hlin, ContinuousLinearMap.fderiv]; exact ⟨le_rfl, conj_opNorm_le⟩

private lemma hasOrderBound_conj {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) : HasOrderBound (fun w ↦ starRingEnd ℂ (f w)) d C₀ C₁ := by
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv
  refine ⟨hf.1, hf.2.1, conjL.differentiable.comp hf.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv, hd⟩ := hf.2.2.2 w hw
  have hfd : fderiv ℝ (fun w ↦ starRingEnd ℂ (f w)) w = conjL.comp (fderiv ℝ f w) :=
    (conjL.hasFDerivAt.comp w (hf.2.2.1 w).hasFDerivAt).fderiv
  refine ⟨by simpa using hv, hfd ▸ (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul conj_opNorm_le hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩

private lemma hasOrderBound_const_mul (c : ℂ) {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) :
    HasOrderBound (fun w ↦ c * f w) d (‖c‖ * C₀) (‖c‖ * C₁) := by
  refine ⟨mul_nonneg (norm_nonneg c) hf.1, mul_nonneg (norm_nonneg c) hf.2.1,
    hf.2.2.1.const_mul c, fun w hw ↦ ?_⟩
  obtain ⟨hv, hd⟩ := hf.2.2.2 w hw
  have hfd : fderiv ℝ (fun w ↦ c * f w) w = c • fderiv ℝ f w :=
    ((hf.2.2.1 w).hasFDerivAt.const_mul c).fderiv
  exact ⟨(norm_mul c (f w)).le.trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg c)).trans_eq
    (by ring)), hfd ▸ (norm_smul_le c _).trans
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg c)).trans_eq (by ring))⟩

private lemma hasOrderBound_nat_mul (n : ℕ) {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) :
    HasOrderBound (fun w ↦ (n : ℂ) * f w) d ((n : ℝ) * C₀) ((n : ℝ) * C₁) := by
  simpa using hasOrderBound_const_mul (n : ℂ) hf

private lemma hasOrderBound_smulK {c : ℂ} {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ K : ℝ}
    (hc : ‖c‖ ≤ K) (hf : HasOrderBound f d C₀ C₁) :
    HasOrderBound (fun w ↦ c * f w) d (K * C₀) (K * C₁) :=
  hasOrderBound_mono_const (K * C₀) (K * C₁) (hasOrderBound_const_mul c hf)
    (mul_le_mul_of_nonneg_right hc hf.1) (mul_le_mul_of_nonneg_right hc hf.2.1)

private lemma hasOrderBound_add {f g : ℂ → ℂ} {d : ℕ} {C₀ C₁ D₀ D₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) (hg : HasOrderBound g d D₀ D₁) :
    HasOrderBound (fun w ↦ f w + g w) d (C₀ + D₀) (C₁ + D₁) := by
  refine ⟨add_nonneg hf.1 hg.1, add_nonneg hf.2.1 hg.2.1, hf.2.2.1.add hg.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv1, hd1⟩ := hf.2.2.2 w hw; obtain ⟨hv2, hd2⟩ := hg.2.2.2 w hw
  rw [fderiv_fun_add (hf.2.2.1 w) (hg.2.2.1 w)]
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩

private lemma hasOrderBound_sub {f g : ℂ → ℂ} {d : ℕ} {C₀ C₁ D₀ D₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) (hg : HasOrderBound g d D₀ D₁) :
    HasOrderBound (fun w ↦ f w - g w) d (C₀ + D₀) (C₁ + D₁) := by
  refine ⟨add_nonneg hf.1 hg.1, add_nonneg hf.2.1 hg.2.1, hf.2.2.1.sub hg.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv1, hd1⟩ := hf.2.2.2 w hw; obtain ⟨hv2, hd2⟩ := hg.2.2.2 w hw
  rw [fderiv_fun_sub (hf.2.2.1 w) (hg.2.2.1 w)]
  exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

private lemma hasOrderBound_mul {f g : ℂ → ℂ} {d₁ d₂ : ℕ} {C₀ C₁ D₀ D₁ : ℝ}
    (hf : HasOrderBound f d₁ C₀ C₁) (hg : HasOrderBound g d₂ D₀ D₁)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    HasOrderBound (fun w ↦ f w * g w) (d₁ + d₂) (C₀ * D₀) (C₀ * D₁ + D₀ * C₁) := by
  refine ⟨mul_nonneg hf.1 hg.1, add_nonneg (mul_nonneg hf.1 hg.2.1) (mul_nonneg hg.1 hf.2.1),
    hf.2.2.1.mul hg.2.2.1, fun w hw ↦ ?_⟩
  obtain ⟨hv1, hd1⟩ := hf.2.2.2 w hw; obtain ⟨hv2, hd2⟩ := hg.2.2.2 w hw
  refine ⟨(norm_mul _ _).le.trans ((mul_le_mul hv1 hv2 (norm_nonneg _)
    (mul_nonneg hf.1 (pow_nonneg (norm_nonneg w) _))).trans_eq (by rw [pow_add]; ring)), ?_⟩
  rw [fderiv_fun_mul (hf.2.2.1 w) (hg.2.2.1 w)]
  have hexp1 : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := by omega
  have hexp2 : d₂ + (d₁ - 1) = d₁ + d₂ - 1 := by omega
  calc ‖f w • fderiv ℝ g w + g w • fderiv ℝ f w‖
        ≤ ‖f w‖ * ‖fderiv ℝ g w‖ + ‖g w‖ * ‖fderiv ℝ f w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))
    _ ≤ (C₀ * ‖w‖ ^ d₁) * (D₁ * ‖w‖ ^ (d₂ - 1)) +
          (D₀ * ‖w‖ ^ d₂) * (C₁ * ‖w‖ ^ (d₁ - 1)) := by
        gcongr <;> [exact mul_nonneg hf.1 (pow_nonneg (norm_nonneg w) _);
          exact mul_nonneg hg.1 (pow_nonneg (norm_nonneg w) _)]
    _ = (C₀ * D₁) * ‖w‖ ^ (d₁ + (d₂ - 1)) + (D₀ * C₁) * ‖w‖ ^ (d₂ + (d₁ - 1)) := by
        rw [pow_add, pow_add]; ring
    _ = (C₀ * D₁ + D₀ * C₁) * ‖w‖ ^ (d₁ + d₂ - 1) := by rw [hexp1, hexp2]; ring

private lemma hasOrderBound_mul4 {f g : ℂ → ℂ} {d₁ d₂ : ℕ} {C₀ C₁ D₀ D₁ : ℝ}
    (hf : HasOrderBound f d₁ C₀ C₁) (hg : HasOrderBound g d₂ D₀ D₁)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (h4 : 4 ≤ d₁ + d₂) :
    HasOrderBound (fun w ↦ f w * g w) 4 (C₀ * D₀) (C₀ * D₁ + D₀ * C₁) :=
  hasOrderBound_mono_deg 4 (hasOrderBound_mul hf hg hd₁ hd₂) h4

private lemma hasOrderBound_sq {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) (hd : 1 ≤ d) :
    HasOrderBound (fun w ↦ f w ^ 2) (d + d) (C₀ * C₀) (2 * C₀ * C₁) := by
  have h := hasOrderBound_mul hf hf hd hd
  convert h using 1
  · ext w; ring
  · ring

private lemma hasOrderBound_cube {f : ℂ → ℂ} {d : ℕ} {C₀ C₁ : ℝ}
    (hf : HasOrderBound f d C₀ C₁) (hd : 1 ≤ d) :
    HasOrderBound (fun w ↦ f w ^ 3) (d + (d + d)) (C₀ * (C₀ * C₀)) (3 * C₀ * C₀ * C₁) := by
  have h := hasOrderBound_mul hf (hasOrderBound_sq hf hd) hd (by omega)
  convert h using 1
  · ext w; ring
  · ring

private lemma hasOrderBound_diffCubeFactor {f g : ℂ → ℂ} {d₂ : ℕ} {A₀ A₁ B₀ B₁ : ℝ}
    (hf : HasOrderBound f 1 A₀ A₁) (hg : HasOrderBound g d₂ B₀ B₁) (hd₂ : 2 ≤ d₂) :
    HasOrderBound (fun w ↦ 3 * f w ^ 2 + 3 * f w * g w + g w ^ 2) 2
      (3 * A₀ ^ 2 + 3 * A₀ * B₀ + B₀ ^ 2)
      (6 * A₀ * A₁ + 3 * (A₀ * B₁ + B₀ * A₁) + 2 * B₀ * B₁) := by
  have p1 : HasOrderBound (fun w ↦ 3 * f w ^ 2) 2 (3 * A₀ ^ 2) (6 * A₀ * A₁) := by
    have s := hasOrderBound_nat_mul 3 (hasOrderBound_sq hf le_rfl)
    convert s using 1 <;> norm_num <;> ring
  have p2 : HasOrderBound (fun w ↦ 3 * f w * g w) 2 (3 * A₀ * B₀) (3 * (A₀ * B₁ + B₀ * A₁)) := by
    have s := hasOrderBound_mono_deg 2
      (hasOrderBound_nat_mul 3 (hasOrderBound_mul hf hg le_rfl (by omega))) (by omega)
    convert s using 1
    · ext w; norm_num [mul_assoc]
    · norm_num; ring
  have p3 : HasOrderBound (fun w ↦ g w ^ 2) 2 (B₀ ^ 2) (2 * B₀ * B₁) := by
    have s := hasOrderBound_mono_deg 2 (hasOrderBound_sq hg (by omega)) (by omega)
    convert s using 1; ring
  exact hasOrderBound_add (hasOrderBound_add p1 p2) p3

private def nfQuadPart (h₂₀ h₁₁ h₀₂ w : ℂ) : ℂ :=
  h₂₀ * w ^ 2 + h₁₁ * w * starRingEnd ℂ w + h₀₂ * (starRingEnd ℂ w) ^ 2

private def nfCubicPart (h₃₀ h₁₂ h₀₃ w : ℂ) : ℂ :=
  h₃₀ * w ^ 3 + h₁₂ * w * (starRingEnd ℂ w) ^ 2 + h₀₃ * (starRingEnd ℂ w) ^ 3

private lemma hasOrderBound_nfQuadPart (h₂₀ h₁₁ h₀₂ : ℂ) {K : ℝ}
    (hh20 : ‖h₂₀‖ ≤ K) (hh11 : ‖h₁₁‖ ≤ K) (hh02 : ‖h₀₂‖ ≤ K) :
    HasOrderBound (nfQuadPart h₂₀ h₁₁ h₀₂) 2 (3 * K) (6 * K) := by
  have hw2 : HasOrderBound (fun w : ℂ ↦ w ^ 2) 2 1 2 := by
    simpa using hasOrderBound_sq hasOrderBound_id le_rfl
  have hwc2 : HasOrderBound (fun w : ℂ ↦ (starRingEnd ℂ w) ^ 2) 2 1 2 := by
    simpa using hasOrderBound_sq hasOrderBound_conj_id le_rfl
  have hwwc : HasOrderBound (fun w : ℂ ↦ w * starRingEnd ℂ w) 2 1 2 := by
    have h := hasOrderBound_mul hasOrderBound_id hasOrderBound_conj_id le_rfl le_rfl
    convert h using 1 <;> norm_num
  have a2 : HasOrderBound (fun w ↦ h₁₁ * w * starRingEnd ℂ w) 2 (K * 1) (K * 2) := by
    have s := hasOrderBound_smulK hh11 hwwc; convert s using 1; ext w; ring
  exact hasOrderBound_mono_const (3 * K) (6 * K) (hasOrderBound_add
    (hasOrderBound_add (hasOrderBound_smulK hh20 hw2) a2) (hasOrderBound_smulK hh02 hwc2))
    (by linarith) (by linarith)

private lemma hasOrderBound_nfCubicPart (h₃₀ h₁₂ h₀₃ : ℂ) {K : ℝ}
    (hh30 : ‖h₃₀‖ ≤ K) (hh12 : ‖h₁₂‖ ≤ K) (hh03 : ‖h₀₃‖ ≤ K) :
    HasOrderBound (nfCubicPart h₃₀ h₁₂ h₀₃) 3 (3 * K) (9 * K) := by
  have hw3 : HasOrderBound (fun w : ℂ ↦ w ^ 3) 3 1 3 := by
    simpa using hasOrderBound_cube hasOrderBound_id le_rfl
  have hwc3 : HasOrderBound (fun w : ℂ ↦ (starRingEnd ℂ w) ^ 3) 3 1 3 := by
    simpa using hasOrderBound_cube hasOrderBound_conj_id le_rfl
  have hwc2 : HasOrderBound (fun w : ℂ ↦ (starRingEnd ℂ w) ^ 2) 2 1 2 := by
    simpa using hasOrderBound_sq hasOrderBound_conj_id le_rfl
  have hwwc2 : HasOrderBound (fun w : ℂ ↦ w * (starRingEnd ℂ w) ^ 2) 3 1 3 := by
    have h := hasOrderBound_mul hasOrderBound_id hwc2 le_rfl (by omega)
    convert h using 1 <;> norm_num
  have b2 : HasOrderBound (fun w ↦ h₁₂ * w * (starRingEnd ℂ w) ^ 2) 3 (K * 1) (K * 3) := by
    have s := hasOrderBound_smulK hh12 hwwc2; convert s using 1; ext w; ring
  exact hasOrderBound_mono_const (3 * K) (9 * K) (hasOrderBound_add
    (hasOrderBound_add (hasOrderBound_smulK hh30 hw3) b2) (hasOrderBound_smulK hh03 hwc3))
    (by linarith) (by linarith)

private noncomputable def nfResPhiPart (lam c₂₁ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w : ℂ) : ℂ :=
  let N₁ := lam * w; let N₃ := c₂₁ * w ^ 2 * starRingEnd ℂ w
  h₂₀ * (N₃ * (2 * N₁ + N₃)) +
  h₁₁ * (N₃ * starRingEnd ℂ N₁ + N₁ * starRingEnd ℂ N₃ + N₃ * starRingEnd ℂ N₃) +
  h₀₂ * (starRingEnd ℂ N₃ * (2 * starRingEnd ℂ N₁ + starRingEnd ℂ N₃)) +
  h₃₀ * (N₃ * (3 * N₁ ^ 2 + 3 * N₁ * N₃ + N₃ ^ 2)) +
  h₁₂ * (N₃ * (starRingEnd ℂ N₁ + starRingEnd ℂ N₃) ^ 2 +
    N₁ * (starRingEnd ℂ N₃ * (2 * starRingEnd ℂ N₁ + starRingEnd ℂ N₃))) +
  h₀₃ * (starRingEnd ℂ N₃ * (3 * (starRingEnd ℂ N₁) ^ 2 +
    3 * starRingEnd ℂ N₁ * starRingEnd ℂ N₃ + (starRingEnd ℂ N₃) ^ 2))

private def nfResPolyPart (g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w : ℂ) : ℂ :=
  let C := nfCubicPart h₃₀ h₁₂ h₀₃ w; let R := nfQuadPart h₂₀ h₁₁ h₀₂ w + C
  g₂₀ * (2 * w * C + R ^ 2) +
  g₁₁ * (w * starRingEnd ℂ C + starRingEnd ℂ w * C + R * starRingEnd ℂ R) +
  g₀₂ * (2 * starRingEnd ℂ w * starRingEnd ℂ C + (starRingEnd ℂ R) ^ 2) +
  g₃₀ * (R * (3 * w ^ 2 + 3 * w * R + R ^ 2)) +
  g₂₁ * (R * (2 * w + R) * (starRingEnd ℂ w + starRingEnd ℂ R) + w ^ 2 * starRingEnd ℂ R) +
  g₁₂ * (R * (starRingEnd ℂ w + starRingEnd ℂ R) ^ 2 +
    w * starRingEnd ℂ R * (2 * starRingEnd ℂ w + starRingEnd ℂ R)) +
  g₀₃ * (starRingEnd ℂ R * (3 * (starRingEnd ℂ w) ^ 2 +
    3 * starRingEnd ℂ w * starRingEnd ℂ R + (starRingEnd ℂ R) ^ 2))

private lemma nfConjugacy_residual_eq_factored
    {lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ} (hres : IsNonresonantNormalForm lam) (w : ℂ) :
    nfConjugacy (nfH20 lam g₂₀) (nfH11 lam g₁₁) (nfH02 lam g₀₂)
      (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂) (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃)
      (nfNormalForm lam (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁) w) -
      complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
        (nfConjugacy (nfH20 lam g₂₀) (nfH11 lam g₁₁) (nfH02 lam g₀₂)
          (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂)
          (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃) w) =
      nfResPhiPart lam (nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁) (nfH20 lam g₂₀) (nfH11 lam g₁₁)
        (nfH02 lam g₀₂) (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂)
        (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃) w -
      nfResPolyPart g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ (nfH20 lam g₂₀) (nfH11 lam g₁₁)
        (nfH02 lam g₀₂) (nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀) (nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂)
        (nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃) w := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := (isNonresonantNormalForm_iff).mp hres
  have hm20 : (lam ^ 2 - lam) * nfH20 lam g₂₀ = g₂₀ := by
    rw [nfH20_def]; exact mul_div_cancel₀ _ hd1
  have hm11 : ((‖lam‖ ^ 2 : ℂ) - lam) * nfH11 lam g₁₁ = g₁₁ := by
    rw [nfH11_def]; exact mul_div_cancel₀ _ hd2
  have hm02 : ((starRingEnd ℂ lam) ^ 2 - lam) * nfH02 lam g₀₂ = g₀₂ := by
    rw [nfH02_def]; exact mul_div_cancel₀ _ hd3
  have hm30 : (lam ^ 3 - lam) * nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀ = nfC30 lam g₂₀ g₁₁ g₀₂ g₃₀ := by
    rw [nfH30_def]; exact mul_div_cancel₀ _ hd4
  have hm12 : ((‖lam‖ ^ 2 : ℂ) * starRingEnd ℂ lam - lam) *
      nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂ = nfC12 lam g₂₀ g₁₁ g₀₂ g₁₂ := by
    rw [nfH12_def]; exact mul_div_cancel₀ _ hd5
  have hm03 : ((starRingEnd ℂ lam) ^ 3 - lam) * nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃ =
      nfC03 lam g₂₀ g₁₁ g₀₂ g₀₃ := by rw [nfH03_def]; exact mul_div_cancel₀ _ hd6
  have hmul : lam * starRingEnd ℂ lam = (‖lam‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [nfResPhiPart, nfResPolyPart, nfQuadPart, nfCubicPart, nfConjugacy_def,
    complexCubicPoly_def, nfNormalForm_def, map_add, map_mul, map_pow, Complex.conj_conj]
  have h20' : lam ^ 2 * nfH20 lam g₂₀ - lam * nfH20 lam g₂₀ - g₂₀ = 0 := by linear_combination hm20
  have h11' : (lam * starRingEnd ℂ lam) * nfH11 lam g₁₁ - lam * nfH11 lam g₁₁ - g₁₁ = 0 := by
    rw [hmul]; linear_combination hm11
  have h02' : (starRingEnd ℂ lam) ^ 2 * nfH02 lam g₀₂ - lam * nfH02 lam g₀₂ - g₀₂ = 0 := by
    linear_combination hm02
  have h30' : lam ^ 3 * nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀ - lam * nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀ -
      (2 * g₂₀ * nfH20 lam g₂₀ + g₁₁ * starRingEnd ℂ (nfH02 lam g₀₂) + g₃₀) = 0 := by
    rw [← nfC30_def]; linear_combination hm30
  have h12' : (lam * starRingEnd ℂ lam) * starRingEnd ℂ lam * nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂ -
      lam * nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂ -
      (2 * g₂₀ * nfH02 lam g₀₂ + g₁₁ * (nfH11 lam g₁₁ + starRingEnd ℂ (nfH20 lam g₂₀)) +
        2 * g₀₂ * starRingEnd ℂ (nfH11 lam g₁₁) + g₁₂) = 0 := by
    rw [hmul, ← nfC12_def]; linear_combination hm12
  have h03' : (starRingEnd ℂ lam) ^ 3 * nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃ -
      lam * nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃ -
      (g₁₁ * nfH02 lam g₀₂ + 2 * g₀₂ * starRingEnd ℂ (nfH20 lam g₂₀) + g₀₃) = 0 := by
    rw [← nfC03_def]; linear_combination hm03
  rw [nfC21_def]
  linear_combination w ^ 2 * h20' + w * starRingEnd ℂ w * h11' + (starRingEnd ℂ w) ^ 2 * h02' +
    w ^ 3 * h30' + w * (starRingEnd ℂ w) ^ 2 * h12' + (starRingEnd ℂ w) ^ 3 * h03'

/-- Differentiability of `nfConjugacy` over `ℝ`. -/
theorem differentiable_nfConjugacy (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) :
    Differentiable ℝ (nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) := by
  have hconj : Differentiable ℝ (starRingEnd ℂ) :=
    (Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).differentiable
  change Differentiable ℝ (fun w ↦ w + h₂₀ * w ^ 2 + h₁₁ * w * starRingEnd ℂ w +
    h₀₂ * (starRingEnd ℂ w) ^ 2 + h₃₀ * w ^ 3 + h₁₂ * w * (starRingEnd ℂ w) ^ 2 +
    h₀₃ * (starRingEnd ℂ w) ^ 3); fun_prop

/-- Differentiability of `complexCubicPoly` over `ℝ`. -/
theorem differentiable_complexCubicPoly (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) :
    Differentiable ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) := by
  have hconj : Differentiable ℝ (starRingEnd ℂ) :=
    (Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).differentiable
  change Differentiable ℝ (fun z ↦ lam * z + g₂₀ * z ^ 2 + g₁₁ * z * starRingEnd ℂ z +
    g₀₂ * (starRingEnd ℂ z) ^ 2 + g₃₀ * z ^ 3 + g₂₁ * z ^ 2 * starRingEnd ℂ z +
    g₁₂ * z * (starRingEnd ℂ z) ^ 2 + g₀₃ * (starRingEnd ℂ z) ^ 3); fun_prop

/-- Differentiability of `nfNormalForm` over `ℝ`. -/
theorem differentiable_nfNormalForm (lam c₂₁ : ℂ) : Differentiable ℝ (nfNormalForm lam c₂₁) := by
  have hconj : Differentiable ℝ (starRingEnd ℂ) :=
    (Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).differentiable
  change Differentiable ℝ (fun w ↦ lam * w + c₂₁ * w ^ 2 * starRingEnd ℂ w); fun_prop

private lemma hasOrderBound_nfResPhiPart
    (lam c₂₁ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) {K : ℝ} (hK1 : 1 ≤ K)
    (hlam : ‖lam‖ ≤ K) (hc21 : ‖c₂₁‖ ≤ K) (hh20 : ‖h₂₀‖ ≤ K) (hh11 : ‖h₁₁‖ ≤ K)
    (hh02 : ‖h₀₂‖ ≤ K) (hh30 : ‖h₃₀‖ ≤ K) (hh12 : ‖h₁₂‖ ≤ K) (hh03 : ‖h₀₃‖ ≤ K) :
    HasOrderBound (nfResPhiPart lam c₂₁ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) 4 (30 * K ^ 4) (177 * K ^ 4) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK34 : K ^ 3 ≤ K ^ 4 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hK1 (pow_nonneg hK0 3)
  have hw2wc : HasOrderBound (fun w : ℂ ↦ w ^ 2 * starRingEnd ℂ w) 3 1 3 := by
    have h := hasOrderBound_mul (by simpa using hasOrderBound_sq hasOrderBound_id le_rfl)
      hasOrderBound_conj_id (by omega) le_rfl
    convert h using 1 <;> norm_num
  have hN1 : HasOrderBound (fun w ↦ lam * w) 1 K K := by
    simpa using hasOrderBound_smulK hlam hasOrderBound_id
  have hN1c := hasOrderBound_conj hN1
  have hN3 : HasOrderBound (fun w ↦ c₂₁ * w ^ 2 * starRingEnd ℂ w) 3 K (3 * K) := by
    have s := hasOrderBound_smulK hc21 hw2wc
    convert s using 1
    · ext w; ring
    · ring
    · ring
  have hN3c := hasOrderBound_conj hN3
  have h2N1N3 : HasOrderBound (fun w ↦ 2 * (lam * w) + c₂₁ * w ^ 2 * starRingEnd ℂ w)
      1 (3 * K) (5 * K) := by
    have t1 : HasOrderBound (fun w ↦ 2 * (lam * w)) 1 (2 * K) (2 * K) := by
      convert hasOrderBound_nat_mul 2 hN1 using 1
    exact hasOrderBound_mono_const (3 * K) (5 * K)
      (hasOrderBound_add t1 (hasOrderBound_mono_deg 1 hN3 (by omega))) (by linarith) (by linarith)
  have h2N1cN3c : HasOrderBound (fun w ↦ 2 * starRingEnd ℂ (lam * w) +
      starRingEnd ℂ (c₂₁ * w ^ 2 * starRingEnd ℂ w)) 1 (3 * K) (5 * K) := by
    have t1 : HasOrderBound (fun w ↦ 2 * starRingEnd ℂ (lam * w)) 1 (2 * K) (2 * K) := by
      convert hasOrderBound_nat_mul 2 hN1c using 1
    exact hasOrderBound_mono_const (3 * K) (5 * K)
      (hasOrderBound_add t1 (hasOrderBound_mono_deg 1 hN3c (by omega))) (by linarith) (by linarith)
  have hN1cN3c := hasOrderBound_mono_const (2 * K) (4 * K)
    (hasOrderBound_add hN1c (hasOrderBound_mono_deg 1 hN3c (by omega))) (by linarith) (by linarith)
  have hT1 := hasOrderBound_mono_const (3 * K ^ 3) (14 * K ^ 3) (hasOrderBound_smulK hh20
    (hasOrderBound_mul4 hN3 h2N1N3 (by omega) le_rfl (by omega))) (by linarith) (by linarith)
  have hT2 := hasOrderBound_mono_const (3 * K ^ 3) (14 * K ^ 3) (hasOrderBound_smulK hh11
    (hasOrderBound_add (hasOrderBound_add (hasOrderBound_mul4 hN3 hN1c (by omega) le_rfl (by omega))
      (hasOrderBound_mul4 hN1 hN3c le_rfl (by omega) (by omega)))
      (hasOrderBound_mul4 hN3 hN3c (by omega) (by omega) (by omega)))) (by linarith) (by linarith)
  have hT3 := hasOrderBound_mono_const (3 * K ^ 3) (14 * K ^ 3) (hasOrderBound_smulK hh02
    (hasOrderBound_mul4 hN3c h2N1cN3c (by omega) le_rfl (by omega))) (by linarith) (by linarith)
  have hPolyN := hasOrderBound_mono_const (7 * K ^ 2) (24 * K ^ 2)
    (hasOrderBound_diffCubeFactor hN1 hN3 (by omega)) (by linarith) (by linarith)
  have hPolyNc := hasOrderBound_mono_const (7 * K ^ 2) (24 * K ^ 2)
    (hasOrderBound_diffCubeFactor hN1c hN3c (by omega)) (by linarith) (by linarith)
  have hT4 := hasOrderBound_mono_const (7 * K ^ 4) (45 * K ^ 4) (hasOrderBound_smulK hh30
    (hasOrderBound_mul4 hN3 hPolyN (by omega) (by omega) (by omega))) (by linarith) (by linarith)
  have hT5 := hasOrderBound_mono_const (7 * K ^ 4) (45 * K ^ 4) (hasOrderBound_smulK hh12
    (hasOrderBound_add (hasOrderBound_mul4 hN3 (hasOrderBound_sq hN1cN3c le_rfl) (by omega)
      (by omega) (by omega)) (hasOrderBound_mul4 hN1 (hasOrderBound_mul4 hN3c h2N1cN3c
      (by omega) le_rfl (by omega)) le_rfl (by omega) (by omega)))) (by linarith) (by linarith)
  have hT6 := hasOrderBound_mono_const (7 * K ^ 4) (45 * K ^ 4) (hasOrderBound_smulK hh03
    (hasOrderBound_mul4 hN3c hPolyNc (by omega) (by omega) (by omega))) (by linarith) (by linarith)
  change HasOrderBound _ 4 (30 * K ^ 4) (177 * K ^ 4)
  exact hasOrderBound_mono_const (30 * K ^ 4) (177 * K ^ 4) (hasOrderBound_add (hasOrderBound_add
    (hasOrderBound_add (hasOrderBound_add (hasOrderBound_add hT1 hT2) hT3) hT4) hT5) hT6)
    (by linarith) (by linarith)

private lemma hasOrderBound_nfResPolyPart
    (g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) {K : ℝ} (hK1 : 1 ≤ K)
    (hg20 : ‖g₂₀‖ ≤ K) (hg11 : ‖g₁₁‖ ≤ K) (hg02 : ‖g₀₂‖ ≤ K) (hg30 : ‖g₃₀‖ ≤ K)
    (hg21 : ‖g₂₁‖ ≤ K) (hg12 : ‖g₁₂‖ ≤ K) (hg03 : ‖g₀₃‖ ≤ K)
    (hh20 : ‖h₂₀‖ ≤ K) (hh11 : ‖h₁₁‖ ≤ K) (hh02 : ‖h₀₂‖ ≤ K)
    (hh30 : ‖h₃₀‖ ≤ K) (hh12 : ‖h₁₂‖ ≤ K) (hh03 : ‖h₀₃‖ ≤ K) :
    HasOrderBound (nfResPolyPart g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) 4
      (1494 * K ^ 4) (10008 * K ^ 4) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK12 : K ≤ K ^ 2 := by simpa [pow_two] using mul_le_mul_of_nonneg_left hK1 hK0
  have hK23 : K ^ 2 ≤ K ^ 3 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hK1 (pow_nonneg hK0 2)
  have hK34 : K ^ 3 ≤ K ^ 4 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hK1 (pow_nonneg hK0 3)
  have hw1 := hasOrderBound_id; have hwc := hasOrderBound_conj_id
  have hw2 : HasOrderBound (fun w : ℂ ↦ w ^ 2) 2 1 2 := by simpa using hasOrderBound_sq hw1 le_rfl
  have hQ := hasOrderBound_nfQuadPart h₂₀ h₁₁ h₀₂ hh20 hh11 hh02
  have hC := hasOrderBound_nfCubicPart h₃₀ h₁₂ h₀₃ hh30 hh12 hh03
  have hCc := hasOrderBound_conj hC
  have hR := hasOrderBound_mono_const (6 * K) (15 * K)
    (hasOrderBound_add hQ (hasOrderBound_mono_deg 2 hC (by omega))) (by linarith) (by linarith)
  have hRc := hasOrderBound_conj hR
  have h2lin (a : ℂ → ℂ) (ha : HasOrderBound a 1 1 1) (b : ℂ → ℂ)
      (hb : HasOrderBound b 3 (3 * K) (9 * K)) :
      HasOrderBound (fun w ↦ 2 * a w * b w) 4 (6 * K) (24 * K) := by
    have s := hasOrderBound_nat_mul 2 (hasOrderBound_mul4 ha hb le_rfl (by omega) (by omega))
    convert s using 1
    · ext w; ring
    · norm_num; ring
    · norm_num; ring
  have hT7 := hasOrderBound_mono_const (42 * K ^ 3) (204 * K ^ 3) (hasOrderBound_smulK hg20
    (hasOrderBound_add (h2lin _ hw1 _ hC) (hasOrderBound_sq hR (by omega))))
    (by nlinarith) (by nlinarith)
  have hT8 := hasOrderBound_mono_const (42 * K ^ 3) (204 * K ^ 3) (hasOrderBound_smulK hg11
    (hasOrderBound_add (hasOrderBound_add (hasOrderBound_mul4 hw1 hCc le_rfl (by omega) (by omega))
      (hasOrderBound_mul4 hwc hC le_rfl (by omega) (by omega)))
      (hasOrderBound_mul4 hR hRc (by omega) (by omega) (by omega)))) (by nlinarith) (by nlinarith)
  have hT9 := hasOrderBound_mono_const (42 * K ^ 3) (204 * K ^ 3) (hasOrderBound_smulK hg02
    (hasOrderBound_add (h2lin _ hwc _ hCc) (hasOrderBound_sq hRc (by omega))))
    (by nlinarith) (by nlinarith)
  have h2wR := hasOrderBound_mono_const (8 * K) (17 * K) (hasOrderBound_add
    (by simpa using hasOrderBound_nat_mul 2 hw1) (hasOrderBound_mono_deg 1 hR (by omega)))
    (by linarith) (by linarith)
  have hwcRc := hasOrderBound_mono_const (7 * K) (16 * K)
    (hasOrderBound_add hwc (hasOrderBound_mono_deg 1 hRc (by omega))) (by linarith) (by linarith)
  have h2wcRc := hasOrderBound_mono_const (8 * K) (17 * K) (hasOrderBound_add
    (by simpa using hasOrderBound_nat_mul 2 hwc) (hasOrderBound_mono_deg 1 hRc (by omega)))
    (by linarith) (by linarith)
  have hPolyW := hasOrderBound_mono_const (57 * K ^ 2) (249 * K ^ 2)
    (hasOrderBound_diffCubeFactor (hasOrderBound_mono_const K K hw1 hK1 hK1) hR (by omega))
    (by nlinarith) (by nlinarith)
  have hPolyWc := hasOrderBound_mono_const (57 * K ^ 2) (249 * K ^ 2)
    (hasOrderBound_diffCubeFactor (hasOrderBound_mono_const K K hwc hK1 hK1) hRc (by omega))
    (by nlinarith) (by nlinarith)
  have hT10 := hasOrderBound_mono_const (342 * K ^ 4) (2349 * K ^ 4)
    (hasOrderBound_smulK hg30 (hasOrderBound_mul4 hR hPolyW (by omega) (by omega) (by omega)))
    (by linarith) (by linarith)
  have hT11 := hasOrderBound_mono_const (342 * K ^ 4) (2349 * K ^ 4) (hasOrderBound_smulK hg21
    (hasOrderBound_add (hasOrderBound_mul4 (hasOrderBound_mul hR h2wR (by omega) le_rfl) hwcRc
      (by omega) le_rfl (by omega)) (hasOrderBound_mul4 hw2 hRc (by omega) (by omega) (by omega))))
    (by nlinarith) (by nlinarith)
  have hT12 := hasOrderBound_mono_const (342 * K ^ 4) (2349 * K ^ 4) (hasOrderBound_smulK hg12
    (hasOrderBound_add (hasOrderBound_mul4 hR (hasOrderBound_sq hwcRc le_rfl) (by omega) (by omega)
      (by omega)) (hasOrderBound_mul4 (hasOrderBound_mul hw1 hRc le_rfl (by omega)) h2wcRc
      (by omega) le_rfl (by omega)))) (by nlinarith) (by nlinarith)
  have hT13 := hasOrderBound_mono_const (342 * K ^ 4) (2349 * K ^ 4)
    (hasOrderBound_smulK hg03 (hasOrderBound_mul4 hRc hPolyWc (by omega) (by omega) (by omega)))
    (by linarith) (by linarith)
  change HasOrderBound _ 4 (1494 * K ^ 4) (10008 * K ^ 4)
  exact hasOrderBound_mono_const (1494 * K ^ 4) (10008 * K ^ 4) (hasOrderBound_add
    (hasOrderBound_add (hasOrderBound_add (hasOrderBound_add (hasOrderBound_add (hasOrderBound_add
      hT7 hT8) hT9) hT10) hT11) hT12) hT13) (by linarith) (by linarith)

private lemma nfNormSum_le (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁ : ℂ) :
    let K := nfNormSum lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
    1 ≤ K ∧ ‖lam‖ ≤ K ∧ ‖g₂₀‖ ≤ K ∧ ‖g₁₁‖ ≤ K ∧ ‖g₀₂‖ ≤ K ∧ ‖g₃₀‖ ≤ K ∧
      ‖g₂₁‖ ≤ K ∧ ‖g₁₂‖ ≤ K ∧ ‖g₀₃‖ ≤ K ∧ ‖h₂₀‖ ≤ K ∧ ‖h₁₁‖ ≤ K ∧ ‖h₀₂‖ ≤ K ∧
      ‖h₃₀‖ ≤ K ∧ ‖h₁₂‖ ≤ K ∧ ‖h₀₃‖ ≤ K ∧ ‖c₂₁‖ ≤ K := by
  have hnn : ∀ z : ℂ, 0 ≤ ‖z‖ := norm_nonneg
  dsimp only [nfNormSum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hnn lam, hnn g₂₀, hnn g₁₁, hnn g₀₂, hnn g₃₀, hnn g₂₁, hnn g₁₂, hnn g₀₃,
      hnn h₂₀, hnn h₁₁, hnn h₀₂, hnn h₃₀, hnn h₁₂, hnn h₀₃, hnn c₂₁]

/-- **Degree-4 Normal-Form Residual Estimate**: when `IsNonresonantNormalForm lam` holds, the
normal-form conjugacy discrepancy
$R_{\mathrm{res}}(w) \coloneqq \Phi(N(w)) - P(\Phi(w))$
satisfies both $\|R_{\mathrm{res}}(w)\| \le B_{\mathrm{res}}\|w\|^4$ and
$\|DR_{\mathrm{res}}(w)\| \le B_{\mathrm{res}}\|w\|^3$ for all $\|w\| \le 1$, where
$B_{\mathrm{res}} = \mathrm{nfResidualBound}(\dots)$ depends polynomially on the norms of the
coefficients. -/
theorem nfConjugacy_residual_O4
    {lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ} (hres : IsNonresonantNormalForm lam) :
    let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
    let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
    let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
    let Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
    let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
    let N := nfNormalForm lam c₂₁
    let B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
    Differentiable ℝ (fun w ↦ Φ (N w) - P (Φ w)) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖Φ (N w) - P (Φ w)‖ ≤ B * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ (fun u ↦ Φ (N u) - P (Φ u)) w‖ ≤ B * ‖w‖ ^ 3 := by
  dsimp only
  set h₂₀ := nfH20 lam g₂₀; set h₁₁ := nfH11 lam g₁₁; set h₀₂ := nfH02 lam g₀₂
  set h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; set h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  set h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; set c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  set K := nfNormSum lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
  obtain ⟨hK1, hlamK, hg20K, hg11K, hg02K, hg30K, hg21K, hg12K, hg03K,
    hh20K, hh11K, hh02K, hh30K, hh12K, hh03K, hc21K⟩ :=
    nfNormSum_le lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
  have hsub := hasOrderBound_sub
    (hasOrderBound_nfResPhiPart lam c₂₁ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hK1
      hlamK hc21K hh20K hh11K hh02K hh30K hh12K hh03K)
    (hasOrderBound_nfResPolyPart g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hK1
      hg20K hg11K hg02K hg30K hg21K hg12K hg03K hh20K hh11K hh02K hh30K hh12K hh03K)
  have hfact_fun : (fun w ↦ nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ (nfNormalForm lam c₂₁ w) -
        complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
          (nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w)) =
      fun w ↦ nfResPhiPart lam c₂₁ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w -
        nfResPolyPart g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ w := by
    ext w; exact nfConjugacy_residual_eq_factored hres w
  have hsum := hasOrderBound_mono_const (12000 * K ^ 4) (12000 * K ^ 4) hsub
    (by linarith [pow_nonneg (zero_le_one.trans hK1) 4])
    (by linarith [pow_nonneg (zero_le_one.trans hK1) 4])
  rw [← hfact_fun] at hsum
  exact ⟨hsum.2.2.1, fun w hw ↦ hsum.2.2.2 w hw⟩

end ResidualEstimates

/-! ### 4. Concrete positive and negative non-resonance & Lyapunov witnesses -/

section ConcreteWitnesses

/-- Unit-circle Pythagorean multiplier $\lambda_0 = (3 + 4i)/5 \in S^1$, non-resonant up to
order $4$. -/
noncomputable def pythagoreanUnit : ℂ := (3 / 5 : ℝ) + Complex.I * (4 / 5 : ℝ)

/-- Definitional expansion of `Dynamics.pythagoreanUnit`. -/
theorem pythagoreanUnit_def :
    pythagoreanUnit = (3 / 5 : ℝ) + Complex.I * (4 / 5 : ℝ) := rfl

private lemma pythagoreanUnit_norm : ‖pythagoreanUnit‖ = 1 := by
  rw [pythagoreanUnit_def, Complex.norm_eq_sqrt_sq_add_sq]; norm_num

/-- `pythagoreanUnit` satisfies the strong non-resonance conditions up to order $4$. -/
theorem isNonresonantNormalForm_pythagorean : IsNonresonantNormalForm pythagoreanUnit := by
  refine isNonresonantNormalForm_of_norm_eq_one pythagoreanUnit_norm ?_ ?_ ?_ ?_
  · intro h; have := congrArg Complex.re h; simp [pythagoreanUnit_def] at this; norm_num at this
  · intro h; have := congrArg Complex.re h; simp [pythagoreanUnit_def, pow_two] at this
    norm_num at this
  · intro h; have := congrArg Complex.re h; simp [pythagoreanUnit_def, pow_succ] at this
    norm_num at this
  · intro h; have := congrArg Complex.re h; simp [pythagoreanUnit_def, pow_succ] at this
    norm_num at this

/-- Negative first Lyapunov coefficient witness at `pythagoreanUnit` with $g_{11} = 1$. -/
theorem firstLyapunovCoeff_pythagorean_neg :
    firstLyapunovCoeff pythagoreanUnit 0 1 0 0 = -(1 / 2 : ℝ) := by
  simp [firstLyapunovCoeff]

/-- Counterexample showing $i \in S^1$ fails `IsNonresonantNormalForm` because $i^4 = 1$. -/
theorem not_isNonresonantNormalForm_I : ¬ IsNonresonantNormalForm Complex.I := by
  intro ⟨_, _, _, _, _, h6⟩
  apply h6
  have hconj : starRingEnd ℂ Complex.I = -Complex.I := by simp
  rw [hconj]; ring_nf; simp

end ConcreteWitnesses

end Dynamics
