module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyKernel
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Three-Point Cauchy Kernel Symmetrization, Menger Curvature, and Phase Decomposition

Reusable Layer 3 theory for three-point kernel symmetrizations, phase-modulated Cauchy kernels,
geometric characterizations of `Complex.mengerCurvatureSq`, and the Lanzani--Pramanik
trigonometric phase-ratio decomposition:

1. **Polymorphic three-point symmetrizations**: `Complex.symmetrizeThree` and
   `Complex.symmetrizeThreeReal` with full $\mathfrak{S}_3$ symmetry, scaling, composition,
   congruence, and real/imaginary splitting identities.
2. **Cauchy, weighted, phase, and formal-adjoint kernels**: `Complex.cauchyKernel`,
   `Complex.cauchyWeightKernel`, `Complex.cauchyPhaseKernel`, and `Complex.formalAdjointKernel`.
3. **Melnikov's identity and constant-phase even splits**: lifting
   `Complex.melnikov_curvature_identity` to unimodular-weight and phase Cauchy kernels, cyclic
   product vanishing `Complex.sum_cauchyKernel_mul_eq_zero`, and the even split `= c² / 2`.
4. **Geometric characterizations of `Complex.mengerCurvatureSq`**: translation and similarity
   invariance, collinearity equivalences, exact planar Lebesgue triangle area
   (`Complex.volume_convexHull_triple_complex`,
   `Complex.mengerCurvatureSq_eq_sixteen_mul_area_sq_div`), and concrete witnesses.
5. **Trigonometric phase-ratio decomposition**: `Complex.phaseSymmetrizationRatio`, recovery
   identities `(1 / 2 ± R_h) * c²`, the exponential difference formula, and the normalized
   `(0, z, 1)` Cartesian and polar trigonometric formulas.

## Main declarations

* `Complex.symmetrizeThree`, `Complex.symmetrizeThreeReal`, `Complex.symmetrizeThree_def`,
  `Complex.symmetrizeThreeReal_def`, `Complex.symmetrizeThree_symm₁₂`,
  `Complex.symmetrizeThree_symm₂₃`, `Complex.symmetrizeThree_cycle`,
  `Complex.symmetrizeThreeReal_symm₁₂`, `Complex.symmetrizeThreeReal_symm₂₃`,
  `Complex.symmetrizeThreeReal_cycle`, `Complex.symmetrizeThree_eq_add_re_im`,
  `Complex.symmetrizeThreeReal_re_sub_im`, `Complex.symmetrizeThree_congr`,
  `Complex.symmetrizeThreeReal_congr`
* `Complex.cauchyKernel`, `Complex.cauchyWeightKernel`, `Complex.cauchyPhaseKernel`,
  `Complex.formalAdjointKernel`, `Complex.cauchyKernel_def`, `Complex.cauchyWeightKernel_def`,
  `Complex.cauchyPhaseKernel_def`, `Complex.formalAdjointKernel_def`
* `Complex.symmetrizeThree_cauchyKernel_eq_mengerCurvatureSq`,
  `Complex.symmetrizeThree_cauchyWeightKernel_eq_mengerCurvatureSq`,
  `Complex.symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq`,
  `Complex.sum_cauchyKernel_mul_eq_zero`,
  `Complex.symmetrizeThreeReal_re_cauchyPhaseKernel_const`,
  `Complex.symmetrizeThreeReal_im_cauchyPhaseKernel_const`,
  `Complex.symmetrizeThreeReal_re_cauchyKernel`, `Complex.symmetrizeThreeReal_im_cauchyKernel`
* `Complex.mengerCurvatureSq_add`, `Complex.mengerCurvatureSq_mul`,
  `Complex.mengerCurvatureSq_pos_iff`, `Complex.collinear_triple_iff_im_star_mul_eq_zero`,
  `Complex.mengerCurvatureSq_eq_zero_iff_collinear`,
  `Complex.mengerCurvatureSq_pos_iff_not_collinear`, `Complex.volume_convexHull_triple_complex`,
  `Complex.mengerCurvatureSq_eq_sixteen_mul_area_sq_div`, `Complex.mengerCurvatureSq_zero_one_I`,
  `Complex.mengerCurvatureSq_zero_one_two`
* `Complex.phaseSymmetrizationRatio`, `Complex.phaseSymmetrizationRatio_def`,
  `Complex.phaseSymmetrizationRatio_const`, `Complex.phaseSymmetrizationRatio_symm₁₂`,
  `Complex.phaseSymmetrizationRatio_symm₂₃`, `Complex.phaseSymmetrizationRatio_cycle`,
  `Complex.symmetrizeThreeReal_re_cauchyPhaseKernel_eq`,
  `Complex.symmetrizeThreeReal_im_cauchyPhaseKernel_eq`,
  `Complex.symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_eq`,
  `Complex.phaseSymmetrizationRatio_zero_one_cartesian`,
  `Complex.phaseSymmetrizationRatio_zero_one`
-/

@[expose] public section

open MeasureTheory Set

namespace Complex

/-! ### 1. Polymorphic three-point kernel symmetrizations -/

section SymmetrizeThree

variable {α β : Type*}

/-- Three-point Hermitian symmetrization of a complex-valued kernel $K : \alpha \times \alpha \to
\mathbb{C}$, defined by
$2\,\mathrm{Re}(K(x_1, x_2)\overline{K(x_1, x_3)} + K(x_2, x_3)\overline{K(x_2, x_1)} +
K(x_3, x_1)\overline{K(x_3, x_2)})$. -/
def symmetrizeThree (K : α → α → ℂ) (x₁ x₂ x₃ : α) : ℝ :=
  2 * (K x₁ x₂ * star (K x₁ x₃) + K x₂ x₃ * star (K x₂ x₁) + K x₃ x₁ * star (K x₃ x₂)).re

/-- Definitional formula for `Complex.symmetrizeThree`. -/
theorem symmetrizeThree_def (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree K x₁ x₂ x₃ =
      2 * (K x₁ x₂ * star (K x₁ x₃) + K x₂ x₃ * star (K x₂ x₁) +
        K x₃ x₁ * star (K x₃ x₂)).re := rfl

/-- Three-point symmetrization of a real-valued kernel $H : \alpha \times \alpha \to \mathbb{R}$,
defined by $2(H(x_1, x_2) H(x_1, x_3) + H(x_2, x_3) H(x_2, x_1) + H(x_3, x_1) H(x_3, x_2))$. -/
def symmetrizeThreeReal (H : α → α → ℝ) (x₁ x₂ x₃ : α) : ℝ :=
  2 * (H x₁ x₂ * H x₁ x₃ + H x₂ x₃ * H x₂ x₁ + H x₃ x₁ * H x₃ x₂)

/-- Definitional formula for `Complex.symmetrizeThreeReal`. -/
theorem symmetrizeThreeReal_def (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal H x₁ x₂ x₃ =
      2 * (H x₁ x₂ * H x₁ x₃ + H x₂ x₃ * H x₂ x₁ + H x₃ x₁ * H x₃ x₂) := rfl

@[simp]
theorem symmetrizeThree_zero (x₁ x₂ x₃ : α) :
    symmetrizeThree (0 : α → α → ℂ) x₁ x₂ x₃ = 0 := by simp [symmetrizeThree_def]

@[simp]
theorem symmetrizeThreeReal_zero (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal (0 : α → α → ℝ) x₁ x₂ x₃ = 0 := by simp [symmetrizeThreeReal_def]

@[simp]
theorem symmetrizeThree_neg (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree (-K) x₁ x₂ x₃ = symmetrizeThree K x₁ x₂ x₃ := by simp [symmetrizeThree_def]

@[simp]
theorem symmetrizeThreeReal_neg (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal (-H) x₁ x₂ x₃ = symmetrizeThreeReal H x₁ x₂ x₃ := by
  simp [symmetrizeThreeReal_def]

@[simp]
theorem symmetrizeThree_ofReal (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThree (fun x y ↦ (H x y : ℂ)) x₁ x₂ x₃ = symmetrizeThreeReal H x₁ x₂ x₃ := by
  simp [symmetrizeThree_def, symmetrizeThreeReal_def]

@[simp]
theorem symmetrizeThree_comp (K : β → β → ℂ) (f : α → β) (x₁ x₂ x₃ : α) :
    symmetrizeThree (fun x y ↦ K (f x) (f y)) x₁ x₂ x₃ =
      symmetrizeThree K (f x₁) (f x₂) (f x₃) := rfl

@[simp]
theorem symmetrizeThreeReal_comp (H : β → β → ℝ) (f : α → β) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal (fun x y ↦ H (f x) (f y)) x₁ x₂ x₃ =
      symmetrizeThreeReal H (f x₁) (f x₂) (f x₃) := rfl

@[simp]
theorem symmetrizeThreeReal_const_mul (c : ℝ) (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal (fun x y ↦ c * H x y) x₁ x₂ x₃ =
      c ^ 2 * symmetrizeThreeReal H x₁ x₂ x₃ := by
  simp only [symmetrizeThreeReal_def]; ring

@[simp]
theorem symmetrizeThree_const_mul (c : ℂ) (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree (fun x y ↦ c * K x y) x₁ x₂ x₃ =
      ‖c‖ ^ 2 * symmetrizeThree K x₁ x₂ x₃ := by
  have hmul : ∀ u v : ℂ, (c * u) * star (c * v) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (u * star v) := by
    intro u v
    have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul', ← hc]; ring
  simp only [symmetrizeThree_def, hmul, ← mul_add, Complex.re_ofReal_mul]; ring

/-- Transposition of the first two arguments leaves `Complex.symmetrizeThree` invariant. -/
theorem symmetrizeThree_symm₁₂ (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree K x₁ x₂ x₃ = symmetrizeThree K x₂ x₁ x₃ := by
  simp only [symmetrizeThree_def, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- Transposition of the last two arguments leaves `Complex.symmetrizeThree` invariant. -/
theorem symmetrizeThree_symm₂₃ (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree K x₁ x₂ x₃ = symmetrizeThree K x₁ x₃ x₂ := by
  simp only [symmetrizeThree_def, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- Cyclic permutation of arguments leaves `Complex.symmetrizeThree` invariant. -/
theorem symmetrizeThree_cycle (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree K x₁ x₂ x₃ = symmetrizeThree K x₂ x₃ x₁ := by
  rw [symmetrizeThree_symm₁₂, symmetrizeThree_symm₂₃]

/-- Transposition of the first two arguments leaves `Complex.symmetrizeThreeReal` invariant. -/
theorem symmetrizeThreeReal_symm₁₂ (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal H x₁ x₂ x₃ = symmetrizeThreeReal H x₂ x₁ x₃ := by
  simp only [symmetrizeThreeReal_def]; ring

/-- Transposition of the last two arguments leaves `Complex.symmetrizeThreeReal` invariant. -/
theorem symmetrizeThreeReal_symm₂₃ (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal H x₁ x₂ x₃ = symmetrizeThreeReal H x₁ x₃ x₂ := by
  simp only [symmetrizeThreeReal_def]; ring

/-- Cyclic permutation of arguments leaves `Complex.symmetrizeThreeReal` invariant. -/
theorem symmetrizeThreeReal_cycle (H : α → α → ℝ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal H x₁ x₂ x₃ = symmetrizeThreeReal H x₂ x₃ x₁ := by
  rw [symmetrizeThreeReal_symm₁₂, symmetrizeThreeReal_symm₂₃]

/-- Real/imaginary additive splitting of the Hermitian three-point symmetrization:
$\mathcal{S}[K] = \mathcal{S}[\mathrm{Re}\,K] + \mathcal{S}[\mathrm{Im}\,K]$. -/
theorem symmetrizeThree_eq_add_re_im (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThree K x₁ x₂ x₃ =
      symmetrizeThreeReal (fun x y ↦ (K x y).re) x₁ x₂ x₃ +
        symmetrizeThreeReal (fun x y ↦ (K x y).im) x₁ x₂ x₃ := by
  simp only [symmetrizeThree_def, symmetrizeThreeReal_def, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Difference between real-part and imaginary-part three-point symmetrizations:
$\mathcal{S}[\mathrm{Re}\,K] - \mathcal{S}[\mathrm{Im}\,K] =
2\,\mathrm{Re}(K(x_1, x_2)K(x_1, x_3) + K(x_2, x_3)K(x_2, x_1) + K(x_3, x_1)K(x_3, x_2))$. -/
theorem symmetrizeThreeReal_re_sub_im (K : α → α → ℂ) (x₁ x₂ x₃ : α) :
    symmetrizeThreeReal (fun x y ↦ (K x y).re) x₁ x₂ x₃ -
        symmetrizeThreeReal (fun x y ↦ (K x y).im) x₁ x₂ x₃ =
      2 * (K x₁ x₂ * K x₁ x₃ + K x₂ x₃ * K x₂ x₁ + K x₃ x₁ * K x₃ x₂).re := by
  simp only [symmetrizeThreeReal_def, Complex.add_re, Complex.mul_re]; ring

/-- Congruence for `Complex.symmetrizeThree` when two kernels agree on $\{x_1, x_2, x_3\}$. -/
theorem symmetrizeThree_congr {K₁ K₂ : α → α → ℂ} {x₁ x₂ x₃ : α}
    (hK : ∀ x ∈ ({x₁, x₂, x₃} : Set α), ∀ y ∈ ({x₁, x₂, x₃} : Set α), K₁ x y = K₂ x y) :
    symmetrizeThree K₁ x₁ x₂ x₃ = symmetrizeThree K₂ x₁ x₂ x₃ := by
  simp only [symmetrizeThree_def, hK x₁ (by simp) x₂ (by simp), hK x₁ (by simp) x₃ (by simp),
    hK x₂ (by simp) x₃ (by simp), hK x₂ (by simp) x₁ (by simp),
    hK x₃ (by simp) x₁ (by simp), hK x₃ (by simp) x₂ (by simp)]

/-- Congruence for `Complex.symmetrizeThreeReal` when two real kernels agree on
$\{x_1, x_2, x_3\}$. -/
theorem symmetrizeThreeReal_congr {H₁ H₂ : α → α → ℝ} {x₁ x₂ x₃ : α}
    (hH : ∀ x ∈ ({x₁, x₂, x₃} : Set α), ∀ y ∈ ({x₁, x₂, x₃} : Set α), H₁ x y = H₂ x y) :
    symmetrizeThreeReal H₁ x₁ x₂ x₃ = symmetrizeThreeReal H₂ x₁ x₂ x₃ := by
  simp only [symmetrizeThreeReal_def, hH x₁ (by simp) x₂ (by simp), hH x₁ (by simp) x₃ (by simp),
    hH x₂ (by simp) x₃ (by simp), hH x₂ (by simp) x₁ (by simp),
    hH x₃ (by simp) x₁ (by simp), hH x₃ (by simp) x₂ (by simp)]

end SymmetrizeThree

/-! ### 2. Cauchy, weighted, phase, and formal-adjoint kernels -/

section CauchyKernels

/-- The standard planar Cauchy kernel $(w, z) \mapsto (w - z)^{-1}$. -/
noncomputable def cauchyKernel (w z : ℂ) : ℂ := (w - z)⁻¹

/-- Definitional formula for `Complex.cauchyKernel`. -/
theorem cauchyKernel_def (w z : ℂ) : cauchyKernel w z = (w - z)⁻¹ := rfl

/-- Left-weighted Cauchy kernel $(w, z) \mapsto \varphi(w)(w - z)^{-1}$. -/
noncomputable def cauchyWeightKernel (φ : ℂ → ℂ) (w z : ℂ) : ℂ := φ w * (w - z)⁻¹

/-- Definitional formula for `Complex.cauchyWeightKernel`. -/
theorem cauchyWeightKernel_def (φ : ℂ → ℂ) (w z : ℂ) :
    cauchyWeightKernel φ w z = φ w * (w - z)⁻¹ := rfl

/-- Phase-modulated Cauchy kernel $(w, z) \mapsto e^{i h(w)}(w - z)^{-1}$ associated with a
real-valued phase function $h : \mathbb{C} \to \mathbb{R}$. -/
noncomputable def cauchyPhaseKernel (h : ℂ → ℝ) (w z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (h w : ℂ)) * (w - z)⁻¹

/-- Definitional formula for `Complex.cauchyPhaseKernel`. -/
theorem cauchyPhaseKernel_def (h : ℂ → ℝ) (w z : ℂ) :
    cauchyPhaseKernel h w z = Complex.exp (Complex.I * (h w : ℂ)) * (w - z)⁻¹ := rfl

/-- Formal Hermitian adjoint kernel $K^*(w, z) = \overline{K(z, w)}$. -/
def formalAdjointKernel {α : Type*} (K : α → α → ℂ) (w z : α) : ℂ := star (K z w)

/-- Definitional formula for `Complex.formalAdjointKernel`. -/
theorem formalAdjointKernel_def {α : Type*} (K : α → α → ℂ) (w z : α) :
    formalAdjointKernel K w z = star (K z w) := rfl

@[simp]
theorem cauchyKernel_self (z : ℂ) : cauchyKernel z z = 0 := by simp [cauchyKernel_def]

/-- Antisymmetry of the planar Cauchy kernel: $K(z, w) = -K(w, z)$. -/
theorem cauchyKernel_swap (w z : ℂ) : cauchyKernel z w = -cauchyKernel w z := by
  rw [cauchyKernel_def, cauchyKernel_def, ← inv_neg, neg_sub]

@[simp]
theorem cauchyWeightKernel_self (φ : ℂ → ℂ) (z : ℂ) : cauchyWeightKernel φ z z = 0 := by
  simp [cauchyWeightKernel_def]

@[simp]
theorem cauchyPhaseKernel_self (h : ℂ → ℝ) (z : ℂ) : cauchyPhaseKernel h z z = 0 := by
  simp [cauchyPhaseKernel_def]

@[simp]
theorem cauchyPhaseKernel_zero (w z : ℂ) :
    cauchyPhaseKernel (0 : ℂ → ℝ) w z = cauchyKernel w z := by
  simp [cauchyPhaseKernel_def, cauchyKernel_def]

/-- `Complex.cauchyPhaseKernel h` is the weighted Cauchy kernel with unimodular weight
$u \mapsto e^{i h(u)}$. -/
theorem cauchyPhaseKernel_eq_cauchyWeightKernel (h : ℂ → ℝ) (w z : ℂ) :
    cauchyPhaseKernel h w z =
      cauchyWeightKernel (fun u ↦ Complex.exp (Complex.I * (h u : ℂ))) w z := rfl

@[simp]
theorem formalAdjointKernel_involutive {α : Type*} (K : α → α → ℂ) :
    formalAdjointKernel (formalAdjointKernel K) = K := by
  funext w z; simp [formalAdjointKernel_def]

@[simp]
theorem formalAdjointKernel_cauchyKernel (w z : ℂ) :
    formalAdjointKernel cauchyKernel w z = -star (cauchyKernel w z) := by
  rw [formalAdjointKernel_def, cauchyKernel_swap, star_neg]

@[simp]
theorem formalAdjointKernel_cauchyPhaseKernel (h : ℂ → ℝ) (w z : ℂ) :
    formalAdjointKernel (cauchyPhaseKernel h) w z =
      -Complex.exp (-Complex.I * (h z : ℂ)) * star (cauchyKernel w z) := by
  have hexp : star (Complex.exp (Complex.I * (h z : ℂ))) =
      Complex.exp (-Complex.I * (h z : ℂ)) := by rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [formalAdjointKernel_def, cauchyPhaseKernel_def, star_mul', hexp, ← cauchyKernel_def,
    cauchyKernel_swap, star_neg]; ring

end CauchyKernels

/-! ### 3. Melnikov's identity for phase/unit-weight kernels and constant-phase even splits -/

section MelnikovAndEvenSplits

/-- Melnikov's curvature identity expressed via `Complex.symmetrizeThree` and
`Complex.cauchyKernel`. -/
theorem symmetrizeThree_cauchyKernel_eq_mengerCurvatureSq {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThree cauchyKernel z₁ z₂ z₃ = mengerCurvatureSq z₁ z₂ z₃ := by
  rw [symmetrizeThree_def]; simp only [cauchyKernel_def, star_inv₀, ← mul_inv]
  exact melnikov_curvature_identity h12 h23 h31

/-- Melnikov's identity for a left-weighted Cauchy kernel with unimodular weights at
$z_1, z_2, z_3$. -/
theorem symmetrizeThree_cauchyWeightKernel_eq_mengerCurvatureSq {φ : ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hφ₁ : ‖φ z₁‖ = 1) (hφ₂ : ‖φ z₂‖ = 1) (hφ₃ : ‖φ z₃‖ = 1)
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThree (cauchyWeightKernel φ) z₁ z₂ z₃ = mengerCurvatureSq z₁ z₂ z₃ := by
  have hterm : ∀ {w : ℂ} (_ : ‖w‖ = 1) (u v : ℂ), (w * u) * star (w * v) = u * star v := by
    intro w hw u v
    have hunit : w * star w = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
    calc (w * u) * star (w * v) = (w * star w) * (u * star v) := by rw [star_mul']; ring
      _ = u * star v := by rw [hunit, one_mul]
  rw [← symmetrizeThree_cauchyKernel_eq_mengerCurvatureSq h12 h23 h31,
    symmetrizeThree_def, symmetrizeThree_def]
  simp only [cauchyWeightKernel_def, cauchyKernel_def, hterm hφ₁, hterm hφ₂, hterm hφ₃]

/-- Melnikov's curvature identity for every phase-modulated Cauchy kernel
$K_h(w, z) = e^{i h(w)}(w - z)^{-1}$. -/
theorem symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq (h : ℂ → ℝ) {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThree (cauchyPhaseKernel h) z₁ z₂ z₃ = mengerCurvatureSq z₁ z₂ z₃ := by
  have hnorm : ∀ z : ℂ, ‖Complex.exp (Complex.I * (h z : ℂ))‖ = 1 := fun z ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  exact symmetrizeThree_cauchyWeightKernel_eq_mengerCurvatureSq
    (hnorm z₁) (hnorm z₂) (hnorm z₃) h12 h23 h31

/-- Cyclic vanishing identity for the unweighted Cauchy kernel: for pairwise distinct
$z_1, z_2, z_3 \in \mathbb{C}$,
$(z_1 - z_2)^{-1}(z_1 - z_3)^{-1} + (z_2 - z_3)^{-1}(z_2 - z_1)^{-1} +
(z_3 - z_1)^{-1}(z_3 - z_2)^{-1} = 0$. -/
theorem sum_cauchyKernel_mul_eq_zero {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    cauchyKernel z₁ z₂ * cauchyKernel z₁ z₃ + cauchyKernel z₂ z₃ * cauchyKernel z₂ z₁ +
      cauchyKernel z₃ z₁ * cauchyKernel z₃ z₂ = 0 := by
  simp only [cauchyKernel_def]
  field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h23, sub_ne_zero.mpr h31,
    sub_ne_zero.mpr h31.symm, sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h23.symm]
  ring

private lemma symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_const (c : ℝ) {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel (fun _ ↦ c) w z).re) z₁ z₂ z₃ -
      symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel (fun _ ↦ c) w z).im) z₁ z₂ z₃ = 0 := by
  rw [symmetrizeThreeReal_re_sub_im]
  have hfac :
      cauchyPhaseKernel (fun _ ↦ c) z₁ z₂ * cauchyPhaseKernel (fun _ ↦ c) z₁ z₃ +
        cauchyPhaseKernel (fun _ ↦ c) z₂ z₃ * cauchyPhaseKernel (fun _ ↦ c) z₂ z₁ +
        cauchyPhaseKernel (fun _ ↦ c) z₃ z₁ * cauchyPhaseKernel (fun _ ↦ c) z₃ z₂ =
      Complex.exp (Complex.I * (c : ℂ)) ^ 2 *
        (cauchyKernel z₁ z₂ * cauchyKernel z₁ z₃ + cauchyKernel z₂ z₃ * cauchyKernel z₂ z₁ +
          cauchyKernel z₃ z₁ * cauchyKernel z₃ z₂) := by
    simp only [cauchyPhaseKernel_def, cauchyKernel_def]; ring
  rw [hfac, sum_cauchyKernel_mul_eq_zero h12 h23 h31, mul_zero, Complex.zero_re, mul_zero]

/-- Constant-phase even split for the real part of the phase-modulated Cauchy kernel:
$\mathcal{S}[\mathrm{Re}\,K_c](z_1, z_2, z_3) = c(z_1, z_2, z_3)^2 / 2$. -/
theorem symmetrizeThreeReal_re_cauchyPhaseKernel_const (c : ℝ) {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel (fun _ ↦ c) w z).re) z₁ z₂ z₃ =
      mengerCurvatureSq z₁ z₂ z₃ / 2 := by
  linarith [(symmetrizeThree_eq_add_re_im (cauchyPhaseKernel (fun _ ↦ c)) z₁ z₂ z₃).symm.trans
    (symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq (fun _ ↦ c) h12 h23 h31),
    symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_const c h12 h23 h31]

/-- Constant-phase even split for the imaginary part of the phase-modulated Cauchy kernel:
$\mathcal{S}[\mathrm{Im}\,K_c](z_1, z_2, z_3) = c(z_1, z_2, z_3)^2 / 2$. -/
theorem symmetrizeThreeReal_im_cauchyPhaseKernel_const (c : ℝ) {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel (fun _ ↦ c) w z).im) z₁ z₂ z₃ =
      mengerCurvatureSq z₁ z₂ z₃ / 2 := by
  linarith [(symmetrizeThree_eq_add_re_im (cauchyPhaseKernel (fun _ ↦ c)) z₁ z₂ z₃).symm.trans
    (symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq (fun _ ↦ c) h12 h23 h31),
    symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_const c h12 h23 h31]

/-- Even split for the real part of the unweighted Cauchy kernel:
$\mathcal{S}[\mathrm{Re}\,K](z_1, z_2, z_3) = c(z_1, z_2, z_3)^2 / 2$. -/
theorem symmetrizeThreeReal_re_cauchyKernel {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThreeReal (fun w z ↦ (cauchyKernel w z).re) z₁ z₂ z₃ =
      mengerCurvatureSq z₁ z₂ z₃ / 2 := by
  simpa [cauchyPhaseKernel_def, cauchyKernel_def] using
    symmetrizeThreeReal_re_cauchyPhaseKernel_const 0 h12 h23 h31

/-- Even split for the imaginary part of the unweighted Cauchy kernel:
$\mathcal{S}[\mathrm{Im}\,K](z_1, z_2, z_3) = c(z_1, z_2, z_3)^2 / 2$. -/
theorem symmetrizeThreeReal_im_cauchyKernel {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    symmetrizeThreeReal (fun w z ↦ (cauchyKernel w z).im) z₁ z₂ z₃ =
      mengerCurvatureSq z₁ z₂ z₃ / 2 := by
  simpa [cauchyPhaseKernel_def, cauchyKernel_def] using
    symmetrizeThreeReal_im_cauchyPhaseKernel_const 0 h12 h23 h31

end MelnikovAndEvenSplits

/-! ### 4. Geometric characterizations of squared Menger curvature -/

section MengerCurvatureGeometry

/-- Translation invariance of squared Menger curvature. -/
theorem mengerCurvatureSq_add (z₁ z₂ z₃ w : ℂ) :
    mengerCurvatureSq (z₁ + w) (z₂ + w) (z₃ + w) = mengerCurvatureSq z₁ z₂ z₃ := by
  simp only [mengerCurvatureSq_def, add_sub_add_right_eq_sub]

/-- Similarity scaling law for squared Menger curvature: for $a \ne 0$,
$c(a z_1, a z_2, a z_3)^2 = c(z_1, z_2, z_3)^2 / \|a\|^2$. -/
theorem mengerCurvatureSq_mul {a : ℂ} (ha : a ≠ 0) (z₁ z₂ z₃ : ℂ) :
    mengerCurvatureSq (a * z₁) (a * z₂) (a * z₃) = mengerCurvatureSq z₁ z₂ z₃ / ‖a‖ ^ 2 := by
  simp only [mengerCurvatureSq_def, ← mul_sub, star_mul', norm_mul]
  have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (star a * star (z₂ - z₁) * (a * (z₃ - z₁))).im =
      ‖a‖ ^ 2 * (star (z₂ - z₁) * (z₃ - z₁)).im := by
    rw [show star a * star (z₂ - z₁) * (a * (z₃ - z₁)) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (star (z₂ - z₁) * (z₃ - z₁)) by rw [← haa]; ring,
      Complex.im_ofReal_mul]
  rw [him]; field_simp [norm_ne_zero_iff.mpr ha]

/-- Positivity criterion for squared Menger curvature of pairwise distinct complex numbers. -/
theorem mengerCurvatureSq_pos_iff {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    0 < mengerCurvatureSq z₁ z₂ z₃ ↔ (star (z₂ - z₁) * (z₃ - z₁)).im ≠ 0 := by
  have hden : 0 < ‖z₁ - z₂‖ ^ 2 * ‖z₂ - z₃‖ ^ 2 * ‖z₃ - z₁‖ ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12)))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h23))))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h31)))
  rw [mengerCurvatureSq_def, div_pos_iff_of_pos_right hden]
  exact ⟨fun hpos h0 ↦ by rw [h0] at hpos; norm_num at hpos,
    fun hne ↦ by linarith [sq_pos_of_ne_zero hne]⟩

/-- Three complex points $z_1, z_2, z_3$ are real-collinear if and only if the signed area
determinant $\mathrm{Im}(\overline{z_2 - z_1}(z_3 - z_1))$ vanishes. -/
theorem collinear_triple_iff_im_star_mul_eq_zero (z₁ z₂ z₃ : ℂ) :
    Collinear ℝ ({z₁, z₂, z₃} : Set ℂ) ↔ (star (z₂ - z₁) * (z₃ - z₁)).im = 0 := by
  have him_eq : (star (z₂ - z₁) * (z₃ - z₁)).im =
      (z₂ - z₁).re * (z₃ - z₁).im - (z₂ - z₁).im * (z₃ - z₁).re := by
    simp [Complex.mul_im]; ring
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (by simp : z₁ ∈ ({z₁, z₂, z₃} : Set ℂ))] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₂, hr₂⟩ := hv z₂ (by simp)
    obtain ⟨r₃, hr₃⟩ := hv z₃ (by simp)
    have hd₂ : z₂ - z₁ = r₂ • v := by simpa [vadd_eq_add] using congrArg (· - z₁) hr₂
    have hd₃ : z₃ - z₁ = r₃ • v := by simpa [vadd_eq_add] using congrArg (· - z₁) hr₃
    rw [him_eq, hd₂, hd₃]; simp [Complex.real_smul]; ring
  · intro him
    rw [him_eq] at him
    rcases eq_or_ne z₂ z₁ with rfl | h12
    · have hset : ({z₂, z₂, z₃} : Set ℂ) = {z₂, z₃} := by ext x; simp
      rw [hset]; exact collinear_pair ℝ z₂ z₃
    · have hd12 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12
      have hnorm_ne : ‖z₂ - z₁‖ ^ 2 ≠ 0 := by
        have : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr hd12
        positivity
      have hsq : ‖z₂ - z₁‖ ^ 2 = (z₂ - z₁).re ^ 2 + (z₂ - z₁).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [collinear_iff_of_mem (by simp : z₁ ∈ ({z₁, z₂, z₃} : Set ℂ))]
      refine ⟨z₂ - z₁, fun p hp ↦ ?_⟩
      rcases (by simpa using hp : p = z₁ ∨ p = z₂ ∨ p = z₃) with hp | hp | hp
      · rw [hp]; exact ⟨0, by simp⟩
      · rw [hp]; exact ⟨1, by simp [vadd_eq_add]⟩
      · rw [hp]
        refine ⟨((z₂ - z₁).re * (z₃ - z₁).re + (z₂ - z₁).im * (z₃ - z₁).im) / ‖z₂ - z₁‖ ^ 2, ?_⟩
        apply Complex.ext
        · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hsub : z₃.re = (z₃ - z₁).re + z₁.re := by simp
          field_simp [hnorm_ne]; rw [hsq, hsub]; linear_combination -(z₂ - z₁).im * him
        · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          have hsub : z₃.im = (z₃ - z₁).im + z₁.im := by simp
          field_simp [hnorm_ne]; rw [hsq, hsub]; linear_combination (z₂ - z₁).re * him

/-- For pairwise distinct points $z_1, z_2, z_3 \in \mathbb{C}$, squared Menger curvature vanishes
if and only if $\{z_1, z_2, z_3\}$ is collinear over $\mathbb{R}$. -/
theorem mengerCurvatureSq_eq_zero_iff_collinear {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    mengerCurvatureSq z₁ z₂ z₃ = 0 ↔ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ) := by
  constructor
  · intro h0
    rw [collinear_triple_iff_im_star_mul_eq_zero]
    by_contra hne
    exact ((mengerCurvatureSq_pos_iff h12 h23 h31).mpr hne).ne' h0
  · intro hcol
    rw [collinear_triple_iff_im_star_mul_eq_zero] at hcol
    rw [mengerCurvatureSq_def, hcol]; simp

/-- Unconditional positivity equivalence: $c(z_1, z_2, z_3)^2 > 0$ if and only if
$\{z_1, z_2, z_3\}$ is not collinear over $\mathbb{R}$. -/
theorem mengerCurvatureSq_pos_iff_not_collinear (z₁ z₂ z₃ : ℂ) :
    0 < mengerCurvatureSq z₁ z₂ z₃ ↔ ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ) := by
  constructor
  · intro hpos hcol
    rw [collinear_triple_iff_im_star_mul_eq_zero] at hcol
    rw [mengerCurvatureSq_def, hcol] at hpos; norm_num at hpos
  · intro hncol
    exact (mengerCurvatureSq_pos_iff (ne₁₂_of_not_collinear hncol) (ne₂₃_of_not_collinear hncol)
      (ne₁₃_of_not_collinear hncol).symm).mpr
      ((collinear_triple_iff_im_star_mul_eq_zero z₁ z₂ z₃).not.mp hncol)

private lemma volume_image_add_left (a : ℂ) (s : Set ℂ) :
    volume ((fun z : ℂ ↦ a + z) '' s) = volume s := by
  have h : (fun z : ℂ ↦ a + z) '' s = (fun z : ℂ ↦ -a + z) ⁻¹' s := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz ↦ ⟨-a + z, hz, by ring⟩⟩
  rw [h, measure_preimage_add]

private lemma convexHull_zero_one_I_eq :
    convexHull ℝ ({(0 : ℂ), 1, Complex.I} : Set ℂ) =
      {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} := by
  ext z
  constructor
  · intro hz
    have hconv : Convex ℝ {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
        by nlinarith [hx.2.2, hy.2.2]⟩
    have hsub : ({(0 : ℂ), 1, Complex.I} : Set ℂ) ⊆
        {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im ≤ 1} := by
      intro w hw
      rcases (by simpa using hw : w = 0 ∨ w = 1 ∨ w = Complex.I) with rfl | rfl | rfl <;> simp
    exact convexHull_min hsub hconv hz
  · rintro ⟨hre, him, hsum⟩
    have hcomb := (convex_convexHull ℝ ({(0 : ℂ), 1, Complex.I} : Set ℂ)).sum_mem
      (t := (Finset.univ : Finset (Fin 3)))
      (w := ![1 - z.re - z.im, z.re, z.im]) (z := ![(0 : ℂ), 1, Complex.I])
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ ↦ by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    convert hcomb using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Complex.ext <;> simp [Complex.real_smul]

private lemma volume_convexHull_zero_one_I :
    volume (convexHull ℝ ({(0 : ℂ), 1, Complex.I} : Set ℂ)) = ENNReal.ofReal (1 / 2) := by
  set T : Set ℂ := convexHull ℝ ({(0 : ℂ), 1, Complex.I} : Set ℂ)
  have hT_eq : T = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} := convexHull_zero_one_I_eq
  set c : ℂ := 1 + Complex.I
  set T' : Set ℂ := (fun z : ℂ ↦ c - z) '' T
  have hT'_eq : T' = {z : ℂ | z.re ≤ 1 ∧ z.im ≤ 1 ∧ 1 ≤ z.re + z.im} := by
    have hc_sub : ∀ w : ℂ, (c - w).re = 1 - w.re ∧ (c - w).im = 1 - w.im := fun w ↦ by
      simp [c]
    ext z
    simp only [T', mem_image, hT_eq, mem_ofPred_eq]
    exact ⟨fun ⟨w, ⟨h1, h2, h3⟩, hw⟩ ↦ by
        rw [← hw, (hc_sub w).1, (hc_sub w).2]; exact ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨c - z, by
        rw [(hc_sub z).1, (hc_sub z).2]; exact ⟨by linarith, by linarith, by linarith⟩, by ring⟩⟩
  have hvol_T' : volume T' = volume T := by
    have hmap : T' = (fun z : ℂ ↦ c + z) '' ((-LinearMap.id : ℂ →ₗ[ℝ] ℂ) '' T) := by
      ext z
      exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨-w, ⟨w, hw, by simp⟩, by ring⟩,
        by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by simp [sub_eq_add_neg]⟩⟩
    have hdet : LinearMap.det (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    rw [hmap, volume_image_add_left, Measure.addHaar_image_linearMap, hdet]; simp
  have hunion : T ∪ T' = Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    simp only [mem_union, hT_eq, hT'_eq, mem_ofPred_eq, mem_preimage,
      Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
    refine ⟨?_, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      (le_total (z.re + z.im) 1).imp (fun h ↦ ⟨h1, h3, h⟩) (fun h ↦ ⟨h2, h4, h⟩)⟩
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    · exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩
  have hvol_sq : volume (T ∪ T') = 1 := by
    rw [hunion, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hinter_zero : volume (T ∩ T') = 0 := by
    let φ : ℂ →ₗ[ℝ] ℝ := Complex.reLm + Complex.imLm
    have hker_ne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
      have : φ 1 = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top); simp [φ] at this
    have hsub : T ∩ T' ⊆ (fun z : ℂ ↦ (1 : ℂ) + z) '' (LinearMap.ker φ : Set ℂ) := by
      intro z ⟨hz1, hz2⟩
      rw [hT_eq] at hz1; rw [hT'_eq] at hz2
      refine ⟨z - 1, ?_, by ring⟩
      change φ (z - 1) = 0
      simp only [φ, LinearMap.add_apply, Complex.reLm_coe, Complex.imLm_coe,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith [hz1.2.2, hz2.2.2]
    refine measure_mono_null hsub ?_
    rw [volume_image_add_left]
    exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne
  have hT'_meas : MeasurableSet T' := by
    rw [hT'_eq]
    have hsum_cont : Continuous (fun z : ℂ ↦ z.re + z.im) :=
      Complex.continuous_re.add Complex.continuous_im
    simpa only [ofPred_and] using
      (isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
        ((isClosed_le Complex.continuous_im continuous_const).measurableSet.inter
          (isClosed_le continuous_const hsum_cont).measurableSet)
  have hadd := measure_union_add_inter (μ := volume) T hT'_meas
  rw [hvol_sq, hinter_zero, add_zero, hvol_T', ← two_mul] at hadd
  calc volume T = (2 : ENNReal)⁻¹ * (2 * volume T) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [← hadd]
    _ = ENNReal.ofReal (1 / 2) := by
        rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Exact planar Lebesgue measure (area) of the closed triangle `convexHull ℝ {z₁, z₂, z₃}` in
$\mathbb{C}$: $\mathrm{vol}(\mathrm{conv}\{z_1, z_2, z_3\}) =
|\mathrm{Im}(\overline{z_2 - z_1}(z_3 - z_1))| / 2$. -/
theorem volume_convexHull_triple_complex (z₁ z₂ z₃ : ℂ) :
    volume (convexHull ℝ ({z₁, z₂, z₃} : Set ℂ)) =
      ENNReal.ofReal (|(star (z₂ - z₁) * (z₃ - z₁)).im| / 2) := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    Complex.reLm.smulRight (z₂ - z₁) + Complex.imLm.smulRight (z₃ - z₁)
  have hL1 : L 1 = z₂ - z₁ := by simp [L]
  have hLI : L Complex.I = z₃ - z₁ := by simp [L]
  have himg_set :
      (fun w : ℂ ↦ z₁ + w) '' (L '' ({(0 : ℂ), 1, Complex.I} : Set ℂ)) = {z₁, z₂, z₃} := by
    ext w; simp [map_zero L, hL1, hLI, eq_comm]
  have hconv_eq :
      convexHull ℝ ({z₁, z₂, z₃} : Set ℂ) =
        (fun w : ℂ ↦ z₁ + w) '' (L '' convexHull ℝ ({(0 : ℂ), 1, Complex.I} : Set ℂ)) := by
    have htr : (fun w : ℂ ↦ z₁ + w) = (AffineEquiv.constVAdd ℝ ℂ z₁).toAffineMap := rfl
    rw [← himg_set, htr, ← AffineMap.image_convexHull, ← LinearMap.image_convexHull]
  have hdet : LinearMap.det L = (star (z₂ - z₁) * (z₃ - z₁)).im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hL1, hLI, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hconv_eq, volume_image_add_left, Measure.addHaar_image_linearMap, hdet,
    volume_convexHull_zero_one_I, ← ENNReal.ofReal_mul (abs_nonneg _)]
  ring_nf

/-- Area formula for squared Menger curvature: for all $z_1, z_2, z_3 \in \mathbb{C}$,
$c(z_1, z_2, z_3)^2 = 16\,\mathrm{Area}(\mathrm{conv}\{z_1, z_2, z_3\})^2 /
(\|z_1 - z_2\|^2 \|z_2 - z_3\|^2 \|z_3 - z_1\|^2)$. -/
theorem mengerCurvatureSq_eq_sixteen_mul_area_sq_div (z₁ z₂ z₃ : ℂ) :
    mengerCurvatureSq z₁ z₂ z₃ =
      16 * ((volume (convexHull ℝ ({z₁, z₂, z₃} : Set ℂ))).toReal) ^ 2 /
        (‖z₁ - z₂‖ ^ 2 * ‖z₂ - z₃‖ ^ 2 * ‖z₃ - z₁‖ ^ 2) := by
  rw [volume_convexHull_triple_complex, ENNReal.toReal_ofReal (by positivity),
    mengerCurvatureSq_def]
  have hsq : (|(star (z₂ - z₁) * (z₃ - z₁)).im| / 2) ^ 2 =
      (star (z₂ - z₁) * (z₃ - z₁)).im ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
  rw [hsq]; ring

/-- Non-degenerate witness: the unit right triangle $(0, 1, i)$ has squared Menger curvature $2$. -/
theorem mengerCurvatureSq_zero_one_I : mengerCurvatureSq 0 1 Complex.I = 2 := by
  rw [mengerCurvatureSq_def]
  have h2 : (‖(1 : ℂ) - Complex.I‖ : ℝ) ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  simp [h2]; norm_num

/-- Collinear witness: the collinear triple $(0, 1, 2)$ has squared Menger curvature $0$. -/
theorem mengerCurvatureSq_zero_one_two : mengerCurvatureSq 0 1 2 = 0 := by
  rw [mengerCurvatureSq_def]; norm_num

end MengerCurvatureGeometry

/-! ### 5. Lanzani--Pramanik trigonometric phase-ratio decomposition -/

section PhaseSymmetrizationRatio

/-- Relative phase-asymmetry ratio
$\mathcal{R}_h(z_1, z_2, z_3) =
(\mathcal{S}[\mathrm{Re}\,K_h](z_1, z_2, z_3) - \mathcal{S}[\mathrm{Im}\,K_h](z_1, z_2, z_3)) /
(2\,c(z_1, z_2, z_3)^2)$. -/
noncomputable def phaseSymmetrizationRatio (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) : ℝ :=
  (symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).re) z₁ z₂ z₃ -
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).im) z₁ z₂ z₃) /
    (2 * mengerCurvatureSq z₁ z₂ z₃)

/-- Definitional formula for `Complex.phaseSymmetrizationRatio`. -/
theorem phaseSymmetrizationRatio_def (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) :
    phaseSymmetrizationRatio h z₁ z₂ z₃ =
      (symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).re) z₁ z₂ z₃ -
        symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).im) z₁ z₂ z₃) /
        (2 * mengerCurvatureSq z₁ z₂ z₃) := rfl

/-- For any constant phase $h \equiv c$ and pairwise distinct $z_1, z_2, z_3 \in \mathbb{C}$, the
phase-asymmetry ratio vanishes identically. -/
theorem phaseSymmetrizationRatio_const (c : ℝ) {z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h31 : z₃ ≠ z₁) :
    phaseSymmetrizationRatio (fun _ ↦ c) z₁ z₂ z₃ = 0 := by
  rw [phaseSymmetrizationRatio_def,
    symmetrizeThreeReal_re_cauchyPhaseKernel_const c h12 h23 h31,
    symmetrizeThreeReal_im_cauchyPhaseKernel_const c h12 h23 h31, sub_self, zero_div]

/-- Symmetry of `Complex.phaseSymmetrizationRatio` under swapping the first two points. -/
theorem phaseSymmetrizationRatio_symm₁₂ (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) :
    phaseSymmetrizationRatio h z₁ z₂ z₃ = phaseSymmetrizationRatio h z₂ z₁ z₃ := by
  rw [phaseSymmetrizationRatio_def, phaseSymmetrizationRatio_def,
    symmetrizeThreeReal_symm₁₂ (fun w z ↦ (cauchyPhaseKernel h w z).re),
    symmetrizeThreeReal_symm₁₂ (fun w z ↦ (cauchyPhaseKernel h w z).im),
    mengerCurvatureSq_symm₁₂]

/-- Symmetry of `Complex.phaseSymmetrizationRatio` under swapping the last two points. -/
theorem phaseSymmetrizationRatio_symm₂₃ (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) :
    phaseSymmetrizationRatio h z₁ z₂ z₃ = phaseSymmetrizationRatio h z₁ z₃ z₂ := by
  rw [phaseSymmetrizationRatio_def, phaseSymmetrizationRatio_def,
    symmetrizeThreeReal_symm₂₃ (fun w z ↦ (cauchyPhaseKernel h w z).re),
    symmetrizeThreeReal_symm₂₃ (fun w z ↦ (cauchyPhaseKernel h w z).im),
    mengerCurvatureSq_symm₂₃]

/-- Cyclic symmetry of `Complex.phaseSymmetrizationRatio`. -/
theorem phaseSymmetrizationRatio_cycle (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) :
    phaseSymmetrizationRatio h z₁ z₂ z₃ = phaseSymmetrizationRatio h z₂ z₃ z₁ := by
  rw [phaseSymmetrizationRatio_symm₁₂, phaseSymmetrizationRatio_symm₂₃]

private lemma pairwise_ne_of_mengerCurvatureSq_ne_zero {z₁ z₂ z₃ : ℂ}
    (hc : mengerCurvatureSq z₁ z₂ z₃ ≠ 0) : z₁ ≠ z₂ ∧ z₂ ≠ z₃ ∧ z₃ ≠ z₁ :=
  ⟨fun h ↦ hc (h ▸ mengerCurvatureSq_of_eq₁₂ z₁ z₃),
    fun h ↦ hc (h ▸ mengerCurvatureSq_of_eq₂₃ z₁ z₂),
    fun h ↦ hc (h ▸ mengerCurvatureSq_of_eq₃₁ z₃ z₂)⟩

/-- Recovery identity for the real-part symmetrization:
$\mathcal{S}[\mathrm{Re}\,K_h](z_1, z_2, z_3) =
(1/2 + \mathcal{R}_h(z_1, z_2, z_3))\,c(z_1, z_2, z_3)^2$ whenever
$c(z_1, z_2, z_3)^2 \ne 0$. -/
theorem symmetrizeThreeReal_re_cauchyPhaseKernel_eq (h : ℂ → ℝ) {z₁ z₂ z₃ : ℂ}
    (hc : mengerCurvatureSq z₁ z₂ z₃ ≠ 0) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).re) z₁ z₂ z₃ =
      (1 / 2 + phaseSymmetrizationRatio h z₁ z₂ z₃) * mengerCurvatureSq z₁ z₂ z₃ := by
  obtain ⟨h12, h23, h31⟩ := pairwise_ne_of_mengerCurvatureSq_ne_zero hc
  have hsum := (symmetrizeThree_eq_add_re_im (cauchyPhaseKernel h) z₁ z₂ z₃).symm.trans
    (symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq h h12 h23 h31)
  rw [phaseSymmetrizationRatio_def]; field_simp [hc]; linarith

/-- Recovery identity for the imaginary-part symmetrization:
$\mathcal{S}[\mathrm{Im}\,K_h](z_1, z_2, z_3) =
(1/2 - \mathcal{R}_h(z_1, z_2, z_3))\,c(z_1, z_2, z_3)^2$ whenever
$c(z_1, z_2, z_3)^2 \ne 0$. -/
theorem symmetrizeThreeReal_im_cauchyPhaseKernel_eq (h : ℂ → ℝ) {z₁ z₂ z₃ : ℂ}
    (hc : mengerCurvatureSq z₁ z₂ z₃ ≠ 0) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).im) z₁ z₂ z₃ =
      (1 / 2 - phaseSymmetrizationRatio h z₁ z₂ z₃) * mengerCurvatureSq z₁ z₂ z₃ := by
  obtain ⟨h12, h23, h31⟩ := pairwise_ne_of_mengerCurvatureSq_ne_zero hc
  have hsum := (symmetrizeThree_eq_add_re_im (cauchyPhaseKernel h) z₁ z₂ z₃).symm.trans
    (symmetrizeThree_cauchyPhaseKernel_eq_mengerCurvatureSq h h12 h23 h31)
  rw [phaseSymmetrizationRatio_def]; field_simp [hc]; linarith

/-- Quotient form of the real-part phase recovery identity. -/
theorem symmetrizeThreeReal_re_cauchyPhaseKernel_div (h : ℂ → ℝ) {z₁ z₂ z₃ : ℂ}
    (hc : mengerCurvatureSq z₁ z₂ z₃ ≠ 0) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).re) z₁ z₂ z₃ /
        mengerCurvatureSq z₁ z₂ z₃ =
      1 / 2 + phaseSymmetrizationRatio h z₁ z₂ z₃ := by
  rw [symmetrizeThreeReal_re_cauchyPhaseKernel_eq h hc, mul_div_cancel_right₀ _ hc]

/-- Quotient form of the imaginary-part phase recovery identity. -/
theorem symmetrizeThreeReal_im_cauchyPhaseKernel_div (h : ℂ → ℝ) {z₁ z₂ z₃ : ℂ}
    (hc : mengerCurvatureSq z₁ z₂ z₃ ≠ 0) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).im) z₁ z₂ z₃ /
        mengerCurvatureSq z₁ z₂ z₃ =
      1 / 2 - phaseSymmetrizationRatio h z₁ z₂ z₃ := by
  rw [symmetrizeThreeReal_im_cauchyPhaseKernel_eq h hc, mul_div_cancel_right₀ _ hc]

/-- Complex exponential difference identity for the phase-modulated Cauchy kernel:
$\mathcal{S}[\mathrm{Re}\,K_h] - \mathcal{S}[\mathrm{Im}\,K_h] =
2\,\mathrm{Re}\!\left(\frac{e^{2 i h(z_1)}}{(z_1 - z_2)(z_1 - z_3)} +
\frac{e^{2 i h(z_2)}}{(z_2 - z_3)(z_2 - z_1)} +
\frac{e^{2 i h(z_3)}}{(z_3 - z_1)(z_3 - z_2)}\right)$. -/
theorem symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_eq (h : ℂ → ℝ) (z₁ z₂ z₃ : ℂ) :
    symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).re) z₁ z₂ z₃ -
        symmetrizeThreeReal (fun w z ↦ (cauchyPhaseKernel h w z).im) z₁ z₂ z₃ =
      2 * (Complex.exp (2 * Complex.I * (h z₁ : ℂ)) / ((z₁ - z₂) * (z₁ - z₃)) +
        Complex.exp (2 * Complex.I * (h z₂ : ℂ)) / ((z₂ - z₃) * (z₂ - z₁)) +
        Complex.exp (2 * Complex.I * (h z₃ : ℂ)) / ((z₃ - z₁) * (z₃ - z₂))).re := by
  rw [symmetrizeThreeReal_re_sub_im]
  have hterm : ∀ u v w : ℂ,
      cauchyPhaseKernel h u v * cauchyPhaseKernel h u w =
        Complex.exp (2 * Complex.I * (h u : ℂ)) / ((u - v) * (u - w)) := fun u v w ↦ by
    have hexp : Complex.exp (Complex.I * (h u : ℂ)) * Complex.exp (Complex.I * (h u : ℂ)) =
        Complex.exp (2 * Complex.I * (h u : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [cauchyPhaseKernel_def, cauchyPhaseKernel_def, div_eq_mul_inv, mul_inv, ← hexp]; ring
  rw [hterm, hterm, hterm]

private lemma re_exp_two_I_div (θ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp (2 * Complex.I * (θ : ℂ)) / w).re =
      (w.re * Real.cos (2 * θ) + w.im * Real.sin (2 * θ)) / ‖w‖ ^ 2 := by
  have heq : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have hdiv : Complex.exp (2 * Complex.I * (θ : ℂ)) / w =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * star w / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]; field_simp [hw, star_ne_zero.mpr hw]
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, heq,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Normalized Cartesian trigonometric formula for `Complex.phaseSymmetrizationRatio h 0 z 1`
when $\mathrm{Im}(z) \ne 0$. -/
theorem phaseSymmetrizationRatio_zero_one_cartesian (h : ℂ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    phaseSymmetrizationRatio h 0 z 1 =
      (‖z - 1‖ ^ 2 * (z.re * Real.cos (2 * h 0) + z.im * Real.sin (2 * h 0)) +
        ‖z‖ ^ 2 * ((1 - z.re) * Real.cos (2 * h 1) - z.im * Real.sin (2 * h 1)) -
        ((z.re * (1 - z.re) + z.im ^ 2) * Real.cos (2 * h z) +
          z.im * (1 - 2 * z.re) * Real.sin (2 * h z))) / (4 * z.im ^ 2) := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hz1 : z - 1 ≠ 0 := fun h1 ↦ hz (by simp [sub_eq_zero.mp h1])
  have h1z : (1 : ℂ) - z ≠ 0 := fun h0 ↦ hz1 (by linear_combination -h0)
  have hnorm_z : ‖z‖ ^ 2 ≠ 0 := by have : 0 < ‖z‖ := norm_pos_iff.mpr hz0; positivity
  have hnorm_z1 : ‖z - 1‖ ^ 2 ≠ 0 := by have : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1; positivity
  have hcurv : mengerCurvatureSq 0 z 1 = 4 * z.im ^ 2 / (‖z‖ ^ 2 * ‖z - 1‖ ^ 2) := by
    rw [mengerCurvatureSq_def]; simp
  rw [phaseSymmetrizationRatio_def, symmetrizeThreeReal_re_sub_im_cauchyPhaseKernel_eq, hcurv]
  have ht1 : Complex.exp (2 * Complex.I * (h 0 : ℂ)) / (((0 : ℂ) - z) * ((0 : ℂ) - 1)) =
      Complex.exp (2 * Complex.I * (h 0 : ℂ)) / z := by ring_nf
  have ht2 : Complex.exp (2 * Complex.I * (h z : ℂ)) / ((z - 1) * (z - 0)) =
      -(Complex.exp (2 * Complex.I * (h z : ℂ)) / (z * (1 - z))) := by
    field_simp [hz0, hz1, h1z]; ring
  have ht3 : Complex.exp (2 * Complex.I * (h 1 : ℂ)) / (((1 : ℂ) - 0) * ((1 : ℂ) - z)) =
      Complex.exp (2 * Complex.I * (h 1 : ℂ)) / (1 - z) := by ring_nf
  rw [ht1, ht2, ht3, Complex.add_re, Complex.add_re, Complex.neg_re,
    re_exp_two_I_div (h 0) hz0, re_exp_two_I_div (h z) (mul_ne_zero hz0 h1z),
    re_exp_two_I_div (h 1) h1z, norm_mul, mul_pow, norm_sub_rev (1 : ℂ) z]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im]
  field_simp [hnorm_z, hnorm_z1, hz]; ring

/-- Lanzani--Pramanik normalized polar trigonometric formula for
`Complex.phaseSymmetrizationRatio h 0 z 1` when $\mathrm{Im}(z) \ne 0$:
$\mathcal{R}_h(0, z, 1) = \frac{|1 - z|}{4|z|\sin^2(\arg z)}
\bigl(|1 - z|\cos(2h(0) - \arg z) + |z|\cos(2h(1) + \arg(\overline{1 - z})) -
\cos(2h(z) + \arg(\overline{1 - z}) - \arg z)\bigr)$. -/
theorem phaseSymmetrizationRatio_zero_one (h : ℂ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    phaseSymmetrizationRatio h 0 z 1 =
      (‖(1 : ℂ) - z‖ / (4 * ‖z‖ * Real.sin (Complex.arg z) ^ 2)) *
        (‖(1 : ℂ) - z‖ * Real.cos (2 * h 0 - Complex.arg z) +
          ‖z‖ * Real.cos (2 * h 1 + Complex.arg (star ((1 : ℂ) - z))) -
          Real.cos (2 * h z + Complex.arg (star ((1 : ℂ) - z)) - Complex.arg z)) := by
  rw [phaseSymmetrizationRatio_zero_one_cartesian h hz]
  set w : ℂ := star ((1 : ℂ) - z)
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hw0 : w ≠ 0 := fun h0 ↦ hz (by simpa [w] using congrArg Complex.im h0)
  have hw_norm : ‖w‖ = ‖(1 : ℂ) - z‖ := by simp only [w, norm_star]
  have hcos_w : Real.cos (Complex.arg w) = (1 - z.re) / ‖(1 : ℂ) - z‖ := by
    rw [Complex.cos_arg hw0, hw_norm]; simp [w]
  have hsin_w : Real.sin (Complex.arg w) = z.im / ‖(1 : ℂ) - z‖ := by
    rw [Complex.sin_arg w, hw_norm]; simp [w]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hn1z : ‖(1 : ℂ) - z‖ ≠ 0 := by rw [← hw_norm]; exact norm_ne_zero_iff.mpr hw0
  rw [norm_sub_rev z 1, show 2 * h z + w.arg - z.arg = 2 * h z + (w.arg - z.arg) by ring,
    Real.cos_sub, Real.cos_add, Real.cos_add, Real.cos_sub, Real.sin_sub,
    Complex.cos_arg hz0, Complex.sin_arg z, hcos_w, hsin_w]
  field_simp [hz, hnz, hn1z]; ring

end PhaseSymmetrizationRatio

end Complex
