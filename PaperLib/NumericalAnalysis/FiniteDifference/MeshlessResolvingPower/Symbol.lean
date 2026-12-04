module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Collocated Difference Operators, Effective Wavenumber Symbols, and Polynomial Consistency

Fourier resolving power symbol calculus, multivariate polynomial consistency, rank-nullity weight
non-uniqueness, and sharp first-order Taylor truncation bounds for explicit collocated meshless
difference operators on scattered stencils:
1. **Collocated difference operators (`collocatedDiffOp`, `collocatedDiffOpC`)**: real/complex
   nodal difference operators, constant annihilation, weight/function linearity, affine weight
   combinations, and real-to-complex coercion compatibility.
2. **Effective wavenumber symbols (`gradSymbol`, `lapSymbol`)**: gradient and Laplacian effective
   wavenumber symbols on real inner-product spaces, exact plane-wave action identities, wavenumber
   inversion and 2D reflection symmetries, orthogonal invariance, and symmetric/antisymmetric
   imaginary-part cancellation.
3. **Polynomial consistency and Taylor error bounds (`IsCollocatedPolyConsistent`)**: order-$m$
   consistency on `RadialBasis.euclideanPolySubspace d m`, affine-combination invariance, the 2D
   constraint count $\binom{2 + m}{m} - 1 = (m^2 + 3m) / 2$, weight non-uniqueness when
   $|I| > \binom{d + m}{m} - 1$, first-moment characterization, sharp quadratic Taylor bounds, and
   an explicit scattered three-node witness in $\mathbb{R}^2$ with $\Theta(s)$ truncation error.

## Main declarations

* **Operators**: `PaperLib.NumericalAnalysis.collocatedDiffOp`,
  `PaperLib.NumericalAnalysis.collocatedDiffOp_def`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_def`,
  `PaperLib.NumericalAnalysis.collocatedDiffOp_const`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_const`,
  `PaperLib.NumericalAnalysis.collocatedDiffOp_affineComb`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_affineComb`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_ofReal`.
* **Symbols**: `PaperLib.NumericalAnalysis.gradSymbol`,
  `PaperLib.NumericalAnalysis.gradSymbol_def`, `PaperLib.NumericalAnalysis.lapSymbol`,
  `PaperLib.NumericalAnalysis.lapSymbol_def`,
  `PaperLib.NumericalAnalysis.gradSymbol_eq_cexp_sum`,
  `PaperLib.NumericalAnalysis.lapSymbol_eq_cexp_sum`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_cexp_eq_gradSymbol`,
  `PaperLib.NumericalAnalysis.collocatedDiffOpC_cexp_eq_lapSymbol`,
  `PaperLib.NumericalAnalysis.gradSymbol_neg`, `PaperLib.NumericalAnalysis.lapSymbol_neg`,
  `PaperLib.NumericalAnalysis.gradSymbol_re_neg_fst_snd`,
  `PaperLib.NumericalAnalysis.gradSymbol_im_neg_fst_snd`,
  `PaperLib.NumericalAnalysis.lapSymbol_re_neg_fst_snd`,
  `PaperLib.NumericalAnalysis.lapSymbol_im_neg_fst_snd`,
  `PaperLib.NumericalAnalysis.gradSymbol_re_neg_fst`,
  `PaperLib.NumericalAnalysis.gradSymbol_im_neg_fst`,
  `PaperLib.NumericalAnalysis.lapSymbol_re_neg_fst`,
  `PaperLib.NumericalAnalysis.lapSymbol_im_neg_fst`,
  `PaperLib.NumericalAnalysis.gradSymbol_eq_of_ortho`,
  `PaperLib.NumericalAnalysis.lapSymbol_eq_of_ortho`,
  `PaperLib.NumericalAnalysis.gradSymbol_im_eq_zero_of_symm`,
  `PaperLib.NumericalAnalysis.lapSymbol_im_eq_zero_of_symm`.
* **Consistency & Taylor bounds**: `PaperLib.NumericalAnalysis.IsCollocatedPolyConsistent`,
  `PaperLib.NumericalAnalysis.isCollocatedPolyConsistent_def`,
  `PaperLib.NumericalAnalysis.isCollocatedPolyConsistent_iff`,
  `PaperLib.NumericalAnalysis.IsCollocatedPolyConsistent.affineComb`,
  `PaperLib.NumericalAnalysis.two_dim_nonconst_poly_dim`,
  `PaperLib.NumericalAnalysis.exists_ne_weights_of_isCollocatedPolyConsistent`,
  `PaperLib.NumericalAnalysis.isCollocatedPolyConsistent_one_fderiv_iff`,
  `PaperLib.NumericalAnalysis.abs_collocatedDiffOp_sub_fderiv_le_of_contDiffOn`,
  `PaperLib.NumericalAnalysis.abs_collocatedDiffOp_sub_fderiv_le`,
  `PaperLib.NumericalAnalysis.scatteredFin3_polyConsistent_and_sharp_error`.
-/

public section

open Set Filter Function
open scoped InnerProductSpace Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Collocated Difference Operators -/

section CollocatedDiffOp

variable {ι V : Type*} [Fintype ι]

/-- Real collocated nodal difference operator $\sum_{j \in \iota} (\phi(x_j) - \phi(x_0)) w_j$. -/
noncomputable def collocatedDiffOp (x : ι → V) (w : ι → ℝ) (φ : V → ℝ) (x₀ : V) : ℝ :=
  ∑ j : ι, (φ (x j) - φ x₀) * w j

/-- Definitional expansion of `PaperLib.NumericalAnalysis.collocatedDiffOp`. -/
theorem collocatedDiffOp_def (x : ι → V) (w : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x w φ x₀ = ∑ j : ι, (φ (x j) - φ x₀) * w j := by rfl

/-- Complex collocated nodal difference operator $\sum_{j \in \iota} (\phi(x_j) - \phi(x_0)) w_j$
with real stencil weights $w : \iota \to \mathbb{R}$. -/
noncomputable def collocatedDiffOpC (x : ι → V) (w : ι → ℝ) (φ : V → ℂ) (x₀ : V) : ℂ :=
  ∑ j : ι, (φ (x j) - φ x₀) * (w j : ℂ)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.collocatedDiffOpC`. -/
theorem collocatedDiffOpC_def (x : ι → V) (w : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x w φ x₀ = ∑ j : ι, (φ (x j) - φ x₀) * (w j : ℂ) := by rfl

/-- Zero stencil weights yield the zero real collocated difference operator. -/
@[simp, grind =]
theorem collocatedDiffOp_zero_weights (x : ι → V) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x 0 φ x₀ = 0 := by simp [collocatedDiffOp_def]

/-- Zero stencil weights yield the zero complex collocated difference operator. -/
@[simp, grind =]
theorem collocatedDiffOpC_zero_weights (x : ι → V) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x 0 φ x₀ = 0 := by simp [collocatedDiffOpC_def]

/-- Every collocated difference operator identically annihilates constant real functions. -/
@[simp]
theorem collocatedDiffOp_const (x : ι → V) (w : ι → ℝ) (c : ℝ) (x₀ : V) :
    collocatedDiffOp x w (fun _ ↦ c) x₀ = 0 := by simp [collocatedDiffOp_def]

/-- Every complex collocated difference operator identically annihilates constant functions. -/
@[simp]
theorem collocatedDiffOpC_const (x : ι → V) (w : ι → ℝ) (c : ℂ) (x₀ : V) :
    collocatedDiffOpC x w (fun _ ↦ c) x₀ = 0 := by simp [collocatedDiffOpC_def]

/-- Zero test function is annihilated by `collocatedDiffOp`. -/
@[simp, grind =]
theorem collocatedDiffOp_zero_fun (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    collocatedDiffOp x w 0 x₀ = 0 := by simp [collocatedDiffOp_def]

/-- Zero test function is annihilated by `collocatedDiffOpC`. -/
@[simp, grind =]
theorem collocatedDiffOpC_zero_fun (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    collocatedDiffOpC x w 0 x₀ = 0 := by simp [collocatedDiffOpC_def]

/-- Additivity of `collocatedDiffOp` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOp_add_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x (w₁ + w₂) φ x₀ =
      collocatedDiffOp x w₁ φ x₀ + collocatedDiffOp x w₂ φ x₀ := by
  simp [collocatedDiffOp_def, mul_add, Finset.sum_add_distrib]

/-- Additivity of `collocatedDiffOpC` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOpC_add_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x (w₁ + w₂) φ x₀ =
      collocatedDiffOpC x w₁ φ x₀ + collocatedDiffOpC x w₂ φ x₀ := by
  simp [collocatedDiffOpC_def, mul_add, Finset.sum_add_distrib]

/-- Negation equivariance of `collocatedDiffOp` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOp_neg_weights (x : ι → V) (w : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x (-w) φ x₀ = -collocatedDiffOp x w φ x₀ := by
  simp [collocatedDiffOp_def, Finset.sum_neg_distrib]

/-- Negation equivariance of `collocatedDiffOpC` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOpC_neg_weights (x : ι → V) (w : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x (-w) φ x₀ = -collocatedDiffOpC x w φ x₀ := by
  simp [collocatedDiffOpC_def, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `collocatedDiffOp` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOp_sub_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x (w₁ - w₂) φ x₀ =
      collocatedDiffOp x w₁ φ x₀ - collocatedDiffOp x w₂ φ x₀ := by simp [sub_eq_add_neg]

/-- Subtraction compatibility of `collocatedDiffOpC` in the nodal weight vector. -/
@[simp, grind =]
theorem collocatedDiffOpC_sub_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x (w₁ - w₂) φ x₀ =
      collocatedDiffOpC x w₁ φ x₀ - collocatedDiffOpC x w₂ φ x₀ := by simp [sub_eq_add_neg]

/-- Homogeneity of `collocatedDiffOp` under scalar multiplication of the weight vector. -/
@[simp, grind =]
theorem collocatedDiffOp_smul_weights (x : ι → V) (c : ℝ) (w : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x (c • w) φ x₀ = c * collocatedDiffOp x w φ x₀ := by
  simp only [collocatedDiffOp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneity of `collocatedDiffOpC` under real scalar multiplication of the weight vector. -/
@[simp, grind =]
theorem collocatedDiffOpC_smul_weights (x : ι → V) (c : ℝ) (w : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x (c • w) φ x₀ = (c : ℂ) * collocatedDiffOpC x w φ x₀ := by
  simp only [collocatedDiffOpC_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `collocatedDiffOp` under an affine combination `c • w₁ + (1 - c) • w₂` of weights. -/
@[grind =]
theorem collocatedDiffOp_affineComb (x : ι → V) (c : ℝ) (w₁ w₂ : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x (c • w₁ + (1 - c) • w₂) φ x₀ =
      c * collocatedDiffOp x w₁ φ x₀ + (1 - c) * collocatedDiffOp x w₂ φ x₀ := by simp

/-- Action of `collocatedDiffOpC` under an affine combination `c • w₁ + (1 - c) • w₂` of weights. -/
@[grind =]
theorem collocatedDiffOpC_affineComb (x : ι → V) (c : ℝ) (w₁ w₂ : ι → ℝ) (φ : V → ℂ) (x₀ : V) :
    collocatedDiffOpC x (c • w₁ + (1 - c) • w₂) φ x₀ =
      (c : ℂ) * collocatedDiffOpC x w₁ φ x₀ + (1 - (c : ℂ)) * collocatedDiffOpC x w₂ φ x₀ := by
  simp

/-- Additivity of `collocatedDiffOp` in the real test function. -/
@[simp, grind =]
theorem collocatedDiffOp_add_fun (x : ι → V) (w : ι → ℝ) (φ ψ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x w (φ + ψ) x₀ = collocatedDiffOp x w φ x₀ + collocatedDiffOp x w ψ x₀ := by
  simp only [collocatedDiffOp_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction compatibility of `collocatedDiffOp` in the real test function. -/
@[simp, grind =]
theorem collocatedDiffOp_sub_fun (x : ι → V) (w : ι → ℝ) (φ ψ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x w (φ - ψ) x₀ = collocatedDiffOp x w φ x₀ - collocatedDiffOp x w ψ x₀ := by
  simp only [collocatedDiffOp_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `collocatedDiffOp` in the real test function. -/
@[simp, grind =]
theorem collocatedDiffOp_smul_fun (x : ι → V) (w : ι → ℝ) (c : ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOp x w (c • φ) x₀ = c * collocatedDiffOp x w φ x₀ := by
  simp only [collocatedDiffOp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Compatibility between `collocatedDiffOpC` and `collocatedDiffOp` on coerced real functions. -/
@[simp]
theorem collocatedDiffOpC_ofReal (x : ι → V) (w : ι → ℝ) (φ : V → ℝ) (x₀ : V) :
    collocatedDiffOpC x w (fun y ↦ (φ y : ℂ)) x₀ = (collocatedDiffOp x w φ x₀ : ℂ) := by
  simp [collocatedDiffOpC_def, collocatedDiffOp_def]

end CollocatedDiffOp

/-! ### 2. Directional Gradient and Laplacian Effective Wavenumber Symbols -/

section Symbols

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Directional gradient effective wavenumber symbol
$k_{\mathrm{eff}}(\boldsymbol{k}) = \sum_j \sin\langle \boldsymbol{k}, x_j - x_0 \rangle w_j +
i \sum_j (1 - \cos\langle \boldsymbol{k}, x_j - x_0 \rangle) w_j$ at evaluation point $x_0$. -/
noncomputable def gradSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) : ℂ :=
  (∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j : ℝ) +
    Complex.I * (∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j : ℝ)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.gradSymbol`. -/
theorem gradSymbol_def (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x w x₀ k =
      (∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j : ℝ) +
        Complex.I * (∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j : ℝ) := by rfl

/-- Laplacian effective squared wavenumber symbol
$q_{\mathrm{eff}}^2(\boldsymbol{k}) = \sum_j (1 - \cos\langle \boldsymbol{k}, x_j - x_0 \rangle) w_j
- i \sum_j \sin\langle \boldsymbol{k}, x_j - x_0 \rangle w_j$ at evaluation point $x_0$. -/
noncomputable def lapSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) : ℂ :=
  (∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j : ℝ) -
    Complex.I * (∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j : ℝ)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.lapSymbol`. -/
theorem lapSymbol_def (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x w x₀ k =
      (∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j : ℝ) -
        Complex.I * (∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j : ℝ) := by rfl

/-- Real part of `gradSymbol` (dispersive sine sum). -/
@[simp, grind =]
theorem gradSymbol_re (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (gradSymbol x w x₀ k).re = ∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j := by
  simp only [gradSymbol_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.ofReal_im, sub_zero, add_zero]

/-- Imaginary part of `gradSymbol` (dissipative cosine-defect sum). -/
@[simp, grind =]
theorem gradSymbol_im (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (gradSymbol x w x₀ k).im = ∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j := by
  simp only [gradSymbol_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.ofReal_re, zero_add]

/-- Real part of `lapSymbol` (diffusive cosine-defect sum). -/
@[simp, grind =]
theorem lapSymbol_re (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (lapSymbol x w x₀ k).re = ∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j := by
  simp only [lapSymbol_def, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.ofReal_im, sub_zero]

/-- Imaginary part of `lapSymbol` (dispersive negated sine sum). -/
@[simp, grind =]
theorem lapSymbol_im (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (lapSymbol x w x₀ k).im = -∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j := by
  simp only [lapSymbol_def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.ofReal_re, zero_add, zero_sub]

/-- Relation $q_{\mathrm{eff}}^2(\boldsymbol{k}) = -i k_{\mathrm{eff}}(\boldsymbol{k})$. -/
theorem lapSymbol_eq_neg_I_mul_gradSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x w x₀ k = -Complex.I * gradSymbol x w x₀ k := by apply Complex.ext <;> simp

/-- Relation $k_{\mathrm{eff}}(\boldsymbol{k}) = i q_{\mathrm{eff}}^2(\boldsymbol{k})$. -/
theorem gradSymbol_eq_I_mul_lapSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x w x₀ k = Complex.I * lapSymbol x w x₀ k := by apply Complex.ext <;> simp

/-- Zero weights yield zero `gradSymbol`. -/
@[simp, grind =]
theorem gradSymbol_zero_weights (x : ι → V) (x₀ k : V) :
    gradSymbol x 0 x₀ k = 0 := by apply Complex.ext <;> simp

/-- Zero weights yield zero `lapSymbol`. -/
@[simp, grind =]
theorem lapSymbol_zero_weights (x : ι → V) (x₀ k : V) :
    lapSymbol x 0 x₀ k = 0 := by apply Complex.ext <;> simp

/-- At zero wavenumber $\boldsymbol{k} = 0$, `gradSymbol` vanishes identically. -/
@[simp, grind =]
theorem gradSymbol_zero_right (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    gradSymbol x w x₀ 0 = 0 := by apply Complex.ext <;> simp

/-- At zero wavenumber $\boldsymbol{k} = 0$, `lapSymbol` vanishes identically. -/
@[simp, grind =]
theorem lapSymbol_zero_right (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    lapSymbol x w x₀ 0 = 0 := by apply Complex.ext <;> simp

/-- Additivity of `gradSymbol` in the weight vector. -/
@[simp, grind =]
theorem gradSymbol_add_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    gradSymbol x (w₁ + w₂) x₀ k = gradSymbol x w₁ x₀ k + gradSymbol x w₂ x₀ k := by
  apply Complex.ext <;> simp [mul_add, Finset.sum_add_distrib]

/-- Additivity of `lapSymbol` in the weight vector. -/
@[simp, grind =]
theorem lapSymbol_add_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    lapSymbol x (w₁ + w₂) x₀ k = lapSymbol x w₁ x₀ k + lapSymbol x w₂ x₀ k := by
  apply Complex.ext
  · simp [mul_add, Finset.sum_add_distrib]
  · simp [mul_add, Finset.sum_add_distrib]; ring

/-- Negation compatibility of `gradSymbol` in the weight vector. -/
@[simp, grind =]
theorem gradSymbol_neg_weights (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x (-w) x₀ k = -gradSymbol x w x₀ k := by
  apply Complex.ext <;> simp [Finset.sum_neg_distrib]

/-- Negation compatibility of `lapSymbol` in the weight vector. -/
@[simp, grind =]
theorem lapSymbol_neg_weights (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x (-w) x₀ k = -lapSymbol x w x₀ k := by
  apply Complex.ext <;> simp [Finset.sum_neg_distrib]

/-- Subtraction compatibility of `gradSymbol` in the weight vector. -/
@[simp, grind =]
theorem gradSymbol_sub_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    gradSymbol x (w₁ - w₂) x₀ k = gradSymbol x w₁ x₀ k - gradSymbol x w₂ x₀ k := by
  simp [sub_eq_add_neg]

/-- Subtraction compatibility of `lapSymbol` in the weight vector. -/
@[simp, grind =]
theorem lapSymbol_sub_weights (x : ι → V) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    lapSymbol x (w₁ - w₂) x₀ k = lapSymbol x w₁ x₀ k - lapSymbol x w₂ x₀ k := by
  simp [sub_eq_add_neg]

/-- Real scalar homogeneity of `gradSymbol` in the weight vector. -/
@[simp, grind =]
theorem gradSymbol_smul_weights (x : ι → V) (c : ℝ) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x (c • w) x₀ k = (c : ℂ) * gradSymbol x w x₀ k := by
  apply Complex.ext
  · simp only [gradSymbol_re, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [gradSymbol_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real scalar homogeneity of `lapSymbol` in the weight vector. -/
@[simp, grind =]
theorem lapSymbol_smul_weights (x : ι → V) (c : ℝ) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x (c • w) x₀ k = (c : ℂ) * lapSymbol x w x₀ k := by
  rw [lapSymbol_eq_neg_I_mul_gradSymbol, gradSymbol_smul_weights,
    lapSymbol_eq_neg_I_mul_gradSymbol]; ring

/-- Action of `gradSymbol` on an affine combination `c • w₁ + (1 - c) • w₂` of weight vectors. -/
@[grind =]
theorem gradSymbol_affineComb (x : ι → V) (c : ℝ) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    gradSymbol x (c • w₁ + (1 - c) • w₂) x₀ k =
      (c : ℂ) * gradSymbol x w₁ x₀ k + (1 - (c : ℂ)) * gradSymbol x w₂ x₀ k := by simp

/-- Action of `lapSymbol` on an affine combination `c • w₁ + (1 - c) • w₂` of weight vectors. -/
@[grind =]
theorem lapSymbol_affineComb (x : ι → V) (c : ℝ) (w₁ w₂ : ι → ℝ) (x₀ k : V) :
    lapSymbol x (c • w₁ + (1 - c) • w₂) x₀ k =
      (c : ℂ) * lapSymbol x w₁ x₀ k + (1 - (c : ℂ)) * lapSymbol x w₂ x₀ k := by simp

private lemma cexp_inner_sub_one_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- Complex-exponential sum representation of `gradSymbol`. -/
theorem gradSymbol_eq_cexp_sum (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x w x₀ k =
      (-Complex.I) *
        ∑ j : ι, (w j : ℂ) * (Complex.exp (Complex.I * (inner ℝ k (x j - x₀) : ℂ)) - 1) := by
  have hterm : ∀ j : ι,
      (-Complex.I) * ((w j : ℂ) * (Complex.exp (Complex.I * (inner ℝ k (x j - x₀) : ℂ)) - 1)) =
        ((Real.sin (inner ℝ k (x j - x₀)) * w j : ℝ) : ℂ) +
          Complex.I * (((1 - Real.cos (inner ℝ k (x j - x₀))) * w j : ℝ) : ℂ) := fun j ↦ by
    rw [cexp_inner_sub_one_eq]; apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← gradSymbol_def]

/-- Complex-exponential sum representation of `lapSymbol`. -/
theorem lapSymbol_eq_cexp_sum (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x w x₀ k =
      -∑ j : ι, (w j : ℂ) * (Complex.exp (Complex.I * (inner ℝ k (x j - x₀) : ℂ)) - 1) := by
  rw [lapSymbol_eq_neg_I_mul_gradSymbol, gradSymbol_eq_cexp_sum, ← mul_assoc]; simp

/-- Exact Fourier plane-wave action in terms of `gradSymbol`:
$\mathcal{L}_{x,w}(e^{i\langle \boldsymbol{k}, \cdot \rangle})(x_0) =
i e^{i\langle \boldsymbol{k}, x_0 \rangle} k_{\mathrm{eff}}(\boldsymbol{k})$. -/
theorem collocatedDiffOpC_cexp_eq_gradSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    collocatedDiffOpC x w (fun y ↦ Complex.exp (Complex.I * (inner ℝ k y : ℂ))) x₀ =
      Complex.I * Complex.exp (Complex.I * (inner ℝ k x₀ : ℂ)) * gradSymbol x w x₀ k := by
  rw [gradSymbol_eq_cexp_sum]
  have hI : ∀ z S : ℂ, Complex.I * z * ((-Complex.I) * S) = z * S := fun _ _ ↦ by
    apply Complex.ext <;> simp
  rw [hI, collocatedDiffOpC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show inner ℝ k (x j) = inner ℝ k x₀ + inner ℝ k (x j - x₀) by
    rw [← inner_add_right, add_sub_cancel], Complex.ofReal_add, mul_add, Complex.exp_add]; ring

/-- Exact Fourier plane-wave action in terms of `lapSymbol`:
$\mathcal{L}_{x,w}(e^{i\langle \boldsymbol{k}, \cdot \rangle})(x_0) =
-e^{i\langle \boldsymbol{k}, x_0 \rangle} q_{\mathrm{eff}}^2(\boldsymbol{k})$. -/
theorem collocatedDiffOpC_cexp_eq_lapSymbol (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    collocatedDiffOpC x w (fun y ↦ Complex.exp (Complex.I * (inner ℝ k y : ℂ))) x₀ =
      -Complex.exp (Complex.I * (inner ℝ k x₀ : ℂ)) * lapSymbol x w x₀ k := by
  rw [collocatedDiffOpC_cexp_eq_gradSymbol, gradSymbol_eq_I_mul_lapSymbol]
  apply Complex.ext
  · simp; ring
  · simp

/-- Oddness of `(gradSymbol x w x₀ ·).re` under $\boldsymbol{k} \mapsto -\boldsymbol{k}$. -/
theorem gradSymbol_re_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (gradSymbol x w x₀ (-k)).re = -(gradSymbol x w x₀ k).re := by
  simp [gradSymbol_re, inner_neg_left, Real.sin_neg, ← Finset.sum_neg_distrib]

/-- Evenness of `(gradSymbol x w x₀ ·).im` under $\boldsymbol{k} \mapsto -\boldsymbol{k}$. -/
theorem gradSymbol_im_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (gradSymbol x w x₀ (-k)).im = (gradSymbol x w x₀ k).im := by
  simp [gradSymbol_im, inner_neg_left, Real.cos_neg]

/-- Wavenumber inversion symmetry $k_{\mathrm{eff}}(-\boldsymbol{k}) =
-\overline{k_{\mathrm{eff}}(\boldsymbol{k})}$. -/
theorem gradSymbol_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    gradSymbol x w x₀ (-k) = -star (gradSymbol x w x₀ k) := by apply Complex.ext <;> simp

/-- Evenness of `(lapSymbol x w x₀ ·).re` under $\boldsymbol{k} \mapsto -\boldsymbol{k}$. -/
theorem lapSymbol_re_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (lapSymbol x w x₀ (-k)).re = (lapSymbol x w x₀ k).re := by
  simp [lapSymbol_re, inner_neg_left, Real.cos_neg]

/-- Oddness of `(lapSymbol x w x₀ ·).im` under $\boldsymbol{k} \mapsto -\boldsymbol{k}$. -/
theorem lapSymbol_im_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    (lapSymbol x w x₀ (-k)).im = -(lapSymbol x w x₀ k).im := by
  simp [lapSymbol_im, inner_neg_left, Real.sin_neg, Finset.sum_neg_distrib]

/-- Hermitian wavenumber inversion symmetry $q_{\mathrm{eff}}^2(-\boldsymbol{k}) =
\overline{q_{\mathrm{eff}}^2(\boldsymbol{k})}$. -/
theorem lapSymbol_neg (x : ι → V) (w : ι → ℝ) (x₀ k : V) :
    lapSymbol x w x₀ (-k) = star (lapSymbol x w x₀ k) := by apply Complex.ext <;> simp

private lemma toLp_fin2_neg (a b : ℝ) :
    (WithLp.toLp 2 ![-a, -b] : EuclideanSpace ℝ (Fin 2)) =
      -(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp

private lemma toLp_fin2_neg_fst_eq_neg_snd (a b : ℝ) :
    (WithLp.toLp 2 ![-a, b] : EuclideanSpace ℝ (Fin 2)) =
      -(WithLp.toLp 2 ![a, -b] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp

/-- In $\mathbb{R}^2$, `(gradSymbol x w x₀ ·).re` is odd under $(k_0, k_1) \mapsto (-k_0, -k_1)$. -/
theorem gradSymbol_re_neg_fst_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (gradSymbol x w x₀ (WithLp.toLp 2 ![-k₀, -k₁])).re =
      -(gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁])).re := by rw [toLp_fin2_neg, gradSymbol_re_neg]

/-- In $\mathbb{R}^2$, `(gradSymbol x w x₀ ·).im` is even under
$(k_0, k_1) \mapsto (-k_0, -k_1)$. -/
theorem gradSymbol_im_neg_fst_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (gradSymbol x w x₀ (WithLp.toLp 2 ![-k₀, -k₁])).im =
      (gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁])).im := by rw [toLp_fin2_neg, gradSymbol_im_neg]

/-- In $\mathbb{R}^2$, `(lapSymbol x w x₀ ·).re` is even under $(k_0, k_1) \mapsto (-k_0, -k_1)$. -/
theorem lapSymbol_re_neg_fst_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (lapSymbol x w x₀ (WithLp.toLp 2 ![-k₀, -k₁])).re =
      (lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁])).re := by rw [toLp_fin2_neg, lapSymbol_re_neg]

/-- In $\mathbb{R}^2$, `(lapSymbol x w x₀ ·).im` is odd under $(k_0, k_1) \mapsto (-k_0, -k_1)$. -/
theorem lapSymbol_im_neg_fst_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (lapSymbol x w x₀ (WithLp.toLp 2 ![-k₀, -k₁])).im =
      -(lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁])).im := by rw [toLp_fin2_neg, lapSymbol_im_neg]

/-- In $\mathbb{R}^2$, $\Re k_{\mathrm{eff}}(-k_0, k_1) = -\Re k_{\mathrm{eff}}(k_0, -k_1)$. -/
theorem gradSymbol_re_neg_fst (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (gradSymbol x w x₀ (WithLp.toLp 2 ![-k₀, k₁])).re =
      -(gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, -k₁])).re := by
  rw [toLp_fin2_neg_fst_eq_neg_snd, gradSymbol_re_neg]

/-- In $\mathbb{R}^2$, $\Im k_{\mathrm{eff}}(-k_0, k_1) = \Im k_{\mathrm{eff}}(k_0, -k_1)$. -/
theorem gradSymbol_im_neg_fst (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (gradSymbol x w x₀ (WithLp.toLp 2 ![-k₀, k₁])).im =
      (gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, -k₁])).im := by
  rw [toLp_fin2_neg_fst_eq_neg_snd, gradSymbol_im_neg]

/-- In $\mathbb{R}^2$, $\Re q_{\mathrm{eff}}^2(-k_0, k_1) = \Re q_{\mathrm{eff}}^2(k_0, -k_1)$. -/
theorem lapSymbol_re_neg_fst (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (lapSymbol x w x₀ (WithLp.toLp 2 ![-k₀, k₁])).re =
      (lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, -k₁])).re := by
  rw [toLp_fin2_neg_fst_eq_neg_snd, lapSymbol_re_neg]

/-- In $\mathbb{R}^2$, $\Im q_{\mathrm{eff}}^2(-k_0, k_1) = -\Im q_{\mathrm{eff}}^2(k_0, -k_1)$. -/
theorem lapSymbol_im_neg_fst (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) :
    (lapSymbol x w x₀ (WithLp.toLp 2 ![-k₀, k₁])).im =
      -(lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, -k₁])).im := by
  rw [toLp_fin2_neg_fst_eq_neg_snd, lapSymbol_im_neg]

/-- Orthogonal displacement invariance of `gradSymbol`. -/
theorem gradSymbol_eq_of_ortho (x : ι → V) (w : ι → ℝ) (x₀ k v : V) (t : ℝ)
    (hv : ∀ j : ι, inner ℝ v (x j - x₀) = 0) :
    gradSymbol x w x₀ (k + t • v) = gradSymbol x w x₀ k := by
  have hinner : ∀ j : ι, inner ℝ (k + t • v) (x j - x₀) = inner ℝ k (x j - x₀) := fun j ↦ by
    rw [inner_add_left, real_inner_smul_left, hv j, mul_zero, add_zero]
  simp [gradSymbol_def, hinner]

/-- Orthogonal displacement invariance of `lapSymbol`. -/
theorem lapSymbol_eq_of_ortho (x : ι → V) (w : ι → ℝ) (x₀ k v : V) (t : ℝ)
    (hv : ∀ j : ι, inner ℝ v (x j - x₀) = 0) :
    lapSymbol x w x₀ (k + t • v) = lapSymbol x w x₀ k := by
  rw [lapSymbol_eq_neg_I_mul_gradSymbol, gradSymbol_eq_of_ortho x w x₀ k v t hv,
    ← lapSymbol_eq_neg_I_mul_gradSymbol]

/-- A 1D stencil in $\mathbb{R}^2$ ($(x_j - x_0)_1 = 0$) has `gradSymbol` independent of $k_1$. -/
theorem gradSymbol_fin2_indep_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) (hy : ∀ j : ι, (x j - x₀) 1 = 0) :
    gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁]) = gradSymbol x w x₀ (WithLp.toLp 2 ![k₀, 0]) := by
  rw [show (WithLp.toLp 2 ![k₀, k₁] : EuclideanSpace ℝ (Fin 2)) =
    WithLp.toLp 2 ![k₀, 0] + k₁ • WithLp.toLp 2 ![0, 1] by ext i; fin_cases i <;> simp]
  refine gradSymbol_eq_of_ortho x w x₀ _ _ k₁ fun j ↦ ?_
  have hj : (x j).ofLp 1 - x₀.ofLp 1 = 0 := by simpa using hy j
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hj]

/-- A 1D stencil in $\mathbb{R}^2$ ($(x_j - x_0)_1 = 0$) has `lapSymbol` independent of $k_1$. -/
theorem lapSymbol_fin2_indep_snd (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k₀ k₁ : ℝ) (hy : ∀ j : ι, (x j - x₀) 1 = 0) :
    lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, k₁]) = lapSymbol x w x₀ (WithLp.toLp 2 ![k₀, 0]) := by
  rw [lapSymbol_eq_neg_I_mul_gradSymbol, gradSymbol_fin2_indep_snd x w x₀ k₀ k₁ hy,
    ← lapSymbol_eq_neg_I_mul_gradSymbol]

/-- Antisymmetric weights on a centrally symmetric stencil have purely real gradient symbol. -/
theorem gradSymbol_im_eq_zero_of_symm (x : ι → V) (w : ι → ℝ) (x₀ k : V) (σ : ι ≃ ι)
    (hx : ∀ j : ι, x (σ j) - x₀ = -(x j - x₀)) (hw : ∀ j : ι, w (σ j) = -w j) :
    (gradSymbol x w x₀ k).im = 0 := by
  rw [gradSymbol_im]
  have hsum : ∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j =
      -(∑ j : ι, (1 - Real.cos (inner ℝ k (x j - x₀))) * w j) := by
    conv_lhs => rw [← Equiv.sum_comp σ (fun j ↦ (1 - Real.cos (inner ℝ k (x j - x₀))) * w j)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j, inner_neg_right, Real.cos_neg, hw j, mul_neg]
  linarith

/-- Symmetric weights on a centrally symmetric stencil have purely real Laplacian symbol. -/
theorem lapSymbol_im_eq_zero_of_symm (x : ι → V) (w : ι → ℝ) (x₀ k : V) (σ : ι ≃ ι)
    (hx : ∀ j : ι, x (σ j) - x₀ = -(x j - x₀)) (hw : ∀ j : ι, w (σ j) = w j) :
    (lapSymbol x w x₀ k).im = 0 := by
  rw [lapSymbol_im]
  have hsum : ∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j =
      -(∑ j : ι, Real.sin (inner ℝ k (x j - x₀)) * w j) := by
    conv_lhs => rw [← Equiv.sum_comp σ (fun j ↦ Real.sin (inner ℝ k (x j - x₀)) * w j)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j, inner_neg_right, Real.sin_neg, hw j, neg_mul]
  linarith

end Symbols

/-! ### 3. Multivariate Polynomial Consistency, Weight Non-Uniqueness, and Sharp Taylor Bounds -/

section PolyConsistency

variable {ι : Type*} [Fintype ι]

/-- Order-$m$ multivariate polynomial consistency of nodal weights $w : \iota \to \mathbb{R}$ on
stencil $x : \iota \to \mathbb{R}^d$ at $x_0$ for $L$: $\mathcal{L}_{x,w}(p)(x_0) = L(p)(x_0)$ for
all $p \in \Pi_m(\mathbb{R}^d)$. -/
def IsCollocatedPolyConsistent (d m : ℕ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p ∈ RadialBasis.euclideanPolySubspace d m, collocatedDiffOp x w p x₀ = L p x₀

/-- Definitional formula for `PaperLib.NumericalAnalysis.IsCollocatedPolyConsistent`. -/
theorem isCollocatedPolyConsistent_def (d m : ℕ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCollocatedPolyConsistent d m L x w x₀ =
      (∀ p ∈ RadialBasis.euclideanPolySubspace d m, collocatedDiffOp x w p x₀ = L p x₀) := by rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsCollocatedPolyConsistent`. -/
theorem isCollocatedPolyConsistent_iff (d m : ℕ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCollocatedPolyConsistent d m L x w x₀ ↔
      ∀ p ∈ RadialBasis.euclideanPolySubspace d m, collocatedDiffOp x w p x₀ = L p x₀ := by rfl

/-- Affine combinations `c • w₁ + (1 - c) • w₂` preserve order-$m$ polynomial consistency. -/
theorem IsCollocatedPolyConsistent.affineComb {d m : ℕ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hw₁ : IsCollocatedPolyConsistent d m L x w₁ x₀)
    (hw₂ : IsCollocatedPolyConsistent d m L x w₂ x₀) (c : ℝ) :
    IsCollocatedPolyConsistent d m L x (c • w₁ + (1 - c) • w₂) x₀ := by
  intro p hp; rw [collocatedDiffOp_affineComb, hw₁ p hp, hw₂ p hp]; ring

/-- In dimension $d = 2$, $\binom{2 + m}{m} - 1 = (m^2 + 3m) / 2$. -/
theorem two_dim_nonconst_poly_dim (m : ℕ) : (2 + m).choose m - 1 = (m ^ 2 + 3 * m) / 2 := by
  have hsymm : (2 + m).choose m = (m + 2).choose 2 := by
    rw [add_comm 2 m]; exact Nat.choose_symm_add
  have hmul : (m + 2) * (m + 2 - 1) = (m ^ 2 + 3 * m) + 2 := by
    rw [show m + 2 - 1 = m + 1 by omega]; ring
  rw [hsymm, Nat.choose_two_right, hmul, Nat.add_div_right _ (by decide : 0 < 2),
    Nat.add_sub_cancel]

/-- Dimension bridge in $d = 2$: $\dim_{\mathbb{R}} \Pi_m(\mathbb{R}^2) - 1 = (m^2 + 3m) / 2$. -/
theorem finrank_euclideanPolySubspace_two_sub_one (m : ℕ) :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace 2 m) - 1 = (m ^ 2 + 3 * m) / 2 := by
  rw [RadialBasis.finrank_euclideanPolySubspace, two_dim_nonconst_poly_dim]

/-- **Rank-nullity non-uniqueness of polynomially consistent stencil weights**: whenever
$|I| > \binom{d + m}{m} - 1$, every polynomially consistent weight vector $w_1$ admits a distinct
weight vector $w_2 \ne w_1$ with the same order-$m$ polynomial consistency at $x_0$. -/
theorem exists_ne_weights_of_isCollocatedPolyConsistent {d m : ℕ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcard : Fintype.card ι > (d + m).choose m - 1)
    (hw₁ : IsCollocatedPolyConsistent d m L x w₁ x₀) :
    ∃ w₂ : ι → ℝ, w₂ ≠ w₁ ∧ IsCollocatedPolyConsistent d m L x w₂ x₀ := by
  classical
  let z₀ : MvPolynomial.PrincipalLattice d m := ⟨0, by simp⟩
  let S := {α : MvPolynomial.PrincipalLattice d m // α ≠ z₀}
  have hcardS : Fintype.card S = (d + m).choose m - 1 := by
    rw [Fintype.card_subtype_compl, MvPolynomial.card_principalLattice, Fintype.card_unique]
  let Φ : (ι → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u α ↦ collocatedDiffOp x u (RadialBasis.euclideanMonomial d α.1.1) x₀
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hnot_inj : ¬Function.Injective Φ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi ℝ, Module.finrank_pi ℝ, hcardS] at hle; omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, hu_ker, hu_ne⟩ := hnot_inj
  have hu_poly : ∀ p ∈ RadialBasis.euclideanPolySubspace d m, collocatedDiffOp x u p x₀ = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨α, rfl⟩ := hq
      by_cases hα : α = z₀
      · subst hα
        change collocatedDiffOp x u (RadialBasis.euclideanMonomial d 0) x₀ = 0
        rw [show RadialBasis.euclideanMonomial d 0 = fun _ ↦ (1 : ℝ) from
          funext (RadialBasis.euclideanMonomial_zero_index d)]
        exact collocatedDiffOp_const x u 1 x₀
      · exact congrFun (LinearMap.mem_ker.mp hu_ker) ⟨α, hα⟩
    | zero => exact collocatedDiffOp_zero_fun x u x₀
    | add _ _ _ _ h₁ h₂ => rw [collocatedDiffOp_add_fun, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [collocatedDiffOp_smul_fun, h₁, mul_zero]
  refine ⟨w₁ + u, fun heq ↦ hu_ne (by simpa using heq), fun p hp ↦ ?_⟩
  rw [collocatedDiffOp_add_weights, hw₁ p hp, hu_poly p hp, add_zero]

/-- Exact first-moment characterization of linear ($m = 1$) polynomial consistency for the
directional derivative $q \mapsto Dq(x_0)(v)$: consistency on $\Pi_1(\mathbb{R}^d)$ holds if and
only if $\sum_j (x_{j,k} - x_{0,k}) w_j = v_k$ for every coordinate $k \in \mathrm{Fin}\, d$. -/
theorem isCollocatedPolyConsistent_one_fderiv_iff {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (x₀ v : EuclideanSpace ℝ (Fin d)) :
    IsCollocatedPolyConsistent d 1 (fun q y ↦ fderiv ℝ q y v) x w x₀ ↔
      ∀ k : Fin d, ∑ j : ι, (x j k - x₀ k) * w j = v k := by
  classical
  have hproj : ∀ k : Fin d, RadialBasis.euclideanMonomial d (Pi.single k 1) =
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun k ↦ funext (RadialBasis.euclideanMonomial_single_one d k)
  constructor
  · intro hw k
    have hpk_mem : RadialBasis.euclideanMonomial d (Pi.single k 1) ∈
        RadialBasis.euclideanPolySubspace d 1 :=
      RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp [Pi.single_apply])
    have h1 := hw (RadialBasis.euclideanMonomial d (Pi.single k 1)) hpk_mem
    dsimp only at h1
    rw [hproj k, ContinuousLinearMap.fderiv] at h1
    simpa [collocatedDiffOp_def] using h1
  · intro hmom p hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨⟨α, hα⟩, rfl⟩ := hq
      dsimp only
      by_cases h0 : α = 0
      · subst h0
        have hconst : RadialBasis.euclideanMonomial d 0 = Function.const _ (1 : ℝ) :=
          funext (RadialBasis.euclideanMonomial_zero_index d)
        rw [hconst, fderiv_const, Pi.zero_apply, zero_apply]
        exact collocatedDiffOp_const x w 1 x₀
      · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp h0
        have hk₀_pos : 0 < α k₀ := Nat.pos_of_ne_zero hk₀
        have hα_single : α = Pi.single k₀ 1 := by
          ext k
          by_cases hk : k = k₀
          · subst hk
            have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k) (f := α)
            simp only [Pi.single_eq_same]; omega
          · have hpair : α k + α k₀ ≤ ∑ i : Fin d, α i := by
              rw [← Finset.sum_pair hk]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            simp only [Pi.single_eq_of_ne hk]; omega
        rw [hα_single, hproj k₀, ContinuousLinearMap.fderiv]
        simpa [collocatedDiffOp_def] using hmom k₀
    | zero => simp [fderiv_zero]
    | add p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      dsimp only at ih₁ ih₂ ⊢
      have hd₁ :=
        (RadialBasis.contDiff_of_mem_euclideanPolySubspace hp₁ 1).differentiable one_ne_zero
      have hd₂ :=
        (RadialBasis.contDiff_of_mem_euclideanPolySubspace hp₂ 1).differentiable one_ne_zero
      rw [collocatedDiffOp_add_fun, ih₁, ih₂, fderiv_add hd₁.differentiableAt hd₂.differentiableAt,
        add_apply]
    | smul c p₁ hp₁ ih₁ =>
      dsimp only at ih₁ ⊢
      have hd₁ :=
        (RadialBasis.contDiff_of_mem_euclideanPolySubspace hp₁ 1).differentiable one_ne_zero
      rw [collocatedDiffOp_smul_fun, ih₁, fderiv_const_smul hd₁.differentiableAt, smul_apply,
        smul_eq_mul]

private lemma linearTaylor_mem_euclideanPolySubspace (d : ℕ) (c : ℝ)
    (L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦ c + L₀ (y - x₀)) ∈
      RadialBasis.euclideanPolySubspace d 1 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hexpand : (fun y : EuclideanSpace ℝ (Fin d) ↦ c + L₀ (y - x₀)) =
      (fun _ ↦ c - L₀ x₀) +
        ∑ k : Fin d, (L₀ (e k)) • RadialBasis.euclideanMonomial d (Pi.single k 1) := by
    ext y
    have hy : y = ∑ k : Fin d, y k • e k := by simpa [e] using (e.sum_repr y).symm
    have hLy : L₀ y = ∑ k : Fin d, L₀ (e k) * y k := by
      conv_lhs => rw [hy]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RadialBasis.euclideanMonomial_single_one, map_sub, hLy]; ring
  rw [hexpand]
  refine (RadialBasis.euclideanPolySubspace d 1).add_mem
    (RadialBasis.const_mem_euclideanPolySubspace d 1 _)
    ((RadialBasis.euclideanPolySubspace d 1).sum_mem fun _ _ ↦
      (RadialBasis.euclideanPolySubspace d 1).smul_mem _
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace ?_))
  classical simp [Pi.single_apply]

private lemma quadratic_taylor_remainder_bound {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin d)} {r M : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) (hy : y ∈ Metric.closedBall x₀ r)
    (hM : ∀ z ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M) :
    |φ y - φ x₀ - fderiv ℝ φ x₀ (y - x₀)| ≤ (M / 2) * ‖y - x₀‖ ^ 2 := by
  rcases eq_or_ne y x₀ with rfl | hyx₀
  · simp
  have hr_pos : 0 < r := lt_of_lt_of_le (dist_pos.mpr hyx₀) (Metric.mem_closedBall.mp hy)
  let s := Metric.closedBall x₀ r
  have hus : UniqueDiffOn ℝ s := uniqueDiffOn_convex (convex_closedBall x₀ r)
    ⟨x₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos)⟩
  let h := y - x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + (1 - t) • h
  have hnorm : ‖h‖ ≤ r := by simpa [h, dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hγ_maps : MapsTo γ (Icc 0 1) s := fun t ⟨_, ht1⟩ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1)]; nlinarith [norm_nonneg h]
  have hγ_ball : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := fun t ⟨_, ht1⟩ ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1.le)]; nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hyx₀)]
  let F : ℝ → ℝ := fun t ↦ φ (γ t) + t * fderivWithin ℝ φ s (γ t) h
  have hγ_cont : Continuous γ := by fun_prop
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    refine (hφ.continuousOn.comp hγ_cont.continuousOn hγ_maps).add (continuousOn_id.mul ?_)
    have hdf := hφ.continuousOn_fderivWithin hus (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn
      (hdf.comp hγ_cont.continuousOn hγ_maps)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (-t * iteratedFDeriv ℝ 2 φ (γ t) ![h, h]) t := fun t ht ↦ by
    have hball_nhds : γ ⁻¹' Metric.ball x₀ r ∈ 𝓝 t :=
      hγ_cont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))
    have heq : (fun u ↦ φ (γ u) + u * fderiv ℝ φ (γ u) h) =ᶠ[𝓝 t] F := by
      filter_upwards [hball_nhds] with u hu
      have hs_u : s ∈ 𝓝 (γ u) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu) Metric.ball_subset_closedBall
      change φ (γ u) + u * fderiv ℝ φ (γ u) h = φ (γ u) + u * fderivWithin ℝ φ s (γ u) h
      rw [fderivWithin_of_mem_nhds hs_u]
    have hφ_at : ContDiffAt ℝ 2 φ (γ t) := hφ.contDiffAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))
        Metric.ball_subset_closedBall)
    have hγ_deriv : HasDerivAt γ (-h) t := by
      simpa [γ] using (((hasDerivAt_id t).const_sub 1).smul_const h).const_add x₀
    have hd1 :=
      HasFDerivAt.comp_hasDerivAt t (hφ_at.differentiableAt (by norm_num)).hasFDerivAt hγ_deriv
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
      (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_fderiv := HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt t hfderiv_diff.hasFDerivAt hγ_deriv)
    refine (hd1.add ((hasDerivAt_id t).mul hd_fderiv)).congr_of_eventuallyEq heq.symm
      |>.congr_deriv ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Function.comp_apply, id_eq, ContinuousLinearMap.apply_apply, map_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(-t * iteratedFDeriv ℝ 2 φ (γ t) ![h, h])| ≤ (M * ‖h‖ ^ 2) * t := fun t ht ↦ by
    rw [abs_mul, abs_neg, abs_of_pos ht.1]
    have hop := (iteratedFDeriv ℝ 2 φ (γ t)).le_opNorm ![h, h]
    rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hop
    have hprod : ‖iteratedFDeriv ℝ 2 φ (γ t)‖ * (‖h‖ * ‖h‖) ≤ M * ‖h‖ ^ 2 := by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (hM (γ t) (hγ_ball t ht)) (sq_nonneg _)
    nlinarith [hop.trans hprod, ht.1]
  let K := M * ‖h‖ ^ 2
  have hquad : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (K / 2) * (u * u)) (K * t) t := fun t ↦
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (K / 2)).congr_deriv (by dsimp; ring)
  have hmono_plus : MonotoneOn (fun t ↦ F t + (K / 2) * (t * t)) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (hF_cont.add (by fun_prop))
      (f' := fun t ↦ -t * iteratedFDeriv ℝ 2 φ (γ t) ![h, h] + K * t) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; exact ((hF_deriv t ht).add (hquad t)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht; linarith [(abs_le.mp (hbound t ht)).1]
  have hmono_minus : MonotoneOn (fun t ↦ -F t + (K / 2) * (t * t)) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (hF_cont.neg.add (by fun_prop))
      (f' := fun t ↦ -(-t * iteratedFDeriv ℝ 2 φ (γ t) ![h, h]) + K * t) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact ((hF_deriv t ht).neg.add (hquad t)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht; linarith [(abs_le.mp (hbound t ht)).2]
  have hle1 := hmono_plus ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hle2 := hmono_minus ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only at hle1 hle2
  have hF0 : F 0 = φ y := by simp [F, γ, h]
  have hF1 : F 1 = φ x₀ + fderiv ℝ φ x₀ h := by
    have hγ1 : γ 1 = x₀ := by simp [γ]
    change φ (γ 1) + 1 * fderivWithin ℝ φ s (γ 1) h = φ x₀ + fderiv ℝ φ x₀ h
    rw [hγ1, one_mul, fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ hr_pos)]
  rw [hF0, hF1] at hle1 hle2; rw [abs_le]; constructor <;> linarith

/-- **Sharp first-order Taylor truncation bound** (`ContDiffOn` version): if $\phi$ is $C^2$ on
$\overline{B}(x_0, r)$, every stencil node lies in $\overline{B}(x_0, r)$, $w$ is linearly
consistent for $q \mapsto Dq(x_0)(v)$, and $\|D^2 \phi(z)\| \le M$ on $\overline{B}(x_0, r)$, then
$|\mathcal{L}_{x,w}(\phi)(x_0) - D\phi(x_0)(v)| \le \frac{M}{2} \sum_j |w_j| \|x_j - x_0\|^2$. -/
theorem abs_collocatedDiffOp_sub_fderiv_le_of_contDiffOn {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin d)} {r M : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r))
    (hx : ∀ j : ι, x j ∈ Metric.closedBall x₀ r)
    (hw : IsCollocatedPolyConsistent d 1 (fun q y ↦ fderiv ℝ q y v) x w x₀)
    (hM : ∀ z ∈ Metric.closedBall x₀ r,
      ‖iteratedFDerivWithin ℝ 2 φ (Metric.closedBall x₀ r) z‖ ≤ M) :
    |collocatedDiffOp x w φ x₀ - fderiv ℝ φ x₀ v| ≤
      (M / 2) * ∑ j : ι, |w j| * ‖x j - x₀‖ ^ 2 := by
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ φ x₀
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ x₀ + L₀ (y - x₀)
  have hq_mem : q ∈ RadialBasis.euclideanPolySubspace d 1 :=
    linearTaylor_mem_euclideanPolySubspace d (φ x₀) L₀ x₀
  have hq_fderiv : fderiv ℝ q x₀ = L₀ :=
    (((L₀.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).const_add (φ x₀)).fderiv)
  have hwq : collocatedDiffOp x w q x₀ = fderiv ℝ φ x₀ v := by
    rw [hw q hq_mem]; dsimp only; rw [hq_fderiv]
  have hdiff : collocatedDiffOp x w φ x₀ - fderiv ℝ φ x₀ v =
      ∑ j : ι, (φ (x j) - φ x₀ - fderiv ℝ φ x₀ (x j - x₀)) * w j := by
    rw [← hwq, collocatedDiffOp_def, collocatedDiffOp_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [q, L₀, sub_self, map_zero, add_zero]; ring
  have hM_ball : ∀ z ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M := fun z hz ↦ by
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz)
    have hus : UniqueDiffOn ℝ (Metric.closedBall x₀ r) :=
      uniqueDiffOn_convex (convex_closedBall x₀ r)
        ⟨x₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self hr_pos)⟩
    have hs_nhds := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
      Metric.ball_subset_closedBall
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hus (hφ.contDiffAt hs_nhds)
      (Metric.ball_subset_closedBall hz)]
    exact hM z (Metric.ball_subset_closedBall hz)
  rw [hdiff]
  calc
    |∑ j : ι, (φ (x j) - φ x₀ - fderiv ℝ φ x₀ (x j - x₀)) * w j|
      ≤ ∑ j : ι, |(φ (x j) - φ x₀ - fderiv ℝ φ x₀ (x j - x₀)) * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |φ (x j) - φ x₀ - fderiv ℝ φ x₀ (x j - x₀)| * |w j| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j : ι, ((M / 2) * ‖x j - x₀‖ ^ 2) * |w j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (quadratic_taylor_remainder_bound hφ (hx j) hM_ball)
            (abs_nonneg _)
    _ = (M / 2) * ∑ j : ι, |w j| * ‖x j - x₀‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Sharp first-order Taylor truncation bound** (`ContDiff` version): for global $C^2$ test
functions $\phi : \mathbb{R}^d \to \mathbb{R}$ with $\|D^2 \phi(z)\| \le M$ on
$\overline{B}(x_0, r)$ ($r \ge 0$),
$|\mathcal{L}_{x,w}(\phi)(x_0) - D\phi(x_0)(v)| \le \frac{M}{2} \sum_j |w_j| \|x_j - x_0\|^2$. -/
theorem abs_collocatedDiffOp_sub_fderiv_le {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin d)} {r M : ℝ}
    (hr : 0 ≤ r) (hφ : ContDiff ℝ 2 φ)
    (hx : ∀ j : ι, x j ∈ Metric.closedBall x₀ r)
    (hw : IsCollocatedPolyConsistent d 1 (fun q y ↦ fderiv ℝ q y v) x w x₀)
    (hM : ∀ z ∈ Metric.closedBall x₀ r, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M) :
    |collocatedDiffOp x w φ x₀ - fderiv ℝ φ x₀ v| ≤
      (M / 2) * ∑ j : ι, |w j| * ‖x j - x₀‖ ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hx0 : ∀ j : ι, x j = x₀ := fun j ↦ by simpa using hx j
    have hv0 : v = 0 := by
      ext k; simpa [hx0] using ((isCollocatedPolyConsistent_one_fderiv_iff x w x₀ v).mp hw k).symm
    subst hv0; simp [collocatedDiffOp_def, hx0]
  · have hus : UniqueDiffOn ℝ (Metric.closedBall x₀ r) :=
      uniqueDiffOn_convex (convex_closedBall x₀ r)
        ⟨x₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self hr_pos)⟩
    refine abs_collocatedDiffOp_sub_fderiv_le_of_contDiffOn hφ.contDiffOn hx hw fun z hz ↦ ?_
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hus (hφ.contDiffAt (n := 2)) hz]; exact hM z hz

/-- Explicit scattered three-node stencil in $\mathbb{R}^2$ at spacing $s > 0$ demonstrating two
distinct linear-consistent ($m = 1$) weight vectors $w_1 \ne w_2$ for $\partial_{x_0}$ at the
origin on `closedBall 0 s`, with exact $\Theta(s)$ truncation error attaining equality in the
quadratic Taylor bound. -/
theorem scatteredFin3_polyConsistent_and_sharp_error {s : ℝ} (hs : 0 < s) :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![s, 0], WithLp.toLp 2 ![0, s], WithLp.toLp 2 ![3 * s / 5, 4 * s / 5]]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w₁ : Fin 3 → ℝ := ![1 / s, 0, 0]
    let w₂ : Fin 3 → ℝ := ![0, -4 / (3 * s), 5 / (3 * s)]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2
    Function.Injective x ∧ (∀ j : Fin 3, x j ∈ Metric.closedBall 0 s) ∧ w₁ ≠ w₂ ∧
      IsCollocatedPolyConsistent 2 1 (fun q y ↦ fderiv ℝ q y e₀) x w₁ 0 ∧
      IsCollocatedPolyConsistent 2 1 (fun q y ↦ fderiv ℝ q y e₀) x w₂ 0 ∧
      collocatedDiffOp x w₁ φ 0 - fderiv ℝ φ 0 e₀ = s ∧
      collocatedDiffOp x w₂ φ 0 - fderiv ℝ φ 0 e₀ = 3 * s / 5 := by
  intro x e₀ w₁ w₂ φ
  have hs_ne : s ≠ 0 := hs.ne'
  have hφ0 : HasFDerivAt φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    convert (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0))) using 1
    · ext y; simp [φ, sq]
    · ext v; simp
  refine ⟨?_, ?_, fun hweq ↦ div_ne_zero one_ne_zero hs_ne (congrFun hweq 0), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 h1 ⊢ <;> linarith
  · intro j
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hs.le,
      EuclideanSpace.norm_sq_eq]
    fin_cases j
    · simp [x, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    · simp [x, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    · simp [x, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; linarith
  · rw [isCollocatedPolyConsistent_one_fderiv_iff]; intro k; fin_cases k <;> rw [Fin.sum_univ_three]
    · change (s - 0) * (1 / s) + (0 - 0) * 0 + (3 * s / 5 - 0) * 0 = 1; field_simp; ring
    · change (0 - 0) * (1 / s) + (s - 0) * 0 + (4 * s / 5 - 0) * 0 = 0; ring
  · rw [isCollocatedPolyConsistent_one_fderiv_iff]; intro k; fin_cases k <;> rw [Fin.sum_univ_three]
    · change (s - 0) * 0 + (0 - 0) * (-4 / (3 * s)) + (3 * s / 5 - 0) * (5 / (3 * s)) = 1
      field_simp; ring
    · change (0 - 0) * 0 + (s - 0) * (-4 / (3 * s)) + (4 * s / 5 - 0) * (5 / (3 * s)) = 0
      field_simp; ring
  · rw [hφ0.fderiv, zero_apply, sub_zero, collocatedDiffOp_def, Fin.sum_univ_three]
    change (s ^ 2 - 0 ^ 2) * (1 / s) + (0 ^ 2 - 0 ^ 2) * 0 + ((3 * s / 5) ^ 2 - 0 ^ 2) * 0 = s
    field_simp; ring
  · rw [hφ0.fderiv, zero_apply, sub_zero, collocatedDiffOp_def, Fin.sum_univ_three]
    change (s ^ 2 - 0 ^ 2) * 0 + (0 ^ 2 - 0 ^ 2) * (-4 / (3 * s)) +
      ((3 * s / 5) ^ 2 - 0 ^ 2) * (5 / (3 * s)) = 3 * s / 5
    field_simp; ring

end PolyConsistency

end PaperLib.NumericalAnalysis
