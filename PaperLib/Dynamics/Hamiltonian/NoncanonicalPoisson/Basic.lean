module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Non-Canonical Poisson Operators, Casimir Invariants, and Weighted Liouville Divergence

Under standard Lean axioms, coordinate vector calculus and algebraic–analytic foundations for
non-canonical
Poisson and skew-symmetric Hamiltonian operator fields on $\mathbb{R}^n$ (`Fin n → ℝ`).

## Main declarations

- **Coordinate calculus**: `PaperLib.Dynamics.partialDeriv`, `PaperLib.Dynamics.grad`,
  `PaperLib.Dynamics.coordJacobianMatrix`, `PaperLib.Dynamics.divergence`,
  `PaperLib.Dynamics.partialDeriv_comm`,
  `PaperLib.Dynamics.differentiableAt_partialDeriv`,
  `PaperLib.Dynamics.fderiv_apply_eq_dotProduct_grad`,
  `PaperLib.Dynamics.partialDeriv_comp_vec`, `PaperLib.Dynamics.grad_comp_vec`,
  `PaperLib.Dynamics.det_coordJacobianMatrix_three_eq_tripleProduct`,
  `PaperLib.Dynamics.divergence_smul`.
- **Skew-symmetric matrix pairings**: `PaperLib.Dynamics.dotProduct_mulVec_of_transpose_eq_neg`,
  `PaperLib.Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg`,
  `PaperLib.Dynamics.dotProduct_mulVec_eq_zero_of_mulVec_eq_zero`.
- **Operators & predicates**: `PaperLib.Dynamics.noncanonicalHamiltonianVec`,
  `PaperLib.Dynamics.hamiltonianLieDeriv`, `PaperLib.Dynamics.noncanonicalBracket`,
  `PaperLib.Dynamics.hamiltonianLieDeriv_eq_noncanonicalBracket`,
  `PaperLib.Dynamics.IsSkewSymmetricOperatorField`,
  `PaperLib.Dynamics.jacobiator`, `PaperLib.Dynamics.SatisfiesJacobiIdentity`,
  `PaperLib.Dynamics.IsPoissonOperatorField`,
  `PaperLib.Dynamics.IsKernelField`, `PaperLib.Dynamics.IsCasimirInvariant`,
  `PaperLib.Dynamics.IsInvariantMeasureDensity`.
- **Core theorems**: `IsSkewSymmetricOperatorField.noncanonicalBracket_swap`,
  `IsSkewSymmetricOperatorField.noncanonicalBracket_self`,
  `IsSkewSymmetricOperatorField.hamiltonianLieDeriv_self_eq_zero`,
  `noncanonicalBracket_mul_left`, `noncanonicalBracket_mul_right`,
  `IsSkewSymmetricOperatorField.dotProduct_hamiltonianVec_eq_zero_of_mulVec_eq_zero`,
  `IsSkewSymmetricOperatorField.dotProduct_hamiltonianVec_eq_zero_of_isKernelField`,
  `IsCasimirInvariant.hamiltonianLieDeriv_eq_zero`,
  `IsSkewSymmetricOperatorField.isCasimirInvariant_of_grad_isKernelField`,
  `noncanonicalBracket_eq_inv_mul_dotProduct_of_smul_grad`,
  `IsSkewSymmetricOperatorField.isCasimirInvariant_of_smul_grad_isKernelField`,
  `IsSkewSymmetricOperatorField.isCasimirInvariant_family_of_smul_grad`,
  `isInvariantMeasureDensity_iff_grad_dot_add_mul_divergence`,
  `satisfiesJacobiIdentity_const_of_transpose_eq_neg`,
  `divergence_noncanonicalHamiltonianVec_const`.
- **Witnesses**: `PaperLib.Dynamics.stdSymplecticMatrix2D`,
  `isPoissonOperatorField_const_stdSymplecticMatrix2D`, `exists_isPoissonOperatorField_ne_zero`,
  `exists_isSkewSymmetricOperatorField_not_satisfiesJacobiIdentity`,
  `exists_isKernelField_ne_zero`, `exists_isCasimirInvariant_nonconst`,
  `exists_isInvariantMeasureDensity_ne_zero`, `exists_not_isSkewSymmetricOperatorField`,
  `exists_not_isKernelField`, `exists_not_isCasimirInvariant`,
  `exists_not_isInvariantMeasureDensity`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

/-! ### Coordinate partial derivatives on `Fin n → ℝ` -/

section PartialDeriv

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
@[expose]
noncomputable def partialDeriv (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv_def (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := by rfl

@[simp, grind =] theorem partialDeriv_apply (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- `PaperLib.Dynamics.partialDeriv` depends only on the germ of `f` at `x`. -/
theorem partialDeriv_congr_eventuallyEq {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (h : f =ᶠ[𝓝 x] g) : partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv_apply, h.fderiv_eq]

/-- Every coordinate partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  rw [partialDeriv_apply, fderiv_const_apply, zero_apply]

/-- Additivity of `PaperLib.Dynamics.partialDeriv` at a point where both summands are
differentiable. -/
theorem partialDeriv_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

/-- Subtraction rule for `PaperLib.Dynamics.partialDeriv` at a point where both maps are
differentiable. -/
theorem partialDeriv_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_sub hf hg, sub_apply]

/-- Negation commutes unconditionally with `PaperLib.Dynamics.partialDeriv`. -/
theorem partialDeriv_neg (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv_apply, fderiv_fun_neg, neg_apply]

/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.partialDeriv` over `ℝ`.
-/
theorem partialDeriv_const_mul (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  have hfun : (fun y ↦ c * f y) = c • f := funext fun y ↦ (smul_eq_mul c (f y)).symm
  rw [partialDeriv_apply, hfun, congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, partialDeriv_apply]

/-- Product rule for `PaperLib.Dynamics.partialDeriv` for differentiable factors at `x`. -/
theorem partialDeriv_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Scalar chain rule for `g ∘ f` with `g : ℝ → ℝ` and `f : (Fin n → ℝ) → ℝ`. -/
theorem partialDeriv_comp_real {g : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (g ∘ f) x = deriv g (f x) * partialDeriv i f x := by
  have heval := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
    (hg.hasDerivAt.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [partialDeriv_apply, partialDeriv_apply, heval]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- Quotient rule for `PaperLib.Dynamics.partialDeriv` where `f`, `g` are differentiable and `g x ≠
0`. -/
theorem partialDeriv_div {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / g x ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ t⁻¹) (g x) := differentiableAt_inv_iff.mpr hgx
  have hdiv : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  have hpd_inv : partialDeriv i (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ * partialDeriv i g x := by
    simpa only [Function.comp_def, deriv_inv] using partialDeriv_comp_real i hinv hg
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x := hg.inv hgx
  rw [hdiv, partialDeriv_mul i hf hginv, hpd_inv]
  field_simp [hgx]
  ring

/-- The `i`-th partial derivative of the `i`-th coordinate projection equals `1`. -/
theorem partialDeriv_coord_self (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y i) x = 1 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv, ContinuousLinearMap.proj_apply,
    Pi.single_eq_same]

/-- The `i`-th partial derivative of a distinct coordinate projection `y j` (`i ≠ j`) vanishes. -/
theorem partialDeriv_coord_of_ne {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = 0 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv, ContinuousLinearMap.proj_apply]
  exact Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hij.symm (1 : ℝ)

/-- Finite-sum linearity of `PaperLib.Dynamics.partialDeriv` for differentiable summands at `x`. -/
theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (i : Fin n) (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv_apply, fderiv_fun_sum hf, sum_apply]

/-- First coordinate partial derivatives of a `C^2` function at `x` are differentiable at `x`. -/
theorem differentiableAt_partialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (partialDeriv i f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (c := (Pi.single i (1 : ℝ) : Fin n → ℝ)))

/-- Global version of `differentiableAt_partialDeriv` for `ContDiff ℝ 2 f`. -/
theorem differentiable_partialDeriv {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Differentiable ℝ (partialDeriv i f) :=
  fun x ↦ differentiableAt_partialDeriv (hf.contDiffAt (x := x)) i

/-- Clairaut–Schwarz symmetry of mixed second partial derivatives for `C^2` functions at `x`. -/
theorem partialDeriv_comm {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin n, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have heval := congrArg (fun L ↦ L (Pi.single a (1 : ℝ)))
      (fderiv_clm_apply hf' (differentiableAt_const (c := (Pi.single b (1 : ℝ) : Fin n → ℝ))))
    rw [partialDeriv_apply, partialDeriv_def, heval]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_const_apply, zero_apply, map_zero, zero_add]
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

end PartialDeriv

/-! ### Gradient, multivariate chain rule, Jacobian matrix, and divergence -/

section GradientAndDivergence

variable {n : ℕ}

/-- The coordinate gradient of `f : (Fin n → ℝ) → ℝ` at `x`: `i ↦ partialDeriv i f x`. -/
@[expose]
noncomputable def grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f x

theorem grad_def (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    grad f x = fun i ↦ partialDeriv i f x := by rfl

@[simp, grind =] theorem grad_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    grad f x i = partialDeriv i f x := by rfl

/-- The gradient of a constant function is zero. -/
theorem grad_const (c : ℝ) (x : Fin n → ℝ) : grad (fun _ ↦ c) x = 0 :=
  funext fun i ↦ partialDeriv_const i c x

/-- Additivity of `PaperLib.Dynamics.grad` at a point where both summands are differentiable. -/
theorem grad_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y + g y) x = grad f x + grad g x :=
  funext fun i ↦ partialDeriv_add i hf hg

/-- Subtraction rule for `PaperLib.Dynamics.grad` for differentiable functions at `x`. -/
theorem grad_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y - g y) x = grad f x - grad g x :=
  funext fun i ↦ partialDeriv_sub i hf hg

/-- Negation commutes unconditionally with `PaperLib.Dynamics.grad`. -/
theorem grad_neg (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : grad (fun y ↦ -f y) x = -grad f x :=
  funext fun i ↦ partialDeriv_neg i f x

/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.grad` over `ℝ`. -/
theorem grad_const_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    grad (fun y ↦ c * f y) x = c • grad f x :=
  funext fun i ↦ partialDeriv_const_mul i c f x

/-- Product (Leibniz) rule for `PaperLib.Dynamics.grad` for differentiable factors at `x`. -/
theorem grad_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y * g y) x = g x • grad f x + f x • grad g x := by
  ext i
  rw [grad_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    grad_apply, grad_apply, partialDeriv_mul i hf hg]
  ring

/-- The gradient of the `i`-th coordinate projection is `Pi.single i 1`. -/
theorem grad_coord (i : Fin n) (x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ y i) x = Pi.single i 1 := by
  ext j; rw [grad_apply]
  by_cases hji : j = i
  · subst hji; rw [partialDeriv_coord_self, Pi.single_eq_same]
  · rw [partialDeriv_coord_of_ne hji, Pi.single_eq_of_ne hji]

/-- Unconditional representation of `fderiv ℝ f x v` as `dotProduct (grad f x) v`. -/
theorem fderiv_apply_eq_dotProduct_grad (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, grad_apply, partialDeriv_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Multivariate chain rule for `PaperLib.Dynamics.partialDeriv` on a composition `g ∘ φ`. -/
theorem partialDeriv_comp_vec {d m : ℕ} {g : (Fin m → ℝ) → ℝ}
    {φ : (Fin d → ℝ) → Fin m → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    partialDeriv i (g ∘ φ) x =
      ∑ k : Fin m, partialDeriv k g (φ x) * partialDeriv i (fun y ↦ φ y k) x := by
  rw [partialDeriv_apply, fderiv_comp x hg hφ, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_dotProduct_grad]
  simp only [dotProduct, grad_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  have heval := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
    ((hasFDerivAt_apply (𝕜 := ℝ) k (φ x)).comp x hφ.hasFDerivAt).fderiv
  simpa only [Function.comp_def, partialDeriv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using heval.symm

/-- Multivariate chain rule for `PaperLib.Dynamics.grad` on a composition `g ∘ φ`. -/
theorem grad_comp_vec {d m : ℕ} {g : (Fin m → ℝ) → ℝ}
    {φ : (Fin d → ℝ) → Fin m → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    grad (g ∘ φ) x = ∑ k : Fin m, partialDeriv k g (φ x) • grad (fun y ↦ φ y k) x := by
  ext i; rw [grad_apply, Finset.sum_apply, partialDeriv_comp_vec hg hφ i]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The coordinate Jacobian matrix of `φ : (Fin n → ℝ) → Fin n → ℝ` at `x`:
`(i, j) ↦ ∂_j φ_i(x)`. -/
@[expose]
noncomputable def coordJacobianMatrix (φ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x

theorem coordJacobianMatrix_def (φ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    coordJacobianMatrix φ x = Matrix.of fun i j ↦ partialDeriv j (fun y ↦ φ y i) x := by rfl

@[simp, grind =] theorem coordJacobianMatrix_apply (φ : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    coordJacobianMatrix φ x i j = partialDeriv j (fun y ↦ φ y i) x := by rfl

/-- The `i`-th row of `coordJacobianMatrix φ x` is `grad (fun y ↦ φ y i) x`. -/
theorem coordJacobianMatrix_row (φ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coordJacobianMatrix φ x i = grad (fun y ↦ φ y i) x := by rfl

/-- In dimension $3$, `(coordJacobianMatrix φ x).det` equals the scalar triple product of the
gradients of the three coordinate functions of `φ`. -/
theorem det_coordJacobianMatrix_three_eq_tripleProduct
    (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    (coordJacobianMatrix φ x).det =
      dotProduct (grad (fun y ↦ φ y 0) x)
        (grad (fun y ↦ φ y 1) x ⨯₃ grad (fun y ↦ φ y 2) x) := by
  have hmat : coordJacobianMatrix φ x =
      ![grad (fun y ↦ φ y 0) x, grad (fun y ↦ φ y 1) x, grad (fun y ↦ φ y 2) x] := by
    ext i j; fin_cases i <;> rfl
  rw [hmat, ← triple_product_eq_det]

/-- The coordinate divergence of `v : (Fin n → ℝ) → Fin n → ℝ` at `x`:
$\sum_i \partial_i v_i(x)$. -/
@[expose]
noncomputable def divergence (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y ↦ v y i) x

theorem divergence_def (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    divergence v x = ∑ i : Fin n, partialDeriv i (fun y ↦ v y i) x := by rfl

/-- `PaperLib.Dynamics.divergence` depends only on the germ of `v` at `x`. -/
theorem divergence_congr_eventuallyEq {v w : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (h : v =ᶠ[𝓝 x] w) : divergence v x = divergence w x :=
  Finset.sum_congr rfl fun i _ ↦
    partialDeriv_congr_eventuallyEq i (h.mono fun _ hy ↦ congrFun hy i)

@[simp, grind =] theorem divergence_zero (x : Fin n → ℝ) :
    divergence (0 : (Fin n → ℝ) → Fin n → ℝ) x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ partialDeriv_const i 0 x

@[simp] theorem divergence_const (c : Fin n → ℝ) (x : Fin n → ℝ) :
    divergence (fun _ ↦ c) x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ partialDeriv_const i (c i) x

/-- Additivity of `PaperLib.Dynamics.divergence` for differentiable vector fields at `x`. -/
theorem divergence_add {v w : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    divergence (fun y ↦ v y + w y) x = divergence v x + divergence w x := by
  rw [divergence_def, divergence_def, divergence_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_add i (differentiableAt_pi.mp hv i) (differentiableAt_pi.mp hw i)

/-- Subtraction rule for `PaperLib.Dynamics.divergence` for differentiable vector fields at `x`. -/
theorem divergence_sub {v w : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    divergence (fun y ↦ v y - w y) x = divergence v x - divergence w x := by
  rw [divergence_def, divergence_def, divergence_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_sub i (differentiableAt_pi.mp hv i) (differentiableAt_pi.mp hw i)

/-- Negation commutes unconditionally with `PaperLib.Dynamics.divergence`. -/
theorem divergence_neg (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    divergence (fun y ↦ -v y) x = -divergence v x := by
  rw [divergence_def, divergence_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_neg i (fun y ↦ v y i) x

/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.divergence` over `ℝ`. -/
theorem divergence_const_smul (c : ℝ) (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    divergence (fun y ↦ c • v y) x = c * divergence v x := by
  rw [divergence_def, divergence_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_const_mul i c (fun y ↦ v y i) x

/-- Product rule for weighted divergence:
$\nabla \cdot (I v) = (\nabla I) \cdot v + I (\nabla \cdot v)$. -/
theorem divergence_smul {I : (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hI : DifferentiableAt ℝ I x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y ↦ I y • v y) x = dotProduct (grad I x) (v x) + I x * divergence v x := by
  rw [divergence_def, divergence_def, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul, grad_apply] using
    partialDeriv_mul i hI (differentiableAt_pi.mp hv i)

end GradientAndDivergence

/-! ### Skew-symmetric matrix pairings -/

section SkewMatrixAlgebra

/-- Skew-symmetry of `u ⬝ᵥ (A *ᵥ v)` when `Aᵀ = -A` over any commutative ring. -/
theorem dotProduct_mulVec_of_transpose_eq_neg {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.transpose = -A) (u v : ι → R) :
    dotProduct u (A.mulVec v) = -dotProduct v (A.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    dotProduct_comm, dotProduct_neg]

/-- Alternating property `u ⬝ᵥ (A *ᵥ u) = 0` for skew-symmetric `A` over a characteristic-zero
commutative domain. -/
theorem dotProduct_mulVec_self_of_transpose_eq_neg {ι R : Type*} [Fintype ι] [CommRing R]
    [IsDomain R] [CharZero R] {A : Matrix ι ι R} (hA : A.transpose = -A) (u : ι → R) :
    dotProduct u (A.mulVec u) = 0 := by
  have h2 : (2 : R) * dotProduct u (A.mulVec u) = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (dotProduct_mulVec_of_transpose_eq_neg hA u u)
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Orthogonality of the image of a skew-symmetric matrix `A` to its kernel. -/
theorem dotProduct_mulVec_eq_zero_of_mulVec_eq_zero {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.transpose = -A) {ξ : ι → R} (hξ : A.mulVec ξ = 0) (v : ι → R) :
    dotProduct ξ (A.mulVec v) = 0 := by
  rw [dotProduct_mulVec_of_transpose_eq_neg hA ξ v, hξ, dotProduct_zero, neg_zero]

end SkewMatrixAlgebra

/-! ### Non-canonical Poisson operators, brackets, Casimirs, and invariant densities -/

section NoncanonicalOperators

variable {n : ℕ} (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)

/-- Non-canonical Hamiltonian vector field $X_H(x) = J(x)\,\nabla H(x)$. -/
@[expose]
noncomputable def noncanonicalHamiltonianVec (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (J x).mulVec (grad H x)

theorem noncanonicalHamiltonianVec_def (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalHamiltonianVec J H x = (J x).mulVec (grad H x) := by rfl

@[simp, grind =] theorem noncanonicalHamiltonianVec_apply (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    noncanonicalHamiltonianVec J H x i = ((J x).mulVec (grad H x)) i := by rfl

/-- Lie derivative of `F` along $X_H$: $\nabla F(x) \cdot (J(x)\,\nabla H(x))$. -/
@[expose]
noncomputable def hamiltonianLieDeriv (H F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad F x) (noncanonicalHamiltonianVec J H x)

theorem hamiltonianLieDeriv_def (H F : (Fin n → ℝ) → ℝ) :
    hamiltonianLieDeriv J H F =
      fun x ↦ dotProduct (grad F x) (noncanonicalHamiltonianVec J H x) := by rfl

theorem hamiltonianLieDeriv_apply (H F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hamiltonianLieDeriv J H F x = dotProduct (grad F x) (noncanonicalHamiltonianVec J H x) := by rfl

/-- Non-canonical bilinear bracket $\{f, g\}_J(x) = \nabla f(x) \cdot (J(x)\,\nabla g(x))$. -/
@[expose]
noncomputable def noncanonicalBracket (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad f x) ((J x).mulVec (grad g x))

theorem noncanonicalBracket_def (f g : (Fin n → ℝ) → ℝ) :
    noncanonicalBracket J f g = fun x ↦ dotProduct (grad f x) ((J x).mulVec (grad g x)) := by rfl

theorem noncanonicalBracket_apply (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J f g x = dotProduct (grad f x) ((J x).mulVec (grad g x)) := by rfl

/-- The Hamiltonian Lie derivative of `F` along $X_H$ equals the bracket $\{F, H\}_J$. -/
theorem hamiltonianLieDeriv_eq_noncanonicalBracket (H F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hamiltonianLieDeriv J H F x = noncanonicalBracket J F H x := by rfl

/-- Predicate stating that `J` is pointwise skew-symmetric: $J(x)^\top = -J(x)$. -/
@[expose]
def IsSkewSymmetricOperatorField : Prop := ∀ x, (J x).transpose = -J x

theorem isSkewSymmetricOperatorField_def :
    IsSkewSymmetricOperatorField J = (∀ x, (J x).transpose = -J x) := by rfl

@[grind =] theorem isSkewSymmetricOperatorField_iff :
    IsSkewSymmetricOperatorField J ↔ ∀ x, (J x).transpose = -J x := by rfl

/-- The Jacobiator $\{f, \{g, h\}_J\}_J + \{g, \{h, f\}_J\}_J + \{h, \{f, g\}_J\}_J$. -/
@[expose]
noncomputable def jacobiator (f g h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  noncanonicalBracket J f (noncanonicalBracket J g h) x +
    noncanonicalBracket J g (noncanonicalBracket J h f) x +
    noncanonicalBracket J h (noncanonicalBracket J f g) x

theorem jacobiator_def (f g h : (Fin n → ℝ) → ℝ) :
    jacobiator J f g h = fun x ↦
      noncanonicalBracket J f (noncanonicalBracket J g h) x +
        noncanonicalBracket J g (noncanonicalBracket J h f) x +
        noncanonicalBracket J h (noncanonicalBracket J f g) x := by rfl

theorem jacobiator_apply (f g h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jacobiator J f g h x =
      noncanonicalBracket J f (noncanonicalBracket J g h) x +
        noncanonicalBracket J g (noncanonicalBracket J h f) x +
        noncanonicalBracket J h (noncanonicalBracket J f g) x := by rfl

/-- Predicate stating that `J` satisfies the Jacobi identity on all `C^2` observables. -/
@[expose]
def SatisfiesJacobiIdentity : Prop :=
  ∀ f g h : (Fin n → ℝ) → ℝ,
    ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ x, jacobiator J f g h x = 0

theorem satisfiesJacobiIdentity_def :
    SatisfiesJacobiIdentity J =
      (∀ f g h : (Fin n → ℝ) → ℝ,
        ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ x, jacobiator J f g h x = 0) := by rfl

@[grind =] theorem satisfiesJacobiIdentity_iff :
    SatisfiesJacobiIdentity J ↔
      ∀ f g h : (Fin n → ℝ) → ℝ,
        ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ x, jacobiator J f g h x = 0 := by rfl

/-- Predicate stating that `J` is a Poisson operator field (skew-symmetric + Jacobi identity). -/
@[expose]
def IsPoissonOperatorField : Prop := IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J

theorem isPoissonOperatorField_def :
    IsPoissonOperatorField J = (IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J) := by
  rfl

@[simp, grind =] theorem isPoissonOperatorField_iff :
    IsPoissonOperatorField J ↔ IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J := by rfl

/-- Predicate stating that `ξ` lies pointwise in the kernel of `J`: $J(x)\,\xi(x) = 0$. -/
@[expose]
def IsKernelField (ξ : (Fin n → ℝ) → Fin n → ℝ) : Prop := ∀ x, (J x).mulVec (ξ x) = 0

theorem isKernelField_def (ξ : (Fin n → ℝ) → Fin n → ℝ) :
    IsKernelField J ξ = (∀ x, (J x).mulVec (ξ x) = 0) := by rfl

@[grind =] theorem isKernelField_iff {ξ : (Fin n → ℝ) → Fin n → ℝ} :
    IsKernelField J ξ ↔ ∀ x, (J x).mulVec (ξ x) = 0 := by rfl

/-- Predicate stating that `C` is a Casimir invariant of `J`: $\{C, H\}_J(x) = 0$ for all `H, x`. -/
@[expose]
def IsCasimirInvariant (C : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ), noncanonicalBracket J C H x = 0

theorem isCasimirInvariant_def (C : (Fin n → ℝ) → ℝ) :
    IsCasimirInvariant J C =
      (∀ (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ), noncanonicalBracket J C H x = 0) := by rfl

@[grind =] theorem isCasimirInvariant_iff {C : (Fin n → ℝ) → ℝ} :
    IsCasimirInvariant J C ↔
      ∀ (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ), noncanonicalBracket J C H x = 0 := by rfl

end NoncanonicalOperators

section InvariantDensity

variable {n : ℕ}

/-- Predicate stating that `I` is an invariant measure density for `v`: $\nabla \cdot (I v) = 0$. -/
@[expose]
def IsInvariantMeasureDensity (v : (Fin n → ℝ) → Fin n → ℝ) (I : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x, divergence (fun y ↦ I y • v y) x = 0

theorem isInvariantMeasureDensity_def (v : (Fin n → ℝ) → Fin n → ℝ) (I : (Fin n → ℝ) → ℝ) :
    IsInvariantMeasureDensity v I = (∀ x, divergence (fun y ↦ I y • v y) x = 0) := by rfl

@[grind =] theorem isInvariantMeasureDensity_iff {v : (Fin n → ℝ) → Fin n → ℝ}
    {I : (Fin n → ℝ) → ℝ} :
    IsInvariantMeasureDensity v I ↔ ∀ x, divergence (fun y ↦ I y • v y) x = 0 := by rfl

end InvariantDensity

/-! ### Core algebraic and analytic theorems -/

section CoreTheorems

variable {n : ℕ} {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

/-- Antisymmetry of `PaperLib.Dynamics.noncanonicalBracket` for a skew-symmetric operator field `J`.
-/
theorem IsSkewSymmetricOperatorField.noncanonicalBracket_swap
    (hJ : IsSkewSymmetricOperatorField J) (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J f g x = -noncanonicalBracket J g f x :=
  dotProduct_mulVec_of_transpose_eq_neg (hJ x) (grad f x) (grad g x)

/-- Every function Poisson-commutes with itself under a skew-symmetric operator field `J`. -/
theorem IsSkewSymmetricOperatorField.noncanonicalBracket_self
    (hJ : IsSkewSymmetricOperatorField J) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J f f x = 0 :=
  dotProduct_mulVec_self_of_transpose_eq_neg (hJ x) (grad f x)

/-- Energy conservation: `H` has vanishing Lie derivative along $X_H$ when `J` is
skew-symmetric. -/
theorem IsSkewSymmetricOperatorField.hamiltonianLieDeriv_self_eq_zero
    (hJ : IsSkewSymmetricOperatorField J) (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hamiltonianLieDeriv J H H x = 0 :=
  hJ.noncanonicalBracket_self H x

/-- Left Leibniz derivation rule for `PaperLib.Dynamics.noncanonicalBracket`. -/
theorem noncanonicalBracket_mul_left (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {f₁ f₂ g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    noncanonicalBracket J (fun y ↦ f₁ y * f₂ y) g x =
      noncanonicalBracket J f₁ g x * f₂ x + f₁ x * noncanonicalBracket J f₂ g x := by
  rw [noncanonicalBracket_apply, grad_mul hf₁ hf₂, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, noncanonicalBracket_apply,
    noncanonicalBracket_apply]; ring

/-- Right Leibniz derivation rule for `PaperLib.Dynamics.noncanonicalBracket`. -/
theorem noncanonicalBracket_mul_right (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {f g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    noncanonicalBracket J f (fun y ↦ g₁ y * g₂ y) x =
      noncanonicalBracket J f g₁ x * g₂ x + g₁ x * noncanonicalBracket J f g₂ x := by
  rw [noncanonicalBracket_apply, grad_mul hg₁ hg₂, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, noncanonicalBracket_apply, noncanonicalBracket_apply]; ring

/-- Any pointwise kernel covector `ξ` of skew-symmetric `J` is orthogonal to $X_H(x)$. -/
theorem IsSkewSymmetricOperatorField.dotProduct_hamiltonianVec_eq_zero_of_mulVec_eq_zero
    (hJ : IsSkewSymmetricOperatorField J) {x : Fin n → ℝ} {ξ : Fin n → ℝ}
    (hξ : (J x).mulVec ξ = 0) (H : (Fin n → ℝ) → ℝ) :
    dotProduct ξ (noncanonicalHamiltonianVec J H x) = 0 :=
  dotProduct_mulVec_eq_zero_of_mulVec_eq_zero (hJ x) hξ (grad H x)

/-- Any global kernel field `ξ` of skew-symmetric `J` is everywhere orthogonal to $X_H$. -/
theorem IsSkewSymmetricOperatorField.dotProduct_hamiltonianVec_eq_zero_of_isKernelField
    (hJ : IsSkewSymmetricOperatorField J) {ξ : (Fin n → ℝ) → Fin n → ℝ} (hξ : IsKernelField J ξ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dotProduct (ξ x) (noncanonicalHamiltonianVec J H x) = 0 :=
  hJ.dotProduct_hamiltonianVec_eq_zero_of_mulVec_eq_zero (hξ x) H

/-- Every Casimir invariant has vanishing Lie derivative along every Hamiltonian flow of `J`. -/
theorem IsCasimirInvariant.hamiltonianLieDeriv_eq_zero {C : (Fin n → ℝ) → ℝ}
    (hC : IsCasimirInvariant J C) (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hamiltonianLieDeriv J H C x = 0 := hC H x

/-- If `grad C` is a kernel field of skew-symmetric `J`, then `C` is a Casimir invariant. -/
theorem IsSkewSymmetricOperatorField.isCasimirInvariant_of_grad_isKernelField
    (hJ : IsSkewSymmetricOperatorField J) {C : (Fin n → ℝ) → ℝ} (hC : IsKernelField J (grad C)) :
    IsCasimirInvariant J C :=
  fun H x ↦ hJ.dotProduct_hamiltonianVec_eq_zero_of_isKernelField hC H x

/-- Rescaling identity: if `ξ x = lam x • grad C x` with `lam x ≠ 0`, then `{C, H}_J(x)` equals
`(lam x)⁻¹ * (ξ x ⬝ᵥ X_H(x))`. -/
theorem noncanonicalBracket_eq_inv_mul_dotProduct_of_smul_grad
    {C H : (Fin n → ℝ) → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ} {lam : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hξ : ξ x = lam x • grad C x) (hlam : lam x ≠ 0) :
    noncanonicalBracket J C H x =
      (lam x)⁻¹ * dotProduct (ξ x) (noncanonicalHamiltonianVec J H x) := by
  rw [hξ, smul_dotProduct, smul_eq_mul, noncanonicalHamiltonianVec_def,
    ← noncanonicalBracket_apply, inv_mul_cancel_left₀ hlam]

/-- Integrating-factor Casimir criterion: if a kernel field `ξ` of skew-symmetric `J` is
everywhere a non-vanishing scalar multiple of `grad C`, then `C` is a Casimir invariant. -/
theorem IsSkewSymmetricOperatorField.isCasimirInvariant_of_smul_grad_isKernelField
    (hJ : IsSkewSymmetricOperatorField J) {C : (Fin n → ℝ) → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ}
    {lam : (Fin n → ℝ) → ℝ} (hker : IsKernelField J ξ) (hξ : ∀ x, ξ x = lam x • grad C x)
    (hlam : ∀ x, lam x ≠ 0) : IsCasimirInvariant J C := fun H x ↦ by
  rw [noncanonicalBracket_eq_inv_mul_dotProduct_of_smul_grad (hξ x) (hlam x),
    hJ.dotProduct_hamiltonianVec_eq_zero_of_isKernelField hker H x, mul_zero]

/-- Multi-Casimir integrating-factor criterion for a `Fin k`-indexed family of observables whose
gradients are pointwise nonzero scalar multiples of kernel fields of `J`. -/
theorem IsSkewSymmetricOperatorField.isCasimirInvariant_family_of_smul_grad
    {k : ℕ} (hJ : IsSkewSymmetricOperatorField J) {C : Fin k → (Fin n → ℝ) → ℝ}
    {ξ : Fin k → (Fin n → ℝ) → Fin n → ℝ} {lam : Fin k → (Fin n → ℝ) → ℝ}
    (hker : ∀ r : Fin k, IsKernelField J (ξ r))
    (hξ : ∀ (r : Fin k) (x : Fin n → ℝ), ξ r x = lam r x • grad (C r) x)
    (hlam : ∀ (r : Fin k) (x : Fin n → ℝ), lam r x ≠ 0) :
    ∀ r : Fin k, IsCasimirInvariant J (C r) :=
  fun r ↦ hJ.isCasimirInvariant_of_smul_grad_isKernelField (hker r) (hξ r) (hlam r)

/-- Weighted Liouville theorem: for differentiable `I` and `v`, `I` is an invariant measure
density for `v` iff $(\nabla I) \cdot v + I (\nabla \cdot v) = 0$ everywhere. -/
theorem isInvariantMeasureDensity_iff_grad_dot_add_mul_divergence
    {v : (Fin n → ℝ) → Fin n → ℝ} {I : (Fin n → ℝ) → ℝ}
    (hI : Differentiable ℝ I) (hv : Differentiable ℝ v) :
    IsInvariantMeasureDensity v I ↔
      ∀ x, dotProduct (grad I x) (v x) + I x * divergence v x = 0 := by
  simp only [isInvariantMeasureDensity_iff]
  exact forall_congr' fun x ↦ by rw [divergence_smul (hI x) (hv x)]

private lemma partialDeriv_noncanonicalBracket_const {A : Matrix (Fin n) (Fin n) ℝ}
    {g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (k : Fin n) :
    partialDeriv k (noncanonicalBracket (fun _ ↦ A) g h) x =
      ∑ i, ∑ j, A i j * (partialDeriv k (partialDeriv i g) x * partialDeriv j h x +
        partialDeriv i g x * partialDeriv k (partialDeriv j h) x) := by
  have hfn : noncanonicalBracket (fun _ ↦ A) g h =
      fun y ↦ ∑ i, ∑ j, A i j * (partialDeriv i g y * partialDeriv j h y) := funext fun y ↦ by
    simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun y ↦ A i j * (partialDeriv i g y * partialDeriv j h y)) x :=
    fun i j ↦ DifferentiableAt.const_mul
      ((differentiableAt_partialDeriv hg i).fun_mul (differentiableAt_partialDeriv hh j)) (A i j)
  rw [hfn, partialDeriv_finset_sum Finset.univ k fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_finset_sum Finset.univ k fun j _ ↦ hterm i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [partialDeriv_const_mul,
      partialDeriv_mul k (differentiableAt_partialDeriv hg i) (differentiableAt_partialDeriv hh j)]

private lemma const_jacobi_pair_cancel {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    {u v w : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m u x *
        partialDeriv k (partialDeriv i v) x * partialDeriv j w x) +
      (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m w x *
        partialDeriv i u x * partialDeriv k (partialDeriv j v) x) = 0 := by
  have hanti : ∀ a b : Fin n, A b a = -A a b := fun a b ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA a) b
  have hrot : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ,
      (∑ m, ∑ k, ∑ i, ∑ j, f m k i j) = ∑ i, ∑ j, ∑ k, ∑ m, f m k i j := fun f ↦ by
    calc _ = ∑ m, ∑ i, ∑ k, ∑ j, f m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ k, ∑ j, f m k i j := Finset.sum_comm
      _ = ∑ i, ∑ m, ∑ j, ∑ k, f m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m, ∑ k, f m k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ m, f m k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrot (fun m k i j ↦ A m k * A i j * partialDeriv m w x * partialDeriv i u x *
    partialDeriv k (partialDeriv j v) x)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hanti i j, partialDeriv_comm hv i k]; ring

/-- Every constant skew-symmetric matrix operator field on `Fin n → ℝ` satisfies the Jacobi
identity on all `C^2` observables. -/
theorem satisfiesJacobiIdentity_const_of_transpose_eq_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) : SatisfiesJacobiIdentity (fun _ : Fin n → ℝ ↦ A) := by
  intro f g h hf hg hh x
  have hexpand : ∀ a b c : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 b → ContDiff ℝ 2 c →
      noncanonicalBracket (fun _ ↦ A) a (noncanonicalBracket (fun _ ↦ A) b c) x =
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv k (partialDeriv i b) x * partialDeriv j c x) +
        (∑ m, ∑ k, ∑ i, ∑ j, A m k * A i j * partialDeriv m a x *
          partialDeriv i b x * partialDeriv k (partialDeriv j c) x) := fun a b c hb hc ↦ by
    rw [noncanonicalBracket_apply, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [grad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [grad_apply, partialDeriv_noncanonicalBracket_const hb.contDiffAt hc.contDiffAt k,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [jacobiator_apply, hexpand f g h hg hh, hexpand g h f hh hf, hexpand h f g hf hg]
  have h1 := const_jacobi_pair_cancel hA (u := f) (v := g) (w := h) (x := x) hg.contDiffAt
  have h2 := const_jacobi_pair_cancel hA (u := g) (v := h) (w := f) (x := x) hh.contDiffAt
  have h3 := const_jacobi_pair_cancel hA (u := h) (v := f) (w := g) (x := x) hf.contDiffAt
  linarith

/-- Every constant skew-symmetric matrix operator field on `Fin n → ℝ` is a Poisson operator. -/
theorem isPoissonOperatorField_const_of_transpose_eq_neg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) : IsPoissonOperatorField (fun _ : Fin n → ℝ ↦ A) :=
  ⟨fun _ ↦ hA, satisfiesJacobiIdentity_const_of_transpose_eq_neg hA⟩

/-- Classical Liouville divergence-free theorem: for a constant skew-symmetric matrix `A` and a
`C^2` Hamiltonian `H`, the Hamiltonian vector field `x ↦ A *ᵥ ∇H(x)` is divergence-free. -/
theorem divergence_noncanonicalHamiltonianVec_const {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) {H : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hH : ContDiffAt ℝ 2 H x) :
    divergence (noncanonicalHamiltonianVec (fun _ ↦ A) H) x = 0 := by
  have hanti : ∀ i j : Fin n, A j i = -A i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  have hsum : divergence (noncanonicalHamiltonianVec (fun _ ↦ A) H) x =
      ∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j H) x := by
    rw [divergence_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (fun y ↦ noncanonicalHamiltonianVec (fun _ ↦ A) H y i) =
        fun y ↦ ∑ j, A i j * partialDeriv j H y := funext fun y ↦ by
      simp only [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, grad_apply]
    rw [hrow, partialDeriv_finset_sum Finset.univ i
      (fun j _ ↦ (differentiableAt_partialDeriv hH j).const_mul (A i j))]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_const_mul i (A i j) (partialDeriv j H) x
  have hneg : (∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j H) x) +
      (∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j H) x) = 0 := by
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hanti i j, partialDeriv_comm hH j i]; ring
  rw [hsum]; linarith

end CoreTheorems

/-! ### Canonical symplectic matrix and non-vacuity / non-tautology witnesses -/

section Witnesses

/-- The canonical $2 \times 2$ symplectic matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
constructed via `Matrix.of` for module-system compatibility. -/
@[expose]
def stdSymplecticMatrix2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

theorem stdSymplecticMatrix2D_def :
    stdSymplecticMatrix2D =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem stdSymplecticMatrix2D_apply (i j : Fin 2) :
    stdSymplecticMatrix2D i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- `PaperLib.Dynamics.stdSymplecticMatrix2D` is nonzero. -/
theorem stdSymplecticMatrix2D_ne_zero : stdSymplecticMatrix2D ≠ 0 := fun h ↦ by
  have h10 := congrFun (congrFun h 1) 0; simp [stdSymplecticMatrix2D_apply] at h10

/-- `PaperLib.Dynamics.stdSymplecticMatrix2D` is skew-symmetric: $J_2^\top = -J_2$. -/
theorem stdSymplecticMatrix2D_transpose :
    stdSymplecticMatrix2D.transpose = -stdSymplecticMatrix2D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdSymplecticMatrix2D_apply]

/-- The constant operator field `fun _ ↦ stdSymplecticMatrix2D` is skew-symmetric. -/
theorem isSkewSymmetricOperatorField_const_stdSymplecticMatrix2D :
    IsSkewSymmetricOperatorField (fun _ : Fin 2 → ℝ ↦ stdSymplecticMatrix2D) :=
  fun _ ↦ stdSymplecticMatrix2D_transpose

/-- The constant operator field `fun _ ↦ stdSymplecticMatrix2D` is a Poisson operator field. -/
theorem isPoissonOperatorField_const_stdSymplecticMatrix2D :
    IsPoissonOperatorField (fun _ : Fin 2 → ℝ ↦ stdSymplecticMatrix2D) :=
  isPoissonOperatorField_const_of_transpose_eq_neg stdSymplecticMatrix2D_transpose

/-- Non-vacuity witness: a nonzero Poisson operator field exists on `Fin 2 → ℝ`. -/
theorem exists_isPoissonOperatorField_ne_zero :
    ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ, IsPoissonOperatorField J ∧ ∃ x, J x ≠ 0 :=
  ⟨fun _ ↦ stdSymplecticMatrix2D, isPoissonOperatorField_const_stdSymplecticMatrix2D,
    0, stdSymplecticMatrix2D_ne_zero⟩

/-- Separation witness: there exists a skew-symmetric operator field on `Fin 3 → ℝ` failing the
Jacobi identity, showing `IsSkewSymmetricOperatorField` is strictly weaker than
`IsPoissonOperatorField`. -/
theorem exists_isSkewSymmetricOperatorField_not_satisfiesJacobiIdentity :
    ∃ J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      IsSkewSymmetricOperatorField J ∧ ¬ SatisfiesJacobiIdentity J := by
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 2 then x 1 else if i = 2 ∧ j = 1 then -x 1 else 0
  refine ⟨J, fun x ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [J], fun hJac ↦ ?_⟩
  have hbr : ∀ a b : Fin 3, noncanonicalBracket J (fun y ↦ y a) (fun y ↦ y b) = fun y ↦ J y a b :=
    fun a b ↦ funext fun y ↦ by
      rw [noncanonicalBracket_apply, grad_coord, grad_coord]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h01 : noncanonicalBracket J (fun y ↦ y 0) (fun y ↦ y 1) = fun _ ↦ 1 := by
    rw [hbr]; ext y; simp [J]
  have h12 : noncanonicalBracket J (fun y ↦ y 1) (fun y ↦ y 2) = fun y ↦ y 1 := by
    rw [hbr]; ext y; simp [J]
  have h20 : noncanonicalBracket J (fun y ↦ y 2) (fun y ↦ y 0) = fun _ ↦ 0 := by
    rw [hbr]; ext y; simp [J]
  have hzero := hJac (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 2)
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0) (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2) 0
  have hconst : ∀ (f : (Fin 3 → ℝ) → ℝ) (c : ℝ), noncanonicalBracket J f (fun _ ↦ c) 0 = 0 :=
    fun _ _ ↦ by rw [noncanonicalBracket_apply, grad_const, Matrix.mulVec_zero, dotProduct_zero]
  rw [jacobiator_apply, h12, h20, h01, hconst, hconst] at hzero
  norm_num at hzero

private def rank2Skew3D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma rank2Skew3D_transpose : rank2Skew3D.transpose = -rank2Skew3D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rank2Skew3D]

private lemma rank2Skew3D_ne_zero : rank2Skew3D ≠ 0 := fun h ↦ by
  have h10 := congrFun (congrFun h 1) 0; simp [rank2Skew3D] at h10

private lemma rank2Skew3D_mulVec_single_two : rank2Skew3D.mulVec (Pi.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp [rank2Skew3D, Matrix.mulVec, dotProduct]

/-- Non-vacuity witness for `PaperLib.Dynamics.IsKernelField` via a nonzero Poisson operator on
`Fin 3 → ℝ`. -/
theorem exists_isKernelField_ne_zero :
    ∃ (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ξ : (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsPoissonOperatorField J ∧ (∃ x, J x ≠ 0) ∧ IsKernelField J ξ ∧ ∃ x, ξ x ≠ 0 :=
  ⟨fun _ ↦ rank2Skew3D, fun _ ↦ Pi.single 2 1,
    isPoissonOperatorField_const_of_transpose_eq_neg rank2Skew3D_transpose,
    ⟨0, rank2Skew3D_ne_zero⟩, fun _ ↦ rank2Skew3D_mulVec_single_two,
    ⟨0, fun h ↦ by have h2 := congrFun h 2; simp at h2⟩⟩

/-- Non-vacuity witness for `PaperLib.Dynamics.IsCasimirInvariant`: a nonzero Poisson operator on
`Fin 3 → ℝ` admitting the non-constant Casimir $C(x) = x_2$. -/
theorem exists_isCasimirInvariant_nonconst :
    ∃ (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : (Fin 3 → ℝ) → ℝ),
      IsPoissonOperatorField J ∧ (∃ x, J x ≠ 0) ∧
        IsCasimirInvariant J C ∧ ∃ x y, C x ≠ C y :=
  let hJ := isPoissonOperatorField_const_of_transpose_eq_neg rank2Skew3D_transpose
  ⟨fun _ ↦ rank2Skew3D, fun y ↦ y 2, hJ, ⟨0, rank2Skew3D_ne_zero⟩,
    hJ.1.isCasimirInvariant_of_grad_isKernelField fun _ ↦ by
      rw [grad_coord]; exact rank2Skew3D_mulVec_single_two,
    ⟨0, Pi.single 2 1, by simp⟩⟩

/-- Non-vacuity witness for `PaperLib.Dynamics.IsInvariantMeasureDensity`: a nonzero divergence-free
Hamiltonian vector field on `Fin 2 → ℝ` with unit invariant density. -/
theorem exists_isInvariantMeasureDensity_ne_zero :
    ∃ (v : (Fin 2 → ℝ) → Fin 2 → ℝ) (I : (Fin 2 → ℝ) → ℝ),
      (∃ x, v x ≠ 0) ∧ (∃ x, I x ≠ 0) ∧ IsInvariantMeasureDensity v I := by
  let v : (Fin 2 → ℝ) → Fin 2 → ℝ :=
    noncanonicalHamiltonianVec (fun _ ↦ stdSymplecticMatrix2D) (fun y ↦ y 0)
  refine ⟨v, fun _ ↦ 1, ⟨0, fun hv0 ↦ ?_⟩, ⟨0, one_ne_zero⟩, fun x ↦ ?_⟩
  · have h1 := congrFun hv0 1
    dsimp only [v] at h1
    rw [noncanonicalHamiltonianVec_apply, grad_coord] at h1
    simp [Matrix.mulVec, dotProduct, stdSymplecticMatrix2D_apply] at h1
  · have h1 : (fun y : Fin 2 → ℝ ↦ (1 : ℝ) • v y) = v := funext fun y ↦ one_smul ℝ (v y)
    rw [h1]
    exact divergence_noncanonicalHamiltonianVec_const stdSymplecticMatrix2D_transpose
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffAt

/-- Non-tautology witness: the constant identity matrix field on `Fin 2 → ℝ` is not
skew-symmetric. -/
theorem exists_not_isSkewSymmetricOperatorField :
    ∃ J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ, ¬ IsSkewSymmetricOperatorField J :=
  ⟨fun _ ↦ 1, fun h ↦ by have h00 := congrFun (congrFun (h 0) 0) 0; norm_num at h00⟩

/-- Non-tautology witness: `Pi.single 0 1` is not in the kernel of `stdSymplecticMatrix2D`. -/
theorem exists_not_isKernelField :
    ∃ (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (ξ : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsPoissonOperatorField J ∧ ¬ IsKernelField J ξ :=
  ⟨fun _ ↦ stdSymplecticMatrix2D, fun _ ↦ Pi.single 0 1,
    isPoissonOperatorField_const_stdSymplecticMatrix2D, fun h ↦ by
      have h1 := congrFun (h 0) 1
      simp [Matrix.mulVec, dotProduct, stdSymplecticMatrix2D_apply] at h1⟩

/-- Non-tautology witness: `x ↦ x 0` is not a Casimir invariant of `stdSymplecticMatrix2D`. -/
theorem exists_not_isCasimirInvariant :
    ∃ (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (C : (Fin 2 → ℝ) → ℝ),
      IsPoissonOperatorField J ∧ ¬ IsCasimirInvariant J C :=
  ⟨fun _ ↦ stdSymplecticMatrix2D, fun y ↦ y 0,
    isPoissonOperatorField_const_stdSymplecticMatrix2D, fun h ↦ by
      have hval := h (fun y ↦ y 1) 0
      rw [noncanonicalBracket_apply, grad_coord, grad_coord] at hval
      simp [dotProduct, Matrix.mulVec, stdSymplecticMatrix2D_apply] at hval⟩

/-- Non-tautology witness: density `1` is not invariant for the radial field `id` on `Fin 2 → ℝ`
(whose divergence is `2`). -/
theorem exists_not_isInvariantMeasureDensity :
    ∃ (v : (Fin 2 → ℝ) → Fin 2 → ℝ) (I : (Fin 2 → ℝ) → ℝ), ¬ IsInvariantMeasureDensity v I := by
  refine ⟨id, fun _ ↦ 1, fun h ↦ ?_⟩
  have hdiv := h 0
  have hsmul : (fun y : Fin 2 → ℝ ↦ (1 : ℝ) • id y) = id := funext fun y ↦ one_smul ℝ y
  rw [hsmul, divergence_def, Fin.sum_univ_two] at hdiv
  dsimp only [id_eq] at hdiv
  rw [partialDeriv_coord_self 0 0, partialDeriv_coord_self 1 0] at hdiv
  norm_num at hdiv

end Witnesses

end PaperLib.Dynamics
