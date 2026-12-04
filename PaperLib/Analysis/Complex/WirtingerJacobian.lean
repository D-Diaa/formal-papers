module

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Wirtinger Derivatives, Jacobian Matrices, and Calculus Rules

Coordinate Wirtinger partial derivatives, Wirtinger Jacobian matrices, real-coordinate conversion
and recovery formulas, product/conjugation/modulus/chain rules (including the multivariate
Wirtinger Jacobian matrix chain rule), and concrete evaluation witnesses under standard Lean
axioms.

This module builds directly on `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv` from
`TauCeti.Analysis.Complex.Wirtinger.Basic` and scalar `Complex.wirtingerPartial` and
`Complex.wirtingerConjPartial` from `PaperLib.Analysis.Complex.AnnulusHolder.Basic`.

## Main declarations

* **Coordinate Wirtinger derivatives and Jacobian matrices**:
  `Complex.wirtingerCoord`, `Complex.conjWirtingerCoord`, `Complex.wirtingerJacobian`,
  `Complex.conjWirtingerJacobian`, together with untagged `_def` and `@[simp, grind =]` `_apply`
  lemmas.
* **Real-coordinate conversion and recovery**:
  `Complex.wirtingerPartial_eq_deriv_real_sub_I_mul_imag`,
  `Complex.wirtingerConjPartial_eq_deriv_real_add_I_mul_imag`,
  `Complex.deriv_realPart_eq_wirtingerPartial_add_wirtingerConjPartial`,
  `Complex.deriv_imagPart_eq_I_mul_wirtingerPartial_sub_wirtingerConjPartial`,
  `Complex.wirtingerCoord_eq_deriv_real_sub_I_mul_imag`,
  `Complex.conjWirtingerCoord_eq_deriv_real_add_I_mul_imag`,
  `Complex.deriv_realCoord_eq_wirtingerCoord_add_conjWirtingerCoord`,
  `Complex.deriv_imagCoord_eq_I_mul_wirtingerCoord_sub_conjWirtingerCoord`.
* **Product, conjugation, modulus, and chain rules**:
  `Complex.wirtingerDeriv_fun_mul`, `Complex.wirtingerDeriv_star_apply`,
  `Complex.conjWirtingerDeriv_star_apply`, `Complex.wirtingerDeriv_norm_apply`,
  `Complex.conjWirtingerDeriv_norm_apply`, `Complex.wirtingerCoord_norm`,
  `Complex.conjWirtingerCoord_norm`, `Complex.wirtingerDeriv_comp_apply`,
  `Complex.conjWirtingerDeriv_comp_apply`, `Complex.wirtingerCoord_comp`,
  `Complex.conjWirtingerCoord_comp`, `Complex.wirtingerJacobian_comp`,
  `Complex.conjWirtingerJacobian_comp`.
* **Concrete non-trivial witnesses**:
  `Complex.wirtingerPartial_normSq_witness`, `Complex.wirtingerConjPartial_normSq_witness`,
  `Complex.wirtingerPartial_norm_witness`, `Complex.wirtingerConjPartial_norm_witness`,
  `Complex.wirtingerJacobian_finTwo_witness`.
-/

public section

open Filter Topology

namespace Complex

/-! ### Coordinate Wirtinger Partial Derivatives and Jacobian Matrices -/

section Definitions

/-- The `j`-th coordinate Wirtinger partial derivative `∂f/∂z_j(z) := ∂f(z)(e_j)` of
`f : (ι → ℂ) → ℂ` at `z : ι → ℂ`. -/
noncomputable def wirtingerCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (j : ι) : ℂ :=
  TauCeti.wirtingerDeriv f z (Pi.single j 1)

theorem wirtingerCoord_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) :
    wirtingerCoord f = fun z j ↦ TauCeti.wirtingerDeriv f z (Pi.single j 1) := by rfl

@[simp, grind =]
theorem wirtingerCoord_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (j : ι) :
    wirtingerCoord f z j = TauCeti.wirtingerDeriv f z (Pi.single j 1) := by rfl

/-- The `j`-th coordinate conjugate Wirtinger partial derivative
`∂f/∂\bar{z}_j(z) := \bar{∂}f(z)(e_j)` of `f : (ι → ℂ) → ℂ` at `z : ι → ℂ`. -/
noncomputable def conjWirtingerCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (j : ι) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (Pi.single j 1)

theorem conjWirtingerCoord_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) :
    conjWirtingerCoord f = fun z j ↦ TauCeti.conjWirtingerDeriv f z (Pi.single j 1) := by rfl

@[simp, grind =]
theorem conjWirtingerCoord_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (j : ι) :
    conjWirtingerCoord f z j = TauCeti.conjWirtingerDeriv f z (Pi.single j 1) := by rfl

/-- The Wirtinger Jacobian matrix `J_∂ F(z)` of `f : (ι → ℂ) → (κ → ℂ)` at `z : ι → ℂ`,
with `(i, j)`-entry `∂f_i/∂z_j(z)`. -/
noncomputable def wirtingerJacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) (z : ι → ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun i j ↦ wirtingerCoord (fun w ↦ f w i) z j

theorem wirtingerJacobian_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) :
    wirtingerJacobian f = fun z ↦ Matrix.of fun i j ↦ wirtingerCoord (fun w ↦ f w i) z j := by rfl

@[simp, grind =]
theorem wirtingerJacobian_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) (z : ι → ℂ) (i : κ) (j : ι) :
    wirtingerJacobian f z i j = wirtingerCoord (fun w ↦ f w i) z j := by rfl

/-- The conjugate Wirtinger Jacobian matrix `J_{\bar{∂}} F(z)` of `f : (ι → ℂ) → (κ → ℂ)` at
`z : ι → ℂ`, with `(i, j)`-entry `∂f_i/∂\bar{z}_j(z)`. -/
noncomputable def conjWirtingerJacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) (z : ι → ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun i j ↦ conjWirtingerCoord (fun w ↦ f w i) z j

theorem conjWirtingerJacobian_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) :
    conjWirtingerJacobian f =
      fun z ↦ Matrix.of fun i j ↦ conjWirtingerCoord (fun w ↦ f w i) z j := by rfl

@[simp, grind =]
theorem conjWirtingerJacobian_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (κ → ℂ)) (z : ι → ℂ) (i : κ) (j : ι) :
    conjWirtingerJacobian f z i j = conjWirtingerCoord (fun w ↦ f w i) z j := by rfl

end Definitions

/-! ### Conversion Between Wirtinger and Real Coordinate Derivatives -/

section RealConversion

private lemma hasDerivAt_real_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x v : V) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + ((t - c : ℝ) : ℂ) • v) v c := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - c) 1 c := (hasDerivAt_id c).sub_const c
  have hcomp : HasDerivAt (fun t : ℝ ↦ (Complex.ofRealCLM.smulRight v) (t - c))
      ((Complex.ofRealCLM.smulRight v) 1) c :=
    (Complex.ofRealCLM.smulRight v).hasFDerivAt.comp_hasDerivAt c hsub
  simpa [Complex.ofRealCLM_apply] using HasDerivAt.const_add x hcomp

private lemma hasDerivAt_imag_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x v : V) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + (I * ((t - c : ℝ) : ℂ)) • v) (I • v) c := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - c) 1 c := (hasDerivAt_id c).sub_const c
  let L : ℝ →L[ℝ] V := ((ContinuousLinearMap.mul ℝ ℂ I).comp Complex.ofRealCLM).smulRight v
  have hcomp : HasDerivAt (fun t : ℝ ↦ L (t - c)) (L 1) c :=
    L.hasFDerivAt.comp_hasDerivAt c hsub
  simpa [L, Complex.ofRealCLM_apply] using HasDerivAt.const_add x hcomp

private lemma deriv_real_line_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) (c : ℝ) :
    deriv (fun t : ℝ ↦ f (x + ((t - c : ℝ) : ℂ) • v)) c = fderiv ℝ f x v := by
  have hline := hasDerivAt_real_line x v c
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + ((c - c : ℝ) : ℂ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt c hline).deriv

private lemma deriv_imag_line_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) (c : ℝ) :
    deriv (fun t : ℝ ↦ f (x + (I * ((t - c : ℝ) : ℂ)) • v)) c = fderiv ℝ f x (I • v) := by
  have hline := hasDerivAt_imag_line x v c
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (I * ((c - c : ℝ) : ℂ)) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt c hline).deriv

private lemma complex_add_sub_re_eq (z : ℂ) (t : ℝ) :
    z + ((t - z.re : ℝ) : ℂ) • (1 : ℂ) = (t : ℂ) + I * (z.im : ℂ) := by
  apply Complex.ext <;> simp

private lemma complex_add_I_sub_im_eq (z : ℂ) (t : ℝ) :
    z + (I * ((t - z.im : ℝ) : ℂ)) • (1 : ℂ) = (z.re : ℂ) + I * (t : ℂ) := by
  apply Complex.ext <;> simp

private lemma update_add_sub_re_eq {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (j : ι) (t : ℝ) :
    z + ((t - (z j).re : ℝ) : ℂ) • Pi.single j (1 : ℂ) =
      Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self]
    exact complex_add_sub_re_eq (z k) t
  · simp [hk]

private lemma update_add_I_sub_im_eq {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (j : ι) (t : ℝ) :
    z + (I * ((t - (z j).im : ℝ) : ℂ)) • Pi.single j (1 : ℂ) =
      Function.update z j (((z j).re : ℂ) + I * (t : ℂ)) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self]
    exact complex_add_I_sub_im_eq (z k) t
  · simp [hk]

/-- Expresses the scalar Wirtinger derivative `∂f/∂z(z)` in terms of the real-axis and
imaginary-axis partial derivatives at `z = x + \mathrm{i} y`. -/
theorem wirtingerPartial_eq_deriv_real_sub_I_mul_imag {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerPartial f z =
      (2 : ℂ)⁻¹ * (deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (z.im : ℂ))) z.re -
        I * deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im) := by
  rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  · simpa only [complex_add_sub_re_eq] using (deriv_real_line_eq hf 1 z.re).symm
  · congr 1
    simpa only [complex_add_I_sub_im_eq] using (deriv_imag_line_eq hf 1 z.im).symm

/-- Expresses the scalar conjugate Wirtinger derivative `∂f/∂\bar{z}(z)` in terms of the
real-axis and imaginary-axis partial derivatives at `z = x + \mathrm{i} y`. -/
theorem wirtingerConjPartial_eq_deriv_real_add_I_mul_imag {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerConjPartial f z =
      (2 : ℂ)⁻¹ * (deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (z.im : ℂ))) z.re +
        I * deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im) := by
  rw [wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  · simpa only [complex_add_sub_re_eq] using (deriv_real_line_eq hf 1 z.re).symm
  · congr 1
    simpa only [complex_add_I_sub_im_eq] using (deriv_imag_line_eq hf 1 z.im).symm

/-- Recovers the real-axis derivative `∂_x f(z)` as `∂f/∂z(z) + ∂f/∂\bar{z}(z)`. -/
theorem deriv_realPart_eq_wirtingerPartial_add_wirtingerConjPartial {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (z.im : ℂ))) z.re =
      wirtingerPartial f z + wirtingerConjPartial f z := by
  rw [wirtingerPartial_eq_deriv_real_sub_I_mul_imag hf,
    wirtingerConjPartial_eq_deriv_real_add_I_mul_imag hf]
  ring

/-- Recovers the imaginary-axis derivative `∂_y f(z)` as
`\mathrm{i} (∂f/∂z(z) - ∂f/∂\bar{z}(z))`. -/
theorem deriv_imagPart_eq_I_mul_wirtingerPartial_sub_wirtingerConjPartial {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im =
      I * (wirtingerPartial f z - wirtingerConjPartial f z) := by
  rw [wirtingerPartial_eq_deriv_real_sub_I_mul_imag hf,
    wirtingerConjPartial_eq_deriv_real_add_I_mul_imag hf]
  calc
    deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im
        = -(I * I) * deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im := by
            rw [I_mul_I]; ring
    _ = I * ((2 : ℂ)⁻¹ * (deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (z.im : ℂ))) z.re -
          I * deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im) -
          (2 : ℂ)⁻¹ * (deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (z.im : ℂ))) z.re +
          I * deriv (fun t : ℝ ↦ f ((z.re : ℂ) + I * (t : ℂ))) z.im)) := by ring

/-- Expresses the `j`-th coordinate Wirtinger derivative `∂f/∂z_j(z)` in terms of the real and
imaginary coordinate slice derivatives at `z_j = x_j + \mathrm{i} y_j`. -/
theorem wirtingerCoord_eq_deriv_real_sub_I_mul_imag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (j : ι) :
    wirtingerCoord f z j =
      (2 : ℂ)⁻¹ *
        (deriv (fun t : ℝ ↦ f (Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)))) (z j).re -
          I * deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ))))
            (z j).im) := by
  rw [wirtingerCoord_apply, TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  · simpa only [update_add_sub_re_eq] using
      (deriv_real_line_eq hf (Pi.single j 1) (z j).re).symm
  · congr 1
    simpa only [update_add_I_sub_im_eq] using
      (deriv_imag_line_eq hf (Pi.single j 1) (z j).im).symm

/-- Expresses the `j`-th coordinate conjugate Wirtinger derivative `∂f/∂\bar{z}_j(z)` in terms of
the real and imaginary coordinate slice derivatives at `z_j = x_j + \mathrm{i} y_j`. -/
theorem conjWirtingerCoord_eq_deriv_real_add_I_mul_imag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (j : ι) :
    conjWirtingerCoord f z j =
      (2 : ℂ)⁻¹ *
        (deriv (fun t : ℝ ↦ f (Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)))) (z j).re +
          I * deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ))))
            (z j).im) := by
  rw [conjWirtingerCoord_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  · simpa only [update_add_sub_re_eq] using
      (deriv_real_line_eq hf (Pi.single j 1) (z j).re).symm
  · congr 1
    simpa only [update_add_I_sub_im_eq] using
      (deriv_imag_line_eq hf (Pi.single j 1) (z j).im).symm

/-- Recovers the `j`-th real coordinate derivative `∂_{x_j} f(z)` as
`∂f/∂z_j(z) + ∂f/∂\bar{z}_j(z)`. -/
theorem deriv_realCoord_eq_wirtingerCoord_add_conjWirtingerCoord
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (j : ι) :
    deriv (fun t : ℝ ↦ f (Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)))) (z j).re =
      wirtingerCoord f z j + conjWirtingerCoord f z j := by
  rw [wirtingerCoord_eq_deriv_real_sub_I_mul_imag hf j,
    conjWirtingerCoord_eq_deriv_real_add_I_mul_imag hf j]
  ring

/-- Recovers the `j`-th imaginary coordinate derivative `∂_{y_j} f(z)` as
`\mathrm{i} (∂f/∂z_j(z) - ∂f/∂\bar{z}_j(z))`. -/
theorem deriv_imagCoord_eq_I_mul_wirtingerCoord_sub_conjWirtingerCoord
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (j : ι) :
    deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ)))) (z j).im =
      I * (wirtingerCoord f z j - conjWirtingerCoord f z j) := by
  rw [wirtingerCoord_eq_deriv_real_sub_I_mul_imag hf j,
    conjWirtingerCoord_eq_deriv_real_add_I_mul_imag hf j]
  calc
    deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ)))) (z j).im
        = -(I * I) *
            deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ))))
              (z j).im := by rw [I_mul_I]; ring
    _ = I * ((2 : ℂ)⁻¹ *
          (deriv (fun t : ℝ ↦ f (Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)))) (z j).re -
            I * deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ))))
              (z j).im) -
          (2 : ℂ)⁻¹ *
          (deriv (fun t : ℝ ↦ f (Function.update z j ((t : ℂ) + I * ((z j).im : ℂ)))) (z j).re +
            I * deriv (fun t : ℝ ↦ f (Function.update z j (((z j).re : ℂ) + I * (t : ℂ))))
              (z j).im)) := by ring

end RealConversion

/-! ### Product, Conjugation, Modulus, and Chain Rules -/

section CalculusRules

/-- Product rule for the Wirtinger derivative: for real-differentiable `f, g : V → ℂ`,
`∂(f g)(x) = f(x) • ∂g(x) + g(x) • ∂f(x)`. -/
theorem wirtingerDeriv_fun_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    TauCeti.wirtingerDeriv (fun y ↦ f y * g y) x =
      f x • TauCeti.wirtingerDeriv g x + g x • TauCeti.wirtingerDeriv f x := by
  ext v
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_star_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (x v : V) :
    fderiv ℝ (fun y ↦ star (f y)) x v = star (fderiv ℝ f x v) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hcomp : HasFDerivAt (fun y ↦ star (f y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ star (f y)) x := by
      intro hstar
      have hback : DifferentiableAt ℝ (fun y ↦ Complex.conjCLE.symm (star (f y))) x :=
        Complex.conjCLE.symm.differentiableAt.comp x hstar
      have hfun : (fun y ↦ Complex.conjCLE.symm (star (f y))) = f :=
        funext fun y ↦ Complex.conjCLE.symm_apply_apply (f y)
      exact hf (hfun ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf]
    simp

/-- Conjugation rule for the Wirtinger derivative: `∂(\bar{f})(x)v = \overline{\bar{∂}f(x)v}`
for any `f : V → ℂ` and `x, v : V`. -/
theorem wirtingerDeriv_star_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (x v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ star (f y)) x v =
      star (TauCeti.conjWirtingerDeriv f x v) := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_star_apply,
    fderiv_star_apply]
  simp only [smul_eq_mul, star_mul, star_add, star_inv₀, star_ofNat, Complex.star_def,
    Complex.conj_I]
  ring

/-- Conjugation rule for the conjugate Wirtinger derivative:
`\bar{∂}(\bar{f})(x)v = \overline{∂f(x)v}` for any `f : V → ℂ` and `x, v : V`. -/
theorem conjWirtingerDeriv_star_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (x v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ star (f y)) x v =
      star (TauCeti.wirtingerDeriv f x v) := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, fderiv_star_apply,
    fderiv_star_apply]
  simp only [smul_eq_mul, star_mul, star_sub, star_inv₀, star_ofNat, Complex.star_def,
    Complex.conj_I]
  ring

private lemma fderiv_ofReal_norm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (w : V) :
    fderiv ℝ (fun y ↦ (‖f y‖ : ℂ)) x w =
      ((2 * ‖f x‖ : ℝ) : ℂ)⁻¹ * (star (f x) * fderiv ℝ f x w + f x * star (fderiv ℝ f x w)) := by
  let φ : V → ℝ := fun y ↦ (f y * star (f y)).re
  have hstar : DifferentiableAt ℝ (fun y ↦ star (f y)) x :=
    Complex.conjCLE.differentiableAt.comp x hf
  have hmul : DifferentiableAt ℝ (fun y ↦ f y * star (f y)) x := hf.mul hstar
  have hφ : DifferentiableAt ℝ φ x := Complex.reCLM.differentiableAt.comp x hmul
  have hφ_val : ∀ y, φ y = ‖f y‖ ^ 2 := fun y ↦ by
    simp only [φ, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hφx_pos : 0 < φ x := by
    rw [hφ_val]
    exact sq_pos_of_pos (norm_pos_iff.mpr hfx)
  have hsqrt_fderiv : HasFDerivAt (fun y ↦ Real.sqrt (φ y))
      ((1 / (2 * Real.sqrt (φ x))) • fderiv ℝ φ x) x :=
    (Real.hasDerivAt_sqrt hφx_pos.ne').comp_hasFDerivAt x hφ.hasFDerivAt
  have hnorm_fderiv : HasFDerivAt (fun y ↦ ‖f y‖) ((2 * ‖f x‖)⁻¹ • fderiv ℝ φ x) x := by
    have h1 : HasFDerivAt (fun y ↦ Real.sqrt (φ y)) ((2 * ‖f x‖)⁻¹ • fderiv ℝ φ x) x := by
      simpa only [hφ_val, Real.sqrt_sq (norm_nonneg (f x)), one_div] using hsqrt_fderiv
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      (hφ_val y ▸ Real.sqrt_sq (norm_nonneg (f y))).symm)
  have hcoe_fderiv : HasFDerivAt (fun y ↦ (‖f y‖ : ℂ))
      (Complex.ofRealCLM.comp ((2 * ‖f x‖)⁻¹ • fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hnorm_fderiv
  have hmul_apply : fderiv ℝ (fun y ↦ f y * star (f y)) x w =
      f x * star (fderiv ℝ f x w) + star (f x) * fderiv ℝ f x w := by
    rw [fderiv_fun_mul hf hstar, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, fderiv_star_apply]
  have hφ_apply : fderiv ℝ φ x w =
      (f x * star (fderiv ℝ f x w) + star (f x) * fderiv ℝ f x w).re := by
    have hcomp : HasFDerivAt φ (Complex.reCLM.comp (fderiv ℝ (fun y ↦ f y * star (f y)) x)) x :=
      Complex.reCLM.hasFDerivAt.comp x hmul.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hmul_apply]
  rw [hcoe_fderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, _root_.smul_apply,
    smul_eq_mul, hφ_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-- Modulus rule for the Wirtinger derivative: for `f : V → ℂ` real-differentiable at `x`
with `f x ≠ 0`, expresses `∂‖f‖(x)v` in terms of `∂f(x)v` and `\bar{∂}f(x)v`. -/
theorem wirtingerDeriv_norm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ (‖f y‖ : ℂ)) x v =
      ((2 * ‖f x‖ : ℝ) : ℂ)⁻¹ *
        (star (f x) * TauCeti.wirtingerDeriv f x v +
          f x * star (TauCeti.conjWirtingerDeriv f x v)) := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_ofReal_norm_apply hf hfx v,
    fderiv_ofReal_norm_apply hf hfx (I • v), TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, star_mul, star_add, star_inv₀, star_ofNat, Complex.star_def,
    Complex.conj_I]
  ring

/-- Modulus rule for the conjugate Wirtinger derivative: for `f : V → ℂ` real-differentiable at
`x` with `f x ≠ 0`, expresses `\bar{∂}‖f‖(x)v` in terms of `\bar{∂}f(x)v` and `∂f(x)v`. -/
theorem conjWirtingerDeriv_norm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (‖f y‖ : ℂ)) x v =
      ((2 * ‖f x‖ : ℝ) : ℂ)⁻¹ *
        (star (f x) * TauCeti.conjWirtingerDeriv f x v +
          f x * star (TauCeti.wirtingerDeriv f x v)) := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_ofReal_norm_apply hf hfx v,
    fderiv_ofReal_norm_apply hf hfx (I • v), TauCeti.conjWirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, star_mul, star_sub, star_inv₀, star_ofNat, Complex.star_def,
    Complex.conj_I]
  ring

/-- Coordinate Wirtinger modulus rule `∂‖f‖/∂z_j(z)`. -/
theorem wirtingerCoord_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) (j : ι) :
    wirtingerCoord (fun w ↦ (‖f w‖ : ℂ)) z j =
      ((2 * ‖f z‖ : ℝ) : ℂ)⁻¹ *
        (star (f z) * wirtingerCoord f z j + f z * star (conjWirtingerCoord f z j)) := by
  simpa only [wirtingerCoord_apply, conjWirtingerCoord_apply] using
    wirtingerDeriv_norm_apply hf hfz (Pi.single j 1)

/-- Coordinate conjugate Wirtinger modulus rule `∂‖f‖/∂\bar{z}_j(z)`. -/
theorem conjWirtingerCoord_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) (j : ι) :
    conjWirtingerCoord (fun w ↦ (‖f w‖ : ℂ)) z j =
      ((2 * ‖f z‖ : ℝ) : ℂ)⁻¹ *
        (star (f z) * conjWirtingerCoord f z j + f z * star (wirtingerCoord f z j)) := by
  simpa only [wirtingerCoord_apply, conjWirtingerCoord_apply] using
    conjWirtingerDeriv_norm_apply hf hfz (Pi.single j 1)

/-- Wirtinger chain rule for `∂(g ∘ f)(u)ξ` on complex normed spaces. -/
theorem wirtingerDeriv_comp_apply {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {f : U → V} {u : U}
    (hg : DifferentiableAt ℝ g (f u)) (hf : DifferentiableAt ℝ f u) (ξ : U) :
    TauCeti.wirtingerDeriv (g ∘ f) u ξ =
      TauCeti.wirtingerDeriv g (f u) (TauCeti.wirtingerDeriv f u ξ) +
        TauCeti.conjWirtingerDeriv g (f u) (TauCeti.conjWirtingerDeriv f u ξ) := by
  have hcomp : fderiv ℝ (g ∘ f) u = (fderiv ℝ g (f u)).comp (fderiv ℝ f u) := fderiv_comp u hg hf
  rw [TauCeti.wirtingerDeriv_apply, hcomp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have h1 : TauCeti.wirtingerDeriv g (f u) (TauCeti.wirtingerDeriv f u ξ) =
      (2 : ℂ)⁻¹ • (TauCeti.wirtingerDeriv g (f u) (fderiv ℝ f u ξ) -
        I • TauCeti.wirtingerDeriv g (f u) (fderiv ℝ f u (I • ξ))) := by
    conv_lhs => arg 2; rw [TauCeti.wirtingerDeriv_apply]
    rw [map_smul, map_sub, map_smul]
  have h2 : TauCeti.conjWirtingerDeriv g (f u) (TauCeti.conjWirtingerDeriv f u ξ) =
      (2 : ℂ)⁻¹ • (TauCeti.conjWirtingerDeriv g (f u) (fderiv ℝ f u ξ) -
        I • TauCeti.conjWirtingerDeriv g (f u) (fderiv ℝ f u (I • ξ))) := by
    conv_lhs => arg 2; rw [TauCeti.conjWirtingerDeriv_apply]
    rw [map_smulₛₗ, map_add, map_smulₛₗ]
    simp only [map_inv₀, map_ofNat, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [h1, h2]
  simp only [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  module

/-- Conjugate Wirtinger chain rule for `\bar{∂}(g ∘ f)(u)ξ` on complex normed spaces. -/
theorem conjWirtingerDeriv_comp_apply {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {f : U → V} {u : U}
    (hg : DifferentiableAt ℝ g (f u)) (hf : DifferentiableAt ℝ f u) (ξ : U) :
    TauCeti.conjWirtingerDeriv (g ∘ f) u ξ =
      TauCeti.wirtingerDeriv g (f u) (TauCeti.conjWirtingerDeriv f u ξ) +
        TauCeti.conjWirtingerDeriv g (f u) (TauCeti.wirtingerDeriv f u ξ) := by
  have hcomp : fderiv ℝ (g ∘ f) u = (fderiv ℝ g (f u)).comp (fderiv ℝ f u) := fderiv_comp u hg hf
  rw [TauCeti.conjWirtingerDeriv_apply, hcomp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have h1 : TauCeti.wirtingerDeriv g (f u) (TauCeti.conjWirtingerDeriv f u ξ) =
      (2 : ℂ)⁻¹ • (TauCeti.wirtingerDeriv g (f u) (fderiv ℝ f u ξ) +
        I • TauCeti.wirtingerDeriv g (f u) (fderiv ℝ f u (I • ξ))) := by
    conv_lhs => arg 2; rw [TauCeti.conjWirtingerDeriv_apply]
    rw [map_smul, map_add, map_smul]
  have h2 : TauCeti.conjWirtingerDeriv g (f u) (TauCeti.wirtingerDeriv f u ξ) =
      (2 : ℂ)⁻¹ • (TauCeti.conjWirtingerDeriv g (f u) (fderiv ℝ f u ξ) +
        I • TauCeti.conjWirtingerDeriv g (f u) (fderiv ℝ f u (I • ξ))) := by
    conv_lhs => arg 2; rw [TauCeti.wirtingerDeriv_apply]
    rw [map_smulₛₗ, map_sub, map_smulₛₗ]
    simp only [map_inv₀, map_ofNat, Complex.conj_I, neg_smul, sub_neg_eq_add]
  rw [h1, h2]
  simp only [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  module

private lemma wirtingerDeriv_pi_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (v : ι → ℂ) (k : κ) :
    TauCeti.wirtingerDeriv f z v k = TauCeti.wirtingerDeriv (fun w ↦ f w k) z v := by
  let π : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) k
  have hπ : DifferentiableAt ℂ π (f z) := π.differentiableAt
  have hcomp := wirtingerDeriv_comp_apply (hπ.restrictScalars ℝ) hf v
  rw [hπ.conjWirtingerDeriv_eq_zero, hπ.wirtingerDeriv_eq_fderiv, π.fderiv] at hcomp
  simpa [π, Function.comp_def] using hcomp.symm

private lemma conjWirtingerDeriv_pi_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z) (v : ι → ℂ) (k : κ) :
    TauCeti.conjWirtingerDeriv f z v k = TauCeti.conjWirtingerDeriv (fun w ↦ f w k) z v := by
  let π : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) k
  have hπ : DifferentiableAt ℂ π (f z) := π.differentiableAt
  have hcomp := conjWirtingerDeriv_comp_apply (hπ.restrictScalars ℝ) hf v
  rw [hπ.conjWirtingerDeriv_eq_zero, hπ.wirtingerDeriv_eq_fderiv, π.fderiv] at hcomp
  simpa [π, Function.comp_def] using hcomp.symm

/-- Coordinate Wirtinger chain rule for scalar-valued compositions `g ∘ f`. -/
theorem wirtingerCoord_comp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : (κ → ℂ) → ℂ} {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) (j : ι) :
    wirtingerCoord (g ∘ f) z j =
      ∑ k : κ, wirtingerCoord g (f z) k * wirtingerCoord (fun w ↦ f w k) z j +
        ∑ k : κ, conjWirtingerCoord g (f z) k * star (conjWirtingerCoord (fun w ↦ f w k) z j) := by
  have hv : TauCeti.wirtingerDeriv f z (Pi.single j 1) =
      ∑ k : κ, wirtingerCoord (fun w ↦ f w k) z j • Pi.single k (1 : ℂ) := by
    ext m
    simp [wirtingerDeriv_pi_apply hf, Pi.single_apply]
  have hw : TauCeti.conjWirtingerDeriv f z (Pi.single j 1) =
      ∑ k : κ, conjWirtingerCoord (fun w ↦ f w k) z j • Pi.single k (1 : ℂ) := by
    ext m
    simp [conjWirtingerDeriv_pi_apply hf, Pi.single_apply]
  rw [wirtingerCoord_apply, wirtingerDeriv_comp_apply hg hf (Pi.single j 1), hv, hw]
  simp only [map_sum, map_smul, map_smulₛₗ, smul_eq_mul, ← Complex.star_def,
    wirtingerCoord_apply, conjWirtingerCoord_apply, mul_comm]

/-- Coordinate conjugate Wirtinger chain rule for scalar-valued compositions `g ∘ f`. -/
theorem conjWirtingerCoord_comp {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : (κ → ℂ) → ℂ} {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) (j : ι) :
    conjWirtingerCoord (g ∘ f) z j =
      ∑ k : κ, wirtingerCoord g (f z) k * conjWirtingerCoord (fun w ↦ f w k) z j +
        ∑ k : κ, conjWirtingerCoord g (f z) k * star (wirtingerCoord (fun w ↦ f w k) z j) := by
  have hv : TauCeti.wirtingerDeriv f z (Pi.single j 1) =
      ∑ k : κ, wirtingerCoord (fun w ↦ f w k) z j • Pi.single k (1 : ℂ) := by
    ext m
    simp [wirtingerDeriv_pi_apply hf, Pi.single_apply]
  have hw : TauCeti.conjWirtingerDeriv f z (Pi.single j 1) =
      ∑ k : κ, conjWirtingerCoord (fun w ↦ f w k) z j • Pi.single k (1 : ℂ) := by
    ext m
    simp [conjWirtingerDeriv_pi_apply hf, Pi.single_apply]
  rw [conjWirtingerCoord_apply, conjWirtingerDeriv_comp_apply hg hf (Pi.single j 1), hw, hv]
  simp only [map_sum, map_smul, map_smulₛₗ, smul_eq_mul, ← Complex.star_def,
    wirtingerCoord_apply, conjWirtingerCoord_apply, mul_comm]

/-- Matrix chain rule for the Wirtinger Jacobian:
`J_∂(g ∘ f)(z) = J_∂ g(f(z)) J_∂ f(z) + J_{\bar{∂}} g(f(z)) \overline{J_{\bar{∂}} f(z)}`. -/
theorem wirtingerJacobian_comp {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : (κ → ℂ) → (μ → ℂ)} {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtingerJacobian (g ∘ f) z =
      wirtingerJacobian g (f z) * wirtingerJacobian f z +
        conjWirtingerJacobian g (f z) * (conjWirtingerJacobian f z).map star := by
  ext i j
  have hgi : DifferentiableAt ℝ (fun y ↦ g y i) (f z) := (differentiableAt_pi.mp hg) i
  simp only [wirtingerJacobian_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    conjWirtingerJacobian_apply]
  exact wirtingerCoord_comp hgi hf j

/-- Matrix chain rule for the conjugate Wirtinger Jacobian:
`J_{\bar{∂}}(g ∘ f)(z) = J_∂ g(f(z)) J_{\bar{∂}} f(z) + J_{\bar{∂}} g(f(z)) \overline{J_∂ f(z)}`. -/
theorem conjWirtingerJacobian_comp {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : (κ → ℂ) → (μ → ℂ)} {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    conjWirtingerJacobian (g ∘ f) z =
      wirtingerJacobian g (f z) * conjWirtingerJacobian f z +
        conjWirtingerJacobian g (f z) * (wirtingerJacobian f z).map star := by
  ext i j
  have hgi : DifferentiableAt ℝ (fun y ↦ g y i) (f z) := (differentiableAt_pi.mp hg) i
  simp only [conjWirtingerJacobian_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    wirtingerJacobian_apply]
  exact conjWirtingerCoord_comp hgi hf j

end CalculusRules

/-! ### Concrete Non-Trivial Witnesses -/

section Witnesses

private lemma wirtingerPartial_id_apply (z : ℂ) : wirtingerPartial id z = 1 := by
  rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_id, ContinuousLinearMap.id_apply]

private lemma wirtingerConjPartial_id_apply (z : ℂ) : wirtingerConjPartial id z = 0 := by
  rw [wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_id]
  rfl

private lemma three_add_four_mul_I_ne_zero : (3 + 4 * I : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma norm_three_add_four_mul_I : ‖(3 + 4 * I : ℂ)‖ = 5 := by
  rw [← Real.sqrt_sq (norm_nonneg (3 + 4 * I : ℂ)), ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq (3 + 4 * I) = 25 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [hns, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete witness evaluating `∂(|z|^2)/∂z` at `z = 3 + 4 * I` to `3 - 4 * I`. -/
theorem wirtingerPartial_normSq_witness :
    wirtingerPartial (fun z : ℂ ↦ z * star z) (3 + 4 * I) = 3 - 4 * I := by
  let z₀ : ℂ := 3 + 4 * I
  have hid : DifferentiableAt ℝ (fun z : ℂ ↦ z) z₀ := differentiableAt_id
  have hstar : DifferentiableAt ℝ (fun z : ℂ ↦ star z) z₀ :=
    Complex.conjCLE.differentiableAt.comp z₀ hid
  have hmul := wirtingerDeriv_fun_mul hid hstar
  rw [wirtingerPartial_apply, hmul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, wirtingerDeriv_star_apply (fun z : ℂ ↦ z) z₀ 1]
  have h1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 1 := wirtingerPartial_id_apply z₀
  have h2 : TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 0 :=
    wirtingerConjPartial_id_apply z₀
  rw [h1, h2]
  apply Complex.ext <;> simp [z₀]

/-- Concrete witness evaluating `∂(|z|^2)/∂\bar{z}` at `z = 3 + 4 * I` to `3 + 4 * I`. -/
theorem wirtingerConjPartial_normSq_witness :
    wirtingerConjPartial (fun z : ℂ ↦ z * star z) (3 + 4 * I) = 3 + 4 * I := by
  let z₀ : ℂ := 3 + 4 * I
  have hid : DifferentiableAt ℝ (fun z : ℂ ↦ z) z₀ := differentiableAt_id
  have hstar : DifferentiableAt ℝ (fun z : ℂ ↦ star z) z₀ :=
    Complex.conjCLE.differentiableAt.comp z₀ hid
  have hmul := TauCeti.conjWirtingerDeriv_fun_mul hid hstar
  rw [wirtingerConjPartial_apply, hmul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, conjWirtingerDeriv_star_apply (fun z : ℂ ↦ z) z₀ 1]
  have h1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 1 := wirtingerPartial_id_apply z₀
  have h2 : TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 0 :=
    wirtingerConjPartial_id_apply z₀
  rw [h1, h2]
  apply Complex.ext <;> simp [z₀]

/-- Concrete witness evaluating `∂|z|/∂z` at `z = 3 + 4 * I` to `(3 - 4 * I) / 10`. -/
theorem wirtingerPartial_norm_witness :
    wirtingerPartial (fun z : ℂ ↦ (‖z‖ : ℂ)) (3 + 4 * I) = (3 - 4 * I) / 10 := by
  let z₀ : ℂ := 3 + 4 * I
  have hid : DifferentiableAt ℝ (fun z : ℂ ↦ z) z₀ := differentiableAt_id
  rw [wirtingerPartial_apply, wirtingerDeriv_norm_apply hid three_add_four_mul_I_ne_zero 1]
  have h1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 1 := wirtingerPartial_id_apply z₀
  have h2 : TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 0 :=
    wirtingerConjPartial_id_apply z₀
  rw [h1, h2, norm_three_add_four_mul_I]
  apply Complex.ext <;> simp [z₀] <;> norm_num

/-- Concrete witness evaluating `∂|z|/∂\bar{z}` at `z = 3 + 4 * I` to `(3 + 4 * I) / 10`. -/
theorem wirtingerConjPartial_norm_witness :
    wirtingerConjPartial (fun z : ℂ ↦ (‖z‖ : ℂ)) (3 + 4 * I) = (3 + 4 * I) / 10 := by
  let z₀ : ℂ := 3 + 4 * I
  have hid : DifferentiableAt ℝ (fun z : ℂ ↦ z) z₀ := differentiableAt_id
  rw [wirtingerConjPartial_apply,
    conjWirtingerDeriv_norm_apply hid three_add_four_mul_I_ne_zero 1]
  have h1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 1 := wirtingerPartial_id_apply z₀
  have h2 : TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z) z₀ 1 = 0 :=
    wirtingerConjPartial_id_apply z₀
  rw [h1, h2, norm_three_add_four_mul_I]
  apply Complex.ext <;> simp [z₀] <;> norm_num

/-- Concrete multivariate Wirtinger Jacobian witness on `Fin 2 → ℂ`. -/
theorem wirtingerJacobian_finTwo_witness (z : Fin 2 → ℂ) :
    wirtingerJacobian (fun w : Fin 2 → ℂ ↦ ![w 0 * star (w 1), w 1]) z 0 0 = star (z 1) := by
  simp only [wirtingerJacobian_apply, wirtingerCoord_apply, Matrix.cons_val_zero]
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  have hp0 : DifferentiableAt ℂ p0 z := p0.differentiableAt
  have hp1 : DifferentiableAt ℂ p1 z := p1.differentiableAt
  have hstar : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ star (p1 w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hp1.restrictScalars ℝ)
  change TauCeti.wirtingerDeriv (fun w ↦ p0 w * star (p1 w)) z (Pi.single 0 1) = star (z 1)
  rw [wirtingerDeriv_fun_mul (hp0.restrictScalars ℝ) hstar, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, wirtingerDeriv_star_apply p1 z (Pi.single 0 1),
    hp0.wirtingerDeriv_eq_fderiv, hp1.conjWirtingerDeriv_eq_zero, p0.fderiv]
  simp [p0, p1]

end Witnesses

end Complex
