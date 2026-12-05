module

public import PaperLib.NumberTheory.ModularForms.MaassForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.Bounds

/-!
# Harmonic Weak Maass Forms, Mock Modular Forms, and Mixed Mock Modular Forms

Layer 3 analytic foundations on the Poincaré upper half-plane `ℍ` for Zwegers–Zagier–Bringmann–Ono
mock modular theory: Wirtinger derivatives `∂/∂τ`, `∂/∂τ̄`, the Bruinier–Funke shadow operator
`ξ_k`, the weight-`k` hyperbolic Laplacian `Δ_k`, linear exponential cusp growth, harmonic weak
Maass forms, regularized non-holomorphic Eichler integrals `nonholomorphicEichlerIntegral`, shadow
completion pairs `IsShadowEichlerPair`, mock modular completions and mock modular forms, and mixed
mock modular forms built directly over Mathlib's `ModularForm` and `SlashAction`.

## Main declarations

- `ModularForm.IsC1OnUpperHalfPlane`, `ModularForm.IsHolomorphicOnUpperHalfPlane`,
  `ModularForm.dbarUpperHalfPlane`, `ModularForm.dUpperHalfPlane`, `ModularForm.xiOperator`,
  `ModularForm.weightLaplacian`: regularity, Wirtinger operators, shadow operator `ξ_k`, and
  weight-`k` hyperbolic Laplacian `Δ_k` (agreeing with `hyperbolicLaplacian` at `k = 0`).
- `ModularForm.dbarUpperHalfPlane_eq_zero_of_holomorphic`,
  `ModularForm.xiOperator_eq_zero_of_holomorphic`,
  `ModularForm.weightLaplacian_eq_zero_of_holomorphic`,
  `ModularForm.weightLaplacian_im_zpow`, `ModularForm.xiOperator_im_zpow`: holomorphic vanishing
  and canonical non-holomorphic eigenfunctions `τ ↦ (Im τ)^(1 - k)`.
- `ModularForm.HasLinearExponentialGrowthAtImInfty`,
  `ModularForm.HasLinearExponentialGrowthAtCusps`, `ModularForm.IsHarmonicWeakMaassForm`:
  cusp growth and weight-`k` harmonic weak Maass forms for `Γ ≤ SL(2, ℤ)`, including the
  non-vacuous `T`-invariant witness on `Subgroup.zpowers ModularGroup.T` and Ramanujan's completed
  weight-`2` Eisenstein series `E₂*`.
- `ModularForm.nonholomorphicEichlerIntegral`, `ModularForm.IsShadowEichlerPair`,
  `ModularForm.IsMockModularCompletion`, `ModularForm.IsMockModularForm`,
  `ModularForm.IsMixedMockModularForm`: canonical regularized non-holomorphic Eichler integrals of
  dual-weight `2 - k` shadows, mock modular forms (including `EisensteinSeries.E2`), mixed mock
  modular forms, `T`-periodicity, linear and modular-product closure, subgroup monotonicity,
  holomorphicity, and holomorphic as well as non-holomorphic negative witnesses.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory
open scoped ContDiff Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Regularity, Wirtinger Operators, Shadow Operator, and Weight-`k` Laplacian -/

/-- A function `f : ℍ → ℂ` is `C¹` on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real `C¹` on
`{w : ℂ | 0 < w.im}`. -/
def IsC1OnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

/-- A function `f : ℍ → ℂ` is holomorphic on `ℍ` if it is complex-manifold differentiable on `ℍ`. -/
def IsHolomorphicOnUpperHalfPlane (f : ℍ → ℂ) : Prop := MDiff f

theorem isC1OnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsC1OnUpperHalfPlane f ↔ ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  Iff.rfl

theorem isHolomorphicOnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsHolomorphicOnUpperHalfPlane f ↔ MDiff f := Iff.rfl

theorem isHolomorphicOnUpperHalfPlane_iff_differentiableOn (f : ℍ → ℂ) :
    IsHolomorphicOnUpperHalfPlane f ↔
      DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  UpperHalfPlane.mdifferentiable_iff

theorem IsC2OnUpperHalfPlane.isC1 {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane f :=
  ((isC2OnUpperHalfPlane_iff f).mp hf).of_le (by norm_num)

theorem IsSmoothOnUpperHalfPlane.isC1 {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane f := hf.isC2.isC1

/-- Every holomorphic function on `ℍ` is real smooth (`C^∞`) on `ℍ`. -/
theorem IsHolomorphicOnUpperHalfPlane.isSmooth {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) : IsSmoothOnUpperHalfPlane f := by
  rw [isSmoothOnUpperHalfPlane_iff]
  have hdiff : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  exact ((hdiff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet).contDiffOn
    (n := (∞ : WithTop ℕ∞)) UpperHalfPlane.isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ

/-- Every holomorphic function on `ℍ` is real `C²` on `ℍ`. -/
theorem IsHolomorphicOnUpperHalfPlane.isC2 {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) : IsC2OnUpperHalfPlane f := hf.isSmooth.isC2

/-- Every holomorphic function on `ℍ` is real `C¹` on `ℍ`. -/
theorem IsHolomorphicOnUpperHalfPlane.isC1 {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) : IsC1OnUpperHalfPlane f := hf.isSmooth.isC1

/-- The anti-holomorphic Wirtinger derivative
`∂f / ∂τ̄ = (1 / 2) * (∂f / ∂x + i * ∂f / ∂y)` at `τ ∈ ℍ`. -/
noncomputable def dbarUpperHalfPlane (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (2 : ℂ)⁻¹ *
    (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
      I * deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im)

/-- The holomorphic Wirtinger derivative
`∂f / ∂τ = (1 / 2) * (∂f / ∂x - i * ∂f / ∂y)` at `τ ∈ ℍ`. -/
noncomputable def dUpperHalfPlane (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (2 : ℂ)⁻¹ *
    (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re -
      I * deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im)

/-- The Bruinier–Funke shadow operator `ξ_k(f)(τ) = 2 i y^k * conj(∂f / ∂τ̄)` at `τ ∈ ℍ`. -/
noncomputable def xiOperator (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  2 * I * (τ.im : ℂ) ^ k * star (dbarUpperHalfPlane f τ)

/-- The weight-`k` hyperbolic Laplacian
`Δ_k f = -y² (∂_x² f + ∂_y² f) + i k y (∂_x f + i ∂_y f) = Δ_hyp f + 2 i k y (∂f / ∂τ̄)`. -/
noncomputable def weightLaplacian (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  hyperbolicLaplacian f τ + 2 * I * (k : ℂ) * (τ.im : ℂ) * dbarUpperHalfPlane f τ

theorem dbarUpperHalfPlane_def (f : ℍ → ℂ) (τ : ℍ) :
    dbarUpperHalfPlane f τ =
      (2 : ℂ)⁻¹ *
        (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
          I * deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I))
            τ.im) := by rfl

theorem dUpperHalfPlane_def (f : ℍ → ℂ) (τ : ℍ) :
    dUpperHalfPlane f τ =
      (2 : ℂ)⁻¹ *
        (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re -
          I * deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I))
            τ.im) := by rfl

theorem xiOperator_def (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    xiOperator k f τ = 2 * I * (τ.im : ℂ) ^ k * star (dbarUpperHalfPlane f τ) := by rfl

theorem weightLaplacian_def (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    weightLaplacian k f τ =
      hyperbolicLaplacian f τ + 2 * I * (k : ℂ) * (τ.im : ℂ) * dbarUpperHalfPlane f τ := by rfl

/-- Explicit real-coordinate partial-derivative formula for `weightLaplacian`. -/
theorem weightLaplacian_eq_partials (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    weightLaplacian k f τ =
      -((τ.im : ℂ) ^ 2) *
        (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)))
            τ.re +
          deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)))
            τ.im) +
      I * (k : ℂ) * (τ.im : ℂ) *
        (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
          I * deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I))
            τ.im) := by
  rw [weightLaplacian_def, hyperbolicLaplacian_def, dbarUpperHalfPlane_def]; ring

/-- Compatibility at weight `k = 0`: `weightLaplacian 0` agrees with `hyperbolicLaplacian`. -/
@[simp]
theorem weightLaplacian_zero_weight (f : ℍ → ℂ) (τ : ℍ) :
    weightLaplacian 0 f τ = hyperbolicLaplacian f τ := by
  simp [weightLaplacian_def]

private lemma coe_re_add_im_mul_I (τ : ℍ) : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) :=
  Complex.re_add_im (τ : ℂ)

private lemma ofComplex_re_add_im_mul_I (τ : ℍ) :
    UpperHalfPlane.ofComplex ((τ.re : ℂ) + (τ.im : ℂ) * I) = τ := by
  rw [coe_re_add_im_mul_I, UpperHalfPlane.ofComplex_apply]

private lemma differentiableAt_xSlice {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    DifferentiableAt ℝ
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re :=
  ((hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [τ.im_pos]))).comp
    τ.re ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const)).differentiableAt
    one_ne_zero

private lemma differentiableAt_ySlice {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    DifferentiableAt ℝ
      (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im :=
  ((hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [τ.im_pos]))).comp
    τ.im (contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const))).differentiableAt
    one_ne_zero

@[simp] theorem dbarUpperHalfPlane_const (c : ℂ) (τ : ℍ) :
    dbarUpperHalfPlane (fun _ ↦ c) τ = 0 := by simp [dbarUpperHalfPlane_def]

@[simp] theorem dbarUpperHalfPlane_zero (τ : ℍ) : dbarUpperHalfPlane 0 τ = 0 :=
  dbarUpperHalfPlane_const 0 τ

@[simp] theorem dUpperHalfPlane_const (c : ℂ) (τ : ℍ) :
    dUpperHalfPlane (fun _ ↦ c) τ = 0 := by simp [dUpperHalfPlane_def]

@[simp] theorem dUpperHalfPlane_zero (τ : ℍ) : dUpperHalfPlane 0 τ = 0 :=
  dUpperHalfPlane_const 0 τ

@[simp] theorem xiOperator_const (k : ℤ) (c : ℂ) (τ : ℍ) :
    xiOperator k (fun _ ↦ c) τ = 0 := by simp [xiOperator_def]

@[simp] theorem xiOperator_zero (k : ℤ) (τ : ℍ) : xiOperator k 0 τ = 0 := xiOperator_const k 0 τ

@[simp] theorem weightLaplacian_const (k : ℤ) (c : ℂ) (τ : ℍ) :
    weightLaplacian k (fun _ ↦ c) τ = 0 := by simp [weightLaplacian_def]

@[simp] theorem weightLaplacian_zero (k : ℤ) (τ : ℍ) : weightLaplacian k 0 τ = 0 :=
  weightLaplacian_const k 0 τ

/-- Additivity of `dbarUpperHalfPlane` on `C¹` functions. -/
theorem dbarUpperHalfPlane_add {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dbarUpperHalfPlane (f + g) τ = dbarUpperHalfPlane f τ + dbarUpperHalfPlane g τ := by
  rw [dbarUpperHalfPlane_def, dbarUpperHalfPlane_def, dbarUpperHalfPlane_def]
  have hx := deriv_add (differentiableAt_xSlice hf τ) (differentiableAt_xSlice hg τ)
  have hy := deriv_add (differentiableAt_ySlice hf τ) (differentiableAt_ySlice hg τ)
  have hfx : (fun x : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) =
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) +
      (fun x : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) := rfl
  have hfy : (fun y : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) =
      (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) +
      (fun y : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) := rfl
  rw [hfx, hfy, hx, hy]; ring

/-- `ℂ`-linearity of `dbarUpperHalfPlane` on `C¹` functions. -/
theorem dbarUpperHalfPlane_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane (c • f) τ = c * dbarUpperHalfPlane f τ := by
  rw [dbarUpperHalfPlane_def, dbarUpperHalfPlane_def]
  have hx := ((differentiableAt_xSlice hf τ).hasDerivAt.const_mul c).deriv
  have hy := ((differentiableAt_ySlice hf τ).hasDerivAt.const_mul c).deriv
  change (2 : ℂ)⁻¹ * (deriv (fun x : ℝ ↦
      c * (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
    I * deriv (fun y : ℝ ↦
      c * (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im) = _
  rw [hx, hy]; ring

theorem dbarUpperHalfPlane_neg {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane (-f) τ = -dbarUpperHalfPlane f τ := by
  simpa using dbarUpperHalfPlane_smul (-1 : ℂ) hf τ

theorem dbarUpperHalfPlane_sub {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dbarUpperHalfPlane (f - g) τ = dbarUpperHalfPlane f τ - dbarUpperHalfPlane g τ := by
  have hneg : IsC1OnUpperHalfPlane (-g) := ContDiffOn.neg hg
  rw [sub_eq_add_neg, dbarUpperHalfPlane_add hf hneg τ, dbarUpperHalfPlane_neg hg τ, sub_eq_add_neg]

/-- Additivity of `dUpperHalfPlane` on `C¹` functions. -/
theorem dUpperHalfPlane_add {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dUpperHalfPlane (f + g) τ = dUpperHalfPlane f τ + dUpperHalfPlane g τ := by
  rw [dUpperHalfPlane_def, dUpperHalfPlane_def, dUpperHalfPlane_def]
  have hx := deriv_add (differentiableAt_xSlice hf τ) (differentiableAt_xSlice hg τ)
  have hy := deriv_add (differentiableAt_ySlice hf τ) (differentiableAt_ySlice hg τ)
  have hfx : (fun x : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) =
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) +
      (fun x : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) := rfl
  have hfy : (fun y : ℝ ↦ ((f + g) ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) =
      (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) +
      (fun y : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) := rfl
  rw [hfx, hfy, hx, hy]; ring

/-- `ℂ`-linearity of `dUpperHalfPlane` on `C¹` functions. -/
theorem dUpperHalfPlane_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane (c • f) τ = c * dUpperHalfPlane f τ := by
  rw [dUpperHalfPlane_def, dUpperHalfPlane_def]
  have hx := ((differentiableAt_xSlice hf τ).hasDerivAt.const_mul c).deriv
  have hy := ((differentiableAt_ySlice hf τ).hasDerivAt.const_mul c).deriv
  change (2 : ℂ)⁻¹ * (deriv (fun x : ℝ ↦
      c * (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re -
    I * deriv (fun y : ℝ ↦
      c * (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im) = _
  rw [hx, hy]; ring

theorem dUpperHalfPlane_neg {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane (-f) τ = -dUpperHalfPlane f τ := by
  simpa using dUpperHalfPlane_smul (-1 : ℂ) hf τ

theorem dUpperHalfPlane_sub {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dUpperHalfPlane (f - g) τ = dUpperHalfPlane f τ - dUpperHalfPlane g τ := by
  have hneg : IsC1OnUpperHalfPlane (-g) := ContDiffOn.neg hg
  rw [sub_eq_add_neg, dUpperHalfPlane_add hf hneg τ, dUpperHalfPlane_neg hg τ, sub_eq_add_neg]

/-- Additivity of the shadow operator `xiOperator` on `C¹` functions. -/
theorem xiOperator_add (k : ℤ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    xiOperator k (f + g) τ = xiOperator k f τ + xiOperator k g τ := by
  rw [xiOperator_def, xiOperator_def, xiOperator_def, dbarUpperHalfPlane_add hf hg τ,
    star_add, mul_add]

/-- Conjugate-linearity of the shadow operator `xiOperator` on `C¹` functions. -/
theorem xiOperator_smul (k : ℤ) (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    xiOperator k (c • f) τ = star c * xiOperator k f τ := by
  rw [xiOperator_def, xiOperator_def, dbarUpperHalfPlane_smul c hf τ, star_mul']; ring

theorem xiOperator_neg (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    xiOperator k (-f) τ = -xiOperator k f τ := by
  simpa using xiOperator_smul k (-1 : ℂ) hf τ

theorem xiOperator_sub (k : ℤ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    xiOperator k (f - g) τ = xiOperator k f τ - xiOperator k g τ := by
  have hneg : IsC1OnUpperHalfPlane (-g) := ContDiffOn.neg hg
  rw [sub_eq_add_neg, xiOperator_add k hf hneg τ, xiOperator_neg k hg τ, sub_eq_add_neg]

/-- Additivity of the weight-`k` hyperbolic Laplacian on `C²` functions. -/
theorem weightLaplacian_add (k : ℤ) {f g : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (hg : IsC2OnUpperHalfPlane g) (τ : ℍ) :
    weightLaplacian k (f + g) τ = weightLaplacian k f τ + weightLaplacian k g τ := by
  rw [weightLaplacian_def, weightLaplacian_def, weightLaplacian_def,
    hyperbolicLaplacian_add hf hg τ, dbarUpperHalfPlane_add hf.isC1 hg.isC1 τ]; ring

/-- `ℂ`-linearity of the weight-`k` hyperbolic Laplacian on `C²` functions. -/
theorem weightLaplacian_smul (k : ℤ) (c : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    weightLaplacian k (c • f) τ = c * weightLaplacian k f τ := by
  rw [weightLaplacian_def, weightLaplacian_def,
    hyperbolicLaplacian_smul c hf τ, dbarUpperHalfPlane_smul c hf.isC1 τ]; ring

theorem weightLaplacian_neg (k : ℤ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    weightLaplacian k (-f) τ = -weightLaplacian k f τ := by
  simpa using weightLaplacian_smul k (-1 : ℂ) hf τ

theorem weightLaplacian_sub (k : ℤ) {f g : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (hg : IsC2OnUpperHalfPlane g) (τ : ℍ) :
    weightLaplacian k (f - g) τ = weightLaplacian k f τ - weightLaplacian k g τ := by
  have hneg : IsC2OnUpperHalfPlane (-g) :=
    (isC2OnUpperHalfPlane_iff _).mpr (ContDiffOn.neg ((isC2OnUpperHalfPlane_iff g).mp hg))
  rw [sub_eq_add_neg, weightLaplacian_add k hf hneg τ, weightLaplacian_neg k hg τ, sub_eq_add_neg]

/-- Product rule for `dbarUpperHalfPlane` on `C¹` functions. -/
theorem dbarUpperHalfPlane_mul {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dbarUpperHalfPlane (f * g) τ =
      dbarUpperHalfPlane f τ * g τ + f τ * dbarUpperHalfPlane g τ := by
  rw [dbarUpperHalfPlane_def, dbarUpperHalfPlane_def, dbarUpperHalfPlane_def]
  have hx := deriv_mul (differentiableAt_xSlice hf τ) (differentiableAt_xSlice hg τ)
  have hy := deriv_mul (differentiableAt_ySlice hf τ) (differentiableAt_ySlice hg τ)
  have hfx : (fun x : ℝ ↦ ((f * g) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) =
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) *
      (fun x : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) := rfl
  have hfy : (fun y : ℝ ↦ ((f * g) ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) =
      (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) *
      (fun y : ℝ ↦ (g ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) := rfl
  rw [hfx, hfy, hx, hy]
  simp only [Function.comp_apply, ofComplex_re_add_im_mul_I]; ring

private lemma hasDerivAt_comp_real {F : ℂ → ℂ} {γ : ℝ → ℂ} {f' v : ℂ} {t : ℝ}
    (hF : HasDerivAt F f' (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s : ℝ ↦ F (γ s)) (v * f') t := by
  have h1 : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ)
      (γ t) := hF.hasFDerivAt.restrictScalars ℝ
  change HasDerivAt (F ∘ γ) (v * f') t
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using
    (h1.comp t hγ.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_horiz (y t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (1 : ℂ) t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)

private lemma hasDerivAt_vert (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) I t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)

private lemma deriv_xSlice_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im}) (τ : ℍ) (x : ℝ) :
    deriv (fun t : ℝ ↦ F ((t : ℂ) + (τ.im : ℂ) * I)) x = deriv F ((x : ℂ) + (τ.im : ℂ) * I) := by
  have hd : DifferentiableAt ℂ F ((x : ℂ) + (τ.im : ℂ) * I) :=
    hF.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [τ.im_pos]))
  simpa using (hasDerivAt_comp_real (γ := fun t : ℝ ↦ (t : ℂ) + (τ.im : ℂ) * I)
    hd.hasDerivAt (hasDerivAt_horiz τ.im x)).deriv

private lemma deriv_ySlice_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im}) (τ : ℍ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ F ((τ.re : ℂ) + (t : ℂ) * I)) y =
      I * deriv F ((τ.re : ℂ) + (y : ℂ) * I) := by
  have hd : DifferentiableAt ℂ F ((τ.re : ℂ) + (y : ℂ) * I) :=
    hF.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [hy]))
  exact (hasDerivAt_comp_real (γ := fun t : ℝ ↦ (τ.re : ℂ) + (t : ℂ) * I)
    hd.hasDerivAt (hasDerivAt_vert τ.re y)).deriv

/-- Cauchy–Riemann vanishing: every holomorphic function on `ℍ` satisfies `∂f / ∂τ̄ = 0`. -/
theorem dbarUpperHalfPlane_eq_zero_of_holomorphic {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) : dbarUpperHalfPlane f τ = 0 := by
  have hF : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  rw [dbarUpperHalfPlane_def, deriv_xSlice_of_differentiableOn hF τ τ.re,
    deriv_ySlice_of_differentiableOn hF τ τ.im_pos, coe_re_add_im_mul_I]
  linear_combination (2 : ℂ)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) τ * I_sq

/-- On holomorphic functions, `dUpperHalfPlane f τ` equals the complex derivative of
`f ∘ UpperHalfPlane.ofComplex` at `τ`. -/
theorem dUpperHalfPlane_eq_deriv_of_holomorphic {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane f τ = deriv (f ∘ UpperHalfPlane.ofComplex) τ := by
  have hF : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  rw [dUpperHalfPlane_def, deriv_xSlice_of_differentiableOn hF τ τ.re,
    deriv_ySlice_of_differentiableOn hF τ τ.im_pos, coe_re_add_im_mul_I]
  linear_combination -(2 : ℂ)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) τ * I_sq

/-- Multiplication of a `C¹` function by a holomorphic factor commutes with `∂ / ∂τ̄`. -/
theorem dbarUpperHalfPlane_mul_of_holomorphic {h f : ℍ → ℂ}
    (hh : IsHolomorphicOnUpperHalfPlane h) (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane (h * f) τ = h τ * dbarUpperHalfPlane f τ := by
  rw [dbarUpperHalfPlane_mul hh.isC1 hf τ, dbarUpperHalfPlane_eq_zero_of_holomorphic hh τ,
    zero_mul, zero_add]

/-- The shadow operator `ξ_k` annihilates every holomorphic function on `ℍ`. -/
theorem xiOperator_eq_zero_of_holomorphic (k : ℤ) {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) : xiOperator k f τ = 0 := by
  rw [xiOperator_def, dbarUpperHalfPlane_eq_zero_of_holomorphic hf τ, star_zero, mul_zero]

/-- Every holomorphic function on `ℍ` is harmonic under `hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_eq_zero_of_holomorphic {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) : hyperbolicLaplacian f τ = 0 := by
  have hF : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  have hF' : DifferentiableOn ℂ (deriv (f ∘ UpperHalfPlane.ofComplex)) {w : ℂ | 0 < w.im} :=
    hF.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hx1 : deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) =
      fun x : ℝ ↦ deriv (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I) :=
    funext (deriv_xSlice_of_differentiableOn hF τ)
  have hy1 :
      deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im]
        fun y : ℝ ↦ I * deriv (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I) := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy
    exact deriv_ySlice_of_differentiableOn hF τ hy
  have hy2 :
      deriv (fun y : ℝ ↦ I * deriv (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I))
        τ.im = -deriv (deriv (f ∘ UpperHalfPlane.ofComplex)) τ := by
    have hd : HasDerivAt (deriv (f ∘ UpperHalfPlane.ofComplex))
        (deriv (deriv (f ∘ UpperHalfPlane.ofComplex)) ((τ.re : ℂ) + (τ.im : ℂ) * I))
        ((τ.re : ℂ) + (τ.im : ℂ) * I) :=
      (hF'.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (by simp [τ.im_pos]))).hasDerivAt
    have hcomp := hasDerivAt_comp_real (γ := fun y : ℝ ↦ (τ.re : ℂ) + (y : ℂ) * I)
      hd (hasDerivAt_vert τ.re τ.im)
    rw [(hcomp.const_mul I).deriv, coe_re_add_im_mul_I]
    linear_combination deriv (deriv (f ∘ UpperHalfPlane.ofComplex)) τ * I_sq
  rw [hyperbolicLaplacian_def, hx1, deriv_xSlice_of_differentiableOn hF' τ τ.re,
    coe_re_add_im_mul_I, hy1.deriv_eq, hy2, add_neg_cancel, mul_zero]

/-- Every holomorphic function on `ℍ` is annihilated by the weight-`k` Laplacian `Δ_k`. -/
theorem weightLaplacian_eq_zero_of_holomorphic (k : ℤ) {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) : weightLaplacian k f τ = 0 := by
  rw [weightLaplacian_def, hyperbolicLaplacian_eq_zero_of_holomorphic hf τ,
    dbarUpperHalfPlane_eq_zero_of_holomorphic hf τ, mul_zero, add_zero]

/-- Explicit `∂ / ∂τ̄` of integer powers of `Im τ`: `∂(y^n)/∂τ̄ = (i n / 2) y^(n - 1)`. -/
theorem dbarUpperHalfPlane_im_zpow (n : ℤ) (τ : ℍ) :
    dbarUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ n) τ =
      (2 : ℂ)⁻¹ * I * (n : ℂ) * (τ.im : ℂ) ^ (n - 1) := by
  have hx : (fun x : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ n) ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) = fun _ : ℝ ↦ (τ.im : ℂ) ^ n := by
    ext x
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (τ.im : ℂ) * I).im by simp [τ.im_pos])]
  have hy_ev : (fun y : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ n) ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im] fun y : ℝ ↦ (y : ℂ) ^ n := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((τ.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy])]
  have hy_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (τ.im : ℂ) ^ (n - 1)) τ.im := by
    simpa using hasDerivAt_comp_real (γ := fun y : ℝ ↦ (y : ℂ))
      (hasDerivAt_zpow n (τ.im : ℂ) (Or.inl (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')))
      (Complex.ofRealCLM.hasDerivAt (x := τ.im))
  rw [dbarUpperHalfPlane_def, hx, deriv_const, zero_add, hy_ev.deriv_eq, hy_d.deriv]; ring

/-- `∂(Im τ) / ∂τ̄ = i / 2`. -/
theorem dbarUpperHalfPlane_im (τ : ℍ) :
    dbarUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ)) τ = (2 : ℂ)⁻¹ * I := by
  simpa using dbarUpperHalfPlane_im_zpow 1 τ

/-- The shadow of `τ ↦ (Im τ)^(1 - k)` under `ξ_k` is the constant `1 - k`. -/
theorem xiOperator_im_zpow (k : ℤ) (τ : ℍ) :
    xiOperator k (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) τ = (1 - k : ℂ) := by
  have hy : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  rw [xiOperator_def, dbarUpperHalfPlane_im_zpow (1 - k) τ]
  have hstar : star ((2 : ℂ)⁻¹ * I * ((1 - k : ℤ) : ℂ) * (τ.im : ℂ) ^ (1 - k - 1)) =
      -(2 : ℂ)⁻¹ * I * ((1 - k : ℤ) : ℂ) * (τ.im : ℂ) ^ (-k) := by
    rw [show (1 - k - 1 : ℤ) = -k by ring]
    simp only [Complex.star_def, map_mul, map_inv₀, map_zpow₀, map_intCast, conj_ofReal, conj_I,
      map_ofNat]; ring
  rw [hstar]
  have hpow : (τ.im : ℂ) ^ k * (τ.im : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hy, add_neg_cancel, zpow_zero]
  push_cast
  linear_combination (-(1 - (k : ℂ)) * (τ.im : ℂ) ^ k * (τ.im : ℂ) ^ (-k)) * I_sq +
    (1 - (k : ℂ)) * hpow

/-- For every weight `k ∈ ℤ`, the function `τ ↦ (Im τ)^(1 - k)` is `Δ_k`-harmonic. -/
theorem weightLaplacian_im_zpow (k : ℤ) (τ : ℍ) :
    weightLaplacian k (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) τ = 0 := by
  have hy : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hcpow : (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) =
      fun z : ℍ ↦ (z.im : ℂ) ^ (((1 - k : ℤ) : ℂ)) := by
    ext z; exact (Complex.cpow_intCast (z.im : ℂ) (1 - k)).symm
  rw [weightLaplacian_def, hcpow, hyperbolicLaplacian_im_cpow, ← hcpow,
    dbarUpperHalfPlane_im_zpow (1 - k) τ]
  have hpow : (τ.im : ℂ) * (τ.im : ℂ) ^ (1 - k - 1) = (τ.im : ℂ) ^ (1 - k) := by
    rw [← zpow_one_add₀ hy]; congr 1; ring
  rw [Complex.cpow_intCast (τ.im : ℂ) (1 - k)]; push_cast
  linear_combination ((k : ℂ) * (1 - (k : ℂ)) * (τ.im : ℂ) * (τ.im : ℂ) ^ (1 - k - 1)) * I_sq -
    (k : ℂ) * (1 - (k : ℂ)) * hpow

/-- Weight-`0` harmonicity of `τ ↦ Im τ`. -/
theorem weightLaplacian_im_zero (τ : ℍ) :
    weightLaplacian 0 (fun z : ℍ ↦ (z.im : ℂ)) τ = 0 := by
  simpa using weightLaplacian_im_zpow 0 τ

/-- Weight-`2` harmonicity of `τ ↦ (Im τ)⁻¹` (the non-holomorphic correction term of `E₂*`). -/
theorem weightLaplacian_inv_im_two (τ : ℍ) :
    weightLaplacian 2 (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) τ = 0 := by
  simpa using weightLaplacian_im_zpow 2 τ

/-- Negative witness: `τ ↦ Im τ` is not holomorphic on `ℍ`. -/
theorem not_isHolomorphicOnUpperHalfPlane_im :
    ¬ IsHolomorphicOnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ)) := by
  intro h
  have h0 := dbarUpperHalfPlane_eq_zero_of_holomorphic h UpperHalfPlane.I
  rw [dbarUpperHalfPlane_im] at h0
  exact mul_ne_zero (inv_ne_zero two_ne_zero) I_ne_zero h0

/-! ### 2. Linear Exponential Cusp Growth and Harmonic Weak Maass Forms -/

/-- A function `f : ℍ → ℂ` has at most linear exponential growth at `i∞` if
`τ ↦ exp(-C * Im τ) * f τ` is bounded as `Im τ → ∞` for some `C : ℝ`. -/
def HasLinearExponentialGrowthAtImInfty (f : ℍ → ℂ) : Prop :=
  ∃ C : ℝ, UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ (Real.exp (-C * τ.im) : ℂ) * f τ)

/-- A function `F : ℍ → ℂ` has at most linear exponential growth at every cusp of `Γ ≤ SL(2, ℤ)`
in weight `k` if `F ∣[k] g` has linear exponential growth at `i∞` whenever `g • ∞` is a cusp of
`Γ.map (mapGL ℝ)`. -/
def HasLinearExponentialGrowthAtCusps (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) : Prop :=
  ∀ {c : OnePoint ℝ}, IsCusp c (Γ.map (mapGL ℝ)) →
    ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
      HasLinearExponentialGrowthAtImInfty (F ∣[k] g)

/-- A weight-`k` *harmonic weak Maass form* for `Γ ≤ SL(2, ℤ)` is a real `C²` function
`F : ℍ → ℂ` that is weight-`k` slash-invariant under `Γ`, annihilated by the weight-`k`
hyperbolic Laplacian `Δ_k`, and of at most linear exponential growth at every cusp of `Γ`. -/
def IsHarmonicWeakMaassForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) : Prop :=
  IsC2OnUpperHalfPlane F ∧
    (∀ γ ∈ Γ, F ∣[k] γ = F) ∧
    (∀ τ : ℍ, weightLaplacian k F τ = 0) ∧
    HasLinearExponentialGrowthAtCusps Γ k F

theorem hasLinearExponentialGrowthAtImInfty_iff (f : ℍ → ℂ) :
    HasLinearExponentialGrowthAtImInfty f ↔
      ∃ C : ℝ, UpperHalfPlane.IsBoundedAtImInfty
        (fun τ : ℍ ↦ (Real.exp (-C * τ.im) : ℂ) * f τ) := Iff.rfl

theorem hasLinearExponentialGrowthAtCusps_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) :
    HasLinearExponentialGrowthAtCusps Γ k F ↔
      ∀ {c : OnePoint ℝ}, IsCusp c (Γ.map (mapGL ℝ)) →
        ∀ g : GL (Fin 2) ℝ, g • (OnePoint.infty : OnePoint ℝ) = c →
          HasLinearExponentialGrowthAtImInfty (F ∣[k] g) := Iff.rfl

theorem isHarmonicWeakMaassForm_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) :
    IsHarmonicWeakMaassForm Γ k F ↔
      IsC2OnUpperHalfPlane F ∧ (∀ γ ∈ Γ, F ∣[k] γ = F) ∧
        (∀ τ : ℍ, weightLaplacian k F τ = 0) ∧ HasLinearExponentialGrowthAtCusps Γ k F := Iff.rfl

/-- Every function bounded at `i∞` has at most linear exponential growth at `i∞`. -/
theorem hasLinearExponentialGrowthAtImInfty_of_isBoundedAtImInfty {f : ℍ → ℂ}
    (hf : UpperHalfPlane.IsBoundedAtImInfty f) : HasLinearExponentialGrowthAtImInfty f :=
  ⟨0, by simpa using hf⟩

theorem hasLinearExponentialGrowthAtImInfty_zero :
    HasLinearExponentialGrowthAtImInfty (0 : ℍ → ℂ) :=
  hasLinearExponentialGrowthAtImInfty_of_isBoundedAtImInfty
    UpperHalfPlane.zero_form_isBoundedAtImInfty

private lemma isBoundedAtImInfty_exp_mul_mono {f : ℍ → ℂ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (hf : UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ (Real.exp (-C₁ * τ.im) : ℂ) * f τ)) :
    UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ (Real.exp (-C₂ * τ.im) : ℂ) * f τ) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf ⊢
  obtain ⟨M, A, hMA⟩ := hf
  refine ⟨M, A, fun τ hτ ↦ ?_⟩
  have hexp : Real.exp (-C₂ * τ.im) ≤ Real.exp (-C₁ * τ.im) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hC) τ.im_pos.le)
  have h1 : ‖(Real.exp (-C₂ * τ.im) : ℂ) * f τ‖ ≤ ‖(Real.exp (-C₁ * τ.im) : ℂ) * f τ‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  exact h1.trans (hMA τ hτ)

theorem HasLinearExponentialGrowthAtImInfty.add {f g : ℍ → ℂ}
    (hf : HasLinearExponentialGrowthAtImInfty f) (hg : HasLinearExponentialGrowthAtImInfty g) :
    HasLinearExponentialGrowthAtImInfty (f + g) := by
  obtain ⟨C₁, h₁⟩ := hf; obtain ⟨C₂, h₂⟩ := hg
  refine ⟨max C₁ C₂, ?_⟩
  have heq : (fun τ : ℍ ↦ (Real.exp (-max C₁ C₂ * τ.im) : ℂ) * (f + g) τ) =
      (fun τ : ℍ ↦ (Real.exp (-max C₁ C₂ * τ.im) : ℂ) * f τ) +
      (fun τ : ℍ ↦ (Real.exp (-max C₁ C₂ * τ.im) : ℂ) * g τ) := by
    ext τ; simp [Pi.add_apply, mul_add]
  rw [heq]
  exact (isBoundedAtImInfty_exp_mul_mono (le_max_left C₁ C₂) h₁).add
    (isBoundedAtImInfty_exp_mul_mono (le_max_right C₁ C₂) h₂)

theorem HasLinearExponentialGrowthAtImInfty.smul (c : ℂ) {f : ℍ → ℂ}
    (hf : HasLinearExponentialGrowthAtImInfty f) :
    HasLinearExponentialGrowthAtImInfty (c • f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have heq : (fun τ : ℍ ↦ (Real.exp (-C * τ.im) : ℂ) * (c • f) τ) =
      c • (fun τ : ℍ ↦ (Real.exp (-C * τ.im) : ℂ) * f τ) := by
    ext τ; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]; exact hC.const_smul_left c

theorem hasLinearExponentialGrowthAtCusps_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    HasLinearExponentialGrowthAtCusps Γ k 0 := fun _ g _ ↦ by
  rw [SlashAction.zero_slash]; exact hasLinearExponentialGrowthAtImInfty_zero

theorem HasLinearExponentialGrowthAtCusps.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
    (hF : HasLinearExponentialGrowthAtCusps Γ k F) (hG : HasLinearExponentialGrowthAtCusps Γ k G) :
    HasLinearExponentialGrowthAtCusps Γ k (F + G) := fun hc g hg ↦ by
  rw [SlashAction.add_slash]; exact (hF hc g hg).add (hG hc g hg)

theorem HasLinearExponentialGrowthAtCusps.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {F : ℍ → ℂ}
    (hF : HasLinearExponentialGrowthAtCusps Γ k F) :
    HasLinearExponentialGrowthAtCusps Γ k (c • F) := fun hx g hg ↦ by
  rw [ModularForm.smul_slash]; exact (hF hx g hg).smul (UpperHalfPlane.σ g c)

theorem HasLinearExponentialGrowthAtCusps.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂)
    {k : ℤ} {F : ℍ → ℂ} (hF : HasLinearExponentialGrowthAtCusps Γ₂ k F) :
    HasLinearExponentialGrowthAtCusps Γ₁ k F :=
  fun hc g hg ↦ hF (hc.mono (Subgroup.map_mono h)) g hg

/-- On a finite-index subgroup `Γ ≤ SL(2, ℤ)`, cusp growth implies linear exponential growth of
`F ∣[k] γ` at `i∞` for every `γ ∈ SL(2, ℤ)`. -/
theorem HasLinearExponentialGrowthAtCusps.slash_SL2Z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} {F : ℍ → ℂ} (hF : HasLinearExponentialGrowthAtCusps Γ k F) (γ : SL(2, ℤ)) :
    HasLinearExponentialGrowthAtImInfty (F ∣[k] γ) := by
  have hcusp : IsCusp (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) (Γ.map (mapGL ℝ)) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (𝒢 := Γ.map (mapGL ℝ))).mpr
      (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩)
  exact hF hcusp (mapGL ℝ γ) rfl

/-- Every Mathlib `ModularForm` has at most linear exponential growth at all cusps. -/
theorem hasLinearExponentialGrowthAtCusps_of_modularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) : HasLinearExponentialGrowthAtCusps Γ k f :=
  fun hc g hg ↦ hasLinearExponentialGrowthAtImInfty_of_isBoundedAtImInfty (f.bdd_at_cusps' hc g hg)

/-- The zero function is a harmonic weak Maass form of every weight `k` and level `Γ`. -/
theorem isHarmonicWeakMaassForm_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    IsHarmonicWeakMaassForm Γ k 0 :=
  ⟨(isC2OnUpperHalfPlane_iff _).mpr contDiffOn_const, fun _ _ ↦ SlashAction.zero_slash _ _,
    fun τ ↦ weightLaplacian_zero k τ, hasLinearExponentialGrowthAtCusps_zero Γ k⟩

/-- Closure of harmonic weak Maass forms under addition. -/
theorem IsHarmonicWeakMaassForm.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
    (hF : IsHarmonicWeakMaassForm Γ k F) (hG : IsHarmonicWeakMaassForm Γ k G) :
    IsHarmonicWeakMaassForm Γ k (F + G) :=
  ⟨(isC2OnUpperHalfPlane_iff _).mpr
      (ContDiffOn.add ((isC2OnUpperHalfPlane_iff F).mp hF.1)
        ((isC2OnUpperHalfPlane_iff G).mp hG.1)),
    fun γ hγ ↦ by rw [SlashAction.add_slash, hF.2.1 γ hγ, hG.2.1 γ hγ],
    fun τ ↦ by rw [weightLaplacian_add k hF.1 hG.1 τ, hF.2.2.1 τ, hG.2.2.1 τ, add_zero],
    HasLinearExponentialGrowthAtCusps.add hF.2.2.2 hG.2.2.2⟩

/-- Closure of harmonic weak Maass forms under `ℂ`-scalar multiplication. -/
theorem IsHarmonicWeakMaassForm.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {F : ℍ → ℂ}
    (hF : IsHarmonicWeakMaassForm Γ k F) : IsHarmonicWeakMaassForm Γ k (c • F) :=
  ⟨(isC2OnUpperHalfPlane_iff _).mpr
      (contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff F).mp hF.1)),
    fun γ hγ ↦ by rw [SL_smul_slash, hF.2.1 γ hγ],
    fun τ ↦ by rw [weightLaplacian_smul k c hF.1 τ, hF.2.2.1 τ, mul_zero],
    HasLinearExponentialGrowthAtCusps.smul c hF.2.2.2⟩

theorem IsHarmonicWeakMaassForm.neg {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : IsHarmonicWeakMaassForm Γ k F) : IsHarmonicWeakMaassForm Γ k (-F) := by
  simpa using hF.smul (-1 : ℂ)

theorem IsHarmonicWeakMaassForm.sub {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
    (hF : IsHarmonicWeakMaassForm Γ k F) (hG : IsHarmonicWeakMaassForm Γ k G) :
    IsHarmonicWeakMaassForm Γ k (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

/-- Subgroup monotonicity for harmonic weak Maass forms. -/
theorem IsHarmonicWeakMaassForm.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) {k : ℤ}
    {F : ℍ → ℂ} (hF : IsHarmonicWeakMaassForm Γ₂ k F) : IsHarmonicWeakMaassForm Γ₁ k F :=
  ⟨hF.1, fun γ hγ ↦ hF.2.1 γ (h hγ), hF.2.2.1, HasLinearExponentialGrowthAtCusps.mono h hF.2.2.2⟩

/-- Every holomorphic `ModularForm` of weight `k` for `Γ` is a weight-`k` harmonic weak Maass
form for `Γ`. -/
theorem isHarmonicWeakMaassForm_of_modularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) : IsHarmonicWeakMaassForm Γ k f :=
  ⟨(show IsHolomorphicOnUpperHalfPlane f from f.holo').isC2,
    fun γ hγ ↦ f.slash_action_eq' (mapGL ℝ γ) ⟨γ, hγ, rfl⟩,
    fun τ ↦ weightLaplacian_eq_zero_of_holomorphic k f.holo' τ,
    hasLinearExponentialGrowthAtCusps_of_modularForm f⟩

private lemma isC2OnUpperHalfPlane_im_zpow (n : ℤ) :
    IsC2OnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ n) := by
  rw [isC2OnUpperHalfPlane_iff]
  have hcongr : Set.EqOn ((fun z : ℍ ↦ (z.im : ℂ) ^ n) ∘ UpperHalfPlane.ofComplex)
      (fun w : ℂ ↦ ((w.im ^ n : ℝ) : ℂ)) {w : ℂ | 0 < w.im} := fun w hw ↦ by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have him : ContDiffOn ℝ 2 (fun w : ℂ ↦ w.im) {w : ℂ | 0 < w.im} :=
    Complex.imCLM.contDiff.contDiffOn
  have hreal : ContDiffOn ℝ 2 (fun w : ℂ ↦ w.im ^ n) {w : ℂ | 0 < w.im} := by
    cases n with
    | ofNat m => simpa using him.pow m
    | negSucc m =>
      simp only [zpow_negSucc]
      exact (him.pow (m + 1)).inv fun w hw ↦ pow_ne_zero _ (ne_of_gt hw)
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).congr hcongr

/-- Positive non-holomorphic witness on `⊥`: `τ ↦ (Im τ)^(1 - k)` is a weight-`k` harmonic weak
Maass form for `⊥`. See `isHarmonicWeakMaassForm_zpowers_T_im_zpow` and
`isHarmonicWeakMaassForm_E2Star` for non-vacuous witnesses with active cusps. -/
theorem isHarmonicWeakMaassForm_bot_im_zpow (k : ℤ) :
    IsHarmonicWeakMaassForm ⊥ k (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) := by
  refine ⟨isC2OnUpperHalfPlane_im_zpow (1 - k), fun γ hγ ↦ ?_, weightLaplacian_im_zpow k, ?_⟩
  · rw [Subgroup.mem_bot.mp hγ, SlashAction.slash_one]
  · intro c hc
    obtain ⟨p, ⟨γ, hγ, rfl⟩, hpar, -⟩ := hc
    rw [Subgroup.mem_bot.mp hγ, map_one] at hpar
    exact False.elim (hpar.1 ⟨1, by simp⟩)

private lemma im_smul_of_lowerLeft_zero (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0) (τ : ℍ) :
    (g • τ).im = |g.det.val| * τ.im / (g 1 1) ^ 2 := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  have hden : UpperHalfPlane.denom g τ = (g 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom, hg]
  rw [hden, Complex.normSq_ofReal, sq]

private lemma hasLinearExponentialGrowthAtImInfty_im_zpow (n : ℤ) :
    HasLinearExponentialGrowthAtImInfty (fun z : ℍ ↦ (z.im : ℂ) ^ n) := by
  cases n with
  | ofNat m =>
    refine ⟨(m : ℝ), ?_⟩
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨(m.factorial : ℝ), 1, fun τ hτ ↦ ?_⟩
    have hτpos : 0 < τ.im := lt_of_lt_of_le zero_lt_one hτ
    have hpow : τ.im ^ m ≤ (m.factorial : ℝ) * Real.exp ((m : ℝ) * τ.im) := by
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : τ.im ^ (m' + 1) / ((m' + 1).factorial : ℝ) ≤ Real.exp τ.im :=
          Real.pow_div_factorial_le_exp τ.im hτpos.le (m' + 1)
        have hm1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
        have h2 : Real.exp τ.im ≤ Real.exp (((m' + 1 : ℕ) : ℝ) * τ.im) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hfac : (0 : ℝ) < (m' + 1).factorial := by positivity
        calc τ.im ^ (m' + 1) = ((m' + 1).factorial : ℝ) * (τ.im ^ (m' + 1) /
              ((m' + 1).factorial : ℝ)) := by field_simp
          _ ≤ ((m' + 1).factorial : ℝ) * Real.exp τ.im := mul_le_mul_of_nonneg_left h1 hfac.le
          _ ≤ ((m' + 1).factorial : ℝ) * Real.exp (((m' + 1 : ℕ) : ℝ) * τ.im) :=
            mul_le_mul_of_nonneg_left h2 hfac.le
    simp only [Int.ofNat_eq_natCast, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, zpow_natCast, norm_pow,
      Real.norm_of_nonneg hτpos.le]
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-(m : ℝ) * τ.im)).le
    have hexp : Real.exp (-(m : ℝ) * τ.im) * Real.exp ((m : ℝ) * τ.im) = 1 := by
      rw [← Real.exp_add, show -(m : ℝ) * τ.im + (m : ℝ) * τ.im = 0 by ring, Real.exp_zero]
    linarith [show Real.exp (-(m : ℝ) * τ.im) * ((m.factorial : ℝ) * Real.exp ((m : ℝ) * τ.im)) =
        (m.factorial : ℝ) by rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, hexp, mul_one]]
  | negSucc m =>
    refine ⟨0, ?_⟩
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨1, 1, fun τ hτ ↦ ?_⟩
    simp only [neg_zero, zero_mul, Real.exp_zero, ofReal_one, one_mul, zpow_negSucc, norm_inv,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le zero_lt_one hτ).le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hτ)

private lemma mapGL_coe_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ i j : ℝ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mapGL_T_zpow_matrix (m : ℤ) :
    ((mapGL ℝ (ModularGroup.T ^ m) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (m : ℝ); 0, 1] := by
  ext i j
  rw [mapGL_coe_entry, ModularGroup.coe_T_zpow m]
  fin_cases i <;> fin_cases j <;> simp

private lemma mapGL_T_matrix :
    ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
  simpa using mapGL_T_zpow_matrix 1

private lemma isCusp_zpowers_T_iff {c : OnePoint ℝ} :
    IsCusp c ((Subgroup.zpowers ModularGroup.T).map (mapGL ℝ)) ↔ c = OnePoint.infty := by
  constructor
  · rintro ⟨_, ⟨γ, ⟨m, rfl⟩, rfl⟩, hpar, hc⟩
    have hm : m ≠ 0 := by
      rintro rfl
      change ((mapGL ℝ (ModularGroup.T ^ (0 : ℤ))) : GL (Fin 2) ℝ).IsParabolic at hpar
      rw [zpow_zero, map_one] at hpar
      exact hpar.1 ⟨1, by simp⟩
    cases c with
    | infty => rfl
    | coe x =>
      have hfix : (mapGL ℝ (ModularGroup.T ^ m)) • (x : OnePoint ℝ) =
          ((x + m : ℝ) : OnePoint ℝ) := by
        rw [OnePoint.smul_some_eq_ite, mapGL_T_zpow_matrix m]
        simp
      rw [hfix] at hc
      have hxm : x + (m : ℝ) = x := OnePoint.coe_eq_coe.mp hc
      exact absurd (Int.cast_eq_zero.mp (by linarith : (m : ℝ) = 0)) hm
  · rintro rfl
    refine ⟨mapGL ℝ ModularGroup.T, ⟨ModularGroup.T, Subgroup.mem_zpowers _, rfl⟩, ?_, ?_⟩
    · refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
      · have h01 := congrFun (congrFun ha 0) 1
        rw [mapGL_T_matrix] at h01
        simp at h01
      · change Matrix.discr ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 0
        rw [mapGL_T_matrix, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
        norm_num
    · rw [OnePoint.smul_infty_eq_self_iff, mapGL_T_matrix]; rfl

/-- Non-vacuous non-holomorphic harmonic weak Maass form witness: on the parabolic subgroup
`Γ_∞ = ⟨T⟩ ≤ SL(2, ℤ)` (where `∞` is a genuine cusp), `τ ↦ (Im τ)^(1 - k)` is a weight-`k`
harmonic weak Maass form with active cusp growth proved at `∞`. -/
theorem isHarmonicWeakMaassForm_zpowers_T_im_zpow (k : ℤ) :
    IsHarmonicWeakMaassForm (Subgroup.zpowers ModularGroup.T) k (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) ∧
      IsCusp OnePoint.infty ((Subgroup.zpowers ModularGroup.T).map (mapGL ℝ)) := by
  refine ⟨⟨isC2OnUpperHalfPlane_im_zpow (1 - k), fun γ hγ ↦ ?_, weightLaplacian_im_zpow k, ?_⟩,
    isCusp_zpowers_T_iff.mpr rfl⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    ext τ
    have hden : UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ m)) τ = 1 := by
      rw [UpperHalfPlane.denom, mapGL_T_zpow_matrix m]; simp
    rw [SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul]
    change (((m : ℝ) +ᵥ τ).im : ℂ) ^ (1 - k) *
      UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ m)) τ ^ (-k) = _
    rw [hden]; simp
  · intro c hc g hg
    rw [isCusp_zpowers_T_iff] at hc; subst hc
    have hg10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hg
    have hg11 : g 1 1 ≠ 0 := by
      intro h0
      have hdet := g.det_ne_zero
      rw [Matrix.det_fin_two, hg10, h0] at hdet
      exact hdet (by ring)
    set C : ℂ := ((|g.det.val| / (g 1 1) ^ 2 : ℝ) : ℂ) ^ (1 - k) *
      ((g 1 1 : ℂ) ^ (-k) * ((|g.det.val| : ℝ) : ℂ) ^ (k - 1))
    have hEq : ((fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) ∣[k] g) =
        C • (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - k)) := by
      ext τ
      have hden : UpperHalfPlane.denom g τ = (g 1 1 : ℂ) := by
        simp [UpperHalfPlane.denom, hg10]
      rw [ModularForm.slash_apply, hden, im_smul_of_lowerLeft_zero g hg10]
      have hsig : UpperHalfPlane.σ g (((|g.det.val| * τ.im / (g 1 1) ^ 2 : ℝ) : ℂ) ^ (1 - k)) =
          (((|g.det.val| * τ.im / (g 1 1) ^ 2 : ℝ) : ℂ) ^ (1 - k)) := by
        rw [map_zpow₀, UpperHalfPlane.σ_ofReal]
      rw [hsig]
      have hmul : (((|g.det.val| * τ.im / (g 1 1) ^ 2 : ℝ) : ℂ)) =
          (((|g.det.val| / (g 1 1) ^ 2 : ℝ) : ℂ)) * (τ.im : ℂ) := by
        push_cast; ring
      rw [hmul, mul_zpow]
      simp only [C, Pi.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    exact (hasLinearExponentialGrowthAtImInfty_im_zpow (1 - k)).smul C

private lemma inv_im_slash_SL (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] γ) τ =
      ((τ.im : ℂ))⁻¹ - (2 * I) * ((γ 1 0 : ℂ) / UpperHalfPlane.denom (mapGL ℝ γ) τ) := by
  have hden : UpperHalfPlane.denom (mapGL ℝ γ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have him_smul : (γ • τ).im = τ.im / Complex.normSq (UpperHalfPlane.denom (mapGL ℝ γ) τ) := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (mapGL ℝ γ) τ
    have hdet : |(mapGL ℝ γ).det.val| = 1 := by simp
    change ((mapGL ℝ γ) • τ).im = _
    simpa [hdet] using h1
  have hnormSq : (Complex.normSq (UpperHalfPlane.denom (mapGL ℝ γ) τ) : ℂ) =
      UpperHalfPlane.denom (mapGL ℝ γ) τ * (starRingEnd ℂ) (UpperHalfPlane.denom (mapGL ℝ γ) τ) :=
    (Complex.mul_conj (UpperHalfPlane.denom (mapGL ℝ γ) τ)).symm
  rw [SL_slash_apply]
  change ((γ • τ).im : ℂ)⁻¹ * (UpperHalfPlane.denom (mapGL ℝ γ) τ) ^ (-(2 : ℤ)) = _
  rw [him_smul, Complex.ofReal_div, inv_div, hnormSq, _root_.zpow_neg, zpow_two]
  have hconj : (starRingEnd ℂ) (UpperHalfPlane.denom (mapGL ℝ γ) τ) =
      UpperHalfPlane.denom (mapGL ℝ γ) τ - 2 * I * (γ 1 0 : ℂ) * (τ.im : ℂ) := by
    rw [UpperHalfPlane.denom, mapGL_coe_entry γ 1 0, mapGL_coe_entry γ 1 1]
    simp only [map_add, map_mul, map_intCast, Complex.ofReal_intCast]
    have hτ : (starRingEnd ℂ) (τ : ℂ) = (τ : ℂ) - 2 * I * (τ.im : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hτ]; ring
  rw [hconj]; field_simp [hden, him]

/-- Ramanujan's non-holomorphic completed weight-`2` Eisenstein series
`E₂*(τ) = E₂(τ) - 3 / (π Im τ)`. -/
@[expose] noncomputable def E2Star (τ : ℍ) : ℂ :=
  EisensteinSeries.E2 τ - (3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹

theorem E2Star_def :
    E2Star = fun τ : ℍ ↦ EisensteinSeries.E2 τ - (3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹ := rfl

@[simp, grind =]
theorem E2Star_apply (τ : ℍ) :
    E2Star τ = EisensteinSeries.E2 τ - (3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹ := rfl

/-- Weight-`2` modularity of `E₂*` under the full modular group `SL(2, ℤ)`. -/
theorem E2Star_slash_SL (γ : SL(2, ℤ)) : E2Star ∣[(2 : ℤ)] γ = E2Star := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzeta : (1 / (2 * riemannZeta 2) : ℂ) = 3 / (Real.pi : ℂ) ^ 2 := by
    rw [riemannZeta_two]; field_simp; ring
  have hE2Star : E2Star = EisensteinSeries.E2 - (3 / (Real.pi : ℂ)) •
      (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by ext τ; simp [E2Star_apply]
  rw [hE2Star, SlashAction.sub_slash, SL_smul_slash, EisensteinSeries.E2_slash_action, hzeta]
  ext τ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_im_slash_SL, EisensteinSeries.D2]
  have hden : UpperHalfPlane.denom (mapGL ℝ γ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  change EisensteinSeries.E2 τ -
      3 / (Real.pi : ℂ) ^ 2 * (2 * Real.pi * I * (γ 1 0 : ℂ) /
        UpperHalfPlane.denom (mapGL ℝ γ) τ) -
      3 / (Real.pi : ℂ) * (((τ.im : ℂ))⁻¹ -
        2 * I * ((γ 1 0 : ℂ) / UpperHalfPlane.denom (mapGL ℝ γ) τ)) = _
  field_simp [hpi, hden]; ring

/-- `E₂*` is a genuine non-holomorphic weight-`2` harmonic weak Maass form for the full modular
group `SL(2, ℤ)` (with active cusp growth at every cusp of `SL(2, ℤ)`). -/
theorem isHarmonicWeakMaassForm_E2Star : IsHarmonicWeakMaassForm ⊤ 2 E2Star := by
  have hinv_c2 : IsC2OnUpperHalfPlane (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by
    simpa [_root_.zpow_neg_one] using isC2OnUpperHalfPlane_im_zpow (-1)
  have hE2_c2 : IsC2OnUpperHalfPlane EisensteinSeries.E2 :=
    (show IsHolomorphicOnUpperHalfPlane EisensteinSeries.E2 from E2_mdifferentiable).isC2
  have hE2Star : E2Star = EisensteinSeries.E2 - (3 / (Real.pi : ℂ)) •
      (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by ext τ; simp [E2Star_apply]
  refine ⟨?_, fun γ _ ↦ E2Star_slash_SL γ, fun τ ↦ ?_, ?_⟩
  · rw [hE2Star]
    exact (isC2OnUpperHalfPlane_iff _).mpr <| ((isC2OnUpperHalfPlane_iff _).mp hE2_c2).sub
      (contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff _).mp hinv_c2))
  · rw [hE2Star, weightLaplacian_sub 2 hE2_c2 ((isC2OnUpperHalfPlane_iff _).mpr
        (contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff _).mp hinv_c2))) τ,
      weightLaplacian_eq_zero_of_holomorphic 2 E2_mdifferentiable τ,
      weightLaplacian_smul 2 _ hinv_c2 τ, weightLaplacian_inv_im_two τ, mul_zero, sub_zero]
  · intro c hc g hg
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (by rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩)
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    have hE2bdd : UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ∣[(2 : ℤ)] g) :=
      TauCeti.EisensteinSeries.isBoundedAt_E2 hcSL g hg
    have hinv_bdd :
        UpperHalfPlane.IsBoundedAtImInfty ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] g) := by
      have h10 : ((mapGL ℝ γ)⁻¹ * g) 1 0 = 0 := by
        rw [← OnePoint.smul_infty_eq_self_iff, mul_smul, hg, inv_smul_smul]
      have hcomp : ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] g) =
          (((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] (mapGL ℝ γ)) ∣[(2 : ℤ)]
            ((mapGL ℝ γ)⁻¹ * g)) := by rw [← SlashAction.slash_mul, mul_inv_cancel_left]
      rw [hcomp]
      apply UpperHalfPlane.IsBoundedAtImInfty.slash 2 h10
      have heq : ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] (mapGL ℝ γ)) =
          (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) + (-(Real.pi : ℂ)⁻¹) • EisensteinSeries.D2 γ := by
        ext τ
        change ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] γ) τ = _
        simp only [inv_im_slash_SL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        change ((τ.im : ℂ))⁻¹ - 2 * I * ((γ 1 0 : ℂ) / UpperHalfPlane.denom (mapGL ℝ γ) τ) =
          ((τ.im : ℂ))⁻¹ + -(Real.pi : ℂ)⁻¹ *
            (2 * Real.pi * I * (γ 1 0 : ℂ) / UpperHalfPlane.denom (mapGL ℝ γ) τ)
        field_simp [hpi]; ring
      rw [heq]
      have hinv0 : UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by
        rw [UpperHalfPlane.isBoundedAtImInfty_iff]
        refine ⟨1, 1, fun τ hτ ↦ ?_⟩
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le zero_lt_one hτ).le]
        exact inv_le_one_of_one_le₀ hτ
      exact hinv0.add ((TauCeti.EisensteinSeries.isBoundedAtImInfty_D2 γ).const_smul_left _)
    have hsub : E2Star ∣[(2 : ℤ)] g = (EisensteinSeries.E2 ∣[(2 : ℤ)] g) -
        (UpperHalfPlane.σ g (3 / (Real.pi : ℂ))) • ((fun z : ℍ ↦ ((z.im : ℂ))⁻¹) ∣[(2 : ℤ)] g) := by
      rw [hE2Star, SlashAction.sub_slash, ModularForm.smul_slash]
    rw [hsub]
    exact hasLinearExponentialGrowthAtImInfty_of_isBoundedAtImInfty
      (hE2bdd.sub (hinv_bdd.const_smul_left _))

/-- Negative witness: `τ ↦ (τ : ℂ)` is not a weight-`0` harmonic weak Maass form for `SL(2, ℤ)`. -/
theorem not_isHarmonicWeakMaassForm_top_coe :
    ¬ IsHarmonicWeakMaassForm ⊤ 0 (fun τ : ℍ ↦ (τ : ℂ)) := by
  intro h
  have hT := congrFun (h.2.1 ModularGroup.T (Subgroup.mem_top _)) UpperHalfPlane.I
  rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, UpperHalfPlane.modular_T_smul] at hT
  have h1 : (1 : ℂ) + (UpperHalfPlane.I : ℂ) = (UpperHalfPlane.I : ℂ) := by
    simp [UpperHalfPlane.coe_vadd] at hT
  exact one_ne_zero (by linear_combination h1)

/-! ### 3. Regularized Non-Holomorphic Eichler Integrals and Mock Modular Forms -/

/-- The regularized non-holomorphic Eichler integral attached to a dual-weight `2 - k` shadow
function `s : ℍ → ℂ` with constant term `c₀` at `i∞`:
`g(τ) = P_k(c₀, Im τ) - 2^(k - 1) ∫_{0}^{∞} conj(s(τ + i u) - c₀) (2 Im τ + u)^(-k) du`,
where `P_k(c₀, y) = conj(c₀) * log y` if `k = 1` and `conj(c₀) / (1 - k) * y^(1 - k)` if `k ≠ 1`.
This normalization satisfies `ξ_k(g) = s` and vanishes identically when `s = 0, c₀ = 0`. -/
@[expose] noncomputable def nonholomorphicEichlerIntegral (k : ℤ) (s : ℍ → ℂ) (c₀ : ℂ)
    (τ : ℍ) : ℂ :=
  (if k = 1 then star c₀ * (Real.log τ.im : ℂ)
    else (star c₀ / (1 - (k : ℂ))) * (τ.im : ℂ) ^ (1 - k)) -
  (2 : ℂ) ^ (k - 1) * ∫ u : ℝ in Set.Ioi (0 : ℝ),
    star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
      ((2 * τ.im + u : ℝ) : ℂ) ^ (-k)

theorem nonholomorphicEichlerIntegral_def (k : ℤ) (s : ℍ → ℂ) (c₀ : ℂ) (τ : ℍ) :
    nonholomorphicEichlerIntegral k s c₀ τ =
      (if k = 1 then star c₀ * (Real.log τ.im : ℂ)
        else (star c₀ / (1 - (k : ℂ))) * (τ.im : ℂ) ^ (1 - k)) -
      (2 : ℂ) ^ (k - 1) * ∫ u : ℝ in Set.Ioi (0 : ℝ),
        star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k) := rfl

/-- The Eichler integral of the zero shadow with zero constant term vanishes identically. -/
@[simp]
theorem nonholomorphicEichlerIntegral_zero (k : ℤ) (τ : ℍ) :
    nonholomorphicEichlerIntegral k 0 0 τ = 0 := by simp [nonholomorphicEichlerIntegral_def]

/-- For a constant shadow `s = const c₀`, the regularized Eichler integral reduces explicitly to
the elementary non-holomorphic term `P_k(c₀, Im τ)`. -/
theorem nonholomorphicEichlerIntegral_const (k : ℤ) (c₀ : ℂ) (τ : ℍ) :
    nonholomorphicEichlerIntegral k (fun _ ↦ c₀) c₀ τ =
      if k = 1 then star c₀ * (Real.log τ.im : ℂ)
      else (star c₀ / (1 - (k : ℂ))) * (τ.im : ℂ) ^ (1 - k) := by
  simp [nonholomorphicEichlerIntegral_def]

/-- A function `g : ℍ → ℂ` is the canonical non-holomorphic Eichler integral of a dual-weight
`2 - k` holomorphic modular form `s ∈ M_{2 - k}(Γ)` with constant term `c₀` at `i∞` if
`s(τ) → c₀` as `Im τ → ∞`, the tail integrand `conj(s(τ + i u) - c₀) (2 Im τ + u)^(-k)` is
integrable on `(0, ∞)` for every `τ ∈ ℍ`, and `g = nonholomorphicEichlerIntegral k s c₀`. -/
def IsShadowEichlerPair (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)) (c₀ : ℂ) (g : ℍ → ℂ) : Prop :=
  Filter.Tendsto s UpperHalfPlane.atImInfty (𝓝 c₀) ∧
    (∀ τ : ℍ, MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
        ((2 * τ.im + u : ℝ) : ℂ) ^ (-k))
      (Set.Ioi 0)) ∧
    ∀ τ : ℍ, g τ = nonholomorphicEichlerIntegral k s c₀ τ

theorem isShadowEichlerPair_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)) (c₀ : ℂ) (g : ℍ → ℂ) :
    IsShadowEichlerPair Γ k s c₀ g ↔
      Filter.Tendsto s UpperHalfPlane.atImInfty (𝓝 c₀) ∧
        (∀ τ : ℍ, MeasureTheory.IntegrableOn
          (fun u : ℝ ↦ star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
            ((2 * τ.im + u : ℝ) : ℂ) ^ (-k))
          (Set.Ioi 0)) ∧
        ∀ τ : ℍ, g τ = nonholomorphicEichlerIntegral k s c₀ τ := Iff.rfl

theorem isShadowEichlerPair_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    IsShadowEichlerPair Γ k 0 0 0 :=
  ⟨tendsto_const_nhds, fun _ ↦ by simp, fun τ ↦ by simp [nonholomorphicEichlerIntegral_def]⟩

theorem isShadowEichlerPair_const_two (Γ : Subgroup SL(2, ℤ)) (c₀ : ℂ) :
    IsShadowEichlerPair Γ 2
      (ModularForm.mcast (by norm_num : (0 : ℤ) = 2 - 2)
        (ModularForm.const (Γ := Γ.map (mapGL ℝ)) c₀))
      c₀ (fun τ : ℍ ↦ -star c₀ * ((τ.im : ℂ))⁻¹) := by
  have hfun : (⇑(ModularForm.mcast (by norm_num : (0 : ℤ) = 2 - 2)
      (ModularForm.const (Γ := Γ.map (mapGL ℝ)) c₀)) : ℍ → ℂ) = fun _ ↦ c₀ := by
    ext z; simp [ModularForm.mcast_apply]
  refine ⟨by rw [hfun]; exact tendsto_const_nhds, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have hzero : (fun u : ℝ ↦ star ((ModularForm.mcast (by norm_num : (0 : ℤ) = 2 - 2)
        (ModularForm.const (Γ := Γ.map (mapGL ℝ)) c₀))
          (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
        ((2 * τ.im + u : ℝ) : ℂ) ^ (-(2 : ℤ))) = 0 := by
      ext u; simp [ModularForm.mcast_apply]
    rw [hzero]; exact integrableOn_zero
  · rw [hfun, nonholomorphicEichlerIntegral_const]
    have h21 : (2 : ℤ) ≠ 1 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h21),
      show (1 - (2 : ℤ) : ℤ) = -1 by ring, _root_.zpow_neg_one,
      show (1 - ((2 : ℤ) : ℂ)) = -1 by norm_num]; ring

theorem IsShadowEichlerPair.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {s₁ s₂ : ModularForm (Γ.map (mapGL ℝ)) (2 - k)} {c₁ c₂ : ℂ} {g₁ g₂ : ℍ → ℂ}
    (h₁ : IsShadowEichlerPair Γ k s₁ c₁ g₁) (h₂ : IsShadowEichlerPair Γ k s₂ c₂ g₂) :
    IsShadowEichlerPair Γ k (s₁ + s₂) (c₁ + c₂) (g₁ + g₂) := by
  have hsplit : ∀ τ : ℍ,
      (fun u : ℝ ↦ star ((s₁ + s₂) (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) -
        (c₁ + c₂)) * ((2 * τ.im + u : ℝ) : ℂ) ^ (-k)) =
      fun u : ℝ ↦
        star (s₁ (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₁) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k) +
        star (s₂ (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₂) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k) := fun τ ↦ by
    ext u; simp only [add_apply]
    rw [show (s₁ _ + s₂ _) - (c₁ + c₂) = (s₁ _ - c₁) + (s₂ _ - c₂) by ring, star_add, add_mul]
  refine ⟨?_, fun τ ↦ by rw [hsplit]; exact (h₁.2.1 τ).add (h₂.2.1 τ), fun τ ↦ ?_⟩
  · change Filter.Tendsto (fun z : ℍ ↦ s₁ z + s₂ z) UpperHalfPlane.atImInfty (𝓝 (c₁ + c₂))
    exact h₁.1.add h₂.1
  · rw [Pi.add_apply, h₁.2.2 τ, h₂.2.2 τ, nonholomorphicEichlerIntegral_def,
      nonholomorphicEichlerIntegral_def, nonholomorphicEichlerIntegral_def, hsplit τ,
      integral_add (h₁.2.1 τ) (h₂.2.1 τ), star_add]
    split_ifs <;> ring

theorem IsShadowEichlerPair.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (a : ℂ)
    {s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)} {c₀ : ℂ} {g : ℍ → ℂ}
    (h : IsShadowEichlerPair Γ k s c₀ g) :
    IsShadowEichlerPair Γ k (star a • s) (star a * c₀) (a • g) := by
  have hscale : ∀ τ : ℍ,
      (fun u : ℝ ↦
        star ((star a • s) (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - star a * c₀) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k)) =
      fun u : ℝ ↦ a * (star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
        ((2 * τ.im + u : ℝ) : ℂ) ^ (-k)) := fun τ ↦ by
    ext u; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, star_mul', star_star, mul_assoc]
  refine ⟨?_, fun τ ↦ by rw [hscale]; exact (h.2.1 τ).const_mul a, fun τ ↦ ?_⟩
  · change Filter.Tendsto (fun z : ℍ ↦ star a * s z) UpperHalfPlane.atImInfty (𝓝 (star a * c₀))
    exact h.1.const_mul (star a)
  · rw [Pi.smul_apply, smul_eq_mul, h.2.2 τ, nonholomorphicEichlerIntegral_def,
      nonholomorphicEichlerIntegral_def, hscale τ, integral_const_mul, star_mul', star_star]
    split_ifs <;> ring

/-- Restriction of a holomorphic modular form to a subgroup `Γ₁ ≤ Γ₂`. -/
@[expose] def restrictModularForm {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) {k : ℤ}
    (f : ModularForm (Γ₂.map (mapGL ℝ)) k) : ModularForm (Γ₁.map (mapGL ℝ)) k where
  toFun := f
  slash_action_eq' A hA := f.slash_action_eq' A (Subgroup.map_mono hle hA)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (Subgroup.map_mono hle))

@[simp]
theorem restrictModularForm_apply {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) {k : ℤ}
    (f : ModularForm (Γ₂.map (mapGL ℝ)) k) (τ : ℍ) : restrictModularForm hle f τ = f τ := rfl

theorem IsShadowEichlerPair.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) {k : ℤ}
    {s : ModularForm (Γ₂.map (mapGL ℝ)) (2 - k)} {c₀ : ℂ} {g : ℍ → ℂ}
    (h : IsShadowEichlerPair Γ₂ k s c₀ g) :
    IsShadowEichlerPair Γ₁ k (restrictModularForm hle s) c₀ g := h

private lemma slash_T_apply (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] ModularGroup.T) τ = f (ModularGroup.T • τ) := by
  have hden : UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) τ = 1 := by
    rw [UpperHalfPlane.denom, mapGL_T_matrix]; simp
  rw [SL_slash_apply]
  change f (ModularGroup.T • τ) * UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) τ ^ (-k) = _
  rw [hden]; simp

/-- Whenever `T ∈ Γ`, the canonical non-holomorphic Eichler integral of any `Γ`-modular shadow
is `1`-periodic (`g (T • τ) = g τ`). -/
theorem IsShadowEichlerPair.periodic_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {k : ℤ} {s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)} {c₀ : ℂ} {g : ℍ → ℂ}
    (h : IsShadowEichlerPair Γ k s c₀ g) (τ : ℍ) : g (ModularGroup.T • τ) = g τ := by
  rw [h.2.2 (ModularGroup.T • τ), h.2.2 τ, nonholomorphicEichlerIntegral_def,
    nonholomorphicEichlerIntegral_def]
  have him : (ModularGroup.T • τ).im = τ.im := by rw [UpperHalfPlane.modular_T_smul]; simp
  rw [him]
  have hsT : ∀ w : ℍ, s (ModularGroup.T • w) = s w := fun w ↦ by
    have hslash : ((s : ℍ → ℂ) ∣[2 - k] ModularGroup.T) w = s w :=
      congrFun (s.slash_action_eq' (mapGL ℝ ModularGroup.T) ⟨ModularGroup.T, hT, rfl⟩) w
    rwa [slash_T_apply] at hslash
  have hint :
      (∫ u : ℝ in Set.Ioi (0 : ℝ),
        star (s (UpperHalfPlane.ofComplex (((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I)) - c₀) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k)) =
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        star (s (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I)) - c₀) *
          ((2 * τ.im + u : ℝ) : ℂ) ^ (-k) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < τ.im + u := add_pos τ.im_pos hu
    have h1 : 0 < ((τ : ℂ) + (u : ℂ) * I).im := by simpa using hu_pos
    have h2 : 0 < (((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I).im := by
      have : (((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I).im = (ModularGroup.T • τ).im + u := by
        simp
      rw [this, him]; exact hu_pos
    have hpt : UpperHalfPlane.ofComplex (((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I) =
        ModularGroup.T • UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I) := by
      apply UpperHalfPlane.ext
      have hL : (UpperHalfPlane.ofComplex (((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I) : ℂ) =
          ((ModularGroup.T • τ : ℍ) : ℂ) + (u : ℂ) * I :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos h2)
      have hR1 : (UpperHalfPlane.ofComplex ((τ : ℂ) + (u : ℂ) * I) : ℂ) =
          (τ : ℂ) + (u : ℂ) * I :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos h1)
      rw [hL, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, hR1]
      ring
    rw [hpt, hsT]
  rw [hint]

/-- A pair `(f, g)` of functions on `ℍ` is a *mock modular completion* of weight `k` for
`Γ ≤ SL(2, ℤ)` if `f` is holomorphic, `g` is real `C²` and equals the canonical regularized
non-holomorphic Eichler integral of some dual-weight `2 - k` holomorphic modular form
`s ∈ M_{2 - k}(Γ)`, and `f + g` is a weight-`k` harmonic weak Maass form for `Γ`. -/
def IsMockModularCompletion (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f g : ℍ → ℂ) : Prop :=
  IsHolomorphicOnUpperHalfPlane f ∧ IsC2OnUpperHalfPlane g ∧
    IsHarmonicWeakMaassForm Γ k (f + g) ∧
    ∃ (s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)) (c₀ : ℂ), IsShadowEichlerPair Γ k s c₀ g

/-- A function `f : ℍ → ℂ` is a *mock modular form* of weight `k` for `Γ ≤ SL(2, ℤ)` if it
admits a canonical non-holomorphic Eichler-integral completion `g : ℍ → ℂ` attached to a shadow
`s ∈ M_{2 - k}(Γ)` making `f + g` a weight-`k` harmonic weak Maass form for `Γ`. -/
def IsMockModularForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ g : ℍ → ℂ, IsMockModularCompletion Γ k f g

theorem isMockModularCompletion_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f g : ℍ → ℂ) :
    IsMockModularCompletion Γ k f g ↔
      IsHolomorphicOnUpperHalfPlane f ∧ IsC2OnUpperHalfPlane g ∧
        IsHarmonicWeakMaassForm Γ k (f + g) ∧
        ∃ (s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)) (c₀ : ℂ), IsShadowEichlerPair Γ k s c₀ g :=
  Iff.rfl

theorem isMockModularForm_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) :
    IsMockModularForm Γ k f ↔
      IsHolomorphicOnUpperHalfPlane f ∧
        ∃ (g : ℍ → ℂ), IsC2OnUpperHalfPlane g ∧ IsHarmonicWeakMaassForm Γ k (f + g) ∧
          ∃ (s : ModularForm (Γ.map (mapGL ℝ)) (2 - k)) (c₀ : ℂ),
            IsShadowEichlerPair Γ k s c₀ g :=
  ⟨fun ⟨g, hf, hg, hfg, hs⟩ ↦ ⟨hf, g, hg, hfg, hs⟩,
    fun ⟨hf, g, hg, hfg, hs⟩ ↦ ⟨g, hf, hg, hfg, hs⟩⟩

/-- The shadow `ξ_k(f + g)` of a mock modular completion depends only on the non-holomorphic
part `g`. -/
theorem IsMockModularCompletion.xiOperator_eq {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f g : ℍ → ℂ}
    (h : IsMockModularCompletion Γ k f g) (τ : ℍ) :
    xiOperator k (f + g) τ = xiOperator k g τ := by
  rw [xiOperator_add k h.1.isC1 h.2.1.isC1 τ, xiOperator_eq_zero_of_holomorphic k h.1 τ, zero_add]

/-- Every mock modular form is holomorphic on `ℍ`. -/
theorem IsMockModularForm.isHolomorphic {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsMockModularForm Γ k f) : IsHolomorphicOnUpperHalfPlane f := hf.choose_spec.1

/-- Whenever `T ∈ Γ`, every mock modular form of any weight `k` for `Γ` is `1`-periodic
(`f (T • τ) = f τ`). -/
theorem IsMockModularForm.periodic_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {k : ℤ} {f : ℍ → ℂ} (hf : IsMockModularForm Γ k f) (τ : ℍ) :
    f (ModularGroup.T • τ) = f τ := by
  obtain ⟨g, -, -, hmaass, s, c₀, hpair⟩ := hf
  have hfg : (f + g) (ModularGroup.T • τ) = (f + g) τ := by
    have hslash := congrFun (hmaass.2.1 ModularGroup.T hT) τ
    rwa [slash_T_apply] at hslash
  have hg : g (ModularGroup.T • τ) = g τ := hpair.periodic_of_T_mem hT τ
  simp only [Pi.add_apply] at hfg; linear_combination hfg - hg

/-- The zero function is a mock modular form of every weight `k` and level `Γ`. -/
theorem isMockModularForm_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) : IsMockModularForm Γ k 0 :=
  ⟨0, fun _ ↦ mdifferentiableAt_const, (isC2OnUpperHalfPlane_iff _).mpr contDiffOn_const,
    by simpa using isHarmonicWeakMaassForm_zero Γ k, 0, 0, isShadowEichlerPair_zero Γ k⟩

/-- Closure of mock modular forms under addition. -/
theorem IsMockModularForm.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f₁ f₂ : ℍ → ℂ}
    (h₁ : IsMockModularForm Γ k f₁) (h₂ : IsMockModularForm Γ k f₂) :
    IsMockModularForm Γ k (f₁ + f₂) := by
  obtain ⟨g₁, hf₁, hg₁, hmaass₁, s₁, c₁, hpair₁⟩ := h₁
  obtain ⟨g₂, hf₂, hg₂, hmaass₂, s₂, c₂, hpair₂⟩ := h₂
  refine ⟨g₁ + g₂, hf₁.add hf₂, (isC2OnUpperHalfPlane_iff _).mpr
    (ContDiffOn.add ((isC2OnUpperHalfPlane_iff g₁).mp hg₁) ((isC2OnUpperHalfPlane_iff g₂).mp hg₂)),
    ?_, s₁ + s₂, c₁ + c₂, hpair₁.add hpair₂⟩
  rw [show (f₁ + f₂) + (g₁ + g₂) = (f₁ + g₁) + (f₂ + g₂) by abel]; exact hmaass₁.add hmaass₂

/-- Closure of mock modular forms under `ℂ`-scalar multiplication. -/
theorem IsMockModularForm.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {f : ℍ → ℂ}
    (hf : IsMockModularForm Γ k f) : IsMockModularForm Γ k (c • f) := by
  obtain ⟨g, hholo, hg, hmaass, s, c₀, hpair⟩ := hf
  refine ⟨c • g, hholo.const_smul c, (isC2OnUpperHalfPlane_iff _).mpr
    (contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff g).mp hg)), ?_,
    star c • s, star c * c₀, hpair.smul c⟩
  rw [← smul_add]; exact hmaass.smul c

theorem IsMockModularForm.neg {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsMockModularForm Γ k f) : IsMockModularForm Γ k (-f) := by simpa using hf.smul (-1 : ℂ)

theorem IsMockModularForm.sub {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f₁ f₂ : ℍ → ℂ}
    (h₁ : IsMockModularForm Γ k f₁) (h₂ : IsMockModularForm Γ k f₂) :
    IsMockModularForm Γ k (f₁ - f₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Subgroup monotonicity for mock modular forms. -/
theorem IsMockModularForm.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) {k : ℤ} {f : ℍ → ℂ}
    (hf : IsMockModularForm Γ₂ k f) : IsMockModularForm Γ₁ k f := by
  obtain ⟨g, hholo, hg, hmaass, s, c₀, hpair⟩ := hf
  exact ⟨g, hholo, hg, hmaass.mono h, restrictModularForm h s, c₀, hpair.mono h⟩

/-- Every holomorphic `ModularForm` of weight `k` for `Γ` is a mock modular form of weight `k`
for `Γ` (with zero shadow and zero non-holomorphic completion). -/
theorem isMockModularForm_of_modularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) : IsMockModularForm Γ k f :=
  ⟨0, f.holo', (isC2OnUpperHalfPlane_iff _).mpr contDiffOn_const,
    by simpa using isHarmonicWeakMaassForm_of_modularForm f, 0, 0, isShadowEichlerPair_zero Γ k⟩

/-- Positive non-modular mock modular witness: Ramanujan's weight-`2` Eisenstein series `E₂` is a
genuine weight-`2` mock modular form for `SL(2, ℤ)` with nonzero constant shadow `3 / π` and
non-holomorphic completion `τ ↦ -3 / (π Im τ)`. -/
theorem isMockModularForm_E2 : IsMockModularForm ⊤ 2 EisensteinSeries.E2 := by
  refine ⟨fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹, E2_mdifferentiable, ?_, ?_,
    ModularForm.mcast (by norm_num : (0 : ℤ) = 2 - 2)
      (ModularForm.const (Γ := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (3 / (Real.pi : ℂ))),
    (3 / (Real.pi : ℂ)), ?_⟩
  · have hinv : IsC2OnUpperHalfPlane (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by
      simpa [_root_.zpow_neg_one] using isC2OnUpperHalfPlane_im_zpow (-1)
    exact (isC2OnUpperHalfPlane_iff _).mpr <|
      contDiffOn_const.mul ((isC2OnUpperHalfPlane_iff _).mp hinv)
  · convert isHarmonicWeakMaassForm_E2Star using 1
    ext τ; simp [E2Star_apply, sub_eq_add_neg]
  · have hstar : star (3 / (Real.pi : ℂ)) = 3 / (Real.pi : ℂ) := by simp
    simpa [hstar] using isShadowEichlerPair_const_two ⊤ (3 / (Real.pi : ℂ))

/-- Positive witness: every constant `c : ℂ` is a weight-`0` mock modular form for any `Γ`. -/
theorem isMockModularForm_const_zero (Γ : Subgroup SL(2, ℤ)) (c : ℂ) :
    IsMockModularForm Γ 0 (fun _ : ℍ ↦ c) :=
  isMockModularForm_of_modularForm (ModularForm.const (Γ := Γ.map (mapGL ℝ)) c)

/-- Non-holomorphic negative witness: `τ ↦ Im τ` is not a mock modular form for any `Γ` and
weight `k`. -/
theorem not_isMockModularForm_im (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    ¬ IsMockModularForm Γ k (fun z : ℍ ↦ (z.im : ℂ)) :=
  fun h ↦ not_isHolomorphicOnUpperHalfPlane_im h.isHolomorphic

/-- Holomorphic negative witness: `τ ↦ (τ : ℂ)` is holomorphic on `ℍ` yet fails to be a mock
modular form of any weight `k` for `SL(2, ℤ)` (or any subgroup containing `T`). -/
theorem not_isMockModularForm_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ) (k : ℤ) :
    ¬ IsMockModularForm Γ k (fun τ : ℍ ↦ (τ : ℂ)) := by
  intro h
  have hper := h.periodic_of_T_mem hT UpperHalfPlane.I
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at hper
  have h1 : (1 : ℂ) + (UpperHalfPlane.I : ℂ) = (UpperHalfPlane.I : ℂ) := by simp at hper
  exact one_ne_zero (by linear_combination h1)

/-- Holomorphic negative witness for `SL(2, ℤ)`: `τ ↦ (τ : ℂ)` is holomorphic on `ℍ` but is not
a mock modular form of any weight `k : ℤ`. -/
theorem not_isMockModularForm_top_coe (k : ℤ) :
    IsHolomorphicOnUpperHalfPlane (fun τ : ℍ ↦ (τ : ℂ)) ∧
      ¬ IsMockModularForm ⊤ k (fun τ : ℍ ↦ (τ : ℂ)) :=
  ⟨UpperHalfPlane.mdifferentiable_coe, not_isMockModularForm_of_T_mem (Subgroup.mem_top _) k⟩

/-! ### 4. Mixed Mock Modular Forms -/

/-- A function `F : ℍ → ℂ` is a *mixed mock modular form* of weight `k` for `Γ ≤ SL(2, ℤ)` if it
is a finite sum of products `g_i * h_i` of mock modular forms `g_i` of weight `m_i` and
holomorphic modular forms `h_i ∈ M_{k - m_i}(Γ)`. -/
def IsMixedMockModularForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) : Prop :=
  ∃ (n : ℕ) (m : Fin n → ℤ) (g : Fin n → ℍ → ℂ)
    (h : ∀ i : Fin n, ModularForm (Γ.map (mapGL ℝ)) (k - m i)),
    (∀ i, IsMockModularForm Γ (m i) (g i)) ∧ ∀ τ : ℍ, F τ = ∑ i : Fin n, g i τ * h i τ

theorem isMixedMockModularForm_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) :
    IsMixedMockModularForm Γ k F ↔
      ∃ (n : ℕ) (m : Fin n → ℤ) (g : Fin n → ℍ → ℂ)
        (h : ∀ i : Fin n, ModularForm (Γ.map (mapGL ℝ)) (k - m i)),
        (∀ i, IsMockModularForm Γ (m i) (g i)) ∧ ∀ τ : ℍ, F τ = ∑ i : Fin n, g i τ * h i τ :=
  Iff.rfl

/-- The zero function is a mixed mock modular form of every weight `k` and level `Γ`. -/
theorem isMixedMockModularForm_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    IsMixedMockModularForm Γ k 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩

/-- Every mock modular form of weight `k` for `Γ` is a mixed mock modular form of weight `k`. -/
theorem isMixedMockModularForm_of_mockModularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsMockModularForm Γ k f) : IsMixedMockModularForm Γ k f := by
  refine ⟨1, fun _ ↦ k, fun _ ↦ f,
    fun _ ↦ ModularForm.mcast (sub_self k).symm (1 : ModularForm (Γ.map (mapGL ℝ)) 0),
    fun _ ↦ hf, fun τ ↦ by simp [ModularForm.mcast_apply]⟩

/-- Every holomorphic `ModularForm` of weight `k` for `Γ` is a mixed mock modular form of
weight `k`. -/
theorem isMixedMockModularForm_of_modularForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) : IsMixedMockModularForm Γ k f :=
  isMixedMockModularForm_of_mockModularForm (isMockModularForm_of_modularForm f)

/-- Closure of mixed mock modular forms under addition. -/
theorem IsMixedMockModularForm.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F₁ F₂ : ℍ → ℂ}
    (h₁ : IsMixedMockModularForm Γ k F₁) (h₂ : IsMixedMockModularForm Γ k F₂) :
    IsMixedMockModularForm Γ k (F₁ + F₂) := by
  obtain ⟨n₁, m₁, g₁, hm₁, hmock₁, heq₁⟩ := h₁
  obtain ⟨n₂, m₂, g₂, hm₂, hmock₂, heq₂⟩ := h₂
  let m : Fin (n₁ + n₂) → ℤ := fun i ↦
    if hi : (i : ℕ) < n₁ then m₁ ⟨i, hi⟩ else m₂ ⟨(i : ℕ) - n₁, by omega⟩
  let g : Fin (n₁ + n₂) → ℍ → ℂ := fun i ↦
    if hi : (i : ℕ) < n₁ then g₁ ⟨i, hi⟩ else g₂ ⟨(i : ℕ) - n₁, by omega⟩
  let h : ∀ i : Fin (n₁ + n₂), ModularForm (Γ.map (mapGL ℝ)) (k - m i) := fun i ↦
    if hi : (i : ℕ) < n₁ then ModularForm.mcast (by simp [m, hi]) (hm₁ ⟨i, hi⟩)
    else ModularForm.mcast (by simp [m, hi]) (hm₂ ⟨(i : ℕ) - n₁, by omega⟩)
  refine ⟨n₁ + n₂, m, g, h, fun i ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [m, g]; split_ifs with hi
    · exact hmock₁ ⟨i, hi⟩
    · exact hmock₂ ⟨(i : ℕ) - n₁, by omega⟩
  · rw [Pi.add_apply, heq₁ τ, heq₂ τ, Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [g, h, ModularForm.mcast_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g, h, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n₁ _), ↓reduceDIte,
        ModularForm.mcast_apply]
      have hj : (⟨n₁ + (j : ℕ) - n₁, by omega⟩ : Fin n₂) = j := by ext; dsimp; omega
      exact congrArg (fun a : Fin n₂ ↦ g₂ a τ * hm₂ a τ) hj.symm

/-- Closure of mixed mock modular forms under `ℂ`-scalar multiplication. -/
theorem IsMixedMockModularForm.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {F : ℍ → ℂ}
    (hF : IsMixedMockModularForm Γ k F) : IsMixedMockModularForm Γ k (c • F) := by
  obtain ⟨n, m, g, h, hmock, heq⟩ := hF
  refine ⟨n, m, fun i ↦ c • g i, h, fun i ↦ (hmock i).smul c, fun τ ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, heq τ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem IsMixedMockModularForm.neg {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : IsMixedMockModularForm Γ k F) : IsMixedMockModularForm Γ k (-F) := by
  simpa using hF.smul (-1 : ℂ)

theorem IsMixedMockModularForm.sub {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F₁ F₂ : ℍ → ℂ}
    (h₁ : IsMixedMockModularForm Γ k F₁) (h₂ : IsMixedMockModularForm Γ k F₂) :
    IsMixedMockModularForm Γ k (F₁ - F₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Closure of mixed mock modular forms under finite sums. -/
theorem isMixedMockModularForm_sum {ι : Type*} {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (s : Finset ι)
    {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, IsMixedMockModularForm Γ k (F i)) :
    IsMixedMockModularForm Γ k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMixedMockModularForm_zero Γ k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Multiplying a mixed mock modular form of weight `k₁` by a holomorphic modular form of weight
`k₂` yields a mixed mock modular form of weight `k₁ + k₂`. -/
theorem IsMixedMockModularForm.mul_modularForm {Γ : Subgroup SL(2, ℤ)} {k₁ k₂ : ℤ} {F : ℍ → ℂ}
    (hF : IsMixedMockModularForm Γ k₁ F) (f : ModularForm (Γ.map (mapGL ℝ)) k₂) :
    IsMixedMockModularForm Γ (k₁ + k₂) (F * f) := by
  obtain ⟨n, m, g, h, hmock, heq⟩ := hF
  refine ⟨n, m, g,
    fun i ↦ ModularForm.mcast (by ring : (k₁ - m i) + k₂ = (k₁ + k₂) - m i) ((h i).mul f),
    hmock, fun τ ↦ ?_⟩
  rw [Pi.mul_apply, heq τ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [ModularForm.mcast_apply, ModularForm.coe_mul, mul_assoc]

/-- Multiplying a mock modular form of weight `k₁` by a holomorphic modular form of weight `k₂`
yields a mixed mock modular form of weight `k₁ + k₂`. -/
theorem isMixedMockModularForm_mul_modularForm {Γ : Subgroup SL(2, ℤ)} {k₁ k₂ : ℤ} {g : ℍ → ℂ}
    (hg : IsMockModularForm Γ k₁ g) (h : ModularForm (Γ.map (mapGL ℝ)) k₂) :
    IsMixedMockModularForm Γ (k₁ + k₂) (g * h) :=
  (isMixedMockModularForm_of_mockModularForm hg).mul_modularForm h

/-- Every mixed mock modular form is holomorphic on `ℍ`. -/
theorem IsMixedMockModularForm.isHolomorphic {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : IsMixedMockModularForm Γ k F) : IsHolomorphicOnUpperHalfPlane F := by
  obtain ⟨n, m, g, h, hmock, heq⟩ := hF
  have hfun : F = ∑ i : Fin n, g i * (h i : ℍ → ℂ) := by ext τ; simp [heq τ]
  rw [hfun]; exact MDifferentiable.sum fun i _ ↦ (hmock i).isHolomorphic.mul (h i).holo'

/-- Whenever `T ∈ Γ`, every mixed mock modular form of any weight `k` for `Γ` is `1`-periodic
(`F (T • τ) = F τ`). -/
theorem IsMixedMockModularForm.periodic_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {k : ℤ} {F : ℍ → ℂ} (hF : IsMixedMockModularForm Γ k F) (τ : ℍ) :
    F (ModularGroup.T • τ) = F τ := by
  obtain ⟨n, m, g, h, hmock, heq⟩ := hF
  rw [heq (ModularGroup.T • τ), heq τ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh : (h i) (ModularGroup.T • τ) = (h i) τ := by
    have hslash : ((h i : ℍ → ℂ) ∣[k - m i] ModularGroup.T) τ = (h i) τ :=
      congrFun ((h i).slash_action_eq' (mapGL ℝ ModularGroup.T) ⟨ModularGroup.T, hT, rfl⟩) τ
    rwa [slash_T_apply] at hslash
  rw [(hmock i).periodic_of_T_mem hT τ, hh]

/-- Subgroup monotonicity for mixed mock modular forms. -/
theorem IsMixedMockModularForm.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) {k : ℤ}
    {F : ℍ → ℂ} (hF : IsMixedMockModularForm Γ₂ k F) : IsMixedMockModularForm Γ₁ k F := by
  obtain ⟨n, m, g, h, hmock, heq⟩ := hF
  exact ⟨n, m, g, fun i ↦ restrictModularForm hle (h i), fun i ↦ (hmock i).mono hle, heq⟩

/-- Positive witness: every constant `c : ℂ` is a weight-`0` mixed mock modular form for any `Γ`. -/
theorem isMixedMockModularForm_const_zero (Γ : Subgroup SL(2, ℤ)) (c : ℂ) :
    IsMixedMockModularForm Γ 0 (fun _ : ℍ ↦ c) :=
  isMixedMockModularForm_of_mockModularForm (isMockModularForm_const_zero Γ c)

/-- Non-holomorphic negative witness: `τ ↦ Im τ` is not a mixed mock modular form for any `Γ` and
weight `k`. -/
theorem not_isMixedMockModularForm_im (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    ¬ IsMixedMockModularForm Γ k (fun z : ℍ ↦ (z.im : ℂ)) :=
  fun h ↦ not_isHolomorphicOnUpperHalfPlane_im h.isHolomorphic

/-- Holomorphic negative witness: `τ ↦ (τ : ℂ)` is holomorphic on `ℍ` yet fails to be a mixed
mock modular form of any weight `k` for `SL(2, ℤ)` (or any subgroup containing `T`). -/
theorem not_isMixedMockModularForm_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    (k : ℤ) : ¬ IsMixedMockModularForm Γ k (fun τ : ℍ ↦ (τ : ℂ)) := by
  intro h
  have hper := h.periodic_of_T_mem hT UpperHalfPlane.I
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at hper
  have h1 : (1 : ℂ) + (UpperHalfPlane.I : ℂ) = (UpperHalfPlane.I : ℂ) := by simp at hper
  exact one_ne_zero (by linear_combination h1)

/-- Holomorphic negative witness for `SL(2, ℤ)`: `τ ↦ (τ : ℂ)` is holomorphic on `ℍ` but is not
a mixed mock modular form of any weight `k : ℤ`. -/
theorem not_isMixedMockModularForm_top_coe (k : ℤ) :
    IsHolomorphicOnUpperHalfPlane (fun τ : ℍ ↦ (τ : ℂ)) ∧
      ¬ IsMixedMockModularForm ⊤ k (fun τ : ℍ ↦ (τ : ℂ)) :=
  ⟨UpperHalfPlane.mdifferentiable_coe, not_isMixedMockModularForm_of_T_mem (Subgroup.mem_top _) k⟩

end ModularForm

end
