module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-Point Gauss–Lobatto Quadrature and Two-Point Hermite–Taylor Expansions

Numerical quadrature, Peano kernel error analysis, and two-point Hermite–Taylor
(Euler–Maclaurin) expansions on real intervals and finite-dimensional real spaces:

1. **Three-point Gauss–Lobatto (Simpson) quadrature**: `Quadrature.gaussLobatto3` on $[a, b]$ and
   `Quadrature.gaussLobatto3Unit` on $[0, 1]$ valued in any real vector space $F$, cubic exactness,
   Peano kernel `Quadrature.gaussLobatto3PeanoKernel` ($\int_0^1 |K| = 1/2880$), exact $C^4$ Peano
   representation, sharp $M_4 / 2880$ bound, and quartic sharpness on $s^4$.
2. **$(1 - s)$-weighted Taylor remainder quadrature**: `Quadrature.weightedTaylorQuad3`, identity
   with `Quadrature.gaussLobatto3Unit`, quadratic exactness, nonnegative Peano kernel
   `Quadrature.weightedTaylorQuad3PeanoKernel` ($\int_0^1 W = 1/720$), exact $C^3$ Peano
   representation, sharp $M_3 / 720$ bound, and cubic sharpness on $s^3$.
3. **Midpoint elimination and two-point Hermite–Taylor expansion**:
   `Quadrature.hermiteTwoPointEval`, `Quadrature.hermiteTwoPointResidual`,
   `Quadrature.midpoint_elimination_iff`,
   `Quadrature.hermiteTwoPointEval_eq_weightedTaylorQuad3_elim`, Peano representations and bounds
   of orders $3$, $4$, and $5$ ($1/12$, sharp $1/192$, sharp $1/720$), quartic exactness, and
   quintic sharpness on $s^5$.
4. **Vectorization, directional Taylor remainder, and Euclidean bounds**:
   `Matrix.dotProduct_mulVec_eq_vec_vecMulVec_dotProduct`,
   `Matrix.dotProduct_sub_mulVec_eq_vec_vecMulVec_dotProduct_sub`,
   `Quadrature.directional_taylor_second_order_integral_remainder`,
   `Quadrature.gradient_coord_sub_eq_integral_hessian_mulVec`, and
   `Quadrature.abs_hermiteTwoPointResidual_le_of_euclid_bounds`.

## Main declarations

- `Quadrature.gaussLobatto3`, `Quadrature.gaussLobatto3Unit`, `Quadrature.gaussLobatto3Unit_eq`,
  `Quadrature.integral_cubic_eq_gaussLobatto3`, `Quadrature.gaussLobatto3PeanoKernel`,
  `Quadrature.integral_abs_gaussLobatto3PeanoKernel`,
  `Quadrature.integral_sub_gaussLobatto3Unit_eq_peano`,
  `Quadrature.abs_integral_sub_gaussLobatto3Unit_le`,
  `Quadrature.abs_integral_pow_four_sub_gaussLobatto3Unit`.
- `Quadrature.weightedTaylorQuad3`, `Quadrature.weightedTaylorQuad3_eq_gaussLobatto3Unit`,
  `Quadrature.integral_one_sub_mul_quadratic_eq_weightedTaylorQuad3`,
  `Quadrature.weightedTaylorQuad3PeanoKernel`, `Quadrature.integral_weightedTaylorQuad3PeanoKernel`,
  `Quadrature.integral_one_sub_mul_sub_weightedTaylorQuad3_eq_peano`,
  `Quadrature.abs_integral_one_sub_mul_sub_weightedTaylorQuad3_le`,
  `Quadrature.integral_one_sub_mul_pow_three_sub_weightedTaylorQuad3`.
- `Quadrature.hermiteTwoPointEval`, `Quadrature.hermiteTwoPointResidual`,
  `Quadrature.midpoint_elimination_iff`, `Quadrature.gaussLobatto3Unit_eq_iff`,
  `Quadrature.hermiteTwoPointEval_eq_weightedTaylorQuad3_elim`,
  `Quadrature.hermiteTwoPointResidual_eq_peano_three`,
  `Quadrature.abs_hermiteTwoPointResidual_le_of_deriv_three`,
  `Quadrature.hermiteTwoPointResidual_eq_peano_four`,
  `Quadrature.abs_hermiteTwoPointResidual_le_of_deriv_four`,
  `Quadrature.hermiteTwoPointResidual_eq_peano_five`,
  `Quadrature.abs_hermiteTwoPointResidual_le_of_deriv_five`,
  `Quadrature.hermiteTwoPointResidual_quartic_eq_zero`,
  `Quadrature.hermiteTwoPointResidual_pow_five`.
- `Matrix.dotProduct_mulVec_eq_vec_vecMulVec_dotProduct`,
  `Matrix.dotProduct_sub_mulVec_eq_vec_vecMulVec_dotProduct_sub`,
  `Quadrature.directional_taylor_second_order_integral_remainder`,
  `Quadrature.gradient_coord_sub_eq_integral_hessian_mulVec`,
  `Quadrature.abs_hermiteTwoPointResidual_le_of_euclid_bounds`.
-/

@[expose] public section

noncomputable section

namespace Matrix

/-- Bilinear outer-product vectorization identity:
$u \cdot (H v) = \mathrm{vec}(u v^\top) \cdot \mathrm{vec}(H)$. -/
theorem dotProduct_mulVec_eq_vec_vecMulVec_dotProduct_bilinear {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (u : m → R) (v : n → R) (H : Matrix m n R) :
    u ⬝ᵥ (H *ᵥ v) = (Matrix.vecMulVec u v).vec ⬝ᵥ H.vec := by
  simp only [dotProduct, mulVec, Matrix.vec, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic outer-product vectorization identity:
$\xi \cdot (H \xi) = \mathrm{vec}(\xi \xi^\top) \cdot \mathrm{vec}(H)$. -/
theorem dotProduct_mulVec_eq_vec_vecMulVec_dotProduct {R ι : Type*} [CommSemiring R] [Fintype ι]
    (ξ : ι → R) (H : Matrix ι ι R) :
    ξ ⬝ᵥ (H *ᵥ ξ) = (Matrix.vecMulVec ξ ξ).vec ⬝ᵥ H.vec :=
  dotProduct_mulVec_eq_vec_vecMulVec_dotProduct_bilinear ξ ξ H

/-- Difference outer-product vectorization identity:
$\xi \cdot ((H_0 - H_1) \xi) = \mathrm{vec}(\xi \xi^\top) \cdot
(\mathrm{vec}(H_0) - \mathrm{vec}(H_1))$. -/
theorem dotProduct_sub_mulVec_eq_vec_vecMulVec_dotProduct_sub {R ι : Type*} [CommRing R]
    [Fintype ι] (ξ : ι → R) (H₀ H₁ : Matrix ι ι R) :
    ξ ⬝ᵥ ((H₀ - H₁) *ᵥ ξ) = (Matrix.vecMulVec ξ ξ).vec ⬝ᵥ (H₀.vec - H₁.vec) := by
  rw [dotProduct_mulVec_eq_vec_vecMulVec_dotProduct, Matrix.vec_sub]

end Matrix

namespace Quadrature

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### Common Calculus and Peano Integration Helpers -/

private lemma continuousOn_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) : ContinuousOn f (Icc a b) :=
  fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  rw [← uIcc_of_le hab] at hf; exact hf.intervalIntegrable

private lemma hasDerivAt_poly5 {f : ℝ → ℝ} (a₀ a₁ a₂ a₃ a₄ a₅ s d : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5)
    (hd : d = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3 + 5 * a₅ * s ^ 4) :
    HasDerivAt f d s := by
  subst hd
  convert ((((((hasDerivAt_id' s).const_mul a₁).const_add a₀).add
    ((hasDerivAt_pow 2 s).const_mul a₂)).add ((hasDerivAt_pow 3 s).const_mul a₃)).add
    ((hasDerivAt_pow 4 s).const_mul a₄)).add ((hasDerivAt_pow 5 s).const_mul a₅) using 1
  · funext t; exact hf t
  · ring

private lemma abs_integral_mul_le_of_bound {K g : ℝ → ℝ} {M : ℝ}
    (hK : ContinuousOn K (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) :
    |∫ s in (0 : ℝ)..1, K s * g s| ≤ M * ∫ s in (0 : ℝ)..1, |K s| := by
  have hint_Kg : IntervalIntegrable (fun s ↦ K s * g s) volume 0 1 :=
    intervalIntegrable_Icc zero_le_one (hK.mul hg)
  have hint_Kabs : IntervalIntegrable (fun s ↦ |K s|) volume 0 1 :=
    intervalIntegrable_Icc zero_le_one hK.abs
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ s in (0 : ℝ)..1, |K s * g s| ≤ ∫ s in (0 : ℝ)..1, M * |K s| :=
        intervalIntegral.integral_mono_on zero_le_one hint_Kg.abs (hint_Kabs.const_mul M)
          fun s hs ↦ by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM s hs) (abs_nonneg _)
    _ = M * ∫ s in (0 : ℝ)..1, |K s| := intervalIntegral.integral_const_mul M _

private lemma integral_mul_eq_neg_integral_deriv {Q Q' g g' : ℝ → ℝ}
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Q (Q' s) s) (hQ' : ContinuousOn Q' (Icc 0 1))
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc 0 1)) :
    ∫ s in (0 : ℝ)..1, Q' s * g s = -∫ s in (0 : ℝ)..1, Q s * g' s := by
  have hint₁ : IntervalIntegrable (fun s ↦ Q' s * g s) volume 0 1 :=
    intervalIntegrable_Icc zero_le_one (hQ'.mul (continuousOn_of_hasDerivAt_Icc hg))
  have hint₂ : IntervalIntegrable (fun s ↦ Q s * g' s) volume 0 1 :=
    intervalIntegrable_Icc zero_le_one ((continuousOn_of_hasDerivAt_Icc hQ).mul hg')
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ Q t * g t) (Q' s * g s + Q s * g' s) s :=
    fun s hs ↦ by rw [uIcc_of_le zero_le_one] at hs; exact (hQ s hs).mul (hg s hs)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂, hQ0, hQ1] at h0; linarith

private lemma integral_peano_split_half {K K₁ K₂ F₁ F₂ w g : ℝ → ℝ}
    (hK : Continuous K) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂)
    (hw : ContinuousOn w (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hKL : ∀ s ∈ Icc (0 : ℝ) (1 / 2), K s = K₁ s)
    (hKR : ∀ s ∈ Icc (1 / 2 : ℝ) 1, K s = K₂ s)
    (hF₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt F₁ (K₁ s * g s - w s) s)
    (hF₂ : ∀ s ∈ Icc (1 / 2 : ℝ) 1, HasDerivAt F₂ (K₂ s * g s - w s) s) :
    (∫ s in (0 : ℝ)..1, w s) - (F₁ 0 - F₁ (1 / 2) + F₂ (1 / 2) - F₂ 1) =
      ∫ s in (0 : ℝ)..1, K s * g s := by
  have hsub_l : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hsub_r : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hL : ∫ s in (0 : ℝ)..(1 / 2), (K s * g s - w s) = F₁ (1 / 2) - F₁ 0 :=
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [hKL s hs]).trans <|
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hF₁ s (by rwa [uIcc_of_le (by norm_num)] at hs))
        (intervalIntegrable_Icc (by norm_num)
          ((hK₁.continuousOn.mul (hg.mono hsub_l)).sub (hw.mono hsub_l)))
  have hR : ∫ s in (1 / 2 : ℝ)..1, (K s * g s - w s) = F₂ 1 - F₂ (1 / 2) :=
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs; rw [hKR s hs]).trans <|
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hF₂ s (by rwa [uIcc_of_le (by norm_num)] at hs))
        (intervalIntegrable_Icc (by norm_num)
          ((hK₂.continuousOn.mul (hg.mono hsub_r)).sub (hw.mono hsub_r)))
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (fun s ↦ K s * g s - w s) volume 0 (1 / 2) from
      intervalIntegrable_Icc (by norm_num)
        ((hK.continuousOn.mul (hg.mono hsub_l)).sub (hw.mono hsub_l)))
    (show IntervalIntegrable (fun s ↦ K s * g s - w s) volume (1 / 2) 1 from
      intervalIntegrable_Icc (by norm_num)
        ((hK.continuousOn.mul (hg.mono hsub_r)).sub (hw.mono hsub_r)))
  have hint_Kg : IntervalIntegrable (fun s ↦ K s * g s) volume 0 1 :=
    intervalIntegrable_Icc zero_le_one (hK.continuousOn.mul hg)
  rw [hL, hR, intervalIntegral.integral_sub hint_Kg (intervalIntegrable_Icc zero_le_one hw)] at hsum
  linarith

/-! ### Three-Point Gauss–Lobatto (Simpson) Quadrature -/

section GaussLobatto

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Three-point Gauss–Lobatto (Simpson) quadrature rule on $[a, b]$ valued in any real vector
space $F$: $\frac{b - a}{6}\bigl(f(a) + 4 f((a + b)/2) + f(b)\bigr)$. -/
def gaussLobatto3 (f : ℝ → F) (a b : ℝ) : F :=
  ((b - a) / 6 : ℝ) • (f a + (4 : ℝ) • f ((a + b) / 2) + f b)

/-- Three-point Gauss–Lobatto (Simpson) quadrature rule on $[0, 1]$ valued in any real vector
space $F$: $\frac{1}{6} f(0) + \frac{2}{3} f(1/2) + \frac{1}{6} f(1)$. -/
def gaussLobatto3Unit (f : ℝ → F) : F := gaussLobatto3 f 0 1

theorem gaussLobatto3_def (f : ℝ → F) (a b : ℝ) :
    gaussLobatto3 f a b = ((b - a) / 6 : ℝ) • (f a + (4 : ℝ) • f ((a + b) / 2) + f b) := rfl

theorem gaussLobatto3Unit_def (f : ℝ → F) : gaussLobatto3Unit f = gaussLobatto3 f 0 1 := rfl

@[simp, grind =] theorem gaussLobatto3_self (f : ℝ → F) (a : ℝ) : gaussLobatto3 f a a = 0 := by
  simp [gaussLobatto3_def]

@[simp, grind =] theorem gaussLobatto3_zero (a b : ℝ) :
    gaussLobatto3 (fun _ ↦ (0 : F)) a b = 0 := by simp [gaussLobatto3_def]

@[simp] theorem gaussLobatto3_const (c : F) (a b : ℝ) :
    gaussLobatto3 (fun _ ↦ c) a b = (b - a) • c := by rw [gaussLobatto3_def]; module

theorem gaussLobatto3_add (f g : ℝ → F) (a b : ℝ) :
    gaussLobatto3 (fun t ↦ f t + g t) a b = gaussLobatto3 f a b + gaussLobatto3 g a b := by
  simp only [gaussLobatto3_def]; module

theorem gaussLobatto3_smul (c : ℝ) (f : ℝ → F) (a b : ℝ) :
    gaussLobatto3 (fun t ↦ c • f t) a b = c • gaussLobatto3 f a b := by
  simp only [gaussLobatto3_def]; module

@[simp] theorem gaussLobatto3_neg (f : ℝ → F) (a b : ℝ) :
    gaussLobatto3 (fun t ↦ -f t) a b = -gaussLobatto3 f a b := by
  simp only [gaussLobatto3_def]; module

theorem gaussLobatto3_sub (f g : ℝ → F) (a b : ℝ) :
    gaussLobatto3 (fun t ↦ f t - g t) a b = gaussLobatto3 f a b - gaussLobatto3 g a b := by
  simp only [gaussLobatto3_def]; module

/-- Reversing the integration endpoints negates the 3-point Gauss–Lobatto quadrature. -/
theorem gaussLobatto3_symm (f : ℝ → F) (a b : ℝ) :
    gaussLobatto3 f b a = -gaussLobatto3 f a b := by
  rw [gaussLobatto3_def, gaussLobatto3_def, add_comm b a]; module

/-- Two functions agreeing on $[a, b]$ ($a \le b$) have equal 3-point Gauss–Lobatto quadratures. -/
theorem gaussLobatto3_congr {f g : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x = g x) : gaussLobatto3 f a b = gaussLobatto3 g a b := by
  rw [gaussLobatto3_def, gaussLobatto3_def, hfg a (left_mem_Icc.mpr hab),
    hfg ((a + b) / 2) ⟨by linarith, by linarith⟩, hfg b (right_mem_Icc.mpr hab)]

/-- Coordinatewise evaluation of 3-point Gauss–Lobatto quadrature for function-valued integrands. -/
theorem gaussLobatto3_pi_apply {ι : Type*} (f : ℝ → ι → F) (a b : ℝ) (i : ι) :
    gaussLobatto3 f a b i = gaussLobatto3 (fun t ↦ f t i) a b := by simp [gaussLobatto3_def]

/-- Explicit weight expansion of the unit-interval 3-point Gauss–Lobatto rule:
$\frac{1}{6} f(0) + \frac{2}{3} f(1/2) + \frac{1}{6} f(1)$. -/
theorem gaussLobatto3Unit_eq (f : ℝ → F) :
    gaussLobatto3Unit f = (1 / 6 : ℝ) • f 0 + (2 / 3 : ℝ) • f (1 / 2) + (1 / 6 : ℝ) • f 1 := by
  rw [gaussLobatto3Unit_def, gaussLobatto3_def, zero_add]; module

@[simp, grind =] theorem gaussLobatto3Unit_zero :
    gaussLobatto3Unit (fun _ ↦ (0 : F)) = 0 := gaussLobatto3_zero 0 1

@[simp] theorem gaussLobatto3Unit_const (c : F) : gaussLobatto3Unit (fun _ ↦ c) = c := by
  rw [gaussLobatto3Unit_def, gaussLobatto3_const, sub_zero, one_smul]

theorem gaussLobatto3Unit_add (f g : ℝ → F) :
    gaussLobatto3Unit (fun t ↦ f t + g t) = gaussLobatto3Unit f + gaussLobatto3Unit g :=
  gaussLobatto3_add f g 0 1

theorem gaussLobatto3Unit_smul (c : ℝ) (f : ℝ → F) :
    gaussLobatto3Unit (fun t ↦ c • f t) = c • gaussLobatto3Unit f := gaussLobatto3_smul c f 0 1

@[simp] theorem gaussLobatto3Unit_neg (f : ℝ → F) :
    gaussLobatto3Unit (fun t ↦ -f t) = -gaussLobatto3Unit f := gaussLobatto3_neg f 0 1

theorem gaussLobatto3Unit_sub (f g : ℝ → F) :
    gaussLobatto3Unit (fun t ↦ f t - g t) = gaussLobatto3Unit f - gaussLobatto3Unit g :=
  gaussLobatto3_sub f g 0 1

theorem gaussLobatto3Unit_pi_apply {ι : Type*} (f : ℝ → ι → F) (i : ι) :
    gaussLobatto3Unit f i = gaussLobatto3Unit (fun t ↦ f t i) := gaussLobatto3_pi_apply f 0 1 i

end GaussLobatto

/-! ### Polynomial Exactness up to Degree 3 -/

/-- Exactness of 3-point Gauss–Lobatto quadrature on cubic polynomials over any $[a, b]$. -/
theorem integral_cubic_eq_gaussLobatto3 (c₀ c₁ c₂ c₃ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      gaussLobatto3 (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b := by
  have hF : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ c₀ * t + c₁ * t ^ 2 / 2 + c₂ * t ^ 3 / 3 + c₃ * t ^ 4 / 4)
        (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) x := fun x _ ↦
    hasDerivAt_poly5 0 c₀ (c₁ / 2) (c₂ / 3) (c₃ / 4) 0 x _ (fun _ ↦ by ring) (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3).intervalIntegrable
      a b), gaussLobatto3_def, smul_eq_mul, smul_eq_mul]
  ring

/-- Exactness of 3-point Gauss–Lobatto quadrature on constant functions over $[a, b]$. -/
theorem integral_const_eq_gaussLobatto3 (c₀ a b : ℝ) :
    ∫ _x in a..b, c₀ = gaussLobatto3 (fun _ ↦ c₀) a b := by simp

/-- Exactness of 3-point Gauss–Lobatto quadrature on affine functions over $[a, b]$. -/
theorem integral_affine_eq_gaussLobatto3 (c₀ c₁ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x) = gaussLobatto3 (fun x ↦ c₀ + c₁ * x) a b := by
  simpa using integral_cubic_eq_gaussLobatto3 c₀ c₁ 0 0 a b

/-- Exactness of 3-point Gauss–Lobatto quadrature on quadratic polynomials over $[a, b]$. -/
theorem integral_quadratic_eq_gaussLobatto3 (c₀ c₁ c₂ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2) =
      gaussLobatto3 (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2) a b := by
  simpa using integral_cubic_eq_gaussLobatto3 c₀ c₁ c₂ 0 a b

/-- Exactness of unit-interval 3-point Gauss–Lobatto quadrature on cubic polynomials. -/
theorem integral_cubic_eq_gaussLobatto3Unit (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ s in (0 : ℝ)..1, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) =
      gaussLobatto3Unit (fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) :=
  integral_cubic_eq_gaussLobatto3 c₀ c₁ c₂ c₃ 0 1

/-! ### Exact $C^4$ Peano Kernel and Sharp Error Bound for 3-Point Gauss–Lobatto -/

/-- The Peano kernel for unit-interval 3-point Gauss–Lobatto quadrature:
$K(s) = s^3(3s - 2)/72$ for $s \le 1/2$ and $K(1 - s)$ for $s > 1/2$. -/
def gaussLobatto3PeanoKernel (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then s ^ 3 * (3 * s - 2) / 72 else (1 - s) ^ 3 * (3 * (1 - s) - 2) / 72

theorem gaussLobatto3PeanoKernel_def (s : ℝ) :
    gaussLobatto3PeanoKernel s =
      if s ≤ 1 / 2 then s ^ 3 * (3 * s - 2) / 72 else (1 - s) ^ 3 * (3 * (1 - s) - 2) / 72 := rfl

@[simp, grind =] theorem gaussLobatto3PeanoKernel_zero : gaussLobatto3PeanoKernel 0 = 0 := by
  rw [gaussLobatto3PeanoKernel_def]; norm_num

@[simp, grind =] theorem gaussLobatto3PeanoKernel_one : gaussLobatto3PeanoKernel 1 = 0 := by
  rw [gaussLobatto3PeanoKernel_def]; norm_num

theorem gaussLobatto3PeanoKernel_half :
    gaussLobatto3PeanoKernel (1 / 2) = -(1 / 1152) := by
  rw [gaussLobatto3PeanoKernel_def]; norm_num

/-- Symmetry of the 3-point Gauss–Lobatto Peano kernel about $s = 1/2$: $K(1 - s) = K(s)$. -/
theorem gaussLobatto3PeanoKernel_symm (s : ℝ) :
    gaussLobatto3PeanoKernel (1 - s) = gaussLobatto3PeanoKernel s := by
  rw [gaussLobatto3PeanoKernel_def, gaussLobatto3PeanoKernel_def]
  split_ifs
  · have : s = 1 / 2 := by linarith
    subst this; norm_num
  · ring
  · ring
  · linarith

/-- The 3-point Gauss–Lobatto Peano kernel is nonpositive on $[0, 1]$. -/
theorem gaussLobatto3PeanoKernel_nonpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gaussLobatto3PeanoKernel s ≤ 0 := by
  rw [gaussLobatto3PeanoKernel_def]; split_ifs
  · have : 0 ≤ s ^ 3 := pow_nonneg hs.1 3; nlinarith
  · have : 0 ≤ (1 - s) ^ 3 := pow_nonneg (by linarith [hs.2]) 3; nlinarith

/-- The 3-point Gauss–Lobatto Peano kernel is continuous on all of $\mathbb{R}$. -/
theorem continuous_gaussLobatto3PeanoKernel : Continuous gaussLobatto3PeanoKernel :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ hs ↦ by
    rw [hs]; norm_num

/-- **Exact $C^4$ Peano kernel representation for 3-point Gauss–Lobatto quadrature on $[0, 1]$**:
$\int_0^1 f(s)\,ds - Q_{\mathrm{GL3}}(f) = \int_0^1 K(s) f^{(4)}(s)\,ds$. -/
theorem integral_sub_gaussLobatto3Unit_eq_peano {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hcont₄ : ContinuousOn f₄ (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, f s) - gaussLobatto3Unit f =
      ∫ s in (0 : ℝ)..1, gaussLobatto3PeanoKernel s * f₄ s := by
  let K₁ : ℝ → ℝ := fun s ↦ s ^ 3 * (3 * s - 2) / 72
  let K₂ : ℝ → ℝ := fun s ↦ (1 - s) ^ 3 * (3 * (1 - s) - 2) / 72
  let F₁ : ℝ → ℝ := fun s ↦
    K₁ s * f₃ s - (s ^ 3 / 6 - s ^ 2 / 12) * f₂ s + (s ^ 2 / 2 - s / 6) * f₁ s - (s - 1 / 6) * f s
  let F₂ : ℝ → ℝ := fun s ↦
    K₂ s * f₃ s + ((1 - s) ^ 3 / 6 - (1 - s) ^ 2 / 12) * f₂ s +
      ((1 - s) ^ 2 / 2 - (1 - s) / 6) * f₁ s + ((1 - s) - 1 / 6) * f s
  have hmain := integral_peano_split_half (K₁ := K₁) (K₂ := K₂) (F₁ := F₁) (F₂ := F₂)
    continuous_gaussLobatto3PeanoKernel (by fun_prop) (by fun_prop)
    (continuousOn_of_hasDerivAt_Icc hf) hcont₄
    (fun s hs ↦ by rw [gaussLobatto3PeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h])
    (fun s hs ↦ by
      rw [gaussLobatto3PeanoKernel_def]; split_ifs with hle
      · have hs' : s = 1 / 2 := le_antisymm hle hs.1; subst hs'; simp only [K₂]; norm_num
      · rfl)
    (fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      have hdK := hasDerivAt_poly5 (f := K₁) 0 0 0 (-(1 / 36)) (1 / 24) 0 s
        (s ^ 3 / 6 - s ^ 2 / 12) (fun _ ↦ by simp only [K₁]; ring) (by ring)
      have hd1 := hasDerivAt_poly5 (f := fun t ↦ t ^ 3 / 6 - t ^ 2 / 12) 0 0 (-(1 / 12)) (1 / 6)
        0 0 s (s ^ 2 / 2 - s / 6) (fun _ ↦ by ring) (by ring)
      have hd2 := hasDerivAt_poly5 (f := fun t ↦ t ^ 2 / 2 - t / 6) 0 (-(1 / 6)) (1 / 2) 0 0 0 s
        (s - 1 / 6) (fun _ ↦ by ring) (by ring)
      convert (((hdK.mul (hf₃ s hs01)).sub (hd1.mul (hf₂ s hs01))).add
        (hd2.mul (hf₁ s hs01))).sub (((hasDerivAt_id' s).sub_const (1 / 6)).mul (hf s hs01))
        using 1; ring)
    (fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
      have hdK := hasDerivAt_poly5 (f := K₂) (1 / 72) (-(1 / 12)) (1 / 6) (-(5 / 36)) (1 / 24) 0 s
        (-((1 - s) ^ 3 / 6 - (1 - s) ^ 2 / 12)) (fun _ ↦ by simp only [K₂]; ring) (by ring)
      have hd1 := hasDerivAt_poly5 (f := fun t ↦ (1 - t) ^ 3 / 6 - (1 - t) ^ 2 / 12) (1 / 12)
        (-(1 / 3)) (5 / 12) (-(1 / 6)) 0 0 s (-((1 - s) ^ 2 / 2 - (1 - s) / 6))
        (fun _ ↦ by ring) (by ring)
      have hd2 := hasDerivAt_poly5 (f := fun t ↦ (1 - t) ^ 2 / 2 - (1 - t) / 6) (1 / 3) (-(5 / 6))
        (1 / 2) 0 0 0 s (-((1 - s) - 1 / 6)) (fun _ ↦ by ring) (by ring)
      convert (((hdK.mul (hf₃ s hs01)).add (hd1.mul (hf₂ s hs01))).add
        (hd2.mul (hf₁ s hs01))).add
        ((((hasDerivAt_id' s).const_sub 1).sub_const (1 / 6)).mul (hf s hs01)) using 1; ring)
  rw [← hmain]; congr 1
  rw [gaussLobatto3Unit_eq]; simp only [F₁, F₂, K₁, K₂, smul_eq_mul]; ring

/-- Exact quartic error of unit-interval 3-point Gauss–Lobatto quadrature: $-1/120$. -/
theorem integral_pow_four_sub_gaussLobatto3Unit :
    (∫ s in (0 : ℝ)..1, s ^ 4) - gaussLobatto3Unit (fun s ↦ s ^ 4) = -(1 / 120) := by
  rw [integral_pow, gaussLobatto3Unit_eq]; simp only [smul_eq_mul]; norm_num

/-- Quartic sharpness witness for `abs_integral_sub_gaussLobatto3Unit_le`: $f(s) = s^4$ has
$f^{(4)} \equiv 24$ and achieves error $1/120 = 24 / 2880$. -/
theorem abs_integral_pow_four_sub_gaussLobatto3Unit :
    |(∫ s in (0 : ℝ)..1, s ^ 4) - gaussLobatto3Unit (fun s ↦ s ^ 4)| = 1 / 120 := by
  rw [integral_pow_four_sub_gaussLobatto3Unit]; norm_num

/-- The 3-point Gauss–Lobatto Peano kernel integrates to $-1/2880$ on $[0, 1]$. -/
theorem integral_gaussLobatto3PeanoKernel :
    ∫ s in (0 : ℝ)..1, gaussLobatto3PeanoKernel s = -(1 / 2880) := by
  have hrep := integral_sub_gaussLobatto3Unit_eq_peano
    (f := fun s ↦ s ^ 4) (f₁ := fun s ↦ 4 * s ^ 3)
    (f₂ := fun s ↦ 12 * s ^ 2) (f₃ := fun s ↦ 24 * s) (f₄ := fun _ ↦ 24)
    (fun s _ ↦ hasDerivAt_poly5 0 0 0 0 1 0 s _ (fun _ ↦ by ring) (by ring))
    (fun s _ ↦ hasDerivAt_poly5 0 0 0 4 0 0 s _ (fun _ ↦ by ring) (by ring))
    (fun s _ ↦ hasDerivAt_poly5 0 0 12 0 0 0 s _ (fun _ ↦ by ring) (by ring))
    (fun s _ ↦ hasDerivAt_poly5 0 24 0 0 0 0 s _ (fun _ ↦ by ring) (by ring)) continuousOn_const
  rw [integral_pow_four_sub_gaussLobatto3Unit, intervalIntegral.integral_mul_const] at hrep
  linarith

/-- The $L^1$ norm of the 3-point Gauss–Lobatto Peano kernel on $[0, 1]$ is $1/2880$. -/
theorem integral_abs_gaussLobatto3PeanoKernel :
    ∫ s in (0 : ℝ)..1, |gaussLobatto3PeanoKernel s| = 1 / 2880 := by
  have hc : ∫ s in (0 : ℝ)..1, |gaussLobatto3PeanoKernel s| =
      ∫ s in (0 : ℝ)..1, -gaussLobatto3PeanoKernel s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; exact abs_of_nonpos (gaussLobatto3PeanoKernel_nonpos hs)
  rw [hc, intervalIntegral.integral_neg, integral_gaussLobatto3PeanoKernel]; norm_num

/-- **Sharp $C^4$ error bound for unit-interval 3-point Gauss–Lobatto quadrature**:
$|\int_0^1 f(s)\,ds - Q_{\mathrm{GL3}}(f)| \le M_4 / 2880$. -/
theorem abs_integral_sub_gaussLobatto3Unit_le {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {M₄ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hcont₄ : ContinuousOn f₄ (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f₄ s| ≤ M₄) :
    |(∫ s in (0 : ℝ)..1, f s) - gaussLobatto3Unit f| ≤ M₄ / 2880 := by
  rw [integral_sub_gaussLobatto3Unit_eq_peano hf hf₁ hf₂ hf₃ hcont₄]
  exact (abs_integral_mul_le_of_bound continuous_gaussLobatto3PeanoKernel.continuousOn hcont₄
    hbound).trans_eq (by rw [integral_abs_gaussLobatto3PeanoKernel]; ring)

/-! ### $(1 - s)$-Weighted 3-Point Gauss–Lobatto Taylor Remainder Quadrature -/

/-- The $(1 - s)$-weighted 3-point Gauss–Lobatto quadrature rule on $[0, 1]$:
$\frac{1}{6} \psi(0) + \frac{1}{3} \psi(1/2)$. -/
def weightedTaylorQuad3 (ψ : ℝ → ℝ) : ℝ := (1 / 6 : ℝ) * ψ 0 + (1 / 3 : ℝ) * ψ (1 / 2)

theorem weightedTaylorQuad3_def (ψ : ℝ → ℝ) :
    weightedTaylorQuad3 ψ = (1 / 6 : ℝ) * ψ 0 + (1 / 3 : ℝ) * ψ (1 / 2) := rfl

/-- Applying `gaussLobatto3Unit` to $s \mapsto (1 - s)\psi(s)$ yields `weightedTaylorQuad3 ψ`. -/
theorem weightedTaylorQuad3_eq_gaussLobatto3Unit (ψ : ℝ → ℝ) :
    gaussLobatto3Unit (fun s ↦ (1 - s) * ψ s) = weightedTaylorQuad3 ψ := by
  rw [gaussLobatto3Unit_eq, weightedTaylorQuad3_def]; simp only [smul_eq_mul]; ring

@[simp, grind =] theorem weightedTaylorQuad3_zero :
    weightedTaylorQuad3 (fun _ ↦ 0) = 0 := by simp [weightedTaylorQuad3_def]

@[simp] theorem weightedTaylorQuad3_const (c : ℝ) :
    weightedTaylorQuad3 (fun _ ↦ c) = c / 2 := by rw [weightedTaylorQuad3_def]; ring

theorem weightedTaylorQuad3_add (ψ φ : ℝ → ℝ) :
    weightedTaylorQuad3 (fun s ↦ ψ s + φ s) = weightedTaylorQuad3 ψ + weightedTaylorQuad3 φ := by
  simp only [weightedTaylorQuad3_def]; ring

theorem weightedTaylorQuad3_sub (ψ φ : ℝ → ℝ) :
    weightedTaylorQuad3 (fun s ↦ ψ s - φ s) = weightedTaylorQuad3 ψ - weightedTaylorQuad3 φ := by
  simp only [weightedTaylorQuad3_def]; ring

theorem weightedTaylorQuad3_smul (c : ℝ) (ψ : ℝ → ℝ) :
    weightedTaylorQuad3 (fun s ↦ c * ψ s) = c * weightedTaylorQuad3 ψ := by
  simp only [weightedTaylorQuad3_def]; ring

@[simp] theorem weightedTaylorQuad3_neg (ψ : ℝ → ℝ) :
    weightedTaylorQuad3 (fun s ↦ -ψ s) = -weightedTaylorQuad3 ψ := by
  simp only [weightedTaylorQuad3_def]; ring

/-- Quadratic exactness of the $(1 - s)$-weighted 3-point quadrature rule on $[0, 1]$. -/
theorem integral_one_sub_mul_quadratic_eq_weightedTaylorQuad3 (c₀ c₁ c₂ : ℝ) :
    ∫ s in (0 : ℝ)..1, (1 - s) * (c₀ + c₁ * s + c₂ * s ^ 2) =
      weightedTaylorQuad3 (fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2) := by
  have hpoly : (fun s : ℝ ↦ (1 - s) * (c₀ + c₁ * s + c₂ * s ^ 2)) =
      fun s ↦ c₀ + (c₁ - c₀) * s + (c₂ - c₁) * s ^ 2 + (-c₂) * s ^ 3 := by funext s; ring
  rw [← weightedTaylorQuad3_eq_gaussLobatto3Unit, hpoly, integral_cubic_eq_gaussLobatto3Unit]

/-- The Peano kernel for the $(1 - s)$-weighted 3-point quadrature rule on $[0, 1]$:
$W(s) = s^2(s^2 - 4s + 2)/24$ for $s \le 1/2$ and $(1 - s)^4 / 24$ for $s > 1/2$. -/
def weightedTaylorQuad3PeanoKernel (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then s ^ 2 * (s ^ 2 - 4 * s + 2) / 24 else (1 - s) ^ 4 / 24

theorem weightedTaylorQuad3PeanoKernel_def (s : ℝ) :
    weightedTaylorQuad3PeanoKernel s =
      if s ≤ 1 / 2 then s ^ 2 * (s ^ 2 - 4 * s + 2) / 24 else (1 - s) ^ 4 / 24 := rfl

@[simp, grind =] theorem weightedTaylorQuad3PeanoKernel_zero :
    weightedTaylorQuad3PeanoKernel 0 = 0 := by rw [weightedTaylorQuad3PeanoKernel_def]; norm_num

@[simp, grind =] theorem weightedTaylorQuad3PeanoKernel_one :
    weightedTaylorQuad3PeanoKernel 1 = 0 := by rw [weightedTaylorQuad3PeanoKernel_def]; norm_num

theorem weightedTaylorQuad3PeanoKernel_half :
    weightedTaylorQuad3PeanoKernel (1 / 2) = 1 / 384 := by
  rw [weightedTaylorQuad3PeanoKernel_def]; norm_num

/-- The $(1 - s)$-weighted Peano kernel is everywhere nonnegative on $\mathbb{R}$. -/
theorem weightedTaylorQuad3PeanoKernel_nonneg (s : ℝ) :
    0 ≤ weightedTaylorQuad3PeanoKernel s := by
  rw [weightedTaylorQuad3PeanoKernel_def]; split_ifs
  · have : 0 ≤ s ^ 2 - 4 * s + 2 := by nlinarith [sq_nonneg (2 - s)]
    have : 0 ≤ s ^ 2 := sq_nonneg s; nlinarith
  · positivity

/-- The $(1 - s)$-weighted Peano kernel is continuous on all of $\mathbb{R}$. -/
theorem continuous_weightedTaylorQuad3PeanoKernel : Continuous weightedTaylorQuad3PeanoKernel :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ hs ↦ by
    rw [hs]; norm_num

/-- **Exact $C^3$ Peano kernel representation for $(1 - s)$-weighted 3-point quadrature**:
$\int_0^1 (1 - s)\psi(s)\,ds - Q_W(\psi) = \int_0^1 W(s)\psi'''(s)\,ds$. -/
theorem integral_one_sub_mul_sub_weightedTaylorQuad3_eq_peano {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ₁ s) s)
    (hψ₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ₁ (ψ₂ s) s)
    (hψ₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ₂ (ψ₃ s) s)
    (hcont₃ : ContinuousOn ψ₃ (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, (1 - s) * ψ s) - weightedTaylorQuad3 ψ =
      ∫ s in (0 : ℝ)..1, weightedTaylorQuad3PeanoKernel s * ψ₃ s := by
  let W₁ : ℝ → ℝ := fun s ↦ s ^ 2 * (s ^ 2 - 4 * s + 2) / 24
  let W₂ : ℝ → ℝ := fun s ↦ (1 - s) ^ 4 / 24
  let G₁ : ℝ → ℝ := fun s ↦
    W₁ s * ψ₂ s - (s ^ 3 / 6 - s ^ 2 / 2 + s / 6) * ψ₁ s + (s ^ 2 / 2 - s + 1 / 6) * ψ s
  let G₂ : ℝ → ℝ := fun s ↦
    W₂ s * ψ₂ s + ((1 - s) ^ 3 / 6) * ψ₁ s + ((1 - s) ^ 2 / 2) * ψ s
  have hmain := integral_peano_split_half (K₁ := W₁) (K₂ := W₂) (F₁ := G₁) (F₂ := G₂)
    (w := fun s ↦ (1 - s) * ψ s)
    continuous_weightedTaylorQuad3PeanoKernel (by fun_prop) (by fun_prop)
    ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).continuousOn.mul
      (continuousOn_of_hasDerivAt_Icc hψ)) hcont₃
    (fun s hs ↦ by
      rw [weightedTaylorQuad3PeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h])
    (fun s hs ↦ by
      rw [weightedTaylorQuad3PeanoKernel_def]; split_ifs with hle
      · have hs' : s = 1 / 2 := le_antisymm hle hs.1; subst hs'; simp only [W₂]; norm_num
      · rfl)
    (fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      have hdW := hasDerivAt_poly5 (f := W₁) 0 0 (1 / 12) (-(1 / 6)) (1 / 24) 0 s
        (s ^ 3 / 6 - s ^ 2 / 2 + s / 6) (fun _ ↦ by simp only [W₁]; ring) (by ring)
      have hd1 := hasDerivAt_poly5 (f := fun t ↦ t ^ 3 / 6 - t ^ 2 / 2 + t / 6) 0 (1 / 6)
        (-(1 / 2)) (1 / 6) 0 0 s (s ^ 2 / 2 - s + 1 / 6) (fun _ ↦ by ring) (by ring)
      have hd2 := hasDerivAt_poly5 (f := fun t ↦ t ^ 2 / 2 - t + 1 / 6) (1 / 6) (-1) (1 / 2)
        0 0 0 s (s - 1) (fun _ ↦ by ring) (by ring)
      convert ((hdW.mul (hψ₂ s hs01)).sub (hd1.mul (hψ₁ s hs01))).add (hd2.mul (hψ s hs01))
        using 1; ring)
    (fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
      have hdW := hasDerivAt_poly5 (f := W₂) (1 / 24) (-(1 / 6)) (1 / 4) (-(1 / 6)) (1 / 24) 0 s
        (-((1 - s) ^ 3 / 6)) (fun _ ↦ by simp only [W₂]; ring) (by ring)
      have hd1 := hasDerivAt_poly5 (f := fun t ↦ (1 - t) ^ 3 / 6) (1 / 6) (-(1 / 2)) (1 / 2)
        (-(1 / 6)) 0 0 s (-((1 - s) ^ 2 / 2)) (fun _ ↦ by ring) (by ring)
      have hd2 := hasDerivAt_poly5 (f := fun t ↦ (1 - t) ^ 2 / 2) (1 / 2) (-1) (1 / 2) 0 0 0 s
        (-(1 - s)) (fun _ ↦ by ring) (by ring)
      convert ((hdW.mul (hψ₂ s hs01)).add (hd1.mul (hψ₁ s hs01))).add (hd2.mul (hψ s hs01))
        using 1; ring)
  rw [← hmain]; congr 1
  rw [weightedTaylorQuad3_def]; simp only [G₁, G₂, W₁, W₂]; ring

/-- Cubic sharpness witness for `abs_integral_one_sub_mul_sub_weightedTaylorQuad3_le`:
$\psi(s) = s^3$ has $\psi''' \equiv 6$ and achieves error $1/120 = 6/720$. -/
theorem integral_one_sub_mul_pow_three_sub_weightedTaylorQuad3 :
    (∫ s in (0 : ℝ)..1, (1 - s) * s ^ 3) - weightedTaylorQuad3 (fun s ↦ s ^ 3) = 1 / 120 := by
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ t ^ 4 / 4 - t ^ 5 / 5) ((1 - s) * s ^ 3) s := fun s _ ↦
    hasDerivAt_poly5 0 0 0 0 (1 / 4) (-(1 / 5)) s _ (fun _ ↦ by ring) (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * s ^ 3).intervalIntegrable 0 1),
    weightedTaylorQuad3_def]
  norm_num

/-- The $(1 - s)$-weighted Peano kernel integrates to $1/720$ on $[0, 1]$. -/
theorem integral_weightedTaylorQuad3PeanoKernel :
    ∫ s in (0 : ℝ)..1, weightedTaylorQuad3PeanoKernel s = 1 / 720 := by
  have hrep := integral_one_sub_mul_sub_weightedTaylorQuad3_eq_peano
    (ψ := fun s ↦ s ^ 3) (ψ₁ := fun s ↦ 3 * s ^ 2) (ψ₂ := fun s ↦ 6 * s) (ψ₃ := fun _ ↦ 6)
    (fun s _ ↦ hasDerivAt_poly5 0 0 0 1 0 0 s _ (fun _ ↦ by ring) (by ring))
    (fun s _ ↦ hasDerivAt_poly5 0 0 3 0 0 0 s _ (fun _ ↦ by ring) (by ring))
    (fun s _ ↦ hasDerivAt_poly5 0 6 0 0 0 0 s _ (fun _ ↦ by ring) (by ring)) continuousOn_const
  rw [integral_one_sub_mul_pow_three_sub_weightedTaylorQuad3,
    intervalIntegral.integral_mul_const] at hrep
  linarith

/-- **Sharp $C^3$ error bound for the $(1 - s)$-weighted 3-point quadrature rule**:
$|\int_0^1 (1 - s)\psi(s)\,ds - Q_W(\psi)| \le M_3 / 720$. -/
theorem abs_integral_one_sub_mul_sub_weightedTaylorQuad3_le {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {M₃ : ℝ}
    (hψ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ₁ s) s)
    (hψ₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ₁ (ψ₂ s) s)
    (hψ₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ₂ (ψ₃ s) s)
    (hcont₃ : ContinuousOn ψ₃ (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |ψ₃ s| ≤ M₃) :
    |(∫ s in (0 : ℝ)..1, (1 - s) * ψ s) - weightedTaylorQuad3 ψ| ≤ M₃ / 720 := by
  rw [integral_one_sub_mul_sub_weightedTaylorQuad3_eq_peano hψ hψ₁ hψ₂ hcont₃]
  have habs : ∫ s in (0 : ℝ)..1, |weightedTaylorQuad3PeanoKernel s| = 1 / 720 :=
    (intervalIntegral.integral_congr fun s _ ↦
      abs_of_nonneg (weightedTaylorQuad3PeanoKernel_nonneg s)).trans
      integral_weightedTaylorQuad3PeanoKernel
  exact (abs_integral_mul_le_of_bound continuous_weightedTaylorQuad3PeanoKernel.continuousOn hcont₃
    hbound).trans_eq (by rw [habs]; ring)

/-! ### Midpoint Elimination and Two-Point Hermite–Taylor Expansion -/

/-- Two-point Hermite–Taylor (Euler–Maclaurin) approximation of $f(1)$ from endpoint values
$(u_0, g_0, h_0)$ at $0$ and $(g_1, h_1)$ at $1$:
$u_0 + \frac{1}{2}(g_0 + g_1) + \frac{1}{12}(h_0 - h_1)$. -/
def hermiteTwoPointEval (u₀ g₀ h₀ g₁ h₁ : ℝ) : ℝ :=
  u₀ + (1 / 2 : ℝ) * (g₀ + g₁) + (1 / 12 : ℝ) * (h₀ - h₁)

/-- Residual of the two-point Hermite–Taylor expansion:
$u_1 - \bigl(u_0 + \frac{1}{2}(g_0 + g_1) + \frac{1}{12}(h_0 - h_1)\bigr)$. -/
def hermiteTwoPointResidual (u₀ u₁ g₀ g₁ h₀ h₁ : ℝ) : ℝ :=
  u₁ - hermiteTwoPointEval u₀ g₀ h₀ g₁ h₁

theorem hermiteTwoPointEval_def (u₀ g₀ h₀ g₁ h₁ : ℝ) :
    hermiteTwoPointEval u₀ g₀ h₀ g₁ h₁ =
      u₀ + (1 / 2 : ℝ) * (g₀ + g₁) + (1 / 12 : ℝ) * (h₀ - h₁) := rfl

theorem hermiteTwoPointResidual_def (u₀ u₁ g₀ g₁ h₀ h₁ : ℝ) :
    hermiteTwoPointResidual u₀ u₁ g₀ g₁ h₀ h₁ =
      u₁ - hermiteTwoPointEval u₀ g₀ h₀ g₁ h₁ := rfl

theorem hermiteTwoPointResidual_eq_sub (u₀ u₁ g₀ g₁ h₀ h₁ : ℝ) :
    hermiteTwoPointResidual u₀ u₁ g₀ g₁ h₀ h₁ =
      (u₁ - u₀) - (1 / 2 : ℝ) * (g₀ + g₁) - (1 / 12 : ℝ) * (h₀ - h₁) := by
  rw [hermiteTwoPointResidual_def, hermiteTwoPointEval_def]; ring

@[simp, grind =] theorem hermiteTwoPointEval_zero : hermiteTwoPointEval 0 0 0 0 0 = 0 := by
  simp [hermiteTwoPointEval_def]

@[simp, grind =] theorem hermiteTwoPointResidual_zero :
    hermiteTwoPointResidual 0 0 0 0 0 0 = 0 := by simp [hermiteTwoPointResidual_def]

/-- **Midpoint elimination equivalence** in any real vector space $F$:
$\frac{1}{6} a + \frac{2}{3} m + \frac{1}{6} b = \delta \iff
m = \frac{3}{2} \delta - \frac{1}{4}(a + b)$. -/
theorem midpoint_elimination_iff {F : Type*} [AddCommGroup F] [Module ℝ F] (a m b δ : F) :
    (1 / 6 : ℝ) • a + (2 / 3 : ℝ) • m + (1 / 6 : ℝ) • b = δ ↔
      m = (3 / 2 : ℝ) • δ - (1 / 4 : ℝ) • (a + b) :=
  ⟨fun h ↦ by rw [← h]; module, fun hm ↦ by rw [hm]; module⟩

/-- Midpoint elimination formulated directly on `gaussLobatto3Unit`. -/
theorem gaussLobatto3Unit_eq_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ℝ → F) (δ : F) :
    gaussLobatto3Unit f = δ ↔ f (1 / 2) = (3 / 2 : ℝ) • δ - (1 / 4 : ℝ) • (f 0 + f 1) := by
  rw [gaussLobatto3Unit_eq]; exact midpoint_elimination_iff (f 0) (f (1 / 2)) (f 1) δ

/-- Exact algebraic identity linking the two-point Hermite–Taylor evaluation to midpoint elimination
between `weightedTaylorQuad3` and `gaussLobatto3Unit`. -/
theorem hermiteTwoPointEval_eq_weightedTaylorQuad3_elim (u₀ g₀ g₁ : ℝ) (h : ℝ → ℝ) :
    hermiteTwoPointEval u₀ g₀ (h 0) g₁ (h 1) =
      u₀ + g₀ + weightedTaylorQuad3 h + (1 / 2 : ℝ) * ((g₁ - g₀) - gaussLobatto3Unit h) := by
  rw [hermiteTwoPointEval_def, weightedTaylorQuad3_def, gaussLobatto3Unit_eq]
  simp only [smul_eq_mul]; ring

/-- When $Q_{\mathrm{GL3}}(h) = g_1 - g_0$, the two-point Hermite–Taylor evaluation equals
$u_0 + g_0 + Q_W(h)$ with the midpoint value $h(1/2)$ eliminated. -/
theorem hermiteTwoPointEval_eq_add_weightedTaylorQuad3_of_gaussLobatto3Unit {u₀ g₀ g₁ : ℝ}
    {h : ℝ → ℝ} (hh : gaussLobatto3Unit h = g₁ - g₀) :
    hermiteTwoPointEval u₀ g₀ (h 0) g₁ (h 1) = u₀ + g₀ + weightedTaylorQuad3 h := by
  rw [hermiteTwoPointEval_eq_weightedTaylorQuad3_elim, hh, sub_self, mul_zero, add_zero]

/-! ### Exact Peano Representations and Error Bounds of Orders 3, 4, and 5 -/

/-- **Order-3 Peano kernel representation for the two-point Hermite–Taylor residual**:
$R_2(f) = \int_0^1 \frac{1 - 6s + 6s^2}{12} f'''(s)\,ds$. -/
theorem hermiteTwoPointResidual_eq_peano_three {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hcont₃ : ContinuousOn f₃ (Icc 0 1)) :
    hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1) =
      ∫ s in (0 : ℝ)..1, ((1 - 6 * s + 6 * s ^ 2) / 12) * f₃ s := by
  let F : ℝ → ℝ := fun s ↦ ((1 - 6 * s + 6 * s ^ 2) / 12) * f₂ s - (s - 1 / 2) * f₁ s + f s
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - 6 * s + 6 * s ^ 2) / 12) * f₃ s) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hd0 := hasDerivAt_poly5 (f := fun t ↦ (1 - 6 * t + 6 * t ^ 2) / 12) (1 / 12) (-(1 / 2))
      (1 / 2) 0 0 0 s (s - 1 / 2) (fun _ ↦ by ring) (by ring)
    convert ((hd0.mul (hf₂ s hs)).sub (((hasDerivAt_id' s).sub_const (1 / 2)).mul (hf₁ s hs))).add
      (hf s hs) using 1; ring
  have hint := intervalIntegrable_Icc zero_le_one
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - 6 * s + 6 * s ^ 2) / 12).continuousOn.mul hcont₃)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hermiteTwoPointResidual_eq_sub]
  simp only [F]; ring

/-- **Order-3 error bound for the two-point Hermite–Taylor residual**:
if $|f'''(s)| \le M_3$ on $[0, 1]$, then $|R_2(f)| \le M_3 / 12$. -/
theorem abs_hermiteTwoPointResidual_le_of_deriv_three {f f₁ f₂ f₃ : ℝ → ℝ} {M₃ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hcont₃ : ContinuousOn f₃ (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f₃ s| ≤ M₃) :
    |hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1)| ≤ M₃ / 12 := by
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hbound 0 (by norm_num))
  rw [hermiteTwoPointResidual_eq_peano_three hf hf₁ hf₂ hcont₃]
  have hK_le : ∫ s in (0 : ℝ)..1, |(1 - 6 * s + 6 * s ^ 2) / 12| ≤ 1 / 12 :=
    (intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦ |(1 - 6 * s + 6 * s ^ 2) / 12|).intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (1 / 12 : ℝ))) fun s hs ↦ by
        rw [abs_div, show |(12 : ℝ)| = 12 by norm_num]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith [hs.1, hs.2],
          by nlinarith [hs.1, hs.2]⟩) (by norm_num)).trans_eq (by simp)
  exact (abs_integral_mul_le_of_bound
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - 6 * s + 6 * s ^ 2) / 12).continuousOn
    hcont₃ hbound).trans ((mul_le_mul_of_nonneg_left hK_le hM₃).trans_eq (by ring))

/-- **Order-4 Peano kernel representation for the two-point Hermite–Taylor residual**:
$R_2(f) = -\int_0^1 \frac{s(1 - s)(1 - 2s)}{12} f^{(4)}(s)\,ds$. -/
theorem hermiteTwoPointResidual_eq_peano_four {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hcont₄ : ContinuousOn f₄ (Icc 0 1)) :
    hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1) =
      -∫ s in (0 : ℝ)..1, (s * (1 - s) * (1 - 2 * s) / 12) * f₄ s := by
  rw [hermiteTwoPointResidual_eq_peano_three hf hf₁ hf₂ (continuousOn_of_hasDerivAt_Icc hf₃)]
  exact integral_mul_eq_neg_integral_deriv (Q := fun s ↦ s * (1 - s) * (1 - 2 * s) / 12)
    (Q' := fun s ↦ (1 - 6 * s + 6 * s ^ 2) / 12)
    (fun s _ ↦ hasDerivAt_poly5 0 (1 / 12) (-(1 / 4)) (1 / 6) 0 0 s _ (fun _ ↦ by ring) (by ring))
    (by fun_prop) (by norm_num) (by norm_num) hf₃ hcont₄

/-- **Sharp order-4 error bound for the two-point Hermite–Taylor residual**:
if $|f^{(4)}(s)| \le M_4$ on $[0, 1]$, then $|R_2(f)| \le M_4 / 192$. -/
theorem abs_hermiteTwoPointResidual_le_of_deriv_four {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {M₄ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hcont₄ : ContinuousOn f₄ (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f₄ s| ≤ M₄) :
    |hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1)| ≤ M₄ / 192 := by
  rw [hermiteTwoPointResidual_eq_peano_four hf hf₁ hf₂ hf₃ hcont₄, abs_neg]
  let Q : ℝ → ℝ := fun s ↦ s * (1 - s) * (1 - 2 * s) / 12
  have hL : ∫ s in (0 : ℝ)..(1 / 2), |Q s| = 1 / 384 := by
    have hc : ∫ s in (0 : ℝ)..(1 / 2), |Q s| = ∫ s in (0 : ℝ)..(1 / 2), Q s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        exact abs_of_nonneg (by
          have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
          dsimp only [Q]; nlinarith [hs.2])
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_poly5 (f := fun t ↦ (t ^ 2 / 2 - t ^ 3 + t ^ 4 / 2) / 12)
        0 0 (1 / 24) (-(1 / 12)) (1 / 24) 0 s (Q s) (fun _ ↦ by ring) (by simp only [Q]; ring))
      ((by fun_prop : Continuous Q).intervalIntegrable 0 (1 / 2))]; norm_num
  have hR : ∫ s in (1 / 2 : ℝ)..1, |Q s| = 1 / 384 := by
    have hsymm := intervalIntegral.integral_comp_sub_left (fun s ↦ |Q s|) 1 (a := (0 : ℝ))
      (b := 1 / 2)
    have hEq : ∫ s in (0 : ℝ)..(1 / 2), |Q (1 - s)| = ∫ s in (0 : ℝ)..(1 / 2), |Q s| :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show Q (1 - s) = -Q s by simp only [Q]; ring, abs_neg]
    norm_num at hsymm; linarith
  have hQ_int : ∫ s in (0 : ℝ)..1, |Q s| = 1 / 192 := by
    have hcontQ : Continuous fun s : ℝ ↦ |Q s| := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcontQ.intervalIntegrable 0 (1 / 2)) (hcontQ.intervalIntegrable (1 / 2) 1), hL, hR]
    norm_num
  exact (abs_integral_mul_le_of_bound (by fun_prop : Continuous Q).continuousOn hcont₄
    hbound).trans_eq (by rw [hQ_int]; ring)

/-- **Order-5 Peano kernel representation for the two-point Hermite–Taylor residual**:
$R_2(f) = \frac{1}{24} \int_0^1 s^2(1 - s)^2 f^{(5)}(s)\,ds$. -/
theorem hermiteTwoPointResidual_eq_peano_five {f f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hf₄ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₄ (f₅ s) s)
    (hcont₅ : ContinuousOn f₅ (Icc 0 1)) :
    hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1) =
      (1 / 24 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s) ^ 2 * f₅ s := by
  rw [hermiteTwoPointResidual_eq_peano_four hf hf₁ hf₂ hf₃ (continuousOn_of_hasDerivAt_Icc hf₄)]
  have hibp := integral_mul_eq_neg_integral_deriv (Q := fun s ↦ s ^ 2 * (1 - s) ^ 2 / 24)
    (Q' := fun s ↦ s * (1 - s) * (1 - 2 * s) / 12)
    (fun s _ ↦ hasDerivAt_poly5 0 0 (1 / 24) (-(1 / 12)) (1 / 24) 0 s _ (fun _ ↦ by ring) (by ring))
    (by fun_prop) (by norm_num) (by norm_num) hf₄ hcont₅
  rw [hibp, neg_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Sharp order-5 error bound for the two-point Hermite–Taylor residual**:
if $|f^{(5)}(s)| \le M_5$ on $[0, 1]$, then $|R_2(f)| \le M_5 / 720$. -/
theorem abs_hermiteTwoPointResidual_le_of_deriv_five {f f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} {M₅ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₃ (f₄ s) s)
    (hf₄ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₄ (f₅ s) s)
    (hcont₅ : ContinuousOn f₅ (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f₅ s| ≤ M₅) :
    |hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1)| ≤ M₅ / 720 := by
  rw [hermiteTwoPointResidual_eq_peano_five hf hf₁ hf₂ hf₃ hf₄ hcont₅,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24)]
  have hK_int : ∫ s in (0 : ℝ)..1, |s ^ 2 * (1 - s) ^ 2| = 1 / 30 := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ s ^ 2 * (1 - s) ^ 2)
      fun _ _ ↦ abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_poly5 (f := fun t ↦ t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5)
        0 0 0 (1 / 3) (-(1 / 2)) (1 / 5) s _ (fun _ ↦ by ring) (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 * (1 - s) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have hle := abs_integral_mul_le_of_bound
    (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 * (1 - s) ^ 2).continuousOn hcont₅ hbound
  rw [hK_int] at hle; linarith

/-- Quartic exactness of the two-point Hermite–Taylor expansion on polynomials of degree $\le 4$. -/
theorem hermiteTwoPointResidual_quartic_eq_zero (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    let p : ℝ → ℝ := fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4
    let p₁ : ℝ → ℝ := fun s ↦ c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 + 4 * c₄ * s ^ 3
    let p₂ : ℝ → ℝ := fun s ↦ 2 * c₂ + 6 * c₃ * s + 12 * c₄ * s ^ 2
    hermiteTwoPointResidual (p 0) (p 1) (p₁ 0) (p₁ 1) (p₂ 0) (p₂ 1) = 0 := by
  simp only [hermiteTwoPointResidual_eq_sub]; ring

/-- Quintic sharpness witness for `abs_hermiteTwoPointResidual_le_of_deriv_five`: $f(s) = s^5$ has
$f^{(5)} \equiv 120$ and achieves exact residual $1/6 = 120 / 720$. -/
theorem hermiteTwoPointResidual_pow_five :
    let f : ℝ → ℝ := fun s ↦ s ^ 5
    let f₁ : ℝ → ℝ := fun s ↦ 5 * s ^ 4
    let f₂ : ℝ → ℝ := fun s ↦ 20 * s ^ 3
    hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1) = 1 / 6 := by
  simp only [hermiteTwoPointResidual_eq_sub]; norm_num

/-! ### Directional Taylor Remainder, Kinematic Gradient Integral, and Euclidean Bounds -/

/-- Exact 1D second-order Taylor identity with $(1 - s)$-weighted integral remainder on $[0, 1]$:
$f(1) = f(0) + f'(0) + \int_0^1 (1 - s) f''(s)\,ds$. -/
theorem taylor_second_order_integral_remainder {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ s) s)
    (hf₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s)
    (hcont₂ : ContinuousOn f₂ (Icc 0 1)) :
    f 1 = f 0 + f₁ 0 + ∫ s in (0 : ℝ)..1, (1 - s) * f₂ s := by
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t + (1 - t) * f₁ t) ((1 - s) * f₂ s) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    convert (hf s hs).add (((hasDerivAt_id' s).const_sub 1).mul (hf₁ s hs)) using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (intervalIntegrable_Icc zero_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).continuousOn.mul hcont₂))
  norm_num at h; linarith

/-- **Multivariate directional second-order Taylor identity with $(1 - s)$-weighted Hessian integral
remainder**: $u(x + \xi) = u(x) + g(x) \cdot \xi +
\int_0^1 (1 - s)\, \xi^\top H(x + s\xi)\xi\,ds$. -/
theorem directional_taylor_second_order_integral_remainder {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)} {H : (ι → ℝ) → Matrix ι ι ℝ} {x ξ : ι → ℝ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ u (x + t • ξ)) (g (x + s • ξ) ⬝ᵥ ξ) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ g (x + t • ξ) ⬝ᵥ ξ) (ξ ⬝ᵥ (H (x + s • ξ) *ᵥ ξ)) s)
    (hcont : ContinuousOn (fun s : ℝ ↦ ξ ⬝ᵥ (H (x + s • ξ) *ᵥ ξ)) (Icc 0 1)) :
    u (x + ξ) = u x + g x ⬝ᵥ ξ + ∫ s in (0 : ℝ)..1, (1 - s) * (ξ ⬝ᵥ (H (x + s • ξ) *ᵥ ξ)) := by
  simpa using taylor_second_order_integral_remainder h1 h2 hcont

/-- **Kinematic gradient integral identity** (coordinatewise FTC along $s \mapsto x + s\xi$):
$g_k(x + \xi) - g_k(x) = \int_0^1 (H(x + s\xi)\xi)_k\,ds$. -/
theorem gradient_coord_sub_eq_integral_hessian_mulVec {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → (ι → ℝ)} {H : (ι → ℝ) → Matrix ι ι ℝ} {x ξ : ι → ℝ} (k : ι)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ g (x + t • ξ) k) ((H (x + s • ξ) *ᵥ ξ) k) s)
    (hcont : ContinuousOn (fun s : ℝ ↦ (H (x + s • ξ) *ᵥ ξ) k) (Icc 0 1)) :
    g (x + ξ) k - g x k = ∫ s in (0 : ℝ)..1, (H (x + s • ξ) *ᵥ ξ) k := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (by rwa [uIcc_of_le zero_le_one] at hs))
    (intervalIntegrable_Icc zero_le_one hcont)
  simpa using h.symm

/-- Euclidean $L^2$ Cauchy–Schwarz inequality for `dotProduct`:
$|a \cdot b| \le \|a\|_2 \|b\|_2$ via `WithLp.toLp 2`. -/
theorem abs_dotProduct_le_euclid_norm_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    |a ⬝ᵥ b| ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have hinner : inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = a ⬝ᵥ b := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← hinner]; exact abs_real_inner_le_norm (WithLp.toLp 2 a) (WithLp.toLp 2 b)

/-- The Euclidean $L^2$ (Frobenius) norm of the vectorized outer product $\xi\xi^\top$ equals
$\|\xi\|_2^2$. -/
theorem norm_toLp_vec_vecMulVec {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    ‖WithLp.toLp 2 (Matrix.vecMulVec ξ ξ).vec‖ = ‖WithLp.toLp 2 ξ‖ ^ 2 := by
  have hsq : ‖WithLp.toLp 2 (Matrix.vecMulVec ξ ξ).vec‖ ^ 2 = (‖WithLp.toLp 2 ξ‖ ^ 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Matrix.vec, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      Fintype.sum_prod_type]
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.vecMulVec ξ ξ).vec), sq_nonneg ‖WithLp.toLp 2 ξ‖]

/-- Euclidean Cauchy–Schwarz bound for a quadratic form:
$|\xi^\top H \xi| \le \|H\|_F \|\xi\|_2^2$. -/
theorem abs_dotProduct_mulVec_le_euclid_norm {ι : Type*} [Fintype ι]
    (ξ : ι → ℝ) (H : Matrix ι ι ℝ) :
    |ξ ⬝ᵥ (H *ᵥ ξ)| ≤ ‖WithLp.toLp 2 H.vec‖ * ‖WithLp.toLp 2 ξ‖ ^ 2 := by
  rw [Matrix.dotProduct_mulVec_eq_vec_vecMulVec_dotProduct]
  refine (abs_dotProduct_le_euclid_norm_mul (Matrix.vecMulVec ξ ξ).vec H.vec).trans_eq ?_
  rw [norm_toLp_vec_vecMulVec, mul_comm]

/-- **Euclidean Cauchy–Schwarz bound for the multivariate two-point Hermite–Taylor residual**. -/
theorem abs_hermiteTwoPointResidual_le_euclid {ι : Type*} [Fintype ι]
    (u₀ u₁ : ℝ) (g₀ g₁ ξ : ι → ℝ) (H₀ H₁ : Matrix ι ι ℝ) :
    |hermiteTwoPointResidual u₀ u₁ (g₀ ⬝ᵥ ξ) (g₁ ⬝ᵥ ξ)
        (ξ ⬝ᵥ (H₀ *ᵥ ξ)) (ξ ⬝ᵥ (H₁ *ᵥ ξ))| ≤
      |u₁ - u₀| + (1 / 2 : ℝ) * ‖WithLp.toLp 2 (g₀ + g₁)‖ * ‖WithLp.toLp 2 ξ‖ +
        (1 / 12 : ℝ) * ‖WithLp.toLp 2 (H₀ - H₁).vec‖ * ‖WithLp.toLp 2 ξ‖ ^ 2 := by
  rw [hermiteTwoPointResidual_eq_sub, ← add_dotProduct, ← dotProduct_sub, ← Matrix.sub_mulVec]
  have h1 := abs_sub ((u₁ - u₀) - (1 / 2 : ℝ) * ((g₀ + g₁) ⬝ᵥ ξ))
    ((1 / 12 : ℝ) * (ξ ⬝ᵥ ((H₀ - H₁) *ᵥ ξ)))
  have h2 := abs_sub (u₁ - u₀) ((1 / 2 : ℝ) * ((g₀ + g₁) ⬝ᵥ ξ))
  have hcs₁ : |(1 / 2 : ℝ) * ((g₀ + g₁) ⬝ᵥ ξ)| ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (g₀ + g₁)‖ * ‖WithLp.toLp 2 ξ‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_le_euclid_norm_mul (g₀ + g₁) ξ) (by norm_num)
  have hcs₂ : |(1 / 12 : ℝ) * (ξ ⬝ᵥ ((H₀ - H₁) *ᵥ ξ))| ≤
      (1 / 12 : ℝ) * ‖WithLp.toLp 2 (H₀ - H₁).vec‖ * ‖WithLp.toLp 2 ξ‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_euclid_norm ξ (H₀ - H₁)) (by norm_num)
  linarith

/-- **Parameterized Euclidean $L^2$ Cauchy–Schwarz bound for the two-point Hermite–Taylor
residual** from explicit bounds on $|u_1 - u_0|$, $\|g_0 + g_1\|_2$, and $\|H_0 - H_1\|_F$. -/
theorem abs_hermiteTwoPointResidual_le_of_euclid_bounds {ι : Type*} [Fintype ι]
    {u₀ u₁ M_u M_g M_H : ℝ} {g₀ g₁ ξ : ι → ℝ} {H₀ H₁ : Matrix ι ι ℝ}
    (hu : |u₁ - u₀| ≤ M_u)
    (hg : ‖WithLp.toLp 2 (g₀ + g₁)‖ ≤ M_g)
    (hH : ‖WithLp.toLp 2 (H₀ - H₁).vec‖ ≤ M_H) :
    |hermiteTwoPointResidual u₀ u₁ (g₀ ⬝ᵥ ξ) (g₁ ⬝ᵥ ξ)
        (ξ ⬝ᵥ (H₀ *ᵥ ξ)) (ξ ⬝ᵥ (H₁ *ᵥ ξ))| ≤
      M_u + (1 / 2 : ℝ) * M_g * ‖WithLp.toLp 2 ξ‖ +
        (1 / 12 : ℝ) * M_H * ‖WithLp.toLp 2 ξ‖ ^ 2 := by
  refine (abs_hermiteTwoPointResidual_le_euclid u₀ u₁ g₀ g₁ ξ H₀ H₁).trans ?_
  nlinarith [norm_nonneg (WithLp.toLp 2 ξ), sq_nonneg ‖WithLp.toLp 2 ξ‖]

end Quadrature
