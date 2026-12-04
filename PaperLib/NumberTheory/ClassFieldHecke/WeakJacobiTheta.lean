module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Eichler–Zagier Weak Jacobi Theta Generators $\varphi_{-2, 1}$ and $\varphi_{0, 1}$

Constructs the two fundamental even-weight weak Jacobi generators $\varphi_{-2, 1}$
(`TauCeti.jacobiPhiNegTwo`) and $\varphi_{0, 1}$ (`TauCeti.jacobiPhiZero`), and proves their
`SL(2, ℤ)` modular and index-`1` elliptic transformation laws, holomorphicity along arbitrary
holomorphic slices `τ ↦ (τ, w τ)`, zero structure, second-derivative normalization at `z = 0`,
and finite-support exponentially bounded Jacobi series (`HasJacobiSeries`).

## Main declarations

- `TauCeti.jacobiPhiNegTwo`: $\varphi_{-2, 1}(\tau, z) = y^{-1} \theta_q(y)^2 / E(q)^4$.
- `TauCeti.jacobiPhiZero`: $\varphi_{0, 1}(\tau, z) = 4 (\psi_2 + \psi_3 + \psi_4)$.
- `TauCeti.jacobiPhiNegTwo_mod`, `TauCeti.jacobiPhiNegTwo_elliptic`,
  `TauCeti.jacobiPhiNegTwo_eq_zero_iff`, `TauCeti.iteratedDeriv_two_jacobiPhiNegTwo_zero`,
  `TauCeti.exists_hasJacobiSeries_jacobiPhiNegTwo`.
- `TauCeti.jacobiPhiZero_mod`, `TauCeti.jacobiPhiZero_elliptic`,
  `TauCeti.exists_hasJacobiSeries_jacobiPhiZero`, `TauCeti.isWeakJacobiFormZero_jacobiPhiZero`.
-/

public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. General `SL(2, ℤ)` and Elliptic Induction Helpers -/

section TransformationHelpers

private lemma denom_eq_entry (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma sl_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
  rw [← denom_eq_entry]; exact UpperHalfPlane.denom_ne_zero γ τ

private lemma sl2z_det_complex (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.2
  rw [Matrix.det_fin_two] at h; exact_mod_cast h

private lemma sl_smul_coe (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply γ τ

private lemma sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    (((γ₁ * γ₂) 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂) 1 1 : ℂ)) =
      ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁ 1 1 : ℂ)) *
        ((γ₂ 1 0 : ℂ) * (τ : ℂ) + (γ₂ 1 1 : ℂ)) := by
  have h10 : ((γ₁ * γ₂) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have h : ((γ₁ * γ₂) 1 0 : ℤ) = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have h11 : ((γ₁ * γ₂) 1 1 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
    have h : ((γ₁ * γ₂) 1 1 : ℤ) = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hden₂ := sl_denom_ne_zero γ₂ τ
  rw [h10, h11, sl_smul_coe]; field_simp [hden₂]; ring

private lemma jacobi_exp_cocycle (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    ((γ₁ 1 0 : ℂ) * (z / ((γ₂ 1 0 : ℂ) * (τ : ℂ) + (γ₂ 1 1 : ℂ))) ^ 2 /
        ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁ 1 1 : ℂ))) +
      (γ₂ 1 0 : ℂ) * z ^ 2 / ((γ₂ 1 0 : ℂ) * (τ : ℂ) + (γ₂ 1 1 : ℂ)) =
    (((γ₁ * γ₂) 1 0 : ℂ) * z ^ 2) /
      (((γ₁ * γ₂) 1 0 : ℂ) * (τ : ℂ) + ((γ₁ * γ₂) 1 1 : ℂ)) := by
  have h10 : ((γ₁ * γ₂) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have h : ((γ₁ * γ₂) 1 0 : ℤ) = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hdet₂ := sl2z_det_complex γ₂
  have hden₂ := sl_denom_ne_zero γ₂ τ
  have hden₁ := sl_denom_ne_zero γ₁ (γ₂ • τ)
  have hd1d2 :
      ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + (γ₁ 1 1 : ℂ)) *
          ((γ₂ 1 0 : ℂ) * (τ : ℂ) + (γ₂ 1 1 : ℂ)) =
        (γ₁ 1 0 : ℂ) * ((γ₂ 0 0 : ℂ) * (τ : ℂ) + (γ₂ 0 1 : ℂ)) +
          (γ₁ 1 1 : ℂ) * ((γ₂ 1 0 : ℂ) * (τ : ℂ) + (γ₂ 1 1 : ℂ)) := by
    rw [sl_smul_coe, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden₂]
  rw [sl_denom_mul γ₁ γ₂ τ]
  field_simp [hden₁, hden₂]
  rw [h10]
  linear_combination (γ₂ 1 0 : ℂ) * z ^ 2 * hd1d2 - (γ₁ 1 0 : ℂ) * z ^ 2 * hdet₂

private lemma jacobi_mod_of_S_T {φ : ℍ → ℂ → ℂ} {k : ℤ} {m : ℕ}
    (hS : ∀ (τ : ℍ) (z : ℂ), φ (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (τ : ℂ) ^ k * exp (2 * π * I * (m : ℂ) * z ^ 2 / (τ : ℂ)) * φ τ z)
    (hT : ∀ (τ : ℍ) (z : ℂ), φ (ModularGroup.T • τ) z = φ τ z)
    (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    φ (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k *
        exp (2 * π * I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * φ τ z := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  revert τ z
  induction hγ using Subgroup.closure_induction with
  | one => intro τ z; simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · intro τ z; simpa [ModularGroup.S] using hS τ z
    · intro τ z; simpa [ModularGroup.T] using hT τ z
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    intro τ z
    have hcoc := sl_denom_mul g₁ g₂ τ
    have harg : z / (((g₁ * g₂) 1 0 : ℂ) * (τ : ℂ) + ((g₁ * g₂) 1 1 : ℂ)) =
        (z / ((g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ))) /
          ((g₁ 1 0 : ℂ) * ((g₂ • τ : ℍ) : ℂ) + (g₁ 1 1 : ℂ)) := by rw [hcoc, div_div, mul_comm]
    rw [mul_smul, harg, hg₁, hg₂]
    have hexp :
        exp (2 * π * I * (m : ℂ) * (g₁ 1 0 : ℂ) *
            (z / ((g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ))) ^ 2 /
            ((g₁ 1 0 : ℂ) * ((g₂ • τ : ℍ) : ℂ) + (g₁ 1 1 : ℂ))) *
          exp (2 * π * I * (m : ℂ) * (g₂ 1 0 : ℂ) * z ^ 2 /
            ((g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ))) =
        exp (2 * π * I * (m : ℂ) * ((g₁ * g₂) 1 0 : ℂ) * z ^ 2 /
          (((g₁ * g₂) 1 0 : ℂ) * (τ : ℂ) + ((g₁ * g₂) 1 1 : ℂ))) := by
      rw [← Complex.exp_add]; congr 1
      have h := congrArg (fun t ↦ 2 * π * I * (m : ℂ) * t) (jacobi_exp_cocycle g₁ g₂ τ z)
      simpa only [mul_add, mul_div_assoc, mul_assoc] using h
    have hpow : (((g₁ * g₂) 1 0 : ℂ) * (τ : ℂ) + ((g₁ * g₂) 1 1 : ℂ)) ^ k =
        ((g₁ 1 0 : ℂ) * ((g₂ • τ : ℍ) : ℂ) + (g₁ 1 1 : ℂ)) ^ k *
          ((g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ)) ^ k := by rw [hcoc, mul_zpow]
    rw [hpow]
    linear_combination
      (((g₁ 1 0 : ℂ) * ((g₂ • τ : ℍ) : ℂ) + (g₁ 1 1 : ℂ)) ^ k *
        ((g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ)) ^ k * φ τ z) * hexp
  | inv g _ hg =>
    intro τ z
    set τ' : ℍ := g⁻¹ • τ
    set d₁ : ℂ := (g 1 0 : ℂ) * (τ' : ℂ) + (g 1 1 : ℂ)
    set d₂ : ℂ := (g⁻¹ 1 0 : ℂ) * (τ : ℂ) + (g⁻¹ 1 1 : ℂ)
    have hprod : d₁ * d₂ = 1 := by simpa [d₁, d₂, τ'] using (sl_denom_mul g g⁻¹ τ).symm
    have hcoc_exp := jacobi_exp_cocycle g g⁻¹ τ z
    simp only [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne, ne_eq,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_eq, Int.cast_zero, Int.cast_one,
      zero_mul, zero_add, div_one] at hcoc_exp
    have hinv := hg τ' (z / d₂)
    rw [show g • τ' = τ by simp [τ'],
      show (z / d₂) / d₁ = z by rw [div_div, mul_comm, hprod, div_one]] at hinv
    have hd_pow : d₁ ^ k * d₂ ^ k = 1 := by rw [← mul_zpow, hprod, one_zpow]
    have hexp_prod :
        exp (2 * π * I * (m : ℂ) * (g 1 0 : ℂ) * (z / d₂) ^ 2 / d₁) *
          exp (2 * π * I * (m : ℂ) * (g⁻¹ 1 0 : ℂ) * z ^ 2 / d₂) = 1 := by
      rw [← Complex.exp_add]
      have h := congrArg (fun t ↦ 2 * π * I * (m : ℂ) * t) hcoc_exp
      have h0 : 2 * π * I * (m : ℂ) * (g 1 0 : ℂ) * (z / d₂) ^ 2 / d₁ +
          2 * π * I * (m : ℂ) * (g⁻¹ 1 0 : ℂ) * z ^ 2 / d₂ = 0 := by
        simpa only [d₁, d₂, τ', mul_add, mul_div_assoc, mul_assoc, mul_zero] using h
      rw [h0, Complex.exp_zero]
    calc φ (g⁻¹ • τ) (z / d₂)
        = (d₁ ^ k * d₂ ^ k) *
            (exp (2 * π * I * (m : ℂ) * (g 1 0 : ℂ) * (z / d₂) ^ 2 / d₁) *
              exp (2 * π * I * (m : ℂ) * (g⁻¹ 1 0 : ℂ) * z ^ 2 / d₂)) *
            φ τ' (z / d₂) := by rw [hd_pow, hexp_prod, one_mul, one_mul]
      _ = d₂ ^ k * exp (2 * π * I * (m : ℂ) * (g⁻¹ 1 0 : ℂ) * z ^ 2 / d₂) *
            (d₁ ^ k * exp (2 * π * I * (m : ℂ) * (g 1 0 : ℂ) * (z / d₂) ^ 2 / d₁) *
              φ τ' (z / d₂)) := by ring
      _ = d₂ ^ k * exp (2 * π * I * (m : ℂ) * (g⁻¹ 1 0 : ℂ) * z ^ 2 / d₂) * φ τ z := by
            rw [← hinv]

private lemma jacobi_elliptic_of_unit_shifts {φ : ℍ → ℂ → ℂ} {m : ℕ}
    (h1 : ∀ (τ : ℍ) (z : ℂ), φ τ (z + 1) = φ τ z)
    (hτ : ∀ (τ : ℍ) (z : ℂ),
      φ τ (z + (τ : ℂ)) = exp (-2 * π * I * (m : ℂ) * ((τ : ℂ) + 2 * z)) * φ τ z)
    (lam mu : ℤ) (τ : ℍ) (z : ℂ) :
    φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z := by
  have hmu : ∀ (k : ℤ) (w : ℂ), φ τ (w + (k : ℂ)) = φ τ w := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ n ih => intro w; rw [Int.cast_add, Int.cast_one, ← add_assoc, h1, ih]
    | pred n ih =>
      intro w
      have h := h1 τ (w + (-(n : ℤ) - 1 : ℤ))
      rw [show w + (-(n : ℤ) - 1 : ℤ) + 1 = w + (-(n : ℤ) : ℤ) by push_cast; ring] at h
      rw [← h, ih]
  rw [hmu mu]; revert z
  induction lam using Int.induction_on with
  | zero => intro z; simp
  | succ n ih =>
    intro z
    rw [show z + ((n + 1 : ℤ) : ℂ) * (τ : ℂ) = (z + ((n : ℤ) : ℂ) * (τ : ℂ)) + (τ : ℂ) by
      push_cast; ring, hτ, ih z, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  | pred n ih =>
    intro z
    set w : ℂ := z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ)
    have hstep := hτ τ w
    rw [show w + (τ : ℂ) = z + ((-(n : ℤ) : ℤ) : ℂ) * (τ : ℂ) by simp only [w]; push_cast; ring,
      ih z] at hstep
    apply mul_left_cancel₀ (exp_ne_zero (-2 * π * I * (m : ℂ) * ((τ : ℂ) + 2 * w)))
    rw [← hstep, ← mul_assoc, ← Complex.exp_add]; congr 2; simp only [w]; push_cast; ring

end TransformationHelpers

/-! ### 2. The Weight-`-2`, Index-`1` Generator $\varphi_{-2, 1}$ -/

section PhiNegTwo

/-- The weight-`-2`, index-`1` Eichler–Zagier weak Jacobi generator $\varphi_{-2, 1}(\tau, z)$. -/
noncomputable def jacobiPhiNegTwo (τ : ℍ) (z : ℂ) : ℂ :=
  exp (-2 * π * I * z) *
    qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z)) ^ 2 /
    (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4

theorem jacobiPhiNegTwo_def (τ : ℍ) (z : ℂ) :
    jacobiPhiNegTwo τ z =
      exp (-2 * π * I * z) *
        qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z)) ^ 2 /
        (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4 := by rfl

private lemma qParam_one_eq_exp (τ : ℂ) : 𝕢 (1 : ℝ) τ = exp (2 * π * I * τ) := by
  simp [Function.Periodic.qParam]

private lemma norm_qParam_one_lt_one (τ : ℍ) : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
  rw [qParam_one_eq_exp]; exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma norm_exp_pi_I_lt_one_aux {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (π * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re]
  rw [hre]; nlinarith [Real.pi_pos]

private lemma ofComplex_coe_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (UpperHalfPlane.ofComplex τ : ℂ) = τ :=
  congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hτ)

@[simp, grind =] theorem jacobiPhiNegTwo_zero (τ : ℍ) : jacobiPhiNegTwo τ 0 = 0 := by
  simp [jacobiPhiNegTwo_def]

private lemma qTheta_inv_arg {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_eq_mul_tprod_mul_tprod hq, qTheta_eq_mul_tprod_mul_tprod hq, inv_inv]
  rw [show 1 - w⁻¹ = -w⁻¹ * (1 - w) by field_simp [hw]; ring]; ring

theorem jacobiPhiNegTwo_neg (τ : ℍ) (z : ℂ) : jacobiPhiNegTwo τ (-z) = jacobiPhiNegTwo τ z := by
  have hq := norm_qParam_one_lt_one τ
  have hexp_neg : exp (2 * π * I * (-z)) = (exp (2 * π * I * z))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexp_pos : exp (-2 * π * I * (-z)) = exp (2 * π * I * z) := by congr 1; ring
  rw [jacobiPhiNegTwo_def, jacobiPhiNegTwo_def, hexp_neg, hexp_pos,
    qTheta_inv_arg hq (exp_ne_zero _), mul_pow, neg_sq, inv_pow, ← mul_assoc]
  have hcancel : exp (2 * π * I * z) * ((exp (2 * π * I * z)) ^ 2)⁻¹ = exp (-2 * π * I * z) := by
    rw [show -2 * π * I * z = -(2 * π * I * z) by ring, Complex.exp_neg]
    have hne : exp (2 * π * I * z) ≠ 0 := exp_ne_zero _
    field_simp [hne]
  rw [hcancel]

/-- Holomorphicity of `τ ↦ jacobiPhiNegTwo (ofComplex τ) (w τ)` on `{τ | 0 < τ.im}`. -/
theorem differentiableOn_jacobiPhiNegTwo_comp {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w {τ : ℂ | 0 < τ.im}) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) (w τ))
      {τ : ℂ | 0 < τ.im} := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let q : ℂ → ℂ := fun τ ↦ exp (2 * π * I * τ)
  have hq_diff : DifferentiableOn ℂ q U := by fun_prop
  have hq_lt : ∀ τ ∈ U, ‖q τ‖ < 1 := fun τ hτ ↦ UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  let y : ℂ → ℂ := fun τ ↦ exp (2 * π * I * w τ)
  have hy_diff : DifferentiableOn ℂ y U := (hw.const_mul (2 * π * I)).cexp
  have hyinv_diff : DifferentiableOn ℂ (fun τ ↦ (y τ)⁻¹) U :=
    hy_diff.inv fun τ _ ↦ exp_ne_zero _
  have hP1 := differentiableOn_tprod_one_sub_pow_mul hU hq_diff hq_lt hy_diff
  have hP2 := differentiableOn_tprod_one_sub_pow_mul hU hq_diff hq_lt hyinv_diff
  have hE := differentiableOn_tprod_one_sub_pow_mul hU hq_diff hq_lt (differentiableOn_const 1)
  have hnum := ((hw.const_mul (-2 * π * I)).cexp).mul
    ((((differentiableOn_const 1).sub hy_diff).mul (hP1.mul hP2)).pow 2)
  have hden_ne : ∀ τ ∈ U, (∏' n : ℕ, (1 - q τ ^ (n + 1) * (1 : ℂ))) ^ 4 ≠ 0 := fun τ hτ ↦ by
    simp only [mul_one]; exact pow_ne_zero 4 (tprod_one_sub_pow_ne_zero (hq_lt τ hτ))
  refine (hnum.div (hE.pow 4) hden_ne).congr fun τ hτ ↦ ?_
  have hof := ofComplex_coe_eq hτ
  simp only [jacobiPhiNegTwo_def, hof, qParam_one_eq_exp,
    qTheta_eq_mul_tprod_mul_tprod (hq_lt τ hτ), q, y, mul_one, Pi.div_apply, Pi.pow_apply,
    Pi.mul_apply, Pi.sub_apply]

theorem differentiableOn_jacobiPhiNegTwo_tau (z : ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) z)
      {τ : ℂ | 0 < τ.im} :=
  differentiableOn_jacobiPhiNegTwo_comp (differentiableOn_const z)

theorem differentiableOn_jacobiPhiNegTwo_line (r₁ r₂ : ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) (r₁ * τ + r₂))
      {τ : ℂ | 0 < τ.im} :=
  differentiableOn_jacobiPhiNegTwo_comp
    ((differentiableOn_id.const_mul r₁).add (differentiableOn_const r₂))

theorem differentiable_jacobiPhiNegTwo_z (τ : ℍ) : Differentiable ℂ (jacobiPhiNegTwo τ) := by
  have h1 : Differentiable ℂ fun z : ℂ ↦ exp (-2 * π * I * z) := by fun_prop
  exact (h1.mul ((differentiable_qTheta_exp (norm_qParam_one_lt_one τ)).pow 2)).div_const _

theorem jacobiPhiNegTwo_elliptic (lam mu : ℤ) (τ : ℍ) (z : ℂ) :
    jacobiPhiNegTwo τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        jacobiPhiNegTwo τ z := by
  refine jacobi_elliptic_of_unit_shifts (m := 1) (fun τ' w ↦ ?_) (fun τ' w ↦ ?_) lam mu τ z
  · have h1 : exp (2 * π * I * (w + 1)) = exp (2 * π * I * w) := by
      rw [mul_add, mul_one, Complex.exp_add, exp_two_pi_mul_I, mul_one]
    have h2 : exp (-2 * π * I * (w + 1)) = exp (-2 * π * I * w) := by
      rw [mul_add, mul_one, Complex.exp_add, show (-2 * π * I : ℂ) = -(2 * π * I) by ring,
        Complex.exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    simp only [jacobiPhiNegTwo_def, h1, h2]
  · have h1 : exp (2 * π * I * (w + (τ' : ℂ))) = 𝕢 (1 : ℝ) (τ' : ℂ) * exp (2 * π * I * w) := by
      rw [qParam_one_eq_exp, ← Complex.exp_add]; congr 1; ring
    rw [jacobiPhiNegTwo_def, jacobiPhiNegTwo_def, h1,
      qTheta_mul_left (norm_qParam_one_lt_one τ') (Function.Periodic.qParam_ne_zero _)
        (exp_ne_zero _), mul_pow, neg_sq, inv_pow]
    have hexp : exp (-2 * π * I * (w + (τ' : ℂ))) * ((exp (2 * π * I * w)) ^ 2)⁻¹ =
        exp (-2 * π * I * (1 : ℕ) * ((τ' : ℂ) + 2 * w)) * exp (-2 * π * I * w) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← mul_assoc, hexp]; ring

theorem jacobiPhiNegTwo_mod (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    jacobiPhiNegTwo (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-2 : ℤ) *
        exp (2 * π * I * (1 : ℕ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * jacobiPhiNegTwo τ z := by
  refine jacobi_mod_of_S_T (k := -2) (m := 1) (fun τ' w ↦ ?_) (fun τ' w ↦ ?_) γ τ z
  · have hτ0 : (τ' : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ'
    have hScoe : ((ModularGroup.S • τ' : ℍ) : ℂ) = -1 / (τ' : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
    have hE_eq : ∀ ξ : ℂ, (∏' n : ℕ, (1 - exp (2 * π * I * ξ) ^ (n + 1))) ^ 4 =
        exp (-(2 * π * I * ξ / 6)) * η ξ ^ 4 := fun ξ ↦ by
      have h1 : ∏' n : ℕ, (1 - exp (2 * π * I * ξ) ^ (n + 1)) =
          exp (-(2 * π * I * ξ / 24)) * η ξ := by
        rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← mul_assoc, ← Complex.exp_add,
          neg_add_cancel, Complex.exp_zero, one_mul]
      rw [h1, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hη4 : η (-1 / (τ' : ℂ)) ^ 4 = -(τ' : ℂ) ^ 2 * η (τ' : ℂ) ^ 4 := by
      have h := TauCeti.ModularForm.eta_neg_one_div_sq τ'.im_pos
      calc η (-1 / (τ' : ℂ)) ^ 4 = (η (-1 / (τ' : ℂ)) ^ 2) ^ 2 := by ring
        _ = (-I * (τ' : ℂ) * η (τ' : ℂ) ^ 2) ^ 2 := by rw [h]
        _ = -(τ' : ℂ) ^ 2 * η (τ' : ℂ) ^ 4 := by
            linear_combination ((τ' : ℂ) ^ 2 * η (τ' : ℂ) ^ 4) * I_sq
    have hE_S : (∏' n : ℕ, (1 - exp (2 * π * I * (-1 / (τ' : ℂ))) ^ (n + 1))) ^ 4 =
        -(τ' : ℂ) ^ 2 * exp (2 * π * I * (1 / 6 / (τ' : ℂ) + (τ' : ℂ) / 6)) *
          (∏' n : ℕ, (1 - exp (2 * π * I * (τ' : ℂ)) ^ (n + 1))) ^ 4 := by
      rw [hE_eq (-1 / (τ' : ℂ)), hE_eq (τ' : ℂ), hη4]
      have hexp : exp (-(2 * π * I * (-1 / (τ' : ℂ)) / 6)) =
          exp (2 * π * I * (1 / 6 / (τ' : ℂ) + (τ' : ℂ) / 6)) *
            exp (-(2 * π * I * (τ' : ℂ) / 6)) := by
        rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
      rw [hexp]; ring
    have hE_ne : (∏' n : ℕ, (1 - exp (2 * π * I * (τ' : ℂ)) ^ (n + 1))) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ'))
    have hnum_S :
        exp (-2 * π * I * (w / (τ' : ℂ))) *
            qTheta (exp (2 * π * I * (-1 / (τ' : ℂ)))) (exp (2 * π * I * (w / (τ' : ℂ)))) ^ 2 =
          -(exp (2 * π * I * (1 / 6 / (τ' : ℂ) + (τ' : ℂ) / 6)) *
            exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ))) *
            (exp (-2 * π * I * w) *
              qTheta (exp (2 * π * I * (τ' : ℂ))) (exp (2 * π * I * w)) ^ 2) := by
      rw [qTheta_exp_neg_one_div τ'.im_pos w, mul_pow, mul_pow, neg_sq, I_sq,
        ← Complex.exp_nat_mul]
      have hexp :
          exp (-2 * π * I * (w / (τ' : ℂ))) *
              exp (((2 : ℕ) : ℂ) *
                (π * I * ((w ^ 2 + w + 1 / 6) / (τ' : ℂ) + (τ' : ℂ) / 6 - w))) =
            exp (2 * π * I * (1 / 6 / (τ' : ℂ) + (τ' : ℂ) / 6)) *
              exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * exp (-2 * π * I * w) := by
        simp only [← Complex.exp_add]; congr 1; push_cast; field_simp [hτ0]; ring
      linear_combination
        (-qTheta (exp (2 * π * I * (τ' : ℂ))) (exp (2 * π * I * w)) ^ 2) * hexp
    rw [jacobiPhiNegTwo_def, jacobiPhiNegTwo_def, hScoe, qParam_one_eq_exp, qParam_one_eq_exp,
      hnum_S, hE_S, zpow_neg, zpow_two]
    have hexp_ne : exp (2 * π * I * (1 / 6 / (τ' : ℂ) + (τ' : ℂ) / 6)) ≠ 0 := exp_ne_zero _
    field_simp [hτ0, hE_ne, hexp_ne]
  · have hqT : 𝕢 (1 : ℝ) ((ModularGroup.T • τ' : ℍ) : ℂ) = 𝕢 (1 : ℝ) (τ' : ℂ) := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, qParam_one_eq_exp,
        qParam_one_eq_exp, ofReal_one, mul_add, mul_one, Complex.exp_add,
        exp_two_pi_mul_I, one_mul]
    simp only [jacobiPhiNegTwo_def, hqT]

/-- Exact zero characterization:
$\varphi_{-2, 1}(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem jacobiPhiNegTwo_eq_zero_iff (τ : ℍ) (z : ℂ) :
    jacobiPhiNegTwo τ z = 0 ↔ ∃ a b : ℤ, z = (a : ℂ) * (τ : ℂ) + (b : ℂ) := by
  have hq := norm_qParam_one_lt_one τ
  have hE : (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (tprod_one_sub_pow_ne_zero hq)
  constructor
  · intro h0
    rw [jacobiPhiNegTwo_def, div_eq_zero_iff] at h0
    rcases h0 with hnum | hE0
    · rcases mul_eq_zero.mp hnum with hexp | hth
      · exact absurd hexp (exp_ne_zero _)
      · by_contra hnot
        refine qTheta_ne_zero hq (fun k hk ↦ hnot ?_) (eq_zero_of_pow_eq_zero hth)
        rw [qParam_one_eq_exp, ← Complex.exp_int_mul] at hk
        obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.mp hk
        refine ⟨k, b, mul_left_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * π * I : ℂ) ≠ 0)
          (by linear_combination hb)⟩
    · exact absurd hE0 hE
  · rintro ⟨a, b, rfl⟩
    simpa [jacobiPhiNegTwo_zero] using jacobiPhiNegTwo_elliptic a b τ 0

theorem deriv_jacobiPhiNegTwo_zero (τ : ℍ) : deriv (jacobiPhiNegTwo τ) 0 = 0 := by
  have hdiff := (differentiable_jacobiPhiNegTwo_z τ 0).hasDerivAt
  have h0 : HasDerivAt (jacobiPhiNegTwo τ) (deriv (jacobiPhiNegTwo τ) 0) (-0) := by
    simpa [neg_zero] using hdiff
  have hneg : HasDerivAt (fun z ↦ jacobiPhiNegTwo τ (-z)) (-deriv (jacobiPhiNegTwo τ) 0) 0 := by
    simpa [Function.comp_def, mul_neg_one] using h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  rw [show (fun z ↦ jacobiPhiNegTwo τ (-z)) = jacobiPhiNegTwo τ from
    funext (jacobiPhiNegTwo_neg τ)] at hneg
  have huniq := hneg.unique hdiff
  linear_combination -huniq / 2

theorem iteratedDeriv_two_jacobiPhiNegTwo_zero (τ : ℍ) :
    iteratedDeriv 2 (jacobiPhiNegTwo τ) 0 = 2 * (2 * π * I) ^ 2 := by
  have hq := norm_qParam_one_lt_one τ
  set E : ℂ := ∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
  have hE : E ≠ 0 := tprod_one_sub_pow_ne_zero hq
  let g : ℂ → ℂ := fun z ↦ qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))
  have hg0 : g 0 = 0 := by simp [g]
  have hdg : HasDerivAt g (-(2 * π * I) * E ^ 2) 0 := hasDerivAt_qTheta_exp_zero hq
  have hg_cd : ContDiffAt ℂ 2 g 0 := ((differentiable_qTheta_exp hq).contDiff (n := 2)).contDiffAt
  have hg_cd1 : ContDiffAt ℂ 1 g 0 := hg_cd.of_le (by norm_cast)
  have he_cd : ContDiffAt ℂ 2 (fun z : ℂ ↦ exp (-2 * π * I * z)) 0 := by fun_prop
  have hrewrite : jacobiPhiNegTwo τ = fun z ↦ (E ^ 4)⁻¹ * (exp (-2 * π * I * z) * (g z * g z)) := by
    ext z; simp [jacobiPhiNegTwo_def, g, E, sq, div_eq_inv_mul]
  rw [hrewrite, iteratedDeriv_const_mul _ (he_cd.mul (hg_cd.mul hg_cd)),
    iteratedDeriv_fun_mul (n := 2) he_cd (hg_cd.mul hg_cd)]
  have hprod2 := iteratedDeriv_fun_mul (n := 2) hg_cd hg_cd
  have hprod1 := iteratedDeriv_fun_mul (n := 1) hg_cd1 hg_cd1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, iteratedDeriv_zero, iteratedDeriv_one, hg0,
    mul_zero, zero_mul, add_zero, hdg.deriv] at hprod2 hprod1 ⊢
  rw [hprod2, hprod1, Complex.exp_zero, one_mul, mul_zero, add_zero]
  field_simp [hE]

/-- `jacobiPhiNegTwo` admits a finite-support exponentially bounded Jacobi series. -/
theorem exists_hasJacobiSeries_jacobiPhiNegTwo :
    ∃ c : ℕ → ℤ → ℂ, HasJacobiSeries jacobiPhiNegTwo c := by
  have h1 := ((HasJacobiSeries.exp_int 1).add (HasJacobiSeries.const (-2 : ℂ))).add
    (HasJacobiSeries.exp_int (-1))
  obtain ⟨_, _, hP⟩ := hasJacobiSeries_tprod_one_sub_pow_mul 1 (by norm_num) 1
  obtain ⟨_, _, hM⟩ := hasJacobiSeries_tprod_one_sub_pow_mul 1 (by norm_num) (-1)
  obtain ⟨_, hP2⟩ := hP.pow 2
  obtain ⟨_, hM2⟩ := hM.pow 2
  let Einv : ℂ → ℂ := fun q ↦ ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 4)⁻¹
  have hEinv_diff : DifferentiableOn ℂ Einv (Metric.ball 0 1) := by
    have hE_diff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1)))
        (Metric.ball 0 1) := by
      have h := differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball differentiableOn_id
        (fun q hq ↦ mem_ball_zero_iff.mp hq) (differentiableOn_const (1 : ℂ))
      simpa only [id_eq, mul_one] using h
    exact (hE_diff.pow 4).inv fun q hq ↦
      pow_ne_zero 4 (tprod_one_sub_pow_ne_zero (mem_ball_zero_iff.mp hq))
  obtain ⟨_, _, hEinv⟩ := hasJacobiSeries_of_differentiableOn_ball hEinv_diff
  obtain ⟨_, h12⟩ := h1.mul hP2
  obtain ⟨_, h123⟩ := h12.mul hM2
  obtain ⟨cAll, hAll⟩ := h123.mul hEinv
  have heq : (fun (τ : ℍ) (z : ℂ) ↦
      ((exp (2 * π * I * ((1 : ℤ) : ℂ) * z) + (-2) + exp (2 * π * I * ((-1 : ℤ) : ℂ) * z)) *
        (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) *
          (1 * exp (2 * π * I * ((1 : ℤ) : ℂ) * z)))) ^ 2 *
        (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) *
          (1 * exp (2 * π * I * ((-1 : ℤ) : ℂ) * z)))) ^ 2) *
        Einv (𝕢 (1 : ℝ) (τ : ℂ))) = jacobiPhiNegTwo := by
    funext τ z
    rw [jacobiPhiNegTwo_def, qTheta_eq_mul_tprod_mul_tprod (norm_qParam_one_lt_one τ)]
    simp only [Einv, Int.cast_one, Int.cast_neg, one_mul, neg_mul, div_eq_mul_inv]
    have hyinv : (exp (2 * π * I * z))⁻¹ = exp (-(2 * π * I * z)) := (Complex.exp_neg _).symm
    have hpre : exp (-(2 * π * I * z)) * (1 - exp (2 * π * I * z)) ^ 2 =
        exp (2 * π * I * z) + (-2) + exp (-(2 * π * I * z)) := by
      have hc : exp (-(2 * π * I * z)) * exp (2 * π * I * z) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination (-2 + exp (2 * π * I * z)) * hc
    have hmul : ((1 - exp (2 * π * I * z)) *
        ((∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) *
          (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * (exp (2 * π * I * z))⁻¹)))) ^ 2 =
        (1 - exp (2 * π * I * z)) ^ 2 *
          (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) ^ 2 *
          (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-(2 * π * I * z)))) ^ 2 := by
      rw [hyinv]; ring
    rw [hmul, ← mul_assoc, ← mul_assoc, hpre]
    simp only [show ∀ x : ℂ, 2 * π * I * (1 : ℂ) * x = 2 * π * I * x by intro x; ring,
      show ∀ x : ℂ, 2 * π * I * (-1 : ℂ) * x = -(2 * π * I * x) by intro x; ring]
  exact ⟨cAll, heq ▸ hAll⟩

end PhiNegTwo

/-! ### 3. The Weight-`0`, Index-`1` Generator $\varphi_{0, 1}$ -/

section PhiZero

private lemma jacobiPhiNegTwo_half_ne_zero (τ : ℍ) : jacobiPhiNegTwo τ (1 / 2) ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := (jacobiPhiNegTwo_eq_zero_iff τ (1 / 2)).mp h
  have him := congrArg Complex.im hab
  simp only [one_div, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp him.symm with h0 | hτ
    · exact_mod_cast h0
    · exact absurd hτ τ.im_pos.ne'
  subst ha0
  have hre := congrArg Complex.re hab
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
  have h2Z : (1 : ℤ) = 2 * b := by
    exact_mod_cast (show (1 : ℝ) = 2 * (b : ℝ) by
      have : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
      linarith)
  omega

private lemma jacobiPhiNegTwo_half_tau_add_ne_zero (τ : ℍ) (k : ℤ) :
    jacobiPhiNegTwo τ (((τ : ℂ) + (k : ℂ)) / 2) ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := (jacobiPhiNegTwo_eq_zero_iff τ (((τ : ℂ) + (k : ℂ)) / 2)).mp h
  have him := congrArg Complex.im hab
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im,
    Complex.intCast_re, zero_mul] at him
  have him' : τ.im / 2 = (a : ℝ) * τ.im := him
  have h2a : (1 : ℝ) = 2 * (a : ℝ) := mul_right_cancel₀ τ.im_pos.ne' (by linarith)
  have h2aZ : (1 : ℤ) = 2 * a := by exact_mod_cast h2a
  omega

private noncomputable def phiHalfTwo (τ : ℍ) (z : ℂ) : ℂ :=
  jacobiPhiNegTwo τ (z + 1 / 2) / jacobiPhiNegTwo τ (1 / 2)

private noncomputable def phiHalfThree (τ : ℍ) (z : ℂ) : ℂ :=
  exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + ((τ : ℂ) + 1) / 2) /
    jacobiPhiNegTwo τ (((τ : ℂ) + 1) / 2)

private noncomputable def phiHalfFour (τ : ℍ) (z : ℂ) : ℂ :=
  exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + (τ : ℂ) / 2) /
    jacobiPhiNegTwo τ ((τ : ℂ) / 2)

/-- The weight-`0`, index-`1` Eichler–Zagier weak Jacobi generator $\varphi_{0, 1}(\tau, z)$. -/
noncomputable def jacobiPhiZero (τ : ℍ) (z : ℂ) : ℂ :=
  4 * (phiHalfTwo τ z + phiHalfThree τ z + phiHalfFour τ z)

theorem jacobiPhiZero_def (τ : ℍ) (z : ℂ) :
    jacobiPhiZero τ z =
      4 * (jacobiPhiNegTwo τ (z + 1 / 2) / jacobiPhiNegTwo τ (1 / 2) +
        exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + ((τ : ℂ) + 1) / 2) /
          jacobiPhiNegTwo τ (((τ : ℂ) + 1) / 2) +
        exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + (τ : ℂ) / 2) /
          jacobiPhiNegTwo τ ((τ : ℂ) / 2)) := by rfl

@[simp, grind =] theorem jacobiPhiZero_zero (τ : ℍ) : jacobiPhiZero τ 0 = 12 := by
  have h3 : jacobiPhiNegTwo τ (((τ : ℂ) + 1) / 2) ≠ 0 := by
    simpa using jacobiPhiNegTwo_half_tau_add_ne_zero τ 1
  have h4 : jacobiPhiNegTwo τ ((τ : ℂ) / 2) ≠ 0 := by
    simpa using jacobiPhiNegTwo_half_tau_add_ne_zero τ 0
  simp only [jacobiPhiZero, phiHalfTwo, phiHalfThree, phiHalfFour, zero_add, mul_zero,
    Complex.exp_zero, one_mul, div_self (jacobiPhiNegTwo_half_ne_zero τ), div_self h3, div_self h4]
  norm_num

theorem jacobiPhiZero_neg (τ : ℍ) (z : ℂ) : jacobiPhiZero τ (-z) = jacobiPhiZero τ z := by
  have h2 : phiHalfTwo τ (-z) = phiHalfTwo τ z := by
    simp only [phiHalfTwo]; congr 1
    rw [← jacobiPhiNegTwo_neg τ (-z + 1 / 2)]
    have h := jacobiPhiNegTwo_elliptic 0 1 τ (z - 1 / 2)
    simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, zero_pow two_ne_zero,
      mul_zero, Complex.exp_zero, one_mul] at h
    rw [show -(-z + 1 / 2) = z - 1 / 2 by ring, show z + 1 / 2 = z - 1 / 2 + 1 by ring, h]
  have hhalf : ∀ k : ℤ,
      exp (2 * π * I * (-z)) * jacobiPhiNegTwo τ (-z + ((τ : ℂ) + (k : ℂ)) / 2) =
        exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + ((τ : ℂ) + (k : ℂ)) / 2) := fun k ↦ by
    rw [← jacobiPhiNegTwo_neg τ (-z + ((τ : ℂ) + (k : ℂ)) / 2)]
    have h := jacobiPhiNegTwo_elliptic 1 k τ (z - ((τ : ℂ) + (k : ℂ)) / 2)
    simp only [Int.cast_one, one_mul, one_pow, Nat.cast_one, mul_one] at h
    rw [show z + ((τ : ℂ) + (k : ℂ)) / 2 = z - ((τ : ℂ) + (k : ℂ)) / 2 + (τ : ℂ) + (k : ℂ) by
        ring, h, show -(-z + ((τ : ℂ) + (k : ℂ)) / 2) = z - ((τ : ℂ) + (k : ℂ)) / 2 by ring,
      ← mul_assoc, ← Complex.exp_add]
    congr 1
    have harg : 2 * π * I * z + -2 * π * I * ((τ : ℂ) + 2 * (z - ((τ : ℂ) + (k : ℂ)) / 2)) =
        2 * π * I * (-z) + (k : ℂ) * (2 * π * I) := by ring
    rw [harg, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have h3 : phiHalfThree τ (-z) = phiHalfThree τ z := by
    simp only [phiHalfThree]; congr 1; simpa using hhalf 1
  have h4 : phiHalfFour τ (-z) = phiHalfFour τ z := by
    simp only [phiHalfFour]; congr 1; simpa using hhalf 0
  simp only [jacobiPhiZero, h2, h3, h4]

theorem differentiableOn_jacobiPhiZero_comp {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w {τ : ℂ | 0 < τ.im}) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiZero (UpperHalfPlane.ofComplex τ) (w τ))
      {τ : ℂ | 0 < τ.im} := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im}
  have h2 : DifferentiableOn ℂ (fun τ ↦ phiHalfTwo (UpperHalfPlane.ofComplex τ) (w τ)) U :=
    (differentiableOn_jacobiPhiNegTwo_comp (hw.add (differentiableOn_const (1 / 2)))).div
      (differentiableOn_jacobiPhiNegTwo_comp (differentiableOn_const (1 / 2)))
      fun τ _ ↦ jacobiPhiNegTwo_half_ne_zero _
  have hhalf : ∀ k : ℤ, DifferentiableOn ℂ (fun τ : ℂ ↦
      exp (2 * π * I * w τ) *
        jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) (w τ + (τ + (k : ℂ)) / 2) /
        jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) ((τ + (k : ℂ)) / 2)) U := fun k ↦ by
    have harg : DifferentiableOn ℂ (fun τ : ℂ ↦ w τ + (τ + (k : ℂ)) / 2) U :=
      hw.add ((differentiableOn_id.add (differentiableOn_const (k : ℂ))).div_const 2)
    have hden_w : DifferentiableOn ℂ (fun τ : ℂ ↦ (τ + (k : ℂ)) / 2) U :=
      (differentiableOn_id.add (differentiableOn_const (k : ℂ))).div_const 2
    refine ((hw.const_mul (2 * π * I)).cexp.mul
      (differentiableOn_jacobiPhiNegTwo_comp harg)).div
      (differentiableOn_jacobiPhiNegTwo_comp hden_w) fun τ hτ ↦ ?_
    have hof := ofComplex_coe_eq hτ
    simpa only [hof] using jacobiPhiNegTwo_half_tau_add_ne_zero (UpperHalfPlane.ofComplex τ) k
  have h3 : DifferentiableOn ℂ (fun τ ↦ phiHalfThree (UpperHalfPlane.ofComplex τ) (w τ)) U :=
    (hhalf 1).congr fun τ hτ ↦ by simp [phiHalfThree, ofComplex_coe_eq hτ]
  have h4 : DifferentiableOn ℂ (fun τ ↦ phiHalfFour (UpperHalfPlane.ofComplex τ) (w τ)) U :=
    (hhalf 0).congr fun τ hτ ↦ by simp [phiHalfFour, ofComplex_coe_eq hτ]
  exact ((h2.add h3).add h4).const_mul 4

theorem differentiableOn_jacobiPhiZero_tau (z : ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiZero (UpperHalfPlane.ofComplex τ) z)
      {τ : ℂ | 0 < τ.im} :=
  differentiableOn_jacobiPhiZero_comp (differentiableOn_const z)

theorem differentiableOn_jacobiPhiZero_line (r₁ r₂ : ℂ) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ jacobiPhiZero (UpperHalfPlane.ofComplex τ) (r₁ * τ + r₂))
      {τ : ℂ | 0 < τ.im} :=
  differentiableOn_jacobiPhiZero_comp
    ((differentiableOn_id.const_mul r₁).add (differentiableOn_const r₂))

theorem differentiable_jacobiPhiZero_z (τ : ℍ) : Differentiable ℂ (jacobiPhiZero τ) := by
  have hd := differentiable_jacobiPhiNegTwo_z τ
  have he : Differentiable ℂ fun z : ℂ ↦ exp (2 * π * I * z) := by fun_prop
  have h2 : Differentiable ℂ (phiHalfTwo τ) :=
    (hd.comp (differentiable_id.add_const (1 / 2))).div_const _
  have h3 : Differentiable ℂ (phiHalfThree τ) :=
    (he.mul (hd.comp (differentiable_id.add_const (((τ : ℂ) + 1) / 2)))).div_const _
  have h4 : Differentiable ℂ (phiHalfFour τ) :=
    (he.mul (hd.comp (differentiable_id.add_const ((τ : ℂ) / 2)))).div_const _
  exact ((h2.add h3).add h4).const_mul 4

theorem jacobiPhiZero_elliptic (lam mu : ℤ) (τ : ℍ) (z : ℂ) :
    jacobiPhiZero τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        jacobiPhiZero τ z := by
  have h2 : phiHalfTwo τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        phiHalfTwo τ z := by
    simp only [phiHalfTwo]
    rw [show z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ) + 1 / 2 =
      (z + 1 / 2) + (lam : ℂ) * (τ : ℂ) + (mu : ℂ) by ring, jacobiPhiNegTwo_elliptic]
    have hexp :
        exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (z + 1 / 2))) =
          exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
      rw [show -2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (z + 1 / 2)) =
          -2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
            ((-lam : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, mul_div_assoc]
  have hhalf : ∀ k : ℤ,
      exp (2 * π * I * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))) *
        jacobiPhiNegTwo τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ) + ((τ : ℂ) + (k : ℂ)) / 2) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        (exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + ((τ : ℂ) + (k : ℂ)) / 2)) := fun k ↦ by
    rw [show z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ) + ((τ : ℂ) + (k : ℂ)) / 2 =
        (z + ((τ : ℂ) + (k : ℂ)) / 2) + (lam : ℂ) * (τ : ℂ) + (mu : ℂ) by ring,
      jacobiPhiNegTwo_elliptic, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show 2 * π * I * (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) +
          -2 * π * I * (1 : ℕ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (z + ((τ : ℂ) + (k : ℂ)) / 2)) =
        (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) + 2 * π * I * z) +
          ((mu - k * lam : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have h3 : phiHalfThree τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        phiHalfThree τ z := by
    simp only [phiHalfThree, ← mul_div_assoc]; congr 1; simpa using hhalf 1
  have h4 : phiHalfFour τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (1 : ℕ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        phiHalfFour τ z := by
    simp only [phiHalfFour, ← mul_div_assoc]; congr 1; simpa using hhalf 0
  simp only [jacobiPhiZero, h2, h3, h4]; ring

theorem jacobiPhiZero_mod (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    jacobiPhiZero (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (0 : ℤ) *
        exp (2 * π * I * (1 : ℕ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * jacobiPhiZero τ z := by
  refine jacobi_mod_of_S_T (k := 0) (m := 1) (fun τ' w ↦ ?_) (fun τ' w ↦ ?_) γ τ z
  · have hτ0 : (τ' : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ'
    have hScoe : ((ModularGroup.S • τ' : ℍ) : ℂ) = -1 / (τ' : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
    have hS_phi : ∀ u : ℂ, jacobiPhiNegTwo (ModularGroup.S • τ') (u / (τ' : ℂ)) =
        (τ' : ℂ) ^ (-2 : ℤ) * exp (2 * π * I * u ^ 2 / (τ' : ℂ)) * jacobiPhiNegTwo τ' u :=
      fun u ↦ by simpa [ModularGroup.S] using jacobiPhiNegTwo_mod ModularGroup.S τ' u
    have hper1 : ∀ u : ℂ, jacobiPhiNegTwo τ' (u + 1) = jacobiPhiNegTwo τ' u := fun u ↦ by
      simpa using jacobiPhiNegTwo_elliptic 0 1 τ' u
    have hpow_ne : (τ' : ℂ) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ hτ0
    have hdiv : ∀ a b c d e : ℂ, a * (b * c) / (d * e) = (a * (b / d)) * (c / e) := by
      intros; ring
    have h2 : phiHalfTwo (ModularGroup.S • τ') (w / (τ' : ℂ)) =
        exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * phiHalfFour τ' w := by
      simp only [phiHalfTwo, phiHalfFour]
      rw [show w / (τ' : ℂ) + 1 / 2 = (w + (τ' : ℂ) / 2) / (τ' : ℂ) by field_simp [hτ0],
        show (1 / 2 : ℂ) = ((τ' : ℂ) / 2) / (τ' : ℂ) by field_simp [hτ0],
        hS_phi (w + (τ' : ℂ) / 2), hS_phi ((τ' : ℂ) / 2)]
      have hexp :
          exp (2 * π * I * (w + (τ' : ℂ) / 2) ^ 2 / (τ' : ℂ)) /
              exp (2 * π * I * ((τ' : ℂ) / 2) ^ 2 / (τ' : ℂ)) =
            exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * exp (2 * π * I * w) := by
        rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast; field_simp [hτ0]; ring
      rw [mul_div_mul_comm, mul_div_mul_left _ _ hpow_ne, hexp]; ring
    have h4 : phiHalfFour (ModularGroup.S • τ') (w / (τ' : ℂ)) =
        exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * phiHalfTwo τ' w := by
      simp only [phiHalfFour, phiHalfTwo, hScoe]
      rw [show w / (τ' : ℂ) + -1 / (τ' : ℂ) / 2 = (w - 1 / 2) / (τ' : ℂ) by field_simp [hτ0]; ring,
        show -1 / (τ' : ℂ) / 2 = (-1 / 2 : ℂ) / (τ' : ℂ) by field_simp [hτ0],
        hS_phi (w - 1 / 2), hS_phi (-1 / 2),
        show jacobiPhiNegTwo τ' (w - 1 / 2) = jacobiPhiNegTwo τ' (w + 1 / 2) by
          rw [show w + 1 / 2 = (w - 1 / 2) + 1 by ring, hper1],
        show jacobiPhiNegTwo τ' (-1 / 2) = jacobiPhiNegTwo τ' (1 / 2) by
          rw [show (1 / 2 : ℂ) = (-1 / 2 : ℂ) + 1 by ring, hper1]]
      have hexp :
          exp (2 * π * I * (w / (τ' : ℂ))) *
              (exp (2 * π * I * (w - 1 / 2) ^ 2 / (τ' : ℂ)) /
                exp (2 * π * I * (-1 / 2) ^ 2 / (τ' : ℂ))) =
            exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) := by
        rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast; field_simp [hτ0]; ring
      rw [hdiv, mul_div_mul_left _ _ hpow_ne, hexp]
    have h3 : phiHalfThree (ModularGroup.S • τ') (w / (τ' : ℂ)) =
        exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * phiHalfThree τ' w := by
      simp only [phiHalfThree, hScoe]
      rw [show w / (τ' : ℂ) + (-1 / (τ' : ℂ) + 1) / 2 = (w + ((τ' : ℂ) - 1) / 2) / (τ' : ℂ) by
          field_simp [hτ0]; ring,
        show (-1 / (τ' : ℂ) + 1) / 2 = (((τ' : ℂ) - 1) / 2) / (τ' : ℂ) by field_simp [hτ0]; ring,
        hS_phi (w + ((τ' : ℂ) - 1) / 2), hS_phi (((τ' : ℂ) - 1) / 2),
        show jacobiPhiNegTwo τ' (w + ((τ' : ℂ) - 1) / 2) =
            jacobiPhiNegTwo τ' (w + ((τ' : ℂ) + 1) / 2) by
          rw [show w + ((τ' : ℂ) + 1) / 2 = (w + ((τ' : ℂ) - 1) / 2) + 1 by ring, hper1],
        show jacobiPhiNegTwo τ' (((τ' : ℂ) - 1) / 2) = jacobiPhiNegTwo τ' (((τ' : ℂ) + 1) / 2) by
          rw [show ((τ' : ℂ) + 1) / 2 = ((τ' : ℂ) - 1) / 2 + 1 by ring, hper1]]
      have hexp :
          exp (2 * π * I * (w / (τ' : ℂ))) *
              (exp (2 * π * I * (w + ((τ' : ℂ) - 1) / 2) ^ 2 / (τ' : ℂ)) /
                exp (2 * π * I * (((τ' : ℂ) - 1) / 2) ^ 2 / (τ' : ℂ))) =
            exp (2 * π * I * (1 : ℕ) * w ^ 2 / (τ' : ℂ)) * exp (2 * π * I * w) := by
        rw [← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hτ0]; ring
      rw [hdiv, mul_div_mul_left _ _ hpow_ne, hexp]; ring
    simp only [jacobiPhiZero, zpow_zero, one_mul, h2, h3, h4]; ring
  · have hTcoe : ((ModularGroup.T • τ' : ℍ) : ℂ) = (τ' : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]
    have hT_phi : ∀ u : ℂ, jacobiPhiNegTwo (ModularGroup.T • τ') u = jacobiPhiNegTwo τ' u :=
      fun u ↦ by simpa [ModularGroup.T] using jacobiPhiNegTwo_mod ModularGroup.T τ' u
    have hper1 : ∀ u : ℂ, jacobiPhiNegTwo τ' (u + 1) = jacobiPhiNegTwo τ' u := fun u ↦ by
      simpa using jacobiPhiNegTwo_elliptic 0 1 τ' u
    have h2 : phiHalfTwo (ModularGroup.T • τ') w = phiHalfTwo τ' w := by
      simp only [phiHalfTwo, hT_phi]
    have h4 : phiHalfFour (ModularGroup.T • τ') w = phiHalfThree τ' w := by
      simp only [phiHalfFour, phiHalfThree, hTcoe, hT_phi]
    have h3 : phiHalfThree (ModularGroup.T • τ') w = phiHalfFour τ' w := by
      simp only [phiHalfThree, phiHalfFour, hTcoe, hT_phi]
      rw [show w + ((τ' : ℂ) + 1 + 1) / 2 = (w + (τ' : ℂ) / 2) + 1 by ring,
        show ((τ' : ℂ) + 1 + 1) / 2 = (τ' : ℂ) / 2 + 1 by ring, hper1, hper1]
    simp only [jacobiPhiZero, h2, h3, h4]; ring

/-! ### 4. Product Representations and `HasJacobiSeries` for $\varphi_{0, 1}$ -/

/-- Auxiliary Euler-product factor for the half-period translates $\psi_3, \psi_4$. -/
noncomputable def jacobiOddDiskProd (s z : ℂ) : ℂ :=
  (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (2 * π * I * z))) ^ 2 *
    (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (-2 * π * I * z))) ^ 2 *
    (∏' n : ℕ, (1 + s ^ (n + 1))) ^ 4

theorem jacobiOddDiskProd_def (s z : ℂ) :
    jacobiOddDiskProd s z =
      (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (2 * π * I * z))) ^ 2 *
        (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (-2 * π * I * z))) ^ 2 *
        (∏' n : ℕ, (1 + s ^ (n + 1))) ^ 4 := by rfl

theorem tprod_one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (n + 1)) ≠ 0 := by
  have h := tprod_one_sub_pow_mul_ne_zero hq (w := (-1 : ℂ)) fun n hn ↦ by
    have h1 := norm_pow_lt_one hq n.succ_ne_zero
    rw [mul_neg_one, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at hn
    have hnorm : ‖q ^ (n + 1)‖ = 1 := by
      simpa [norm_neg, norm_one] using congrArg norm hn.symm
    linarith
  simpa only [mul_neg_one, sub_neg_eq_add] using h

theorem jacobiOddDiskProd_eq_div {s : ℂ} (hs : ‖s‖ < 1) (z : ℂ) :
    jacobiOddDiskProd s z =
      (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (2 * π * I * z))) ^ 2 *
        (∏' n : ℕ, (1 - s ^ (2 * n + 1) * exp (-2 * π * I * z))) ^ 2 /
        (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 4 := by
  have hinv : (∏' n : ℕ, (1 - s ^ (2 * n + 1)))⁻¹ = ∏' n : ℕ, (1 + s ^ (n + 1)) :=
    (eq_inv_of_mul_eq_one_left (tprod_one_add_pow_mul_tprod_one_sub_pow_odd hs)).symm
  rw [div_eq_mul_inv, ← inv_pow, hinv, jacobiOddDiskProd_def]

private lemma phiHalfTwo_eq_prod (τ : ℍ) (z : ℂ) :
    phiHalfTwo τ z =
      ((exp (2 * π * I * z) + 2 + exp (-2 * π * I * z)) / 4) *
        (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) ^ 2 *
        (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-2 * π * I * z))) ^ 2 *
        ((∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4)⁻¹ := by
  have hq := norm_qParam_one_lt_one τ
  have hE : (∏' n : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (tprod_one_sub_pow_ne_zero hq)
  have hEp : (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (tprod_one_add_pow_ne_zero hq)
  have hexp_half : exp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, exp_pi_mul_I]
  have hexp_neg_half : exp (-2 * π * I * (1 / 2 : ℂ)) = -1 := by
    rw [show -2 * π * I * (1 / 2 : ℂ) = -(π * I) by ring, Complex.exp_neg, exp_pi_mul_I,
      inv_neg, inv_one]
  have hy_half : exp (2 * π * I * (z + 1 / 2)) = -exp (2 * π * I * z) := by
    rw [mul_add, Complex.exp_add, hexp_half, mul_neg_one]
  have hyinv_half : exp (-2 * π * I * (z + 1 / 2)) = -exp (-2 * π * I * z) := by
    rw [mul_add, Complex.exp_add, hexp_neg_half, mul_neg_one]
  have hqneg : qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (-exp (2 * π * I * z)) =
      (1 + exp (2 * π * I * z)) *
        ((∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) *
          (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-2 * π * I * z)))) := by
    rw [qTheta_eq_mul_tprod_mul_tprod hq]
    have hinv : (-exp (2 * π * I * z))⁻¹ = -exp (-2 * π * I * z) := by
      rw [inv_neg, ← Complex.exp_neg]; congr 2; ring
    simp only [sub_neg_eq_add, mul_neg, hinv]
  have hpre : exp (-2 * π * I * z) * (1 + exp (2 * π * I * z)) ^ 2 =
      exp (2 * π * I * z) + 2 + exp (-2 * π * I * z) := by
    have hcancel : exp (-2 * π * I * z) * exp (2 * π * I * z) = 1 := by
      rw [← Complex.exp_add, show -2 * π * I * z + 2 * π * I * z = 0 by ring, Complex.exp_zero]
    linear_combination (2 + exp (2 * π * I * z)) * hcancel
  simp only [phiHalfTwo, jacobiPhiNegTwo_def, hy_half, hyinv_half, hexp_half, hexp_neg_half,
    hqneg, qTheta_neg_one hq]
  rw [div_div_div_cancel_right₀ hE,
    show -1 * (2 * (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 2) ^ 2 =
      -(4 * (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4) by ring,
    show -exp (-2 * π * I * z) *
        ((1 + exp (2 * π * I * z)) *
          ((∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) *
            (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-2 * π * I * z))))) ^ 2 =
        -(exp (2 * π * I * z) + 2 + exp (-2 * π * I * z)) *
          (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) ^ 2 *
          (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-2 * π * I * z))) ^ 2 by
      rw [← hpre]; ring]
  field_simp [hEp]

private lemma qTheta_sq_mul_eq_oddProd {s y : ℂ} (hs : ‖s‖ < 1) (hs0 : s ≠ 0) :
    qTheta (s ^ 2) (s * y) =
      (∏' n : ℕ, (1 - s ^ (2 * n + 1) * y)) * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * y⁻¹)) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  rw [qTheta_eq_mul_tprod_mul_tprod hs2, ← mul_assoc]
  have h1 : (1 - s * y) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (s * y)) =
      ∏' n : ℕ, (1 - s ^ (2 * n + 1) * y) := by
    have hm : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * (n + 1) + 1) * y :=
      (multipliable_one_sub_pow_mul hs2 (s * y)).congr fun n ↦ by ring
    rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - s ^ (2 * n + 1) * y) hm]
    exact congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ by ring)
  have h2 : ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (s * y)⁻¹) =
      ∏' n : ℕ, (1 - s ^ (2 * n + 1) * y⁻¹) :=
    tprod_congr fun n ↦ by
      rw [← pow_mul, mul_inv, ← mul_assoc, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        pow_succ, mul_inv_cancel_right₀ hs0]
  rw [h1, h2]

private lemma phiHalf_halfTau_eq_oddDiskProd (τ : ℍ) (z ω s : ℂ) (hs : ‖s‖ < 1) (hs0 : s ≠ 0)
    (hsq : s ^ 2 = 𝕢 (1 : ℝ) (τ : ℂ)) (hω : exp (2 * π * I * ω) = s) :
    exp (2 * π * I * z) * jacobiPhiNegTwo τ (z + ω) / jacobiPhiNegTwo τ ω =
      jacobiOddDiskProd s z := by
  have hE : (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) ^ 4 ≠ 0 := by
    rw [hsq]; exact pow_ne_zero 4 (tprod_one_sub_pow_ne_zero (norm_qParam_one_lt_one τ))
  have h1 : exp (2 * π * I * (z + ω)) = s * exp (2 * π * I * z) := by
    rw [mul_add, Complex.exp_add, hω, mul_comm]
  have h3 : exp (2 * π * I * z) * exp (-2 * π * I * (z + ω)) = exp (-2 * π * I * ω) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hdiv : ∀ a b c d e : ℂ, a * (b * c / (d * e)) = (a * b / d) * (c / e) := by intros; ring
  rw [jacobiOddDiskProd_eq_div hs, jacobiPhiNegTwo_def, jacobiPhiNegTwo_def, ← hsq, h1, hω,
    mul_div_assoc, div_div_div_cancel_right₀ hE, hdiv, h3, div_self (exp_ne_zero _), one_mul,
    qTheta_sq_mul_eq_oddProd hs hs0, qTheta_sq_self hs, mul_pow,
    show ((∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2) ^ 2 =
      (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 4 by ring,
    show (exp (2 * π * I * z))⁻¹ = exp (-2 * π * I * z) by rw [← Complex.exp_neg]; congr 1; ring]

private lemma phiHalfFour_eq_oddDiskProd (τ : ℍ) (z : ℂ) :
    phiHalfFour τ z = jacobiOddDiskProd (exp (π * I * (τ : ℂ))) z :=
  phiHalf_halfTau_eq_oddDiskProd τ z ((τ : ℂ) / 2) (exp (π * I * (τ : ℂ)))
    (norm_exp_pi_I_lt_one_aux τ.im_pos) (exp_ne_zero _)
    (by rw [qParam_one_eq_exp, sq, ← Complex.exp_add]; congr 1; ring)
    (by congr 1; ring)

private lemma phiHalfThree_eq_oddDiskProd (τ : ℍ) (z : ℂ) :
    phiHalfThree τ z = jacobiOddDiskProd (-exp (π * I * (τ : ℂ))) z :=
  phiHalf_halfTau_eq_oddDiskProd τ z (((τ : ℂ) + 1) / 2) (-exp (π * I * (τ : ℂ)))
    (by rw [norm_neg]; exact norm_exp_pi_I_lt_one_aux τ.im_pos) (neg_ne_zero.mpr (exp_ne_zero _))
    (by rw [neg_sq, qParam_one_eq_exp, sq, ← Complex.exp_add]; congr 1; ring)
    (by rw [show 2 * π * I * (((τ : ℂ) + 1) / 2) = π * I * (τ : ℂ) + π * I by ring,
          Complex.exp_add, exp_pi_mul_I, mul_neg_one])

/-- Decomposition of $\varphi_{0, 1}(\tau, z)$ into its `q`-product term and the even part
of `jacobiOddDiskProd`. -/
theorem jacobiPhiZero_eq_prod_add_oddDiskProd (τ : ℍ) (z : ℂ) :
    jacobiPhiZero τ z =
      (exp (2 * π * I * z) + 2 + exp (-2 * π * I * z)) *
        (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (2 * π * I * z))) ^ 2 *
        (∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1) * exp (-2 * π * I * z))) ^ 2 *
        ((∏' n : ℕ, (1 + 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))) ^ 4)⁻¹ +
      4 * (jacobiOddDiskProd (exp (π * I * (τ : ℂ))) z +
        jacobiOddDiskProd (-exp (π * I * (τ : ℂ))) z) := by
  rw [jacobiPhiZero, phiHalfTwo_eq_prod, phiHalfThree_eq_oddDiskProd, phiHalfFour_eq_oddDiskProd]
  ring

/-- Auxiliary disk-level Jacobi series on `‖s‖ < 1` feeding `hasJacobiSeries_even_in_half_q`. -/
private def HasDiskJacobiSeries (G : ℂ → ℂ → ℂ) (c : ℕ → ℤ → ℂ) : Prop :=
  (∃ B : ℕ → ℕ, (∀ m l, B m < l.natAbs → c m l = 0) ∧
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      ∀ m : ℕ, ∑ l ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ), ‖c m l‖ ≤ C * R ^ m) ∧
  ∀ (s : ℂ), ‖s‖ < 1 → ∀ z : ℂ,
    HasSum (fun m : ℕ ↦ (∑' l : ℤ, c m l * exp (2 * π * I * (l : ℂ) * z)) * s ^ m) (G s z)

private lemma hasSum_exp_of_bound {B : ℕ} {a : ℤ → ℂ}
    (hB : ∀ l : ℤ, B < l.natAbs → a l = 0) (z : ℂ) :
    HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z))
      (∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), a l * exp (2 * π * I * (l : ℂ) * z)) := by
  refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hl; rw [hB l (by omega), zero_mul]

/-- Absolute summability on the open unit disk for any power series converging everywhere on
`‖s‖ < 1`. -/
theorem summable_norm_diskSeries {G : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun m : ℕ ↦ a m * s ^ m) (G s)) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun m : ℕ ↦ ‖a m * s ^ m‖ := by
  set r : ℝ := (‖s‖ + 1) / 2 with hr_def
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg s]
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hsr : ‖s‖ < r := by rw [hr_def]; linarith
  have hr_norm : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have ht := (ha (r : ℂ) hr_norm).summable.tendsto_cofinite_zero.norm
  rw [norm_zero] at ht
  have hbd : ∀ᶠ m : ℕ in cofinite, ‖a m * (r : ℂ) ^ m‖ ≤ 1 :=
    (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually (g := fun m : ℕ ↦ (‖s‖ / r) ^ m)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg s) hr0.le) ((div_lt_one hr0).mpr hsr))
    (hbd.mono fun m hm ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hm
  have hrm : r ^ m ≠ 0 := pow_ne_zero m hr0.ne'
  calc ‖a m‖ * ‖s‖ ^ m = (‖a m‖ * r ^ m) * (‖s‖ / r) ^ m := by
        rw [div_pow ‖s‖ r m, mul_assoc, mul_comm (r ^ m), div_mul_cancel₀ _ hrm]
    _ ≤ 1 * (‖s‖ / r) ^ m := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (‖s‖ / r) ^ m := one_mul _

private lemma HasDiskJacobiSeries.mul {G₁ G₂ : ℂ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : HasDiskJacobiSeries G₁ c₁) (h₂ : HasDiskJacobiSeries G₂ c₂) :
    ∃ c : ℕ → ℤ → ℂ, HasDiskJacobiSeries (fun s z ↦ G₁ s z * G₂ s z) c := by
  obtain ⟨⟨B₁, hB₁, C₁, R₁, hC₁, hR₁, hbd₁⟩, hq₁⟩ := h₁
  obtain ⟨⟨B₂, hB₂, C₂, R₂, hC₂, hR₂, hbd₂⟩, hq₂⟩ := h₂
  let M₁ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup B₁
  let M₂ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup B₂
  let B : ℕ → ℕ := fun n ↦ M₁ n + M₂ n
  let c : ℕ → ℤ → ℂ := fun n l ↦ ∑ k ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)
  have hsupp : ∀ n l, B n < l.natAbs → c n l = 0 := fun n l hl ↦
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hB₁k : B₁ k ≤ M₁ n := Finset.le_sup (f := B₁) hk
      have hB₂nk : B₂ (n - k) ≤ M₂ n :=
        Finset.le_sup (f := B₂) (Finset.mem_range.mpr (by omega))
      have hj' : j.natAbs ≤ B₁ k := by rw [Finset.mem_Icc] at hj; omega
      have hBn : B n = M₁ n + M₂ n := rfl
      rw [hB₂ (n - k) (l - j) (by omega), mul_zero]
  refine ⟨c, ⟨B, hsupp, C₁ * C₂, 2 * max R₁ R₂, mul_nonneg hC₁ hC₂,
    by linarith [le_max_left R₁ R₂], fun n ↦ ?_⟩, fun s hs z ↦ ?_⟩
  · set R := max R₁ R₂
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
          ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖ ≤
        (C₁ * R ^ k) * (C₂ * R ^ (n - k)) := fun k _ ↦ by
      calc ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
            ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖
          ≤ ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ),
              ‖c₁ k j‖ * ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c₂ (n - k) (l - j)‖ := by
            refine (Finset.sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)).trans_eq ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ (∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), ‖c₁ k j‖) *
              (∑ r ∈ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ), ‖c₂ (n - k) r‖) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← Finset.sum_image (f := fun r ↦ ‖c₂ (n - k) r‖) (g := fun l ↦ l - j)
              (fun a _ b _ h ↦ sub_left_injective h)]
            calc ∑ r ∈ (Finset.Icc (-(B n : ℤ)) (B n : ℤ)).image (fun l ↦ l - j), ‖c₂ (n - k) r‖
                = ∑ r ∈ (Finset.Icc (-(B n : ℤ)) (B n : ℤ)).image (fun l ↦ l - j) ∩
                    Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ), ‖c₂ (n - k) r‖ := by
                  symm; refine Finset.sum_subset Finset.inter_subset_left fun r hr hnot ↦ ?_
                  have hr' : r ∉ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ) :=
                    fun hm ↦ hnot (Finset.mem_inter.mpr ⟨hr, hm⟩)
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hr'
                  rw [hB₂ (n - k) r (by omega), norm_zero]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                    fun _ _ _ ↦ norm_nonneg _
        _ ≤ (C₁ * R₁ ^ k) * (C₂ * R₂ ^ (n - k)) :=
            mul_le_mul (hbd₁ k) (hbd₂ (n - k)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg (by linarith) _))
        _ ≤ (C₁ * R ^ k) * (C₂ * R ^ (n - k)) := by
            have := le_max_left R₁ R₂; have := le_max_right R₁ R₂; gcongr
    have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    calc ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c n l‖
        ≤ ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
            ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖ := by
          rw [Finset.sum_comm]; exact Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (C₁ * C₂) * R ^ n := by
          refine (Finset.sum_le_sum hstep).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc (C₁ * R ^ k) * (C₂ * R ^ (n - k)) = (C₁ * C₂) * (R ^ k * R ^ (n - k)) := by ring
            _ = (C₁ * C₂) * R ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk']
      _ = ((n + 1 : ℕ) : ℝ) * ((C₁ * C₂) * R ^ n) := by simp
      _ ≤ (2 : ℝ) ^ n * ((C₁ * C₂) * R ^ n) := by
          have : 0 ≤ R := by linarith [le_max_left R₁ R₂]
          gcongr
      _ = (C₁ * C₂) * (2 * R) ^ n := by rw [mul_pow]; ring
  · have hprod := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_diskSeries (fun s' hs' ↦ hq₁ s' hs' z) hs)
      (summable_norm_diskSeries (fun s' hs' ↦ hq₂ s' hs' z) hs)
    rw [(hq₁ s hs z).tsum_eq, (hq₂ s hs z).tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    have hsum_c : (∑' l : ℤ, c n l * exp (2 * π * I * (l : ℂ) * z)) =
        ∑ k ∈ Finset.range (n + 1),
          (∑' j : ℤ, c₁ k j * exp (2 * π * I * (j : ℂ) * z)) *
          (∑' r : ℤ, c₂ (n - k) r * exp (2 * π * I * (r : ℂ) * z)) := by
      rw [(hasSum_exp_of_bound (hsupp n) z).tsum_eq]
      simp_rw [c, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hB₁k : B₁ k ≤ M₁ n := Finset.le_sup (f := B₁) hk
      have hB₂nk : B₂ (n - k) ≤ M₂ n :=
        Finset.le_sup (f := B₂) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      rw [(hasSum_exp_of_bound (hB₁ k) z).tsum_eq, (hasSum_exp_of_bound (hB₂ (n - k)) z).tsum_eq,
        Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]
      have hj' : j.natAbs ≤ B₁ k := by rw [Finset.mem_Icc] at hj; omega
      have hsub : (Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ)).image (fun r ↦ r + j) ⊆
          Finset.Icc (-(B n : ℤ)) (B n : ℤ) := fun l hl ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hl
        simp only [Finset.mem_Icc] at hr ⊢; have hBn : B n = M₁ n + M₂ n := rfl; omega
      rw [← Finset.sum_subset hsub (fun l _ hl ↦ ?_),
        Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : exp (2 * π * I * ((r + j : ℤ) : ℂ) * z) =
            exp (2 * π * I * (j : ℂ) * z) * exp (2 * π * I * (r : ℂ) * z) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [add_sub_cancel_right, hexp]; ring
      · have hlj : B₂ (n - k) < (l - j).natAbs := by
          by_contra hle; push Not at hle
          exact hl (Finset.mem_image.mpr ⟨l - j, Finset.mem_Icc.mpr (by omega), sub_add_cancel l j⟩)
        rw [hB₂ (n - k) (l - j) hlj, mul_zero, zero_mul]
    rw [hsum_c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show s ^ n = s ^ k * s ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]; ring

private lemma hasDiskJacobiSeries_arith_tprod {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : ℂ) (hu : ‖u‖ ≤ 1) (r : ℤ) :
    ∃ c : ℕ → ℤ → ℂ, HasDiskJacobiSeries
      (fun s z ↦ ∏' k : ℕ, (1 - s ^ (a * k + b) * (u * exp (2 * π * I * (r : ℂ) * z)))) c := by
  let B : ℕ → ℕ := fun m ↦ m * r.natAbs
  let c : ℕ → ℤ → ℂ := fun m l ↦
    ∑ S ∈ (Finset.range m).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = m),
      if (S.card : ℤ) * r = l then (-u) ^ S.card else 0
  have hsupp : ∀ m l, B m < l.natAbs → c m l = 0 := fun m l hl ↦
    Finset.sum_eq_zero fun S hS ↦ by
      have hcard : S.card ≤ m := by
        simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      split_ifs with h
      · exfalso
        have : l.natAbs ≤ m * r.natAbs := by
          rw [← h, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right r.natAbs hcard
        dsimp only [B] at hl; omega
      · rfl
  refine ⟨c, ⟨B, hsupp, 1, 2, zero_le_one, by norm_num, fun m ↦ ?_⟩, fun s hs z ↦ ?_⟩
  · calc ∑ l ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ), ‖c m l‖
        ≤ ∑ S ∈ (Finset.range m).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = m),
            ∑ l ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ),
              ‖if (S.card : ℤ) * r = l then (-u) ^ S.card else 0‖ := by
          rw [Finset.sum_comm]; exact Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ S ∈ (Finset.range m).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hcard : S.card ≤ m := by
            simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
          have hmem : (S.card : ℤ) * r ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ) := by
            have : ((S.card : ℤ) * r).natAbs ≤ B m := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right r.natAbs hcard
            exact Finset.mem_Icc.mpr (by omega)
          simp only [apply_ite norm, norm_zero, Finset.sum_ite_eq, hmem, ite_true, norm_pow,
            norm_neg]
          exact pow_le_one₀ (norm_nonneg u) hu
      _ ≤ ∑ _S ∈ (Finset.range m).powerset, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = 1 * (2 : ℝ) ^ m := by simp
  · refine (hasSum_tprod_one_sub_arith ha hb (u * exp (2 * π * I * (r : ℂ) * z)) s hs).congr_fun
      fun m ↦ ?_
    congr 1; rw [(hasSum_exp_of_bound (hsupp m) z).tsum_eq]
    simp_rw [c, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card ≤ m := by
      simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    have hmem : (S.card : ℤ) * r ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ) := by
      have : ((S.card : ℤ) * r).natAbs ≤ B m := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right r.natAbs hcard
      exact Finset.mem_Icc.mpr (by omega)
    have hite : ∑ l ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ),
        (if (S.card : ℤ) * r = l then (-u) ^ S.card else 0) * exp (2 * π * I * (l : ℂ) * z) =
        (-u) ^ S.card * exp (2 * π * I * (((S.card : ℤ) * r : ℤ) : ℂ) * z) := by
      have : ∀ l : ℤ, (if (S.card : ℤ) * r = l then (-u) ^ S.card else 0) *
          exp (2 * π * I * (l : ℂ) * z) =
          if (S.card : ℤ) * r = l then (-u) ^ S.card * exp (2 * π * I * (l : ℂ) * z) else 0 :=
        fun l ↦ by split_ifs <;> simp
      simp_rw [this, Finset.sum_ite_eq, hmem, ite_true]
    rw [hite, show -(u * exp (2 * π * I * (r : ℂ) * z)) = (-u) * exp (2 * π * I * (r : ℂ) * z) by
        ring, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring

private lemma exists_hasDiskJacobiSeries_oddDiskProd :
    ∃ c : ℕ → ℤ → ℂ, HasDiskJacobiSeries jacobiOddDiskProd c := by
  obtain ⟨_, hP⟩ := hasDiskJacobiSeries_arith_tprod (a := 2) (b := 1) (by omega) le_rfl 1
    (by norm_num) 1
  obtain ⟨_, hM⟩ := hasDiskJacobiSeries_arith_tprod (a := 2) (b := 1) (by omega) le_rfl 1
    (by norm_num) (-1)
  obtain ⟨_, hE⟩ := hasDiskJacobiSeries_arith_tprod (a := 1) (b := 1) le_rfl le_rfl (-1)
    (by norm_num) 0
  obtain ⟨_, hP2⟩ := hP.mul hP; obtain ⟨_, hM2⟩ := hM.mul hM
  obtain ⟨_, hE2⟩ := hE.mul hE; obtain ⟨_, hE4⟩ := hE2.mul hE2
  obtain ⟨_, hPM⟩ := hP2.mul hM2; obtain ⟨cAll, hAll⟩ := hPM.mul hE4
  have heq : (fun s w ↦
      ((∏' k : ℕ, (1 - s ^ (2 * k + 1) * (1 * exp (2 * π * I * ((1 : ℤ) : ℂ) * w)))) *
          (∏' k : ℕ, (1 - s ^ (2 * k + 1) * (1 * exp (2 * π * I * ((1 : ℤ) : ℂ) * w))))) *
        ((∏' k : ℕ, (1 - s ^ (2 * k + 1) * (1 * exp (2 * π * I * ((-1 : ℤ) : ℂ) * w)))) *
          (∏' k : ℕ, (1 - s ^ (2 * k + 1) * (1 * exp (2 * π * I * ((-1 : ℤ) : ℂ) * w))))) *
      (((∏' k : ℕ, (1 - s ^ (1 * k + 1) * (-1 * exp (2 * π * I * ((0 : ℤ) : ℂ) * w)))) *
          (∏' k : ℕ, (1 - s ^ (1 * k + 1) * (-1 * exp (2 * π * I * ((0 : ℤ) : ℂ) * w))))) *
        ((∏' k : ℕ, (1 - s ^ (1 * k + 1) * (-1 * exp (2 * π * I * ((0 : ℤ) : ℂ) * w)))) *
          (∏' k : ℕ, (1 - s ^ (1 * k + 1) * (-1 * exp (2 * π * I * ((0 : ℤ) : ℂ) * w))))))) =
      jacobiOddDiskProd := by
    funext s w
    simp only [jacobiOddDiskProd_def, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, mul_one,
      neg_mul, mul_neg, mul_zero, zero_mul, Complex.exp_zero, sub_neg_eq_add]
    ring
  exact ⟨cAll, heq ▸ hAll⟩

/-- Disk-level `s`-power series of `jacobiOddDiskProd s z` for every fixed `z : ℂ`. -/
theorem exists_hasSum_jacobiOddDiskProd (z : ℂ) :
    ∃ d : ℕ → ℂ, ∀ s : ℂ, ‖s‖ < 1 → HasSum (fun m : ℕ ↦ d m * s ^ m) (jacobiOddDiskProd s z) :=
  let ⟨cAll, hOdd⟩ := exists_hasDiskJacobiSeries_oddDiskProd
  ⟨fun m ↦ ∑' l : ℤ, cAll m l * exp (2 * π * I * (l : ℂ) * z), fun s hs ↦ hOdd.2 s hs z⟩

/-- `jacobiPhiZero` admits a finite-support exponentially bounded Jacobi series. -/
theorem exists_hasJacobiSeries_jacobiPhiZero :
    ∃ c : ℕ → ℤ → ℂ, HasJacobiSeries jacobiPhiZero c := by
  have hpre := (((HasJacobiSeries.exp_int 1).add (HasJacobiSeries.const 2)).add
    (HasJacobiSeries.exp_int (-1))).const_mul (1 / 4)
  obtain ⟨_, _, hP⟩ := hasJacobiSeries_tprod_one_sub_pow_mul (-1) (by norm_num) 1
  obtain ⟨_, _, hM⟩ := hasJacobiSeries_tprod_one_sub_pow_mul (-1) (by norm_num) (-1)
  obtain ⟨_, hP2⟩ := hP.pow 2; obtain ⟨_, hM2⟩ := hM.pow 2
  let Epinv : ℂ → ℂ := fun q ↦ ((∏' n : ℕ, (1 + q ^ (n + 1))) ^ 4)⁻¹
  have hEpinv_diff : DifferentiableOn ℂ Epinv (Metric.ball 0 1) := by
    have hEp_diff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 + q ^ (n + 1)))
        (Metric.ball 0 1) := by
      have h := differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball differentiableOn_id
        (fun q hq ↦ mem_ball_zero_iff.mp hq) (differentiableOn_const (-1 : ℂ))
      simpa only [id_eq, mul_neg_one, sub_neg_eq_add] using h
    exact (hEp_diff.pow 4).inv fun q hq ↦
      pow_ne_zero 4 (tprod_one_add_pow_ne_zero (mem_ball_zero_iff.mp hq))
  obtain ⟨_, _, hEpinv⟩ := hasJacobiSeries_of_differentiableOn_ball hEpinv_diff
  obtain ⟨_, h12⟩ := hpre.mul hP2; obtain ⟨_, h123⟩ := h12.mul hM2
  obtain ⟨cTwo, hTwo'⟩ := h123.mul hEpinv
  have heqTwo : (fun (τ : ℍ) (z : ℂ) ↦
      (1 / 4 : ℂ) * (exp (2 * π * I * ((1 : ℤ) : ℂ) * z) + 2 +
          exp (2 * π * I * ((-1 : ℤ) : ℂ) * z)) *
        (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) *
          (-1 * exp (2 * π * I * ((1 : ℤ) : ℂ) * z)))) ^ 2 *
        (∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) *
          (-1 * exp (2 * π * I * ((-1 : ℤ) : ℂ) * z)))) ^ 2 *
        Epinv (𝕢 (1 : ℝ) (τ : ℂ))) = phiHalfTwo := by
    funext τ z; rw [phiHalfTwo_eq_prod]
    simp only [Epinv, Int.cast_one, Int.cast_neg, one_mul, mul_one, neg_mul, mul_neg,
      sub_neg_eq_add]
    ring
  have hTwo : HasJacobiSeries phiHalfTwo cTwo := heqTwo ▸ hTwo'
  obtain ⟨cOdd, ⟨B, hB, C, R, hC, hR, hbd⟩, hG⟩ := exists_hasDiskJacobiSeries_oddDiskProd
  have hThreeFour' := hasJacobiSeries_even_in_half_q hC hR hB hbd hG
  have heq34 : (fun (τ : ℍ) (z : ℂ) ↦ jacobiOddDiskProd (exp (π * I * (τ : ℂ))) z +
      jacobiOddDiskProd (-exp (π * I * (τ : ℂ))) z) =
      fun τ z ↦ phiHalfThree τ z + phiHalfFour τ z := by
    funext τ z; rw [phiHalfThree_eq_oddDiskProd, phiHalfFour_eq_oddDiskProd, add_comm]
  have hThreeFour : HasJacobiSeries (fun τ z ↦ phiHalfThree τ z + phiHalfFour τ z)
      (fun n l ↦ 2 * cOdd (2 * n) l) := heq34 ▸ hThreeFour'
  have hAll := (hTwo.add hThreeFour).const_mul 4
  have heqAll :
      (fun (τ : ℍ) (z : ℂ) ↦ 4 * (phiHalfTwo τ z + (phiHalfThree τ z + phiHalfFour τ z))) =
      jacobiPhiZero := by funext τ z; simp only [jacobiPhiZero, add_assoc]
  exact ⟨_, heqAll ▸ hAll⟩

theorem isWeakJacobiFormZero_jacobiPhiZero : IsWeakJacobiFormZero 1 jacobiPhiZero :=
  let ⟨c, hc⟩ := exists_hasJacobiSeries_jacobiPhiZero
  (isWeakJacobiFormZero_iff 1 jacobiPhiZero).mpr
    ⟨differentiableOn_jacobiPhiZero_tau, differentiable_jacobiPhiZero_z,
      fun γ τ z ↦ by simpa using jacobiPhiZero_mod γ τ z,
      jacobiPhiZero_elliptic, ⟨c, hc.isWeakJacobiExpansion⟩⟩

end PhiZero

end TauCeti
