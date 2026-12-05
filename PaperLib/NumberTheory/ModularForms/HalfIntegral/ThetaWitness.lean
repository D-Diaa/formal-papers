module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.ThetaSeries.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic

/-!
# Shimura Theta Cocycle and Explicit Half-Integral Cusp Form Witness

This module establishes the $\Gamma_0(4)$ cocycle law for Shimura's theta multiplier $j(\gamma, z)$
and the transformation law $\theta(2 \gamma z) = j(\gamma, z) \theta(2 z)$, and constructs the
explicit nonzero cusp form $\theta(2 z) \Delta(z) \in S_{12 + 1/2}(\Gamma_0(4))$ with real Fourier
coefficients, leading coefficient $a_1 = 1$, and strictly positive value at $z = i / 2$.

## Main declarations

- `PaperLib.HalfIntegralModular.shimuraJ_cocycle`: $\Gamma_0(4)$ cocycle identity
  $j(xy, z) = j(x, y z) j(y, z)$.
- `PaperLib.HalfIntegralModular.jacobiTheta_two_mul_slash`: transformation law
  $\theta(2 \gamma z) = j(\gamma, z) \theta(2 z)$ for $\gamma \in \Gamma_0(4)$.
- `PaperLib.HalfIntegralModular.thetaMulDiscriminant`: explicit cusp form
  $\theta(2 z) \Delta(z) \in S_{12 + 1/2}(\Gamma_0(4))$.
- `PaperLib.HalfIntegralModular.thetaMulDiscriminant_coeff_one`,
  `PaperLib.HalfIntegralModular.thetaMulDiscriminant_coeff_im`,
  `PaperLib.HalfIntegralModular.thetaMulDiscriminant_apply_half_I_im`,
  `PaperLib.HalfIntegralModular.thetaMulDiscriminant_apply_half_I_re_pos`: Fourier and
  imaginary-axis positivity properties of $\theta(2 z) \Delta(z)$.
- `PaperLib.HalfIntegralModular.instNontrivialHalfIntegralCuspForm`,
  `PaperLib.HalfIntegralModular.discriminant_ne_halfIntegralCuspForm`: positive and negative
  witnesses for $S_{12 + 1/2}(\Gamma_0(4))$.
-/

public section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Auxiliary $\Gamma_0(4)$ and branch-cut helpers -/

private lemma odd_emod_four_eq_one_or_three {d : ℤ} (hd : Odd d) : d % 4 = 1 ∨ d % 4 = 3 := by
  rw [Int.odd_iff] at hd; omega

private lemma mem_gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma sl_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

private lemma odd_of_mul_sub_even_eq_one (a b c : ℤ) (h : a * b - 2 * c = 1) : Odd b := by
  rw [Int.odd_iff]
  have hm := congrArg (· % 2) (show a * b = 1 + 2 * c by linear_combination h)
  rw [Int.mul_emod] at hm; rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp_all

private lemma kroneckerSym_sq_eq_one_of_sl (δ : SL(2, ℤ)) :
    (TauCeti.kroneckerSym (δ 1 0) (δ 1 1) : ℂ) ^ 2 = 1 := by
  have hcop : (δ 1 0).gcd (δ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-δ 0 1, δ 0 0, by linear_combination sl_det_eq_one δ⟩
  rcases TauCeti.kroneckerSym_trichotomy (δ 1 0) (δ 1 1) with h | h | h
  · exact absurd (TauCeti.kroneckerSym_eq_zero_iff.mp h) (not_not.mpr hcop)
  · simp [h]
  · simp [h]

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]; norm_num

private lemma cpow_half_neg_one : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show Real.pi * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp

private lemma cpow_half_eq_of_sq_of_re_pos {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) :
    z ^ (1 / 2 : ℂ) = w := by rw [← hsq, one_div]; exact Complex.sq_cpow_two_inv hre

private lemma arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
      fun e ↦ by have := Complex.arg_eq_zero_iff.mp e.symm; linarith,
    Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

private lemma arg_mem_Ioo_of_im_neg {w : ℂ} (hw : w.im < 0) : w.arg ∈ Set.Ioo (-Real.pi) 0 :=
  ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr hw⟩

private lemma cpow_half_mul_re {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    (w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)).re =
      Real.exp ((Real.log ‖w₁‖ + Real.log ‖w₂‖) / 2) * Real.cos ((w₁.arg + w₂.arg) / 2) := by
  rw [Complex.cpow_def_of_ne_zero hw₁, Complex.cpow_def_of_ne_zero hw₂, ← Complex.exp_add,
    ← add_mul, Complex.exp_re]
  congr 2 <;> simp [Complex.log_re, Complex.log_im] <;> ring

private lemma cpow_half_mul_eq_of_arg_mem {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hlo : -Real.pi < w₁.arg + w₂.arg) (hhi : w₁.arg + w₂.arg < Real.pi) :
    (w₁ * w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) :=
  cpow_half_eq_of_sq_of_re_pos (by rw [mul_pow, cpow_half_sq hw₁, cpow_half_sq hw₂]) <| by
    rw [cpow_half_mul_re hw₁ hw₂]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma cpow_half_mul_eq_neg_of_arg_mem {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hlo : Real.pi < w₁.arg + w₂.arg) (hhi : w₁.arg + w₂.arg < 3 * Real.pi) :
    (w₁ * w₂) ^ (1 / 2 : ℂ) = -(w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)) :=
  cpow_half_eq_of_sq_of_re_pos (by rw [neg_sq, mul_pow, cpow_half_sq hw₁, cpow_half_sq hw₂]) <| by
    rw [Complex.neg_re, cpow_half_mul_re hw₁ hw₂]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)))

private lemma mapGL_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl

private lemma denom_mapGL_eq (γ : SL(2, ℤ)) (w : ℂ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) w = UpperHalfPlane.denom γ w := by
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) z =
      UpperHalfPlane.denom γ₁ ((γ₂ • z : ℍ) : ℂ) * UpperHalfPlane.denom γ₂ z := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ₂).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
    exact one_pos
  have h := UpperHalfPlane.denom_cocycle_σ
    (Matrix.SpecialLinearGroup.mapGL ℝ γ₁) (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) z
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) =
      ContinuousAlgEquiv.refl ℝ ℂ := by simp [UpperHalfPlane.σ]
  rw [hσ, ContinuousAlgEquiv.refl_apply] at h
  rwa [← map_mul, denom_mapGL_eq, denom_mapGL_eq, denom_mapGL_eq, mapGL_smul_eq] at h

private lemma periodic_comp_ofComplex_of_vadd {g : ℍ → ℂ} {h : ℝ}
    (hg : ∀ z : ℍ, g (h +ᵥ z) = g z) : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) h := by
  intro w; by_cases hw : 0 < w.im
  · have hw' : 0 < (w + h).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    rw [show (⟨w + h, hw'⟩ : ℍ) = h +ᵥ ⟨w, hw⟩ from by ext; simp [add_comm], hg]
  · have hw' : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw']

/-! ### 2. Generators of $\Gamma_0(4)$ and Shimura theta cocycle -/

private def gamma0FourU : SL(2, ℤ) :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 4 | 1, 1 => 1), by simp [Matrix.det_fin_two]⟩

private lemma gamma0FourU_apply (i j : Fin 2) :
    gamma0FourU i j = match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 4 | 1, 1 => 1 := rfl

private lemma gamma0FourU_mem : gamma0FourU ∈ CongruenceSubgroup.Gamma0 4 := by
  rw [mem_gamma0_iff]; simp [gamma0FourU_apply]

private lemma gamma0FourU_zpow_apply (k : ℤ) :
    (gamma0FourU ^ k) 1 0 = 4 * k ∧ (gamma0FourU ^ k) 1 1 = 1 := by
  have hnat (t : ℕ) : (gamma0FourU ^ t) 0 0 = 1 ∧ (gamma0FourU ^ t) 0 1 = 0 ∧
      (gamma0FourU ^ t) 1 0 = 4 * t ∧ (gamma0FourU ^ t) 1 1 = 1 := by
    induction t with
    | zero => simp
    | succ t iht =>
      rw [pow_succ]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, gamma0FourU_apply, iht]
      exact ⟨by ring, by ring, by push_cast; ring, by ring⟩
  cases k with
  | ofNat t => simpa [Int.ofNat_eq_natCast] using And.intro (hnat t).2.2.1 (hnat t).2.2.2
  | negSucc t =>
    rw [zpow_negSucc]; have h' := hnat (t + 1)
    have hinv : ((gamma0FourU ^ (t + 1))⁻¹ : SL(2, ℤ)) 1 0 = -(gamma0FourU ^ (t + 1)) 1 0 ∧
        ((gamma0FourU ^ (t + 1))⁻¹ : SL(2, ℤ)) 1 1 = (gamma0FourU ^ (t + 1)) 0 0 := by
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [hinv.1, hinv.2, h'.1, h'.2.2.1, Int.negSucc_eq]; exact ⟨by push_cast; ring, rfl⟩

private lemma exists_shift_mul_le (x y : ℤ) (hy : y ≠ 0) :
    ∃ k : ℤ, 2 * (x + k * y).natAbs ≤ y.natAbs := by
  refine ⟨-(x / y) - if 2 * (x % y) ≤ |y| then 0 else if 0 < y then 1 else -1, ?_⟩
  have hdiv := Int.mul_ediv_add_emod x y
  have hmod0 : 0 ≤ x % y := Int.emod_nonneg _ hy; have hmod_lt : x % y < |y| := Int.emod_lt_abs _ hy
  have heq0 : x + -(x / y) * y = x % y := by linear_combination -hdiv
  split_ifs with h1 h2
  · simp only [sub_zero]; rw [heq0]; zify; cases abs_cases (x % y) <;> cases abs_cases y <;> omega
  · rw [show x + (-(x / y) - 1) * y = x % y - y by linear_combination heq0]
    zify; cases abs_cases (x % y - y) <;> cases abs_cases y <;> omega
  · simp only [sub_neg_eq_add]
    rw [show x + (-(x / y) + 1) * y = x % y + y by linear_combination heq0]
    zify; cases abs_cases (x % y + y) <;> cases abs_cases y <;> omega

private lemma gamma0_four_eq_closure :
    CongruenceSubgroup.Gamma0 4 ≤
      Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, gamma0FourU} : Set SL(2, ℤ)) := by
  let S := Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, gamma0FourU} : Set SL(2, ℤ))
  have hT : ModularGroup.T ∈ S := Subgroup.subset_closure (by simp)
  have hneg : (-1 : SL(2, ℤ)) ∈ S := Subgroup.subset_closure (by simp)
  have hU : gamma0FourU ∈ S := Subgroup.subset_closure (by simp)
  intro γ hγ
  suffices ∀ n : ℕ, ∀ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 4 → (A 1 0).natAbs = n → A ∈ S
    from this (γ 1 0).natAbs γ hγ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA hn
    by_cases hc : A 1 0 = 0
    · have hdet := sl_det_eq_one A; rw [hc, mul_zero, sub_zero] at hdet
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · rw [show A = ModularGroup.T ^ (A 0 1) from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hc, hd]]
        exact S.zpow_mem hT (A 0 1)
      · rw [show A = -1 * ModularGroup.T ^ (-(A 0 1)) from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hc, hd]]
        exact S.mul_mem hneg (S.zpow_mem hT (-(A 0 1)))
    · obtain ⟨c₀, hc₀⟩ := (mem_gamma0_iff 4 A).mp hA
      have hdet := sl_det_eq_one A; rw [hc₀] at hdet
      have haodd := odd_of_mul_sub_even_eq_one (A 1 1) (A 0 0) (2 * A 0 1 * c₀)
        (by push_cast at hdet; linear_combination hdet)
      obtain ⟨m, hm_le⟩ := exists_shift_mul_le (A 0 0) (A 1 0) hc
      let B := ModularGroup.T ^ m * A
      have hB10 : B 1 0 = A 1 0 := by simp [B]
      have hB00 : B 0 0 = A 0 0 + m * A 1 0 := by
        simp [B, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
          Fin.sum_univ_two]
      have hBodd : B 0 0 % 2 ≠ 0 := by
        have := Int.odd_iff.mp haodd
        rw [hB00, hc₀, show m * ((4 : ℕ) * c₀ : ℤ) = 4 * (m * c₀) by push_cast; ring]; omega
      have hm : 2 * (B 0 0).natAbs < (A 1 0).natAbs := by
        have : (A 1 0).natAbs % 4 = 0 := by omega
        rw [← hB00] at hm_le; omega
      obtain ⟨r, hr_le⟩ := exists_shift_mul_le c₀ (B 0 0) fun h0 ↦ by simp [h0] at hBodd
      let C := gamma0FourU ^ r * B
      have hC10 : C 1 0 = 4 * (c₀ + r * B 0 0) := by
        have hUr := gamma0FourU_zpow_apply r
        simp only [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hUr.1, hUr.2, hB10, hc₀]; push_cast; ring
      have hC_lt : (C 1 0).natAbs < n := by
        have : (C 1 0).natAbs = 4 * (c₀ + r * B 0 0).natAbs := by
          rw [hC10, Int.natAbs_mul]; norm_num
        rw [← hn]; omega
      rw [show A = ModularGroup.T ^ (-m) * (gamma0FourU ^ (-r) * C) by simp [C, B, ← mul_assoc]]
      exact S.mul_mem (S.zpow_mem hT (-m)) (S.mul_mem (S.zpow_mem hU (-r))
        (ih _ hC_lt C ((mem_gamma0_iff 4 C).mpr (hC10 ▸ dvd_mul_right _ _)) rfl))

private lemma mul_eq_norm_mul_exp_arg (w₁ w₂ : ℂ) :
    w₁ * w₂ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) * Complex.exp (((w₁.arg + w₂.arg : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w₁, ← Complex.norm_mul_exp_arg_mul_I w₂]
  push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add, ← add_mul]

private lemma jacobiTheta_two_mul_U (z : ℍ) :
    jacobiTheta (2 * ((gamma0FourU • z : ℍ) : ℂ)) =
      shimuraJ gamma0FourU z * jacobiTheta (2 * (z : ℂ)) := by
  let w : ℂ := 2 * (z : ℂ)
  have hw_im : 0 < w.im := by simpa [w] using mul_pos two_pos z.im_pos
  have hw0 : w ≠ 0 := fun e ↦ by simp [e] at hw_im
  have h2U : 2 * ((gamma0FourU • z : ℍ) : ℂ) = w / (2 * w + 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [gamma0FourU_apply, w]; ring
  have h2U_im : 0 < (w / (2 * w + 1)).im := by
    rw [← h2U]; simpa using mul_pos two_pos (gamma0FourU • z).im_pos
  have h2w1 : 2 * w + 1 ≠ 0 := fun e ↦ by
    have := congrArg Complex.im e; simp [w] at this; linarith [z.im_pos]
  let wH : ℍ := ⟨w, hw_im⟩; let uH : ℍ := ⟨w / (2 * w + 1), h2U_im⟩
  have hS_eq : ((ModularGroup.S • uH : ℍ) : ℂ) = ((ModularGroup.S • wH : ℍ) : ℂ) - 2 := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
    simp only [uH, wH]; field_simp [hw0]; ring
  have hper : jacobiTheta ((ModularGroup.S • uH : ℍ) : ℂ) =
      jacobiTheta ((ModularGroup.S • wH : ℍ) : ℂ) := by
    have h2 := jacobiTheta_two_add ((ModularGroup.S • uH : ℍ) : ℂ)
    rw [hS_eq, add_comm 2, sub_add_cancel] at h2; rw [hS_eq, ← h2]
  rw [jacobiTheta_S_smul uH, jacobiTheta_S_smul wH] at hper
  let a := -Complex.I * (w / (2 * w + 1)); let b := 2 * w + 1
  have ha_re : 0 < a.re := by simpa [a] using h2U_im
  have ha_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha_re))
  have hb_arg := arg_mem_Ioo_of_im_pos (by simpa [b] using mul_pos two_pos hw_im : 0 < b.im)
  have hprod : a * b = -Complex.I * w := by simp only [a, b]; rw [mul_assoc, div_mul_cancel₀ _ h2w1]
  have hab_re : 0 < (a * b).re := by rw [hprod]; simpa using hw_im
  have hcos : 0 < Real.cos (a.arg + b.arg) := by
    rw [mul_eq_norm_mul_exp_arg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hab_re
    exact (mul_pos_iff.mp hab_re).elim And.right fun ⟨h, _⟩ ↦
      absurd h (by linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)])
  have harg_hi : a.arg + b.arg < Real.pi := by
    by_contra hge
    have hle : 0 ≤ Real.cos (a.arg + b.arg - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [not_lt.mp hge], by linarith [ha_arg.2, hb_arg.2]⟩
    rw [Real.cos_sub_pi] at hle; linarith
  have hsqrt_rel := cpow_half_mul_eq_of_arg_mem (fun e ↦ by simp [e] at ha_re) h2w1
    (by linarith [ha_arg.1, hb_arg.1]) harg_hi
  rw [hprod] at hsqrt_rel
  have hne : a ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr (fun e ↦ by simp [e] at ha_re)
  have hJ : shimuraJ gamma0FourU z = b ^ (1 / 2 : ℂ) := by
    rw [shimuraJ_def, show UpperHalfPlane.denom gamma0FourU z = b by
      simp [ModularGroup.denom_apply, gamma0FourU_apply, b, w]; ring]
    have h10 : gamma0FourU 1 0 = 4 := rfl; have h11 : gamma0FourU 1 1 = 1 := rfl; simp [h10, h11]
  rw [h2U, hJ]; dsimp only [uH, wH] at hper
  change a ^ (1 / 2 : ℂ) * jacobiTheta (w / (2 * w + 1)) =
    (-Complex.I * w) ^ (1 / 2 : ℂ) * jacobiTheta w at hper
  rw [hsqrt_rel, mul_assoc] at hper; exact mul_left_cancel₀ hne hper

private lemma kroneckerSym_neg_one_left_of_odd {d : ℤ} (hd : Odd d) :
    TauCeti.kroneckerSym (-1) d = if d % 4 = 1 then 1 else -1 := by
  rw [TauCeti.kroneckerSym_of_odd (-1) hd, jacobiSym.at_neg_one (Int.natAbs_odd.mpr hd)]
  have hmod : d.natAbs % 4 = 1 ∨ d.natAbs % 4 = 3 := by
    have := Int.natAbs_odd.mpr hd; rw [Nat.odd_iff] at this; omega
  rcases Int.natAbs_eq d with hd_eq | hd_eq <;> rcases hmod with hm | hm
  · rw [ite_eq_right (by omega), ZMod.χ₄_nat_one_mod_four hm, ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ZMod.χ₄_nat_three_mod_four hm, ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_left (by omega), ZMod.χ₄_nat_one_mod_four hm, ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_left (by omega), ZMod.χ₄_nat_three_mod_four hm, ite_eq_left (by omega)]; norm_num

private lemma jacobiSym_eq_of_mul_mod_one {a b : ℤ} {m : ℕ}
    (hcop : a.gcd m = 1) (h : (a * b) % (m : ℤ) = 1 % (m : ℤ)) :
    jacobiSym b m = jacobiSym a m := by
  have hmul : jacobiSym (a * b) m = 1 := by
    rw [jacobiSym.mod_left (a * b) m, h, ← jacobiSym.mod_left 1 m, jacobiSym.one_left]
  rw [jacobiSym.mul_left] at hmul
  rcases jacobiSym.trichotomy a m with h0 | h1 | h1
  · exfalso; rw [jacobiSym.eq_zero_iff] at h0
    exact h0.2 (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcop)
  · rw [h1, one_mul] at hmul; rw [hmul, h1]
  · rw [h1, neg_one_mul] at hmul; omega

private lemma neg_one_pow_eq_ite (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
  rw [← Nat.div_add_mod k 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private lemma odd_natAbs_div_two_mod_two {x : ℤ} (hx : Odd x) :
    (x.natAbs / 2) % 2 = if 0 < x then (if x % 4 = 1 then 0 else 1)
      else (if x % 4 = 1 then 1 else 0) := by
  rcases Int.natAbs_eq x with h | h <;> rcases odd_emod_four_eq_one_or_three hx with hm | hm <;>
    split_ifs <;> omega

private lemma kroneckerSym_U_mul {c₀ c₀' d d' : ℤ} (hc₀ : c₀ ≠ 0) (hc₀' : c₀' ≠ 0)
    (hdet : d * c₀' - c₀ * d' = 1) (hd : Odd d) (hdd' : d' % 4 = d % 4) :
    TauCeti.kroneckerSym c₀' d' =
      (if 0 < c₀ ∧ c₀' < 0 then -1 else 1) * TauCeti.kroneckerSym c₀ d := by
  have hd' : Odd d' := by rw [Int.odd_iff] at hd ⊢; omega
  have hd_odd := Int.natAbs_odd.mpr hd; have hd'_odd := Int.natAbs_odd.mpr hd'
  have hcop1 : d.gcd d'.natAbs = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs_gcd_natAbs]
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨c₀', -c₀, by linear_combination hdet⟩
  have hcop2 : (-d').gcd d.natAbs = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs_gcd_natAbs]
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨c₀, c₀', by linear_combination hdet⟩
  have hmod1 : jacobiSym c₀' d'.natAbs = jacobiSym d d'.natAbs := jacobiSym_eq_of_mul_mod_one hcop1
    (by rw [show d * c₀' = 1 + c₀ * d' by linear_combination hdet]; simp [Int.add_emod])
  have hmod2 : jacobiSym c₀ d.natAbs = jacobiSym (-1) d.natAbs * jacobiSym d' d.natAbs := by
    have heq := jacobiSym_eq_of_mul_mod_one hcop2
      (by rw [show (-d') * c₀ = 1 - d * c₀' by linear_combination hdet]; simp [Int.sub_emod])
    rw [heq, jacobiSym.neg _ hd_odd, jacobiSym.at_neg_one hd_odd]
  have hsplit (x : ℤ) (m : ℕ) : jacobiSym x m =
      (if x < 0 then jacobiSym (-1) m else 1) * jacobiSym x.natAbs m := by
    rcases Int.natAbs_eq x with h | h
    · rw [ite_eq_right (by omega), one_mul]; conv_lhs => rw [h]
    · split_ifs with hx
      · conv_lhs => rw [h, neg_eq_neg_one_mul, jacobiSym.mul_left]
      · obtain rfl : x = 0 := by omega
        rw [one_mul]; rfl
  have hpow_neg1 {m : ℕ} (hm : Odd m) : jacobiSym (-1) m = (-1 : ℤ) ^ (m / 2) := by
    have hm_odd := Nat.odd_iff.mp hm; rw [jacobiSym.at_neg_one hm, neg_one_pow_eq_ite]
    rcases Nat.mod_two_eq_zero_or_one (m / 2) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]; simp [h]
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; simp [h]
  rw [TauCeti.kroneckerSym_of_odd c₀' hd', TauCeti.kroneckerSym_of_odd c₀ hd,
    hmod1, hmod2, hsplit d d'.natAbs, hsplit d' d.natAbs,
    jacobiSym.quadratic_reciprocity hd_odd hd'_odd, hpow_neg1 hd_odd, hpow_neg1 hd'_odd,
    neg_one_pow_eq_ite, neg_one_pow_eq_ite, neg_one_pow_eq_ite, Nat.mul_mod,
    odd_natAbs_div_two_mod_two hd, odd_natAbs_div_two_mod_two hd', hdd']
  have hd0 : d ≠ 0 := fun e ↦ by simp [e] at hd
  have hd'0 : d' ≠ 0 := fun e ↦ by simp [e] at hd'
  rcases odd_emod_four_eq_one_or_three hd with hm4 | hm4 <;>
    rcases lt_or_gt_of_ne hc₀ with hc1 | hc1 <;> rcases lt_or_gt_of_ne hc₀' with hc2 | hc2 <;>
    rcases lt_or_gt_of_ne hd0 with hd1 | hd1 <;> rcases lt_or_gt_of_ne hd'0 with hd2 | hd2 <;>
    try (exfalso; nlinarith)
  all_goals
    simp only [hm4, hc1, hc2, hd1, hd2, not_lt.mpr hc1.le, not_lt.mpr hc2.le,
      not_lt.mpr hd1.le, not_lt.mpr hd2.le, and_self, and_true, and_false, ↓reduceIte]
    norm_num

private lemma cpow_half_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    (-w) ^ (1 / 2 : ℂ) = -Complex.I * w ^ (1 / 2 : ℂ) :=
  cpow_half_eq_of_sq_of_re_pos
    (by rw [mul_pow, neg_sq, Complex.I_sq, cpow_half_sq (fun e ↦ by simp [e] at hw), neg_one_mul])
    (by
      have ha := arg_mem_Ioo_of_im_pos hw
      rw [Complex.cpow_def_of_ne_zero (fun e ↦ by simp [e] at hw), neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg, Complex.exp_im, show (Complex.log w * (1 / 2 : ℂ)).im =
          w.arg / 2 by simp [Complex.mul_im, Complex.log_im]; ring]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])))

private lemma cpow_half_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    (-w) ^ (1 / 2 : ℂ) = Complex.I * w ^ (1 / 2 : ℂ) :=
  cpow_half_eq_of_sq_of_re_pos
    (by rw [mul_pow, Complex.I_sq, cpow_half_sq (fun e ↦ by simp [e] at hw), neg_one_mul])
    (by
      have ha := arg_mem_Ioo_of_im_neg hw
      rw [Complex.cpow_def_of_ne_zero (fun e ↦ by simp [e] at hw), Complex.I_mul_re, Complex.exp_im,
        show (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 by
          simp [Complex.mul_im, Complex.log_im]; ring]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha.2]) (by linarith [ha.1, Real.pi_pos]))))

private lemma shimuraJ_neg_mul (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    shimuraJ (-γ) z = shimuraJ γ z := by
  have hodd := odd_apply_one_one_of_mem_gamma0 hγ
  have h10 : (-γ) 1 0 = -(γ 1 0) := rfl; have h11 : (-γ) 1 1 = -(γ 1 1) := rfl
  have hden : UpperHalfPlane.denom (-γ : SL(2, ℤ)) z = -UpperHalfPlane.denom γ z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, h10, h11]; push_cast; ring
  have heps : (shimuraEps (-(γ 1 1)))⁻¹ = -Complex.I * shimuraEps (γ 1 1) := by
    rw [shimuraEps_neg_of_odd hodd, mul_inv, inv_I, inv_inv]
  by_cases hc : γ 1 0 = 0
  · have hdet := sl_det_eq_one γ; rw [hc, mul_zero, sub_zero] at hdet
    have h10n : (-γ) 1 0 = 0 := by simp [hc]
    have hhalf : (-1 : ℂ) ^ (2⁻¹ : ℂ) = Complex.I := by simpa [one_div] using cpow_half_neg_one
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
      · rw [shimuraJ_def, shimuraJ_def, ModularGroup.denom_apply, ModularGroup.denom_apply]
        simp [hc, hd, h10n, h11, hhalf]
  · have hd0 : γ 1 1 ≠ 0 := fun e ↦ by simp [e] at hodd
    have hJneg1 : ZMod.χ₄ (γ 1 1).natAbs =
        (if γ 1 1 < 0 then -1 else 1) * (if γ 1 1 % 4 = 1 then 1 else -1) := by
      have h1 := kroneckerSym_neg_one_left_of_odd hodd
      rw [TauCeti.kroneckerSym_of_odd (-1) hodd,
        jacobiSym.at_neg_one (Int.natAbs_odd.mpr hodd)] at h1
      rcases lt_or_gt_of_ne hd0 with hd1 | hd1 <;> simp [hd1, not_lt.mpr hd1.le] at h1 ⊢ <;> omega
    have hkron : (TauCeti.kroneckerSym (-(γ 1 0)) (-(γ 1 1)) : ℂ) =
        (if 0 < γ 1 0 then -1 else 1) * (if (γ 1 1) % 4 = 1 then 1 else -1) *
          (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) := by
      rw [TauCeti.kroneckerSym_of_odd (-(γ 1 0)) hodd.neg,
        TauCeti.kroneckerSym_of_odd (γ 1 0) hodd, Int.natAbs_neg,
        jacobiSym.neg _ (Int.natAbs_odd.mpr hodd), hJneg1]
      rcases odd_emod_four_eq_one_or_three hodd with hm | hm <;>
        rcases lt_or_gt_of_ne hc with hc1 | hc1 <;> rcases lt_or_gt_of_ne hd0 with hd1 | hd1 <;>
        simp [hm, hc1, hd1, not_lt.mpr hc1.le, not_lt.mpr hd1.le]
    have him : (UpperHalfPlane.denom γ z).im = (γ 1 0 : ℝ) * z.im := by
      simp [ModularGroup.denom_apply]
    rw [shimuraJ_def, h10, h11, hkron, heps, hden, shimuraJ_def]
    rcases lt_or_gt_of_ne hc with hc1 | hc1
    · rw [cpow_half_neg_of_im_neg (him ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc1) z.im_pos)]
      rcases odd_emod_four_eq_one_or_three hodd with h | h
      · simp only [not_lt.mpr hc1.le, ↓reduceIte, h, shimuraEps_of_emod_four_eq_one]
        linear_combination (-(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
          UpperHalfPlane.denom γ z ^ (1 / 2 : ℂ)) * Complex.I_sq
      · simp only [not_lt.mpr hc1.le, ↓reduceIte, show ¬(3 : ℤ) = 1 by decide, h,
          shimuraEps_of_emod_four_eq_three, inv_I]
        linear_combination ((TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * Complex.I *
          UpperHalfPlane.denom γ z ^ (1 / 2 : ℂ)) * Complex.I_sq
    · rw [cpow_half_neg_of_im_pos (him ▸ mul_pos (Int.cast_pos.mpr hc1) z.im_pos)]
      rcases odd_emod_four_eq_one_or_three hodd with h | h
      · simp only [hc1, ↓reduceIte, h, shimuraEps_of_emod_four_eq_one]
        linear_combination (-(TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
          UpperHalfPlane.denom γ z ^ (1 / 2 : ℂ)) * Complex.I_sq
      · simp only [hc1, ↓reduceIte, show ¬(3 : ℤ) = 1 by decide, h,
          shimuraEps_of_emod_four_eq_three, inv_I]
        linear_combination ((TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) * Complex.I *
          UpperHalfPlane.denom γ z ^ (1 / 2 : ℂ)) * Complex.I_sq

private lemma cpow_half_mul_of_im_pos {w₁ w₂ : ℂ} (h1 : 0 < w₁.im) (h2 : 0 < w₂.im)
    (h12 : (w₁ * w₂).im ≠ 0) :
    (w₁ * w₂) ^ (1 / 2 : ℂ) =
      (if (w₁ * w₂).im < 0 then -1 else 1) * (w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)) := by
  have hw₁ : w₁ ≠ 0 := fun e ↦ by simp [e] at h1
  have hw₂ : w₂ ≠ 0 := fun e ↦ by simp [e] at h2
  have a1 := arg_mem_Ioo_of_im_pos h1; have a2 := arg_mem_Ioo_of_im_pos h2
  split_ifs with hneg
  · have hsin : Real.sin (w₁.arg + w₂.arg) < 0 := by
      rw [mul_eq_norm_mul_exp_arg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hneg
      exact (mul_neg_iff.mp hneg).elim And.right fun ⟨h, _⟩ ↦
        absurd h (by linarith [mul_nonneg (norm_nonneg w₁) (norm_nonneg w₂)])
    have hgt : Real.pi < w₁.arg + w₂.arg := by
      by_contra hle
      exact hsin.not_ge
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [a1.1, a2.1]) (not_lt.mp hle))
    rw [neg_one_mul]; exact cpow_half_mul_eq_neg_of_arg_mem hw₁ hw₂ hgt (by linarith [a1.2, a2.2])
  · have hpos : 0 < (w₁ * w₂).im := lt_of_le_of_ne (not_lt.mp hneg) h12.symm
    have hsin : 0 < Real.sin (w₁.arg + w₂.arg) := by
      rw [mul_eq_norm_mul_exp_arg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hpos
      exact (mul_pos_iff.mp hpos).elim And.right fun ⟨h, _⟩ ↦
        absurd h (by linarith [mul_nonneg (norm_nonneg w₁) (norm_nonneg w₂)])
    have hlt : w₁.arg + w₂.arg < Real.pi := by
      by_contra hge
      have hle : 0 ≤ Real.sin (w₁.arg + w₂.arg - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.mp hge]) (by linarith [a1.2, a2.2])
      rw [Real.sin_sub_pi] at hle; linarith
    rw [one_mul]; exact cpow_half_mul_eq_of_arg_mem hw₁ hw₂ (by linarith [a1.1, a2.1]) hlt

private lemma cpow_half_mul_of_im_pos_neg {w₁ w₂ : ℂ} (h1 : 0 < w₁.im) (h2 : w₂.im < 0) :
    (w₁ * w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) := by
  have a1 := arg_mem_Ioo_of_im_pos h1; have a2 := arg_mem_Ioo_of_im_neg h2
  exact cpow_half_mul_eq_of_arg_mem (fun e ↦ by simp [e] at h1) (fun e ↦ by simp [e] at h2)
    (by linarith [a1.1, a2.1]) (by linarith [a1.2, a2.2])

private lemma shimuraJ_U_mul (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    shimuraJ (gamma0FourU * γ) z = shimuraJ gamma0FourU (γ • z) * shimuraJ γ z := by
  have hodd := odd_apply_one_one_of_mem_gamma0 hγ
  obtain ⟨c₀, hc₀⟩ := (mem_gamma0_iff 4 γ).mp hγ; have hdet := sl_det_eq_one γ
  have h10 : (gamma0FourU * γ) 1 0 = 4 * (γ 0 0 + c₀) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, gamma0FourU_apply, hc₀]; ring
  have h11 : (gamma0FourU * γ) 1 1 = 4 * γ 0 1 + γ 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, gamma0FourU_apply]
  have hd_mod : (gamma0FourU * γ) 1 1 % 4 = γ 1 1 % 4 := by rw [h11]; omega
  have hodd' : Odd ((gamma0FourU * γ) 1 1) := by rw [Int.odd_iff] at hodd ⊢; omega
  have hkron4 (x d : ℤ) (hd : Odd d) :
      TauCeti.kroneckerSym (4 * x) d = TauCeti.kroneckerSym x d := by
    rw [mul_comm, show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact TauCeti.kroneckerSym_mul_sq (by norm_num) (Int.isCoprime_iff_gcd_eq_one.mp
      (let ⟨k, hk⟩ := hd; ⟨-k, 1, by rw [hk]; ring⟩))
  have hdet' : γ 1 1 * (γ 0 0 + c₀) - c₀ * (gamma0FourU * γ) 1 1 = 1 := by
    rw [h11]; linear_combination hdet + γ 0 1 * hc₀
  let a := UpperHalfPlane.denom gamma0FourU ((γ • z : ℍ) : ℂ); let b := UpperHalfPlane.denom γ z
  have hden_coc : UpperHalfPlane.denom (gamma0FourU * γ : SL(2, ℤ)) z = a * b :=
    sl_denom_mul gamma0FourU γ z
  have hU_im : 0 < a.im := by
    simpa [a, ModularGroup.denom_apply, gamma0FourU_apply] using mul_pos four_pos (γ • z).im_pos
  have ha0 : a ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hb0 : b ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [shimuraJ_def, shimuraJ_def, shimuraJ_def, h10, hkron4 _ _ hodd',
    show shimuraEps ((gamma0FourU * γ) 1 1) = shimuraEps (γ 1 1) by
      simp only [shimuraEps_def, hd_mod],
    show γ 1 0 = 4 * c₀ from hc₀, hkron4 _ _ hodd, hden_coc]
  have h10U : gamma0FourU 1 0 = 4 := rfl; have h11U : gamma0FourU 1 1 = 1 := rfl
  rw [h10U, h11U]
  simp only [TauCeti.kroneckerSym_one_right, Int.cast_one, shimuraEps_one, inv_one, mul_one,
    one_mul]
  change (TauCeti.kroneckerSym (γ 0 0 + c₀) ((gamma0FourU * γ) 1 1) : ℂ) *
      (shimuraEps (γ 1 1))⁻¹ * (a * b) ^ (1 / 2 : ℂ) =
    a ^ (1 / 2 : ℂ) * ((TauCeti.kroneckerSym c₀ (γ 1 1) : ℂ) * (shimuraEps (γ 1 1))⁻¹ *
      b ^ (1 / 2 : ℂ))
  by_cases hc0 : c₀ = 0
  · subst hc0
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by simpa [hc₀] using hdet) with
        ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
    · simp [ha1, hd1, show b = 1 by simp [b, ModularGroup.denom_apply, hc₀, hd1]]
    · have hd'_mod : (gamma0FourU * γ) 1 1 % 4 = 3 := by rw [hd_mod, hd1]; decide
      rw [ha1, add_zero, TauCeti.kroneckerSym_zero_left, ite_eq_left (Or.inr hd1),
        kroneckerSym_neg_one_left_of_odd hodd', ite_eq_right (by omega),
        show b = -1 by simp [b, ModularGroup.denom_apply, hc₀, hd1], mul_neg_one,
        cpow_half_neg_of_im_pos hU_im, cpow_half_neg_one, hd1]; simp [← mul_assoc]
  · have him_c : b.im = 4 * (c₀ : ℝ) * z.im := by simp [b, ModularGroup.denom_apply, hc₀]
    have him_c' : (a * b).im = 4 * ((γ 0 0 + c₀ : ℤ) : ℝ) * z.im := by
      rw [← hden_coc, ModularGroup.denom_apply, h10]; simp
    by_cases hc0' : γ 0 0 + c₀ = 0
    · have hmul1 : -c₀ * (gamma0FourU * γ) 1 1 = 1 := by
        rw [show γ 0 0 = -c₀ from eq_neg_of_add_eq_zero_left hc0'] at hdet'
        linear_combination hdet'
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul1 with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
      · have hc₀val : c₀ = -1 := by omega
        rw [cpow_half_mul_of_im_pos_neg hU_im
            (by rw [him_c, hc₀val]; push_cast; linarith [z.im_pos]),
          hc0', hc₀val, TauCeti.kroneckerSym_zero_left, ite_eq_left (Or.inl hcb),
          kroneckerSym_neg_one_left_of_odd hodd, ite_eq_left (by rw [← hd_mod, hcb]; decide)]
        push_cast; ring
      · have hc₀val : c₀ = 1 := by omega
        have hprod1 : a * b = -1 := by
          rw [← hden_coc, ModularGroup.denom_apply, h10, hc0', hcb]; simp
        have him2 : 0 < b.im := by rw [him_c, hc₀val]; push_cast; linarith [z.im_pos]
        have harg_eq : a.arg + b.arg = Real.pi := by
          have hinv : a = -b⁻¹ := by apply eq_of_sub_eq_zero; field_simp; linear_combination hprod1
          have hb_inv_im : b⁻¹.im < 0 := by
            rw [Complex.inv_im]
            exact div_neg_of_neg_of_pos (neg_lt_zero.mpr him2) (Complex.normSq_pos.mpr hb0)
          rw [hinv, Complex.arg_neg_eq_arg_add_pi_of_im_neg hb_inv_im, Complex.arg_inv,
            ite_eq_right (arg_mem_Ioo_of_im_pos him2).2.ne]; ring
        have hlog : Real.log ‖a‖ + Real.log ‖b‖ = 0 := by
          rw [← Real.log_mul (norm_pos_iff.mpr ha0).ne' (norm_pos_iff.mpr hb0).ne',
            ← norm_mul, hprod1, norm_neg, norm_one, Real.log_one]
        have hlog_sum : Complex.log a + Complex.log b = Real.pi * Complex.I := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im] <;> linarith
        have hcp : a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) = (-1 : ℂ) ^ (1 / 2 : ℂ) := by
          rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0,
            ← Complex.exp_add, ← add_mul, hlog_sum, ← Complex.log_neg_one,
            ← Complex.cpow_def_of_ne_zero (by norm_num)]
        rw [hprod1, ← hcp, hc0', hc₀val, TauCeti.kroneckerSym_zero_left, ite_eq_left (Or.inr hcb),
          TauCeti.kroneckerSym_one_left]; push_cast; ring
    · rw [kroneckerSym_U_mul hc0 hc0' hdet' hodd hd_mod]
      by_cases hpos : 0 < c₀
      · have him2 : 0 < b.im := by rw [him_c]; positivity
        have him12_ne : (a * b).im ≠ 0 := by
          rw [him_c']
          exact mul_ne_zero (mul_ne_zero four_ne_zero (Int.cast_ne_zero.mpr hc0')) z.im_ne_zero
        rw [cpow_half_mul_of_im_pos hU_im him2 him12_ne]
        by_cases hneg' : γ 0 0 + c₀ < 0
        · have him12 : (a * b).im < 0 := by
            rw [him_c']; exact mul_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg four_pos (Int.cast_lt_zero.mpr hneg')) z.im_pos
          rw [ite_eq_left him12, ite_eq_left (⟨hpos, hneg'⟩ : 0 < c₀ ∧ γ 0 0 + c₀ < 0)]
          push_cast; ring
        · have hpos' : 0 < γ 0 0 + c₀ := by omega
          have him12 : ¬ (a * b).im < 0 := by rw [him_c']; exact not_lt.mpr (by positivity)
          rw [ite_eq_right him12, ite_eq_right (not_and_of_not_right _ (not_lt.mpr hpos'.le))]
          push_cast; ring
      · have hneg : c₀ < 0 := by omega
        have him2 : b.im < 0 := by
          rw [him_c]; exact mul_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg four_pos (Int.cast_lt_zero.mpr hneg)) z.im_pos
        rw [cpow_half_mul_of_im_pos_neg hU_im him2, ite_eq_right (not_and_of_not_left _ hpos)]
        push_cast; ring

private lemma mem_gamma0_four_of_mem_closure {x : SL(2, ℤ)}
    (hx : x ∈ Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, gamma0FourU} : Set SL(2, ℤ))) :
    x ∈ CongruenceSubgroup.Gamma0 4 := by
  refine (Subgroup.closure_le _).mpr ?_ hx; rintro _ (rfl | rfl | rfl)
  · change (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4; rw [mem_gamma0_iff]; simp
  · change ModularGroup.T ∈ CongruenceSubgroup.Gamma0 4; rw [mem_gamma0_iff]; simp [ModularGroup.T]
  · exact gamma0FourU_mem

/-- Shimura's automorphy factor satisfies the cocycle relation
$j(x y, z) = j(x, y z) \, j(y, z)$ for all $x, y \in \Gamma_0(4)$ and $z \in \mathbb{H}$. -/
theorem shimuraJ_cocycle {x y : SL(2, ℤ)}
    (hx : x ∈ CongruenceSubgroup.Gamma0 4) (hy : y ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    shimuraJ (x * y) z = shimuraJ x (y • z) * shimuraJ y z := by
  have hcl := gamma0_four_eq_closure hx; clear hx
  induction hcl using Subgroup.closure_induction generalizing y z with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · rw [neg_one_mul, shimuraJ_neg_mul y hy z, shimuraJ_neg_one, one_mul]
    · have h10 : (ModularGroup.T * y) 1 0 = y 1 0 := by simp
      have h11 : (ModularGroup.T * y) 1 1 = y 1 1 := by simp
      have hden : UpperHalfPlane.denom (ModularGroup.T * y : SL(2, ℤ)) z =
          UpperHalfPlane.denom y z := by
        rw [sl_denom_mul, show UpperHalfPlane.denom ModularGroup.T ((y • z : ℍ) : ℂ) = 1 from by
          have hT10 : ModularGroup.T 1 0 = 0 := rfl; have hT11 : ModularGroup.T 1 1 = 1 := rfl
          rw [ModularGroup.denom_apply, hT10, hT11]; simp, one_mul]
      rw [shimuraJ_def, h10, h11, hden, shimuraJ_T, one_mul]; rfl
    · exact shimuraJ_U_mul y hy z
  | one => simp
  | mul a b ha hb iha ihb =>
    have hb4 := mem_gamma0_four_of_mem_closure hb
    rw [mul_assoc, iha (Subgroup.mul_mem _ hb4 hy) z, ihb hy z, mul_smul, iha hb4 (y • z)]; ring
  | inv a ha iha =>
    have ha4 := mem_gamma0_four_of_mem_closure ha
    have hcoc1 := iha (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha4) hy) z
    have hcoc2 := iha (Subgroup.inv_mem _ ha4) (y • z)
    rw [mul_inv_cancel_left] at hcoc1; rw [mul_inv_cancel, shimuraJ_one] at hcoc2
    have hne : shimuraJ a (a⁻¹ • y • z) ≠ 0 := shimuraJ_ne_zero_of_mem_gamma0 ha4 _
    have hinv : shimuraJ a⁻¹ (y • z) = (shimuraJ a (a⁻¹ • y • z))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_smul] using hcoc2.symm)
    calc shimuraJ (a⁻¹ * y) z
        = (shimuraJ a (a⁻¹ • y • z))⁻¹ * (shimuraJ a ((a⁻¹ * y) • z) * shimuraJ (a⁻¹ * y) z) := by
          rw [mul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = shimuraJ a⁻¹ (y • z) * shimuraJ y z := by rw [← hcoc1, hinv]

/-- Weight-$1/2$ modular transformation law for $\theta(2z)$ under $\gamma \in \Gamma_0(4)$:
$\theta(2 \gamma z) = j(\gamma, z) \, \theta(2 z)$. -/
theorem jacobiTheta_two_mul_slash {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (z : ℍ) :
    jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) = shimuraJ γ z * jacobiTheta (2 * (z : ℂ)) := by
  have hcl := gamma0_four_eq_closure hγ; clear hγ
  induction hcl using Subgroup.closure_induction generalizing z with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · simp
    · rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, shimuraJ_T, one_mul]
      simpa [mul_add, mul_one, add_comm] using jacobiTheta_two_add (2 * (z : ℂ))
    · exact jacobiTheta_two_mul_U z
  | one => simp
  | mul x y hx hy ihx ihy =>
    rw [mul_smul, ihx (y • z), ihy z,
      shimuraJ_cocycle (mem_gamma0_four_of_mem_closure hx) (mem_gamma0_four_of_mem_closure hy) z]
    ring
  | inv x hx ihx =>
    have hx4 := mem_gamma0_four_of_mem_closure hx
    have hinv_coc := shimuraJ_cocycle hx4 (Subgroup.inv_mem _ hx4) z
    rw [mul_inv_cancel, shimuraJ_one] at hinv_coc
    have hstep := ihx (x⁻¹ • z); rw [← mul_smul, mul_inv_cancel, one_smul] at hstep
    calc jacobiTheta (2 * ((x⁻¹ • z : ℍ) : ℂ))
        = shimuraJ x⁻¹ z * (shimuraJ x (x⁻¹ • z) * jacobiTheta (2 * ((x⁻¹ • z : ℍ) : ℂ))) := by
          rw [← mul_assoc, mul_comm (shimuraJ x⁻¹ z), ← hinv_coc, one_mul]
      _ = shimuraJ x⁻¹ z * jacobiTheta (2 * (z : ℂ)) := by rw [← hstep]

/-! ### 3. Explicit cusp form witness $\theta(2z)\Delta(z) \in S_{12+1/2}(\Gamma_0(4))$ -/

private lemma mdiff_jacobiTheta_two_mul : MDiff (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) := by
  intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine ((differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
    (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma discriminant_slash_eq (γ : SL(2, ℤ)) (z : ℍ) :
    CuspForm.discriminant (γ • z) =
      UpperHalfPlane.denom γ z ^ (12 : ℕ) * CuspForm.discriminant z := by
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (Set.mem_range_self γ) z
  rwa [mapGL_smul_eq, denom_mapGL_eq] at h

/-- Explicit nonzero cusp form $\theta(2z)\Delta(z) \in S_{12 + 1/2}(\Gamma_0(4))$. -/
@[expose] noncomputable def thetaMulDiscriminant : HalfIntegralCuspForm 1 12 where
  toFun z := jacobiTheta (2 * (z : ℂ)) * CuspForm.discriminant z
  holo' := by exact mdiff_jacobiTheta_two_mul.mul CuspForm.discriminant.holo'
  slash_eq' γ hγ z := by
    have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by simpa using hγ
    have hJ2 : shimuraJ γ z ^ 2 = (TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 *
        ((shimuraEps (γ 1 1))⁻¹) ^ 2 * UpperHalfPlane.denom γ z := by
      rw [shimuraJ_def, mul_pow, mul_pow, cpow_half_sq (UpperHalfPlane.denom_ne_zero γ z)]
    have he4 : ((shimuraEps (γ 1 1))⁻¹) ^ 4 = 1 := by
      rw [inv_pow, inv_eq_one, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        shimuraEps_sq_of_odd (odd_apply_one_one_of_mem_gamma0 hγ4)]; split_ifs <;> norm_num
    have hJ24 : shimuraJ γ z ^ 24 = UpperHalfPlane.denom γ z ^ (12 : ℕ) := by
      rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, hJ2, mul_pow, mul_pow,
        kroneckerSym_sq_eq_one_of_sl γ, one_pow, one_mul, ← pow_mul,
        show 2 * 12 = 4 * 6 by norm_num, pow_mul, he4, one_pow, one_mul]
    rw [jacobiTheta_two_mul_slash hγ4 z, discriminant_slash_eq γ z,
      show (2 * 12 + 1 : ℕ) = 1 + 24 by norm_num, pow_add, pow_one, hJ24]; ring
  zero_at_cusps' γ := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have := b.toBasis.finiteDimensional_of_finite; borelize (EuclideanSpace ℝ (Fin 2))
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Real.sqrt 2 • Submodule.span ℤ (Set.range b)
    have hL : ZLattice.IsEven L := ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis b
    have : NeZero (Real.sqrt 2) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩
    have hden0 : ∀ z : ℍ, UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ
    let hθ : ℍ → ℂ := fun z ↦
      jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) * ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ)
    have hhθ_sq (z : ℍ) : hθ z ^ 2 = (ZLattice.thetaSeries L ∣[(1 : ℤ)] γ) z := by
      rw [ModularForm.SL_slash_apply]
      have hts := ZLattice.thetaSeries_smul_span_orthonormalBasis b
        (Real.sqrt_ne_zero'.mpr two_pos) (γ • z)
      simp only [Fintype.card_fin, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat] at hts
      change hθ z ^ 2 = ZLattice.thetaSeries L (γ • z) * UpperHalfPlane.denom γ z ^ (-1 : ℤ)
      rw [hts]; simp only [hθ, mul_pow, _root_.zpow_neg_one, inv_pow, cpow_half_sq (hden0 z)]
    obtain ⟨C, M, hCM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (hL.isBoundedAtImInfty_thetaSeries_slash (k := 1) (by simp) γ)
    have hB : ∀ᶠ z in UpperHalfPlane.atImInfty, ‖hθ z‖ ≤ Real.sqrt (max C 0) :=
      Filter.eventually_iff_exists_mem.mpr ⟨{z : ℍ | M ≤ z.im},
        (UpperHalfPlane.atImInfty_mem _).mpr ⟨M, fun _ h ↦ h⟩, fun z hz ↦
          Real.le_sqrt_of_sq_le (by
            rw [← norm_pow, hhθ_sq z]; exact (hCM z hz).trans (le_max_left _ _))⟩
    have hprod_eq : (fun z : ℍ ↦ halfSlash 12
        (fun w ↦ jacobiTheta (2 * (w : ℂ)) * CuspForm.discriminant w)
        (metaplecticOfSL γ) z) = fun z : ℍ ↦ hθ z * CuspForm.discriminant z := by
      ext z
      have hpow25 : ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-(2 * (12 : ℕ) + 1 : ℤ)) =
          ((UpperHalfPlane.denom γ z) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) *
            UpperHalfPlane.denom γ z ^ (-12 : ℤ) := by
        rw [show -(2 * (12 : ℕ) + 1 : ℤ) = -1 + (2 : ℕ) * (-12 : ℤ) by norm_num, zpow_add₀
          ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr (hden0 z)),
          _root_.zpow_mul, zpow_natCast, cpow_half_sq (hden0 z)]
      have hΔz : CuspForm.discriminant (γ • z) * UpperHalfPlane.denom γ z ^ (-12 : ℤ) =
          CuspForm.discriminant z := by
        rw [discriminant_slash_eq γ z, mul_comm (UpperHalfPlane.denom γ z ^ (12 : ℕ)), mul_assoc,
          ← zpow_natCast (UpperHalfPlane.denom γ z) 12, ← zpow_add₀ (hden0 z),
          show ((12 : ℕ) : ℤ) + (-12 : ℤ) = 0 by norm_num, zpow_zero, mul_one]
      rw [← hΔz]; simp only [halfSlash_def, metaplecticOfSL_mat, metaplecticOfSL_factor, hθ]
      change (jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) * CuspForm.discriminant (γ • z)) * _ = _
      rw [hpow25]; ring
    rw [hprod_eq, tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_mul]
    have hΔ0 := tendsto_zero_iff_norm_tendsto_zero.mp ModularForm.discriminant_isZeroAtImInfty
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by filter_upwards [hB] with _ hz; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      (by simpa using (tendsto_const_nhds (x := Real.sqrt (max C 0))).mul hΔ0)

/-- Definitional equation for `thetaMulDiscriminant` evaluated at `z : ℍ`. -/
lemma thetaMulDiscriminant_def (z : ℍ) :
    thetaMulDiscriminant z = jacobiTheta (2 * (z : ℂ)) * ModularForm.discriminant z := rfl

/-- Evaluation of `thetaMulDiscriminant` at `z : ℍ`. -/
@[simp, grind =] lemma thetaMulDiscriminant_apply (z : ℍ) :
    thetaMulDiscriminant z = jacobiTheta (2 * (z : ℂ)) * ModularForm.discriminant z := rfl

/-- The first Fourier coefficient of `thetaMulDiscriminant` is `1`. -/
theorem thetaMulDiscriminant_coeff_one : thetaMulDiscriminant.coeff 1 = 1 := by
  let fθ : ℍ → ℂ := fun z ↦ jacobiTheta (2 * (z : ℂ))
  have hfθ_per : Function.Periodic (fθ ∘ UpperHalfPlane.ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd fun z ↦ by
      simpa [fθ, mul_add, mul_one, add_comm] using jacobiTheta_two_add (2 * (z : ℂ))
  have hfθ_tend : Filter.Tendsto fθ UpperHalfPlane.atImInfty (𝓝 1) :=
    TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp <| Filter.tendsto_comap_iff.mpr <| by
      simpa [UpperHalfPlane.atImInfty, Function.comp_def] using
        Filter.tendsto_comap.const_mul_atTop zero_lt_two
  have hfθ_bdd : UpperHalfPlane.IsBoundedAtImInfty fθ := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    have hev : ∀ᶠ z in UpperHalfPlane.atImInfty, ‖fθ z‖ ≤ 2 := by
      filter_upwards [hfθ_tend.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with z hz
      rw [Complex.dist_eq] at hz
      calc ‖fθ z‖ = ‖(fθ z - 1) + 1‖ := by ring_nf
        _ ≤ ‖fθ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by norm_num at *; linarith
    obtain ⟨s, hs, h⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem s).mp hs
    exact ⟨2, A, fun z hz ↦ h z (hA z hz)⟩
  have hfθ_c0 : (UpperHalfPlane.qExpansion 1 fθ).coeff 0 = 1 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos (UpperHalfPlane.analyticAt_cuspFunction_zero
      one_pos hfθ_per mdiff_jacobiTheta_two_mul hfθ_bdd) hfθ_per]; exact hfθ_tend.limUnder_eq
  have hΔ_per : Function.Periodic (⇑CuspForm.discriminant ∘ UpperHalfPlane.ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd fun z ↦ by
      have h := congrFun ModularForm.discriminant_T_invariant z
      have hT : UpperHalfPlane.denom ModularGroup.T z = 1 := by
        have h10 : ModularGroup.T 1 0 = 0 := rfl; have h11 : ModularGroup.T 1 1 = 1 := rfl
        rw [ModularGroup.denom_apply, h10, h11]; simp
      rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at h; simpa [hT] using h
  have hΔ_an := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hΔ_per
    CuspForm.discriminant.holo' ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty
  have hΔ_c0 : (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff 0 = 0 := by
    rw [← CuspForm.coe_discriminant, UpperHalfPlane.qExpansion_coeff_zero one_pos hΔ_an hΔ_per,
      CuspForm.coe_discriminant, ModularForm.discriminant_isZeroAtImInfty.valueAtInfty_eq_zero]
  rw [HalfIntegralCuspForm.coeff_def]
  change (UpperHalfPlane.qExpansion 1 (fθ * ⇑CuspForm.discriminant)).coeff 1 = 1
  rw [UpperHalfPlane.qExpansion_mul (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    hfθ_per mdiff_jacobiTheta_two_mul hfθ_bdd) hΔ_an]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hfθ_c0, CuspForm.coe_discriminant,
    hΔ_c0, ModularForm.discriminant_qExpansion_coeff_one]

private lemma conj_qParam_neg_conj (h : ℝ) (w : ℂ) :
    starRingEnd ℂ (Function.Periodic.qParam h (-starRingEnd ℂ w)) =
      Function.Periodic.qParam h w := by
  simp only [Function.Periodic.qParam, ← Complex.exp_conj]
  congr 1; simp [map_ofNat]

private lemma conj_jacobiTheta_neg_conj {w : ℂ} (hw : 0 < w.im) :
    starRingEnd ℂ (jacobiTheta (-starRingEnd ℂ w)) = jacobiTheta w := by
  have hw' : 0 < (-starRingEnd ℂ w).im := by simpa using hw
  have hs0 : HasSum
      (fun n : ℕ ↦
        starRingEnd ℂ (cexp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * -starRingEnd ℂ w)))
      (starRingEnd ℂ ((jacobiTheta (-starRingEnd ℂ w) - 1) / 2)) :=
    Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_nat_jacobiTheta hw')
  have hs1 : HasSum
      (fun n : ℕ ↦ cexp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * w))
      (starRingEnd ℂ ((jacobiTheta (-starRingEnd ℂ w) - 1) / 2)) :=
    hs0.congr_fun fun n ↦ by
      rw [← Complex.exp_conj]; congr 1; simp
  have hs2 := hasSum_nat_jacobiTheta hw
  have heq := hs1.unique hs2
  simp only [map_div₀, map_sub, map_one, map_ofNat] at heq
  linear_combination 2 * heq

private lemma conj_eta_neg_conj {w : ℂ} (hw : 0 < w.im) :
    starRingEnd ℂ (ModularForm.eta (-starRingEnd ℂ w)) = ModularForm.eta w := by
  have hw' : 0 < (-starRingEnd ℂ w).im := by simpa using hw
  have hp1 := ((ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hw').hasProd.map
    (starRingEnd ℂ).toMonoidHom Complex.continuous_conj)
  have hp1' : HasProd (fun n ↦ 1 - ModularForm.eta_q n w)
      (starRingEnd ℂ (∏' n, (1 - ModularForm.eta_q n (-starRingEnd ℂ w)))) := by
    refine hp1.congr fun n ↦ ?_
    simp [ModularForm.eta_q, conj_qParam_neg_conj]
  have hp2 := (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hw).hasProd
  rw [ModularForm.eta, ModularForm.eta, map_mul, conj_qParam_neg_conj, hp1'.unique hp2]

private lemma conj_thetaMulDiscriminant_neg_conj (z : ℍ) :
    starRingEnd ℂ (thetaMulDiscriminant ⟨-starRingEnd ℂ (z : ℂ), by simpa using z.im_pos⟩) =
      thetaMulDiscriminant z := by
  simp only [thetaMulDiscriminant_apply, ModularForm.discriminant, map_mul, map_pow]
  rw [show (2 : ℂ) * -starRingEnd ℂ (z : ℂ) = -starRingEnd ℂ (2 * (z : ℂ)) by simp [map_ofNat],
    conj_jacobiTheta_neg_conj (by simpa using mul_pos two_pos z.im_pos),
    conj_eta_neg_conj z.im_pos]

/-- Every Fourier coefficient of `thetaMulDiscriminant` is real (`im = 0`). -/
theorem thetaMulDiscriminant_coeff_im (n : ℕ) : (thetaMulDiscriminant.coeff n).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 thetaMulDiscriminant) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      thetaMulDiscriminant.periodic_comp_ofComplex thetaMulDiscriminant.holo
      thetaMulDiscriminant.zero_at_imInfty.isBoundedAtImInfty
  have hsum : ∀ z : ℍ, HasSum
      (fun m : ℕ ↦ starRingEnd ℂ (thetaMulDiscriminant.coeff m) • Function.Periodic.qParam 1 z ^ m)
      (thetaMulDiscriminant z) := fun z ↦ by
    let z' : ℍ := ⟨-starRingEnd ℂ (z : ℂ), by simpa using z.im_pos⟩
    have hs : HasSum
        (fun m : ℕ ↦
          starRingEnd ℂ (thetaMulDiscriminant.coeff m * Function.Periodic.qParam 1 z' ^ m))
        (starRingEnd ℂ (thetaMulDiscriminant z')) :=
      Complex.conjCLE.toContinuousLinearMap.hasSum (thetaMulDiscriminant.hasSum_qExpansion z')
    rw [conj_thetaMulDiscriminant_neg_conj z] at hs
    refine hs.congr_fun fun m ↦ ?_
    simp [smul_eq_mul, z', conj_qParam_neg_conj]
  rw [HalfIntegralCuspForm.coeff_def]
  exact UpperHalfPlane.qExpansion_coeff_unique thetaMulDiscriminant one_pos han hsum n

/-- At $z = i / 2$, `thetaMulDiscriminant` takes a real value (`im = 0`). -/
theorem thetaMulDiscriminant_apply_half_I_im :
    (thetaMulDiscriminant ⟨Complex.I / 2, by norm_num⟩).im = 0 := by
  let z₀ : ℍ := ⟨Complex.I / 2, by norm_num⟩
  refine Complex.conj_eq_iff_im.mp ?_
  have h := conj_thetaMulDiscriminant_neg_conj z₀
  have hz₀ : (⟨-starRingEnd ℂ (z₀ : ℂ), by simpa using z₀.im_pos⟩ : ℍ) = z₀ := by
    ext; change -starRingEnd ℂ (Complex.I / 2) = Complex.I / 2
    simp only [map_div₀, Complex.conj_I, map_ofNat]; ring
  rwa [hz₀] at h

/-- At $z = i / 2$, `thetaMulDiscriminant` has strictly positive real part. -/
theorem thetaMulDiscriminant_apply_half_I_re_pos :
    0 < (thetaMulDiscriminant ⟨Complex.I / 2, by norm_num⟩).re := by
  let z₀ : ℍ := ⟨Complex.I / 2, by norm_num⟩
  have hθ_eq : jacobiTheta (2 * (z₀ : ℂ)) =
      ((1 + 2 * ∑' n : ℕ, Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
    have h2z : 2 * (z₀ : ℂ) = Complex.I := by simp only [z₀]; ring
    rw [h2z, jacobiTheta_eq_tsum_nat (by simp : 0 < Complex.I.im)]
    have hterm (n : ℕ) : Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * Complex.I) =
        ((Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1; push_cast
      calc (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * Complex.I
          = (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = -((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2) := by rw [Complex.I_mul_I]; ring
    simp_rw [hterm, ← Complex.ofReal_tsum]; push_cast; rfl
  have hθ_pos : 0 < 1 + 2 * ∑' n : ℕ, Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2)) := by
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2)) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    linarith
  have hη_im : (ModularForm.eta (z₀ : ℂ)).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    have h := conj_eta_neg_conj z₀.im_pos
    have hz₀ : -starRingEnd ℂ (z₀ : ℂ) = (z₀ : ℂ) := by
      change -starRingEnd ℂ (Complex.I / 2) = Complex.I / 2
      simp only [map_div₀, Complex.conj_I, map_ofNat]; ring
    rwa [hz₀] at h
  have hη_eq : ModularForm.eta (z₀ : ℂ) = ((ModularForm.eta (z₀ : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hη_im]
  have hη_re_ne : (ModularForm.eta (z₀ : ℂ)).re ≠ 0 := fun h0 ↦
    ModularForm.eta_ne_zero z₀.2 (by rw [hη_eq, h0, Complex.ofReal_zero])
  have hΔ_eq : ModularForm.discriminant z₀ = (((ModularForm.eta (z₀ : ℂ)).re ^ 24 : ℝ) : ℂ) := by
    rw [ModularForm.discriminant, hη_eq]; push_cast; rfl
  have hΔ_pos : 0 < (ModularForm.eta (z₀ : ℂ)).re ^ 24 := Even.pow_pos (by decide) hη_re_ne
  rw [thetaMulDiscriminant_apply, hθ_eq, hΔ_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hθ_pos hΔ_pos

/-- `HalfIntegralCuspForm 1 12` is nontrivial, witnessed by $\theta(2z)\Delta(z)$. -/
instance instNontrivialHalfIntegralCuspForm : Nontrivial (HalfIntegralCuspForm 1 12) where
  exists_pair_ne := ⟨thetaMulDiscriminant, 0, fun h ↦ by
    have := congrArg (fun f : HalfIntegralCuspForm 1 12 ↦ f.coeff 1) h
    simp [thetaMulDiscriminant_coeff_one] at this⟩

/-- Negative witness: `CuspForm.discriminant` (weight `12`) does not lie in
`HalfIntegralCuspForm 1 12` (weight `12 + 1/2`), as detected by `gamma0FourU`. -/
theorem discriminant_ne_halfIntegralCuspForm (f : HalfIntegralCuspForm 1 12) :
    (f : ℍ → ℂ) ≠ CuspForm.discriminant := by
  intro h; have hf_eq : ∀ z : ℍ, f z = CuspForm.discriminant z := congrFun h
  have hU := f.slash_eq (by simpa using gamma0FourU_mem) UpperHalfPlane.I
  rw [hf_eq, hf_eq, discriminant_slash_eq gamma0FourU UpperHalfPlane.I] at hU
  have hJ : shimuraJ gamma0FourU UpperHalfPlane.I ^ (2 * 12 + 1) =
      (UpperHalfPlane.denom gamma0FourU UpperHalfPlane.I) ^ (1 / 2 : ℂ) *
        UpperHalfPlane.denom gamma0FourU UpperHalfPlane.I ^ (12 : ℕ) := by
    rw [shimuraJ_def]; have h10 : gamma0FourU 1 0 = 4 := rfl; have h11 : gamma0FourU 1 1 = 1 := rfl
    simp only [h10, h11, TauCeti.kroneckerSym_one_right, Int.cast_one, shimuraEps_one, inv_one,
      mul_one, one_mul, show 2 * 12 + 1 = 1 + 2 * 12 by norm_num, pow_add, pow_one, pow_mul,
      cpow_half_sq (UpperHalfPlane.denom_ne_zero gamma0FourU UpperHalfPlane.I)]
  rw [hJ, mul_assoc, mul_left_comm] at hU
  have hne : UpperHalfPlane.denom gamma0FourU UpperHalfPlane.I ^ (12 : ℕ) *
      CuspForm.discriminant UpperHalfPlane.I ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))
      (ModularForm.discriminant_ne_zero _)
  have h1 : (UpperHalfPlane.denom gamma0FourU UpperHalfPlane.I) ^ (1 / 2 : ℂ) = 1 :=
    mul_left_cancel₀ hne (by linear_combination hU.symm)
  have hsq := congrArg (· ^ 2) h1
  rw [cpow_half_sq (UpperHalfPlane.denom_ne_zero _ _), one_pow,
    show UpperHalfPlane.denom gamma0FourU UpperHalfPlane.I = 4 * Complex.I + 1 by
      simp [gamma0FourU_apply, UpperHalfPlane.denom]] at hsq
  have him := congrArg Complex.im hsq; simp at him

end PaperLib.HalfIntegralModular
