/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Pointwise Strictly Positive Operators on Inner Product Spaces

Theory of bounded linear operators `C : E →L[𝕜] E` that are symmetric and satisfy
`0 < RCLike.re ⟪C x, x⟫_𝕜` for every nonzero `x : E`, without requiring a uniform positive lower
bound or invertibility (`IsStrictlyPositive`).

Also establishes kernel-range orthogonality, strict quadratic-form positivity on the range, and
finite-dimensional uniform range coercivity for symmetric positive-semidefinite real linear
operators `Q : E →ₗ[ℝ] E`.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsStrictPositiveForm`,
  `PaperLib.ContinuousLinearMap.isStrictPositiveForm_iff`,
  `PaperLib.ContinuousLinearMap.isStrictPositiveForm_iff_complex`: definition and equational
  characterizations of pointwise strictly positive bounded operators.
* `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.isSymmetric`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.re_inner_pos`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.re_inner_right_pos`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.isPositive`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.nonneg`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.isSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.inner_eq_re`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.injective`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.ker_eq_bot`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.add`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.smul_of_pos`,
  `PaperLib.ContinuousLinearMap.IsStrictPositiveForm.of_isStrictlyPositive`,
  `PaperLib.ContinuousLinearMap.isStrictPositiveForm_linearIsometryEquiv_conj_iff`: basic
  structural, positivity, injectivity, cone-closure, and unitary-invariance properties.
* `PaperLib.ContinuousLinearMap.exists_isStrictPositiveForm_not_isUnit_l2`,
  `PaperLib.ContinuousLinearMap.exists_isPositive_not_isStrictPositiveForm_finTwo`:
  separation witnesses showing pointwise strict positivity sits strictly between positivity and
  uniform strict positivity.
* `PaperLib.LinearMap.isSymmetric_ker_eq_orthogonal_range`,
  `PaperLib.LinearMap.isSymmetric_pos_on_range_of_nonneg`,
  `PaperLib.LinearMap.exists_pos_coercive_on_range`: orthogonal kernel-range duality, range
  strict positivity, and finite-dimensional range coercivity for symmetric positive-semidefinite
  real linear operators.
-/

public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A bounded operator `C` on an inner product space is pointwise strictly positive if it is
symmetric and `0 < re ⟪C x, x⟫_𝕜` for every nonzero `x`. Unlike `IsStrictlyPositive`, no
uniform positive lower bound (or invertibility) is required. -/
def IsStrictPositiveForm (C : E →L[𝕜] E) : Prop :=
  C.IsSymmetric ∧ ∀ x : E, x ≠ 0 → 0 < RCLike.re ⟪C x, x⟫_𝕜

/-- Equational characterization of `IsStrictPositiveForm`. -/
@[grind =]
theorem isStrictPositiveForm_iff {C : E →L[𝕜] E} :
    IsStrictPositiveForm C ↔
      C.IsSymmetric ∧ ∀ x : E, x ≠ 0 → 0 < RCLike.re ⟪C x, x⟫_𝕜 := Iff.rfl

theorem IsStrictPositiveForm.isSymmetric {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C) :
    C.IsSymmetric := hC.1

theorem IsStrictPositiveForm.re_inner_pos {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C)
    {x : E} (hx : x ≠ 0) : 0 < RCLike.re ⟪C x, x⟫_𝕜 := hC.2 x hx

theorem IsStrictPositiveForm.re_inner_right_pos {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C)
    {x : E} (hx : x ≠ 0) : 0 < RCLike.re ⟪x, C x⟫_𝕜 := by
  rw [inner_re_symm]; exact hC.re_inner_pos hx

/-- A pointwise strictly positive operator is positive. -/
theorem IsStrictPositiveForm.isPositive {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C) :
    C.IsPositive := by
  refine ⟨hC.isSymmetric, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; dsimp [ContinuousLinearMap.reApplyInnerSelf]; rw [map_zero, inner_zero_left, map_zero]
  · exact (hC.re_inner_pos hx).le

theorem IsStrictPositiveForm.nonneg {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C) : 0 ≤ C :=
  nonneg_iff_isPositive.mpr hC.isPositive

theorem IsStrictPositiveForm.isSelfAdjoint [CompleteSpace E] {C : E →L[𝕜] E}
    (hC : IsStrictPositiveForm C) : IsSelfAdjoint C := hC.isPositive.isSelfAdjoint

theorem IsStrictPositiveForm.inner_eq_re {C : E →L[𝕜] E}
    (hC : IsStrictPositiveForm C) (x : E) :
    ⟪C x, x⟫_𝕜 = (RCLike.re ⟪C x, x⟫_𝕜 : 𝕜) :=
  (hC.isSymmetric.coe_re_inner_apply_self x).symm

/-- A pointwise strictly positive operator is injective. -/
theorem IsStrictPositiveForm.injective {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C) :
    Function.Injective C := by
  refine (injective_iff_map_eq_zero C).mpr fun x hx ↦ ?_
  by_contra hx0
  have hpos := hC.re_inner_pos hx0
  rw [hx, inner_zero_left, map_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsStrictPositiveForm.ker_eq_bot {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C) :
    LinearMap.ker (C : E →ₗ[𝕜] E) = ⊥ := LinearMap.ker_eq_bot.mpr hC.injective

/-- The sum of two pointwise strictly positive operators is pointwise strictly positive. -/
theorem IsStrictPositiveForm.add {C₁ C₂ : E →L[𝕜] E}
    (h₁ : IsStrictPositiveForm C₁) (h₂ : IsStrictPositiveForm C₂) :
    IsStrictPositiveForm (C₁ + C₂) :=
  ⟨h₁.isSymmetric.add h₂.isSymmetric, fun x hx ↦ by
    rw [add_apply, inner_add_left, map_add]
    exact add_pos (h₁.re_inner_pos hx) (h₂.re_inner_pos hx)⟩

/-- Scaling a pointwise strictly positive operator by a positive real scalar preserves it. -/
theorem IsStrictPositiveForm.smul_of_pos {C : E →L[𝕜] E} (hC : IsStrictPositiveForm C)
    {c : ℝ} (hc : 0 < c) : IsStrictPositiveForm ((c : 𝕜) • C) :=
  ⟨fun x y ↦ by
    change ⟪((c : 𝕜) • C) x, y⟫_𝕜 = ⟪x, ((c : 𝕜) • C) y⟫_𝕜
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
    congr 1
    exact hC.isSymmetric x y,
   fun x hx ↦ by
    rw [smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    exact mul_pos hc (hC.re_inner_pos hx)⟩

/-- Every uniformly strictly positive operator on an inner product space is pointwise strictly
positive. -/
theorem IsStrictPositiveForm.of_isStrictlyPositive {C : E →L[𝕜] E}
    (hC : IsStrictlyPositive C) : IsStrictPositiveForm C := by
  obtain ⟨hC0, ⟨u, rfl⟩⟩ := IsStrictlyPositive.iff_of_unital.mp hC
  have hpos : (u : E →L[𝕜] E).IsPositive := nonneg_iff_isPositive.mp hC0
  refine ⟨hpos.isSymmetric, fun x hx ↦ ?_⟩
  by_contra hle
  have hre0 : RCLike.re ⟪(u : E →L[𝕜] E) x, x⟫_𝕜 = 0 :=
    le_antisymm (not_lt.mp hle) (hpos.re_inner_nonneg_left x)
  set y : E := (u : E →L[𝕜] E) x
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hxy := DFunLike.congr_fun u.inv_mul x
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hxy
    apply hx
    rw [← hxy, show (u : E →L[𝕜] E) x = y from rfl, hy0, map_zero]
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  set A : ℝ := RCLike.re ⟪(u : E →L[𝕜] E) y, y⟫_𝕜
  have hA : 0 ≤ A := hpos.re_inner_nonneg_left y
  set t : ℝ := (A + 1)⁻¹ * ‖y‖ ^ 2
  have hquad : 0 ≤ RCLike.re ⟪(u : E →L[𝕜] E) (x - (t : 𝕜) • y), x - (t : 𝕜) • y⟫_𝕜 :=
    hpos.re_inner_nonneg_left _
  have hsym_xy : ⟪(u : E →L[𝕜] E) x, y⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪y, y⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hsym_yx : ⟪(u : E →L[𝕜] E) y, x⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪((u : E →L[𝕜] E) : E →ₗ[𝕜] E) y, x⟫_𝕜 = _
    rw [hpos.isSymmetric y x]
    exact hsym_xy
  have hexp : RCLike.re ⟪(u : E →L[𝕜] E) (x - (t : 𝕜) • y), x - (t : 𝕜) • y⟫_𝕜 =
      -2 * t * ‖y‖ ^ 2 + t ^ 2 * A := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hsym_xy, hsym_yx, RCLike.conj_ofReal]
    simp only [map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re]
    rw [show RCLike.re ⟪(u : E →L[𝕜] E) x, x⟫_𝕜 = 0 from hre0]
    dsimp [A]
    ring
  rw [hexp] at hquad
  have hneg : -2 * t * ‖y‖ ^ 2 + t ^ 2 * A < 0 := by
    have hA1 : 0 < A + 1 := by positivity
    have hcalc : -2 * t * ‖y‖ ^ 2 + t ^ 2 * A =
        -(((‖y‖ ^ 2) ^ 2 * (A + 2)) / (A + 1) ^ 2) := by
      dsimp [t]; field_simp; ring
    rw [hcalc]
    have hnum : 0 < (‖y‖ ^ 2) ^ 2 * (A + 2) := by positivity
    have hden : 0 < (A + 1) ^ 2 := sq_pos_of_pos hA1
    exact neg_lt_zero.mpr (div_pos hnum hden)
  linarith

/-- Pointwise strict positivity is invariant under unitary conjugation. -/
theorem isStrictPositiveForm_linearIsometryEquiv_conj_iff
    {C : E →L[𝕜] E} (U : E ≃ₗᵢ[𝕜] F) :
    IsStrictPositiveForm ((U : E →L[𝕜] F) ∘L C ∘L (U.symm : F →L[𝕜] E)) ↔
      IsStrictPositiveForm C := by
  have hsym : ((U : E →L[𝕜] F) ∘L C ∘L (U.symm : F →L[𝕜] E)).IsSymmetric ↔
      C.IsSymmetric := by
    constructor <;> intro h x y
    · have h' := h (U x) (U y)
      change ⟪U (C (U.symm (U x))), U y⟫_𝕜 = ⟪U x, U (C (U.symm (U y)))⟫_𝕜 at h'
      simp only [U.symm_apply_apply, U.inner_map_map] at h'; exact h'
    · change ⟪U (C (U.symm x)), y⟫_𝕜 = ⟪x, U (C (U.symm y))⟫_𝕜
      rw [← U.apply_symm_apply y, U.inner_map_map, ← U.apply_symm_apply x, U.inner_map_map,
        U.symm_apply_apply, U.symm_apply_apply]
      exact h (U.symm x) (U.symm y)
  refine and_congr hsym ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have h' := h (U x) (fun h0 ↦ hx (U.injective (h0.trans (map_zero U).symm)))
    change 0 < RCLike.re ⟪U (C (U.symm (U x))), U x⟫_𝕜 at h'
    simpa only [U.symm_apply_apply, U.inner_map_map] using h'
  · have hinner : ⟪((U : E →L[𝕜] F) ∘L C ∘L (U.symm : F →L[𝕜] E)) y, y⟫_𝕜 =
        ⟪C (U.symm y), U.symm y⟫_𝕜 := by
      change ⟪U (C (U.symm y)), y⟫_𝕜 = ⟪C (U.symm y), U.symm y⟫_𝕜
      rw [← U.apply_symm_apply y, U.inner_map_map, U.symm_apply_apply]
    rw [hinner]
    exact h (U.symm y) (fun h0 ↦ hy (U.symm.injective (h0.trans (map_zero U.symm).symm)))

/-- Over `ℂ`, a bounded operator is pointwise strictly positive iff its quadratic form is real
everywhere and strictly positive on nonzero vectors. -/
theorem isStrictPositiveForm_iff_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : H →L[ℂ] H) :
    IsStrictPositiveForm C ↔
      ∀ x : H, ((RCLike.re ⟪C x, x⟫_ℂ : ℂ) = ⟪C x, x⟫_ℂ) ∧
        (x ≠ 0 → 0 < RCLike.re ⟪C x, x⟫_ℂ) := by
  rw [isStrictPositiveForm_iff, forall_and]
  refine and_congr_left fun _ ↦ ?_
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  simp_rw [Complex.conj_eq_iff_re, RCLike.re_to_complex, coe_coe]

end

/-! ### Separation witnesses on `ℓ²(ℕ, ℂ)` and `EuclideanSpace ℂ (Fin 2)` -/

section

private abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

/-- Positive and sharpness witness on `ℓ²(ℕ, ℂ)`: the diagonal operator
`(D x) n = (n + 1)⁻¹ • x n` is pointwise strictly positive, yet not invertible. -/
theorem exists_isStrictPositiveForm_not_isUnit_l2 :
    ∃ D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStrictPositiveForm D ∧ ¬ IsUnit D ∧ ¬ IsStrictlyPositive D := by
  let w : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hw_pos (n : ℕ) : 0 < w n := by positivity
  have hw_le (n : ℕ) : w n ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hterm_le (x : ComplexL2) (n : ℕ) : ‖(w n : ℂ) * x n‖ ≤ ‖x n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos n).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_le n)
  have hmem (x : ComplexL2) : Memℓp (fun n : ℕ ↦ (w n : ℂ) * x n) 2 := by
    rw [memℓp_gen_iff h2]
    exact ((lp.memℓp x).summable h2).of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦
        Real.rpow_le_rpow (norm_nonneg _) (hterm_le x n) h2.le
  let Dfun (x : ComplexL2) : ComplexL2 := ⟨fun n ↦ (w n : ℂ) * x n, hmem x⟩
  let D : ComplexL2 →L[ℂ] ComplexL2 := LinearMap.mkContinuous
    { toFun := Dfun
      map_add' := fun x y ↦ by
        ext n; rw [lp.coeFn_add, Pi.add_apply]; change (w n : ℂ) * (x n + y n) = _; ring
      map_smul' := fun c x ↦ by
        ext n; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change (w n : ℂ) * (c * x n) = c * ((w n : ℂ) * x n); ring }
    1 fun x ↦ by
      rw [one_mul]; change ‖Dfun x‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Summable.tsum_le_tsum
          (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (hterm_le x n) h2.le)
          ((lp.memℓp (Dfun x)).summable h2) ((lp.memℓp x).summable h2)) (by positivity)
  have hD_apply (x : ComplexL2) (n : ℕ) : D x n = (w n : ℂ) * x n := rfl
  have hsym : D.IsSymmetric := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    rw [coe_coe, hD_apply, hD_apply, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]; ring
  have hpos : ∀ x : ComplexL2, x ≠ 0 → 0 < RCLike.re ⟪D x, x⟫_ℂ := by
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x k ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (by ext n; exact hall n)
    have hsum :
        HasSum (fun n : ℕ ↦ RCLike.re ⟪D x n, x n⟫_ℂ) (RCLike.re ⟪D x, x⟫_ℂ) :=
      (lp.hasSum_inner (D x) x).map Complex.reCLM Complex.reCLM.continuous
    have hterm (n : ℕ) : RCLike.re ⟪D x n, x n⟫_ℂ = w n * ‖x n‖ ^ 2 := by
      rw [hD_apply, RCLike.inner_apply, RCLike.re_to_complex, map_mul, Complex.conj_ofReal,
        mul_left_comm, Complex.re_ofReal_mul]
      rw [show (x n * starRingEnd ℂ (x n)).re = ‖x n‖ ^ 2 by
        rw [← RCLike.inner_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]]
    have hle : w k * ‖x k‖ ^ 2 ≤ RCLike.re ⟪D x, x⟫_ℂ := by
      rw [← hsum.tsum_eq, ← hterm k]
      exact hsum.summable.le_tsum k fun n _ ↦ by rw [hterm n]; positivity
    exact (mul_pos (hw_pos k) (sq_pos_of_pos (norm_pos_iff.mpr hk))).trans_le hle
  have hnot_unit : ¬ IsUnit D := by
    intro hu; set M : ℝ := ‖Ring.inverse D‖; obtain ⟨n, hn⟩ := exists_nat_gt M
    let en : ComplexL2 := lp.single 2 n (1 : ℂ)
    have hen : ‖en‖ = 1 := by simp [en]
    have hDen : ‖D en‖ = w n := by
      have hEq : D en = (w n : ℂ) • en := by
        ext k; rw [hD_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hkn : k = n <;> [subst hkn; skip] <;> simp [en, lp.single_apply, *]
      rw [hEq, norm_smul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw_pos n).le]
    have h1 : 1 ≤ M * w n := by
      have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel D hu) en
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
      calc (1 : ℝ) = ‖en‖ := hen.symm
        _ = ‖Ring.inverse D (D en)‖ := by rw [hinv]
        _ ≤ M * ‖D en‖ := (Ring.inverse D).le_opNorm (D en)
        _ = M * w n := by rw [hDen]
    have h2 : M * w n < 1 := by
      dsimp only [w]
      rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]; push_cast; linarith
    linarith
  exact ⟨D, ⟨hsym, hpos⟩, hnot_unit, fun hsp ↦ hnot_unit hsp.isUnit⟩

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: a nonzero rank-one projection is positive,
yet not pointwise strictly positive. -/
theorem exists_isPositive_not_isStrictPositiveForm_finTwo :
    ∃ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      P ≠ 0 ∧ 0 ≤ P ∧ ¬ IsStrictPositiveForm P := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (DFunLike.congr_fun h0 e₀)
    simp [P, e₀, InnerProductSpace.rankOne_apply] at h
  refine ⟨P, hP_ne, nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀),
    fun hsp ↦ ?_⟩
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0; simp [e₁] at h
  have hpos := hsp.re_inner_pos he₁_ne
  have hPe₁ : P e₁ = 0 := by
    simp [P, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  rw [hPe₁, inner_zero_left, map_zero] at hpos; exact lt_irrefl 0 hpos

end

end PaperLib.ContinuousLinearMap

namespace PaperLib.LinearMap

section

/-- For a symmetric linear operator `Q` on a real inner product space `E`, the orthogonal
complement `(LinearMap.range Q)ᗮ` equals `LinearMap.ker Q`. -/
theorem isSymmetric_ker_eq_orthogonal_range
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →ₗ[ℝ] E} (hQ : Q.IsSymmetric) :
    (LinearMap.range Q)ᗮ = LinearMap.ker Q :=
  hQ.orthogonal_range

/-- For a symmetric positive-semidefinite linear operator `Q` on a real inner product space `E`,
the quadratic form `⟪y, Q y⟫_ℝ` is strictly positive on nonzero vectors `y ∈ LinearMap.range Q`. -/
theorem isSymmetric_pos_on_range_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →ₗ[ℝ] E} (hQ : Q.IsSymmetric) (hpsd : ∀ x : E, 0 ≤ ⟪x, Q x⟫_ℝ)
    {y : E} (hy : y ∈ LinearMap.range Q) (hy_ne : y ≠ 0) :
    0 < ⟪y, Q y⟫_ℝ := by
  refine lt_of_le_of_ne (hpsd y) (fun h0 ↦ ?_)
  have hQ_zero : Q y = 0 := by
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [inner_zero_right]
    by_contra hz
    set c : ℝ := |⟪z, Q z⟫_ℝ| + 1
    set t : ℝ := -⟪z, Q y⟫_ℝ / c
    have hc : 0 < c := by positivity
    have hnonneg : 0 ≤ ⟪y + t • z, Q (y + t • z)⟫_ℝ := hpsd (y + t • z)
    have hexp : ⟪y + t • z, Q (y + t • z)⟫_ℝ =
        2 * t * ⟪z, Q y⟫_ℝ + t ^ 2 * ⟪z, Q z⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [← h0, real_inner_comm (Q z) y, hQ z y]
      ring
    have hneg : 2 * t * ⟪z, Q y⟫_ℝ + t ^ 2 * ⟪z, Q z⟫_ℝ < 0 := by
      have hc_eq : c = ⟪z, Q z⟫_ℝ + 1 := by
        dsimp [c]; rw [abs_of_nonneg (hpsd z)]
      have hcalc : 2 * t * ⟪z, Q y⟫_ℝ + t ^ 2 * ⟪z, Q z⟫_ℝ =
          -(⟪z, Q y⟫_ℝ ^ 2 * (⟪z, Q z⟫_ℝ + 2) / c ^ 2) := by
        dsimp [t]; rw [hc_eq]; field_simp; ring
      rw [hcalc]
      have hnum : 0 < ⟪z, Q y⟫_ℝ ^ 2 * (⟪z, Q z⟫_ℝ + 2) := by
        have hz2 : 0 < ⟪z, Q y⟫_ℝ ^ 2 := sq_pos_iff.mpr hz
        have hzQ : 0 ≤ ⟪z, Q z⟫_ℝ := hpsd z
        positivity
      exact neg_lt_zero.mpr (div_pos hnum (sq_pos_of_pos hc))
    linarith
  have hy_ker : y ∈ LinearMap.ker Q := hQ_zero
  rw [← isSymmetric_ker_eq_orthogonal_range hQ] at hy_ker
  exact hy_ne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ y).mp hy_ker y hy))

/-- For a symmetric positive-semidefinite linear operator `Q` on a finite-dimensional real inner
product space `E`, `Q` is uniformly coercive on `LinearMap.range Q`: there exists `lam₀ > 0` such
that `lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ` for all `y ∈ LinearMap.range Q`. -/
theorem exists_pos_coercive_on_range
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : E →ₗ[ℝ] E} (hQ : Q.IsSymmetric) (hpsd : ∀ x : E, 0 ≤ ⟪x, Q x⟫_ℝ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ y ∈ LinearMap.range Q, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ := by
  let S : Set ↥(LinearMap.range Q) := Metric.sphere (0 : ↥(LinearMap.range Q)) 1
  by_cases hS : S.Nonempty
  · have hcomp : IsCompact S := isCompact_sphere (0 : ↥(LinearMap.range Q)) 1
    have hcont : Continuous (fun u : ↥(LinearMap.range Q) ↦ ⟪(u : E), Q (u : E)⟫_ℝ) :=
      continuous_subtype_val.inner (Q.continuous_of_finiteDimensional.comp continuous_subtype_val)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hS hcont.continuousOn
    have hu₀_norm : ‖(u₀ : E)‖ = 1 := by
      simpa only [S, mem_sphere_zero_iff_norm, Submodule.norm_coe] using hu₀_mem
    have hu₀_ne : (u₀ : E) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    refine ⟨⟪(u₀ : E), Q (u₀ : E)⟫_ℝ,
      isSymmetric_pos_on_range_of_nonneg hQ hpsd u₀.property hu₀_ne, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; rw [norm_zero, map_zero, inner_zero_right]; norm_num
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : ↥(LinearMap.range Q) := ‖y‖⁻¹ • ⟨y, hy⟩
      have hu_mem : u ∈ S := by
        simp only [S, mem_sphere_zero_iff_norm, u]
        rw [← Submodule.norm_coe, Submodule.coe_smul, norm_smul,
          Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hyn.ne']
      have hmin : ⟪(u₀ : E), Q (u₀ : E)⟫_ℝ ≤ ⟪(u : E), Q (u : E)⟫_ℝ := hu₀_min hu_mem
      have hu_eq : ⟪(u : E), Q (u : E)⟫_ℝ = (‖y‖ ^ 2)⁻¹ * ⟪y, Q y⟫_ℝ := by
        change ⟪‖y‖⁻¹ • y, Q (‖y‖⁻¹ • y)⟫_ℝ = _
        rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hu_eq] at hmin
      calc ⟪(u₀ : E), Q (u₀ : E)⟫_ℝ * ‖y‖ ^ 2
          ≤ ((‖y‖ ^ 2)⁻¹ * ⟪y, Q y⟫_ℝ) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
        _ = ⟪y, Q y⟫_ℝ := by
            rw [mul_right_comm, inv_mul_cancel₀ (sq_pos_of_pos hyn).ne', one_mul]
  · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; rw [norm_zero, map_zero, inner_zero_right]; norm_num
    · exfalso
      apply hS
      refine ⟨‖y‖⁻¹ • ⟨y, hy⟩, ?_⟩
      simp only [S, mem_sphere_zero_iff_norm]
      rw [← Submodule.norm_coe, Submodule.coe_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]

end

end PaperLib.LinearMap
