/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.KorevaarDichotomy

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Diagonalized Second-Order Jacobi Lower Bound for Korevaar Maximum Principle

Pointwise diagonalized Jacobi lower bound on
`V x = exp (c_n * log (otKimMcCannHessian u c T x 0 0))` with exponent `c_n = 1 / (11 * n)` in
orthonormal coordinates where `otKimMcCannHessian u c T x₀` is diagonal with maximal eigenvalue
`w₁₁ = W 0 0` and uniform determinant lower bound `m_det ≤ W.det`.

## Main declarations

* `TauCeti.PDE.ot_diagonal_jacobi_lower_bound`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere
open Filter InnerProductSpace Matrix Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Auxiliary algebraic and calculus bounds -/

section Helpers

private lemma pow_le_one_add_pow_of_le' {r : ℝ} (hr : 0 ≤ r) {k m : ℕ} (hkm : k ≤ m) :
    r ^ k ≤ 1 + r ^ m := by
  rcases le_or_gt r 1 with hr1 | hr1
  · linarith [pow_le_one₀ hr hr1 (n := k), pow_nonneg hr m]
  · linarith [pow_le_pow_right₀ hr1.le hkm]

private lemma affine_poly_le {a b x y R₁ R₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ R₁) (hy : y ≤ R₂) :
    a * x + b * y ≤ a * R₁ + b * R₂ := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma w11_inv_monomial_bounds' {n : ℕ} (hn : 1 ≤ n) {w m_det : ℝ}
    (hw : 0 < w) (hm : 0 < m_det) (hwinv : w⁻¹ ≤ w ^ (n - 1) / m_det) :
    w⁻¹ ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) ∧
    w⁻¹ * w ^ 2 ≤ 1 + w ^ (3 * n - 1) ∧
    (∀ z : ℝ, 0 < z → z⁻¹ ≤ w ^ (n - 1) / m_det →
      w⁻¹ * z⁻¹ ≤ (1 / m_det ^ 2) * (1 + w ^ (3 * n - 1)) ∧
      w⁻¹ * z⁻¹ * w ^ 2 ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) ∧
      w⁻¹ ^ 2 * z⁻¹ ≤ (1 / m_det ^ 3) * (1 + w ^ (3 * n - 1))) := by
  have hw_nn : 0 ≤ w := hw.le
  have h1 : w⁻¹ ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) := by
    calc w⁻¹ ≤ (1 / m_det) * w ^ (n - 1) := by simpa [div_eq_mul_inv, mul_comm] using hwinv
      _ ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le' hw_nn (by omega)) (by positivity)
  have h2 : w⁻¹ * w ^ 2 ≤ 1 + w ^ (3 * n - 1) := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    simpa using pow_le_one_add_pow_of_le' hw_nn (k := 1) (m := 3 * n - 1) (by omega)
  refine ⟨h1, h2, fun z hz hzinv ↦ ⟨?_, ?_, ?_⟩⟩
  · calc w⁻¹ * z⁻¹ ≤ (w ^ (n - 1) / m_det) * (w ^ (n - 1) / m_det) :=
          mul_le_mul hwinv hzinv (inv_nonneg.mpr hz.le) (by positivity)
      _ = (1 / m_det ^ 2) * w ^ (2 * n - 2) := by
          rw [div_mul_div_comm, ← pow_add, show n - 1 + (n - 1) = 2 * n - 2 by omega, sq]; ring
      _ ≤ (1 / m_det ^ 2) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le' hw_nn (by omega)) (by positivity)
  · calc w⁻¹ * z⁻¹ * w ^ 2 = z⁻¹ * w := by field_simp [hw.ne']
      _ ≤ (w ^ (n - 1) / m_det) * w := mul_le_mul_of_nonneg_right hzinv hw_nn
      _ = (1 / m_det) * w ^ n := by
          rw [div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel hn, div_eq_mul_inv, mul_comm,
            one_div]
      _ ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le' hw_nn (by omega)) (by positivity)
  · have hwinv_sq : w⁻¹ ^ 2 ≤ (w ^ (n - 1) / m_det) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hw_nn) hwinv 2
    calc w⁻¹ ^ 2 * z⁻¹ ≤ (w ^ (n - 1) / m_det) ^ 2 * (w ^ (n - 1) / m_det) :=
          mul_le_mul hwinv_sq hzinv (inv_nonneg.mpr hz.le) (by positivity)
      _ = (1 / m_det ^ 3) * w ^ (3 * n - 3) := by
          rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add,
            show (n - 1) * 2 + (n - 1) = 3 * n - 3 by omega]
          ring
      _ ≤ (1 / m_det ^ 3) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le' hw_nn (by omega)) (by positivity)

private lemma abs_iteratedFDeriv_apply_le' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {f : E → ℝ} {x : E}
    {m : Fin k → E} {M : ℝ} (hM : ‖iteratedFDeriv ℝ k f x‖ ≤ M) (hm : ∀ i : Fin k, ‖m i‖ ≤ 1) :
    |iteratedFDeriv ℝ k f x m| ≤ M := by
  have hprod : ∏ i : Fin k, ‖m i‖ ≤ 1 :=
    (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (m i)) fun i _ ↦ hm i).trans_eq
      Finset.prod_const_one
  exact ((Real.norm_eq_abs _).symm.le.trans ((iteratedFDeriv ℝ k f x).le_opNorm m)).trans
    ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by rwa [mul_one]))

private lemma abs_fderiv₂_le_mul_norm_sq' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) :
    |fderiv ℝ (fderiv ℝ f) x v v| ≤ M * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 : |fderiv ℝ (fderiv ℝ f) x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)| ≤ M := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
        TauCeti.continuousMultilinearCurryFin2_apply]
      exact abs_iteratedFDeriv_apply_le' hM fun i ↦ by fin_cases i <;> simpa using hunit
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
    calc |fderiv ℝ (fderiv ℝ f) x v v|
        = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * |fderiv ℝ (fderiv ℝ f) x v v|)) := by
            field_simp [hn.ne']
      _ ≤ ‖v‖ ^ 2 * M := hmul
      _ = M * ‖v‖ ^ 2 := mul_comm _ _

private lemma third_partial_symm' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y c)) x a b =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y a b) x c := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
  have hval : ∀ p q r : E,
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y p q) x r =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x r p q := fun p q r ↦ by
    rw [TauCeti.fderiv_clm_apply_const_apply (hd2.clm_apply (differentiableAt_const p)) q r,
      TauCeti.fderiv_clm_apply_const_apply hd2 p r]
  have h13 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x c a b := by
    rw [TauCeti.fderiv_fderiv_fderiv_apply_comm hu (by simp) a b c,
      ← TauCeti.fderiv_fderiv_fderiv_apply hu b a c,
      ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).isSymmSndFDerivAt
        (by norm_num) a c,
      TauCeti.fderiv_fderiv_fderiv_apply hu b c a]
  rw [TauCeti.fderiv_fderiv_fderiv_apply hu c a b, hval a b c, h13]

private lemma fderiv₂_eventuallyEq' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : E → F} {x₀ : E} (h : a =ᶠ[𝓝 x₀] b) (v w : E) :
    fderiv ℝ (fderiv ℝ a) x₀ v w = fderiv ℝ (fderiv ℝ b) x₀ v w := by
  have hev : fderiv ℝ a =ᶠ[𝓝 x₀] fderiv ℝ b := h.eventuallyEq_nhds.mono fun _ hx ↦ hx.fderiv_eq
  rw [hev.fderiv_eq]

private lemma fderiv₂_piLp_basis' {n : ℕ} {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hT : ContDiffAt ℝ 2 T x₀) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ T) x₀ v v =
      ∑ s : Fin n,
        fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ v v • EuclideanSpace.single s 1 := by
  let proj_s : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun s ↦
    (ContinuousLinearMap.proj s).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  ext s
  have hev_d1 : (fun x ↦ fderiv ℝ (fun y ↦ T y s) x v) =ᶠ[𝓝 x₀]
      fun x ↦ proj_s s (fderiv ℝ T x v) :=
    ((hT.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero).mono
      fun x hx ↦ DifferentiableAt.fderiv_piLp_apply hx s v
  have hproj_d : fderiv ℝ (fun x ↦ proj_s s (fderiv ℝ T x v)) x₀ v =
      (fderiv ℝ (fderiv ℝ T) x₀ v v) s := by
    have hc_p := ((proj_s s).hasFDerivAt.comp x₀ (hT.hasFDerivAt_fderiv_apply le_rfl v)).fderiv
    change fderiv ℝ (proj_s s ∘ fun x ↦ fderiv ℝ T x v) x₀ v = _
    simpa [proj_s] using congrArg (fun L ↦ L v) hc_p
  have hTs_c2 : ContDiffAt ℝ 2 (fun x ↦ T x s) x₀ := (proj_s s).contDiff.contDiffAt.comp x₀ hT
  rw [← hproj_d, ← hev_d1.fderiv_eq, TauCeti.fderiv_clm_apply_const_apply
    (hTs_c2.hasFDerivAt_fderiv le_rfl).differentiableAt v v]
  simp [Pi.single_apply, Finset.sum_apply]

private lemma sq_comm_young_eps {a b eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    a ^ 2 ≤ ((1 + eps) / (1 - eps)) * b ^ 2 + (1 / (2 * eps * (1 - eps))) * (a - b) ^ 2 := by
  have h1 : 0 ≤ ((1 - eps) * a - (1 + eps) * b) ^ 2 + eps ^ 2 * (a + b) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : 2 * eps * (1 - eps) * a ^ 2 ≤
      2 * eps * (1 + eps) * b ^ 2 + (a - b) ^ 2 := by nlinarith
  have hden : 0 < 2 * eps * (1 - eps) := mul_pos (by positivity) (sub_pos.mpr heps1)
  have h3 : 2 * eps * (1 - eps) * a ^ 2 ≤
      2 * eps * (1 - eps) * (((1 + eps) / (1 - eps)) * b ^ 2 +
        (1 / (2 * eps * (1 - eps))) * (a - b) ^ 2) := by
    have hrhs : 2 * eps * (1 - eps) * (((1 + eps) / (1 - eps)) * b ^ 2 +
        (1 / (2 * eps * (1 - eps))) * (a - b) ^ 2) =
        2 * eps * (1 + eps) * b ^ 2 + (a - b) ^ 2 := by
      have he0 : eps ≠ 0 := heps0.ne'
      have he1 : 1 - eps ≠ 0 := (sub_pos.mpr heps1).ne'
      field_simp
    linarith [h2]
  exact le_of_mul_le_mul_left h3 hden

private lemma young_abs_eps {A b eps : ℝ} (heps : 0 < eps) :
    A * |b| ≤ (1 / (4 * eps)) * A ^ 2 + eps * b ^ 2 := by
  have h1 : 0 ≤ (A - 2 * eps * |b|) ^ 2 := sq_nonneg _
  have h2 : 4 * eps * (A * |b|) ≤ A ^ 2 + 4 * eps ^ 2 * b ^ 2 := by
    nlinarith [sq_abs b]
  have hden : 0 < 4 * eps := by positivity
  have h3 : 4 * eps * (A * |b|) ≤ 4 * eps * ((1 / (4 * eps)) * A ^ 2 + eps * b ^ 2) := by
    have hrhs : 4 * eps * ((1 / (4 * eps)) * A ^ 2 + eps * b ^ 2) =
        A ^ 2 + 4 * eps ^ 2 * b ^ 2 := by
      have he0 : eps ≠ 0 := heps.ne'
      field_simp
    linarith [h2]
  exact le_of_mul_le_mul_left h3 hden

private lemma young_abs_sum_le {n : ℕ} {A_bound eps : ℝ} (heps : 0 < eps)
    {coef v : Fin n → ℝ} (hcoef : ∀ k, (coef k) ^ 2 ≤ A_bound) :
    ∑ k : Fin n, coef k * |v k| ≤
      (n : ℝ) * (1 / (4 * eps)) * A_bound + eps * ∑ k : Fin n, (v k) ^ 2 := by
  calc ∑ k : Fin n, coef k * |v k|
      ≤ ∑ k : Fin n, ((1 / (4 * eps)) * A_bound + eps * (v k) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by
          have hy := young_abs_eps (A := coef k) (b := v k) heps
          have hm := mul_le_mul_of_nonneg_left (hcoef k) (by positivity : 0 ≤ 1 / (4 * eps))
          linarith
    _ = (n : ℝ) * (1 / (4 * eps)) * A_bound + eps * ∑ k : Fin n, (v k) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]; ring

private abbrev eB {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

private abbrev cSlice {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (eB i) (eB j)

private lemma w11_inv_d2T_entry_abs_le {n : ℕ} {M_mix_inv M_c3 w₁₁ : ℝ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {i₀ s : Fin n}
    {wdiag : Fin n → ℝ} {hvec : Fin n → ℝ}
    (hM_inv : ∀ a b : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ a b| ≤ M_mix_inv)
    (hd2T : w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀) =
      fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i₀) x₀ (eB i₀) +
        ∑ k : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s k *
          (Real.sqrt (wdiag k) * hvec k))
    (hd_Minv_abs : |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i₀) x₀ (eB i₀)| ≤
      (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) :
    |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| ≤
      (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
        M_mix_inv * ∑ k : Fin n, Real.sqrt (wdiag k) * |hvec k| := by
  rw [hd2T]
  refine (abs_add_le _ _).trans (add_le_add hd_Minv_abs ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hM_inv s k) (by positivity)

private lemma jacobi_commutator_lower {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 M_c4 K_tr2 c_n w₁₁ : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4)
    (hc_pos : 0 < c_n) (hw11_pos : 0 < w₁₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n}
    (hw11_eq : otKimMcCannHessian u c T x₀ i₀ i₀ = w₁₁)
    (hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i)
    (hW_le : ∀ i : Fin n, otKimMcCannHessian u c T x₀ i i ≤ w₁₁)
    (hW_inv_le : ∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤ w₁₁ ^ (n - 1) / m_det)
    (hCxx_ev : ∀ i j : Fin n, (fun x ↦ cSlice c T x i j) =ᶠ[𝓝 x₀]
      fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![(eB i, 0), (eB j, 0)])
    (hcomm_diff : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB i) (eB i) -
        fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i)) x₀ (eB i₀) (eB i₀) =
      fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i₀ i₀)) x₀ (eB i) (eB i) -
        fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i i)) x₀ (eB i₀) (eB i₀))
    (hD3c_bound : ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖u₁‖ ≤ 1 → ‖u₂‖ ≤ 1 → ‖u₃‖ ≤ 1 →
      |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![u₁, u₂, u₃]| ≤ M_c3)
    (htr_d2T : ∀ s : Fin n, w₁₁⁻¹ *
      |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)| ≤
      K_tr2 * (1 + w₁₁ ^ (3 * n - 1)))
    {h : Fin n → Fin n → Fin n → ℝ}
    (hd2T_abs : ∀ s : Fin n,
      |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| ≤
        (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
          M_mix_inv * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|)
    (hjet2_bound : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ∀ k : Fin n,
        |fderiv ℝ (fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂])) x₀
            (eB k) (eB k) -
          ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), v₁, v₂] *
            fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB k) (eB k)| ≤
        2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) :
    let C_comm_rem : ℝ :=
      4 * (n : ℝ) * M_c4 * (1 / m_det ^ 2 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 / m_det);
    let C_comm_T2 : ℝ := (n : ℝ) * M_c3 * K_tr2;
    let C_comm_Minv : ℝ := (n : ℝ) ^ 4 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det +
      (n : ℝ) ^ 5 * M_c3 ^ 2 * M_mix_inv ^ 3 / m_det;
    let A_comm : ℝ := (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det;
    let C_comm_young : ℝ := (n : ℝ) * (1 / (4 * c_n)) * A_comm ^ 2;
    -(C_comm_rem + C_comm_T2 + C_comm_Minv + C_comm_young) * (1 + w₁₁ ^ (3 * n - 1)) -
        c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 ≤
      w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        (fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB i) (eB i) -
         fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i)) x₀ (eB i₀) (eB i₀)) := by
  intro C_comm_rem C_comm_T2 C_comm_Minv A_comm C_comm_young
  obtain ⟨_, _, hmono_z⟩ := w11_inv_monomial_bounds' hn hw11_pos hm_det (hw11_eq ▸ hW_inv_le i₀)
  have hwn1_le : w₁₁ ^ (n - 1) ≤ 1 + w₁₁ ^ (3 * n - 1) :=
    pow_le_one_add_pow_of_le' hw11_pos.le (by omega)
  have hwn_le : w₁₁ ^ n ≤ 1 + w₁₁ ^ (3 * n - 1) :=
    pow_le_one_add_pow_of_le' hw11_pos.le (by omega)
  have hw2n1_le : w₁₁ ^ (2 * n - 1) ≤ 1 + w₁₁ ^ (3 * n - 1) :=
    pow_le_one_add_pow_of_le' hw11_pos.le (by omega)
  have hinl_norm : ∀ i : Fin n, ‖(eB i, (0 : EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    fun i ↦ by simp [eB, PiLp.norm_single]
  have hinr_norm : ∀ s : Fin n, ‖((0 : EuclideanSpace ℝ (Fin n)), eB s)‖ ≤ 1 :=
    fun s ↦ by simp [eB, PiLp.norm_single]
  let rem1 : Fin n → ℝ := fun i ↦
    fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i₀ i₀)) x₀ (eB i) (eB i) -
      ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
        fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)
  let rem2 : Fin n → ℝ := fun i ↦
    fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i i)) x₀ (eB i₀) (eB i₀) -
      ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)] *
        fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)
  have hrem_tot : |w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * (rem1 i - rem2 i)| ≤
      C_comm_rem * (1 + w₁₁ ^ (3 * n - 1)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin n,
        |w₁₁⁻¹ * ((otKimMcCannHessian u c T x₀ i i)⁻¹ * (rem1 i - rem2 i))| ≤
          4 * M_c4 * (1 / m_det ^ 2 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 / m_det) *
            (1 + w₁₁ ^ (3 * n - 1)) := fun i ↦ by
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hw11_pos)
        (inv_pos.mpr (hWi_pos i)))]
      have hr1 : |rem1 i| ≤ 2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
        dsimp only [rem1]
        rw [fderiv₂_eventuallyEq' (hCxx_ev i₀ i₀) (eB i) (eB i)]
        exact hjet2_bound (eB i₀, 0) (eB i₀, 0) (hinl_norm i₀) (hinl_norm i₀) i
      have hr2 : |rem2 i| ≤ 2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
        dsimp only [rem2]
        rw [fderiv₂_eventuallyEq' (hCxx_ev i i) (eB i₀) (eB i₀)]
        exact hjet2_bound (eB i, 0) (eB i, 0) (hinl_norm i) (hinl_norm i) i₀
      have h12 : |rem1 i - rem2 i| ≤ 4 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
        linarith [(abs_sub _ _).trans (add_le_add hr1 hr2)]
      have hmz := hmono_z _ (hWi_pos i) (hW_inv_le i)
      have hprod := mul_le_mul_of_nonneg_left h12
        (mul_nonneg (inv_nonneg.mpr hw11_pos.le) (inv_nonneg.mpr (hWi_pos i).le))
      have h_exp : w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (4 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) =
          (4 * M_c4) * (w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹) +
            (4 * M_c4 * (n : ℝ) ^ 2 * M_mix_inv ^ 2) *
              (w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁ ^ 2) := by ring
      rw [h_exp] at hprod
      refine hprod.trans ((affine_poly_le (by positivity) (by positivity) hmz.1 hmz.2.1).trans_eq
        ?_)
      ring
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_comm_rem]
    ring
  have hT2_i_tot :
      |∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
        (w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i))| ≤
      C_comm_T2 * (1 + w₁₁ ^ (3 * n - 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fin n, |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] * _|
        ≤ ∑ _s : Fin n, M_c3 * (K_tr2 * (1 + w₁₁ ^ (3 * n - 1))) :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hw11_pos)]
            exact mul_le_mul (hD3c_bound _ _ _ (hinr_norm s) (hinl_norm i₀) (hinl_norm i₀))
              (htr_d2T s) (by positivity) hM_c3
      _ = C_comm_T2 * (1 + w₁₁ ^ (3 * n - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            C_comm_T2]; ring
  have hT2_0_tot : |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
      ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)] *
        (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀))| ≤
      (C_comm_Minv + C_comm_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
    have hsum_i : |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)] *
          (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀))| ≤
        (n : ℝ) ^ 2 * (w₁₁ ^ (n - 1) / m_det) * M_c3 *
          ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) +
          A_comm * w₁₁ ^ (n - 1) * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
            |h k i₀ i₀| := by
      calc |∑ i : Fin n, _|
          ≤ ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
              ∑ s : Fin n, |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)]| *
                |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_pos (inv_pos.mpr (hWi_pos i))]
              exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _)))
                (inv_nonneg.mpr (hWi_pos i).le))
        _ ≤ ∑ _i : Fin n, (w₁₁ ^ (n - 1) / m_det) *
              ((n : ℝ) * (M_c3 * ((n : ℝ) ^ 2 * M_mix_inv ^ 2 *
                  (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
                M_mix_inv * ∑ k : Fin n,
                  Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|))) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (hW_inv_le i)
              ((Finset.sum_le_sum fun s _ ↦ mul_le_mul
                (hD3c_bound _ _ _ (hinr_norm s) (hinl_norm i) (hinl_norm i))
                (hd2T_abs s) (abs_nonneg _) hM_c3).trans_eq (by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              A_comm]; ring
    have hpart1 : (n : ℝ) ^ 2 * (w₁₁ ^ (n - 1) / m_det) * M_c3 *
        ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) ≤
        C_comm_Minv * (1 + w₁₁ ^ (3 * n - 1)) := by
      have hpn : w₁₁ ^ (n - 1) * w₁₁ = w₁₁ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      have heq : (n : ℝ) ^ 2 * (w₁₁ ^ (n - 1) / m_det) * M_c3 *
          ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) =
          ((n : ℝ) ^ 4 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det) * w₁₁ ^ (n - 1) +
            ((n : ℝ) ^ 5 * M_c3 ^ 2 * M_mix_inv ^ 3 / m_det) * w₁₁ ^ n := by
        rw [← hpn]; ring
      rw [heq]
      refine (affine_poly_le (by positivity) (by positivity) hwn1_le hwn_le).trans_eq ?_
      dsimp only [C_comm_Minv]; ring
    have hpart2 : A_comm * w₁₁ ^ (n - 1) *
        ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀| ≤
        C_comm_young * (1 + w₁₁ ^ (3 * n - 1)) + c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
      rw [Finset.mul_sum]
      have hrew : ∑ k : Fin n, A_comm * w₁₁ ^ (n - 1) *
            (Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|) =
          ∑ k : Fin n, (A_comm * w₁₁ ^ (n - 1) *
            Real.sqrt (otKimMcCannHessian u c T x₀ k k)) * |h k i₀ i₀| :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      refine (young_abs_sum_le (A_bound := A_comm ^ 2 * (1 + w₁₁ ^ (3 * n - 1))) hc_pos
        fun k ↦ ?_).trans_eq (by dsimp only [C_comm_young]; ring)
      rw [mul_pow, mul_pow, Real.sq_sqrt (hWi_pos k).le, ← pow_mul, mul_comm (n - 1) 2]
      have hw_prod : w₁₁ ^ (2 * (n - 1)) * otKimMcCannHessian u c T x₀ k k ≤
          1 + w₁₁ ^ (3 * n - 1) :=
        calc w₁₁ ^ (2 * (n - 1)) * otKimMcCannHessian u c T x₀ k k
            ≤ w₁₁ ^ (2 * (n - 1)) * w₁₁ :=
              mul_le_mul_of_nonneg_left (hW_le k) (by positivity)
          _ = w₁₁ ^ (2 * n - 1) := by
              rw [← pow_succ, show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
          _ ≤ 1 + w₁₁ ^ (3 * n - 1) := hw2n1_le
      calc A_comm ^ 2 * w₁₁ ^ (2 * (n - 1)) * otKimMcCannHessian u c T x₀ k k
          = A_comm ^ 2 * (w₁₁ ^ (2 * (n - 1)) * otKimMcCannHessian u c T x₀ k k) := by ring
        _ ≤ A_comm ^ 2 * (1 + w₁₁ ^ (3 * n - 1)) :=
            mul_le_mul_of_nonneg_left hw_prod (sq_nonneg _)
    linarith
  have hsplit_sum : w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        (fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB i) (eB i) -
         fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i)) x₀ (eB i₀) (eB i₀)) =
      w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * (rem1 i - rem2 i)) +
      ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
        (w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)) -
      ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)] *
          (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)) := by
    have hid : ∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB i) (eB i) -
           fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i)) x₀ (eB i₀) (eB i₀)) =
        (otKimMcCannHessian u c T x₀ i i)⁻¹ * (rem1 i - rem2 i) +
          ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
            ((otKimMcCannHessian u c T x₀ i i)⁻¹ *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)) -
          (otKimMcCannHessian u c T x₀ i i)⁻¹ *
            ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i, 0), (eB i, 0)] *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀) := fun i ↦ by
      rw [hcomm_diff i]; dsimp only [rem1, rem2]
      have hs : ∑ s : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
            (iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)) =
          ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), (eB i₀, 0), (eB i₀, 0)] *
            ((otKimMcCannHessian u c T x₀ i i)⁻¹ *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i) (eB i)) :=
        Finset.sum_congr rfl fun s _ ↦ by ring
      rw [mul_sub, mul_sub, mul_sub, Finset.mul_sum, hs]; ring
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit_sum]
  linarith [(abs_le.mp hrem_tot).1, (abs_le.mp hT2_i_tot).1, (abs_le.mp hT2_0_tot).2]

private lemma jacobi_logM_lower {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 M_c4 c_n w₁₁ : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4)
    (hc_pos : 0 < c_n) (hw11_pos : 0 < w₁₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n}
    (hw11_eq : otKimMcCannHessian u c T x₀ i₀ i₀ = w₁₁)
    (hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i)
    (hW_le : ∀ i : Fin n, otKimMcCannHessian u c T x₀ i i ≤ w₁₁)
    (hW_inv_le : ∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤ w₁₁ ^ (n - 1) / m_det)
    (hM_det_pos : 0 < (-otMixedHessian c x₀ (T x₀)).det)
    (hM_inv : ∀ s i : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s i| ≤ M_mix_inv)
    (hM_c2_at : ∀ i s : Fin n, ContDiffAt ℝ 2 (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀)
    (hmix_ev : ∀ i s : Fin n, (fun x ↦ otMixedHessian c x (T x) i s) =ᶠ[𝓝 x₀]
      fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![(0, eB s), (eB i, 0)])
    (hd1_M : ∀ i s k : Fin n,
      |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀ (eB k)| ≤
        M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)
    (hD3c_bound : ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖u₁‖ ≤ 1 → ‖u₂‖ ≤ 1 → ‖u₃‖ ≤ 1 →
      |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![u₁, u₂, u₃]| ≤ M_c3)
    {h : Fin n → Fin n → Fin n → ℝ}
    (hd2T_abs : ∀ s : Fin n,
      |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| ≤
        (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
          M_mix_inv * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|)
    (hjet2_bound : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ∀ k : Fin n,
        |fderiv ℝ (fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂])) x₀
            (eB k) (eB k) -
          ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB s), v₁, v₂] *
            fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB k) (eB k)| ≤
        2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) :
    let C_logM_1 : ℝ := 2 * (n : ℝ) ^ 4 * M_mix_inv ^ 2 *
      (M_c3 ^ 2 / m_det + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2);
    let C_logM_rem : ℝ :=
      2 * (n : ℝ) ^ 2 * M_mix_inv * M_c4 * (1 / m_det + (n : ℝ) ^ 2 * M_mix_inv ^ 2);
    let C_logM_Minv : ℝ :=
      (n : ℝ) ^ 5 * M_mix_inv ^ 3 * M_c3 ^ 2 + (n : ℝ) ^ 6 * M_mix_inv ^ 4 * M_c3 ^ 2;
    let A_logM : ℝ := (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3;
    let C_logM_young : ℝ := (n : ℝ) * (1 / (2 * c_n)) * A_logM ^ 2;
    -(C_logM_1 + C_logM_rem + C_logM_Minv + C_logM_young) * (1 + w₁₁ ^ (3 * n - 1)) -
        (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 ≤
      w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det))
        x₀ (eB i₀) (eB i₀) := by
  intro C_logM_1 C_logM_rem C_logM_Minv A_logM C_logM_young
  obtain ⟨hw_inv1, hw_sq_inv, _⟩ :=
    w11_inv_monomial_bounds' hn hw11_pos hm_det (hw11_eq ▸ hW_inv_le i₀)
  have h1_le : 1 ≤ 1 + w₁₁ ^ (3 * n - 1) := by linarith [pow_nonneg hw11_pos.le (3 * n - 1)]
  have hw1_le : w₁₁ ≤ 1 + w₁₁ ^ (3 * n - 1) := by
    simpa using pow_le_one_add_pow_of_le' hw11_pos.le (k := 1) (m := 3 * n - 1) (by omega)
  have hinl_norm : ∀ i : Fin n, ‖(eB i, (0 : EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    fun i ↦ by simp [eB, PiLp.norm_single]
  have hinr_norm : ∀ s : Fin n, ‖((0 : EuclideanSpace ℝ (Fin n)), eB s)‖ ≤ 1 :=
    fun s ↦ by simp [eB, PiLp.norm_single]
  obtain ⟨_, hd2_logM⟩ := fderiv_and_fderiv_fderiv_log_det hM_c2_at hM_det_pos
  rw [hd2_logM (eB i₀), mul_sub]
  have hq_quad : w₁₁⁻¹ * |∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (-otMixedHessian c x₀ (T x₀))⁻¹ i a *
        fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) a b) x₀ (eB i₀) *
        (-otMixedHessian c x₀ (T x₀))⁻¹ b j *
        fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i) x₀ (eB i₀)| ≤
      C_logM_1 * (1 + w₁₁ ^ (3 * n - 1)) := by
    have hs : |∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (-otMixedHessian c x₀ (T x₀))⁻¹ i a *
          fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) a b) x₀ (eB i₀) *
          (-otMixedHessian c x₀ (T x₀))⁻¹ b j *
          fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i) x₀ (eB i₀)| ≤
        (n : ℝ) ^ 4 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 := by
      calc |∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, _|
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              |(-otMixedHessian c x₀ (T x₀))⁻¹ i a| *
                |fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) a b) x₀ (eB i₀)| *
                |(-otMixedHessian c x₀ (T x₀))⁻¹ b j| *
                |fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i) x₀ (eB i₀)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                    rw [abs_mul, abs_mul, abs_mul]))))
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _a : Fin n, ∑ _b : Fin n,
              M_mix_inv * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) *
                M_mix_inv * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                mul_le_mul (mul_le_mul (mul_le_mul (hM_inv i a) (hd1_M a b i₀)
                  (abs_nonneg _) hM_mix_inv) (hM_inv b j) (abs_nonneg _) (by positivity))
                  (hd1_M j i i₀) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 4 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hs2 : (n : ℝ) ^ 4 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 ≤
        2 * (n : ℝ) ^ 4 * M_mix_inv ^ 2 *
          (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
      have hsq : (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 ≤
          2 * (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
        nlinarith [sq_nonneg (M_c3 - (n : ℝ) * M_c3 * M_mix_inv * w₁₁)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (n : ℝ) ^ 4 * M_mix_inv ^ 2)]
    have hm := mul_le_mul_of_nonneg_left (hs.trans hs2) (inv_nonneg.mpr hw11_pos.le)
    have heq : w₁₁⁻¹ * (2 * (n : ℝ) ^ 4 * M_mix_inv ^ 2 *
          (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) =
        (2 * (n : ℝ) ^ 4 * M_mix_inv ^ 2 * M_c3 ^ 2) * w₁₁⁻¹ +
          (2 * (n : ℝ) ^ 6 * M_mix_inv ^ 4 * M_c3 ^ 2) * (w₁₁⁻¹ * w₁₁ ^ 2) := by ring
    rw [heq] at hm
    refine hm.trans ((affine_poly_le (by positivity) (by positivity) hw_inv1 hw_sq_inv).trans_eq ?_)
    dsimp only [C_logM_1]; ring
  have hd2_M : |w₁₁⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i)) x₀ (eB i₀) (eB i₀)| ≤
      (C_logM_rem + C_logM_Minv + C_logM_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
    let m_rem : Fin n → Fin n → ℝ := fun j i ↦
      fderiv ℝ (fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![(0, eB i), (eB j, 0)]))
          x₀ (eB i₀) (eB i₀) -
        ∑ p : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
          fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀)
    have hm_rem_abs : ∀ j i : Fin n,
        |m_rem j i| ≤ 2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := fun j i ↦
      hjet2_bound (0, eB i) (eB j, 0) (hinr_norm i) (hinl_norm j) i₀
    have hM_d2_neg : ∀ j i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i)) x₀ (eB i₀) (eB i₀) =
          -(m_rem j i + ∑ p : Fin n,
            iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀)) := fun j i ↦ by
      have hneg : (fun y ↦ (-otMixedHessian c y (T y)) j i) =
          fun y ↦ -(otMixedHessian c y (T y) j i) := funext fun y ↦ Matrix.neg_apply _ j i
      have h1 : fderiv ℝ (fun y ↦ -(otMixedHessian c y (T y) j i)) =
          fun y ↦ -fderiv ℝ (fun z ↦ otMixedHessian c z (T z) j i) y :=
        funext fun _ ↦ fderiv_fun_neg
      rw [hneg, h1, fderiv_fun_neg, neg_apply, neg_apply,
        fderiv₂_eventuallyEq' (hmix_ev j i) (eB i₀) (eB i₀)]
      dsimp only [m_rem]; ring
    have hsplit_M : w₁₁⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i)) x₀ (eB i₀) (eB i₀) =
        -(w₁₁⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j * m_rem j i) -
        ∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
          ∑ p : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
            (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀)) := by
      have hid1 : ∀ i j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i)) x₀ (eB i₀) (eB i₀) =
          -((-otMixedHessian c x₀ (T x₀))⁻¹ i j * m_rem j i) -
            ∑ p : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
              (iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
                fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀)) := fun i j ↦ by
        rw [hM_d2_neg j i, mul_neg, mul_add, Finset.mul_sum]; ring
      simp_rw [hid1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_sub, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hM_rem_tot : |w₁₁⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (-otMixedHessian c x₀ (T x₀))⁻¹ i j * m_rem j i| ≤
        C_logM_rem * (1 + w₁₁ ^ (3 * n - 1)) := by
      have hs : |∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j * m_rem j i| ≤
          (n : ℝ) ^ 2 * M_mix_inv * (2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) := by
        calc |∑ i : Fin n, ∑ j : Fin n, _|
            ≤ ∑ i : Fin n, ∑ j : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ i j| * |m_rem j i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                  le_of_eq (abs_mul _ _)))
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
                M_mix_inv * (2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul (hM_inv i j) (hm_rem_abs j i) (abs_nonneg _) hM_mix_inv
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hw11_pos)]
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hw11_pos.le)
      have heq : w₁₁⁻¹ * ((n : ℝ) ^ 2 * M_mix_inv *
            (2 * M_c4 * (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2))) =
          (2 * (n : ℝ) ^ 2 * M_mix_inv * M_c4) * w₁₁⁻¹ +
            (2 * (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c4) * (w₁₁⁻¹ * w₁₁ ^ 2) := by ring
      rw [heq] at hm
      refine hm.trans ((affine_poly_le (by positivity) (by positivity) hw_inv1 hw_sq_inv).trans_eq
        ?_)
      dsimp only [C_logM_rem]; ring
    have hM_T2_tot : |∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
        ∑ p : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
          (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀))| ≤
        (C_logM_Minv + C_logM_young) * (1 + w₁₁ ^ (3 * n - 1)) +
          (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
      have hsum_ij : |∑ i : Fin n, ∑ j : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ i j *
          ∑ p : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)] *
            (w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀))| ≤
          (n : ℝ) ^ 3 * M_mix_inv * M_c3 *
            ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) +
            A_logM * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀| := by
        calc |∑ i : Fin n, ∑ j : Fin n, _|
            ≤ ∑ i : Fin n, ∑ j : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ i j| *
                ∑ p : Fin n,
                  |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eB p), (0, eB i), (eB j, 0)]| *
                  |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y p)) x₀ (eB i₀) (eB i₀)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))) (abs_nonneg _)))
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M_mix_inv * ∑ _p : Fin n, M_c3 *
                ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
                  M_mix_inv * ∑ k : Fin n,
                    Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul (hM_inv i j) (Finset.sum_le_sum fun p _ ↦ mul_le_mul
                  (hD3c_bound _ _ _ (hinr_norm p) (hinr_norm i) (hinl_norm j))
                  (hd2T_abs p) (abs_nonneg _) hM_c3) (by positivity) hM_mix_inv
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                A_logM]; ring
      have hpart1 : (n : ℝ) ^ 3 * M_mix_inv * M_c3 *
          ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) ≤
          C_logM_Minv * (1 + w₁₁ ^ (3 * n - 1)) := by
        have heq : (n : ℝ) ^ 3 * M_mix_inv * M_c3 *
            ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) =
            ((n : ℝ) ^ 5 * M_mix_inv ^ 3 * M_c3 ^ 2) * 1 +
              ((n : ℝ) ^ 6 * M_mix_inv ^ 4 * M_c3 ^ 2) * w₁₁ := by ring
        rw [heq]
        refine (affine_poly_le (by positivity) (by positivity) h1_le hw1_le).trans_eq ?_
        dsimp only [C_logM_Minv]; ring
      have hpart2 : A_logM * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
          |h k i₀ i₀| ≤
          C_logM_young * (1 + w₁₁ ^ (3 * n - 1)) + (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
        rw [Finset.mul_sum]
        have hrew : ∑ k : Fin n, A_logM * (Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
              |h k i₀ i₀|) =
            ∑ k : Fin n, (A_logM * Real.sqrt (otKimMcCannHessian u c T x₀ k k)) *
              |h k i₀ i₀| :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]
        refine (young_abs_sum_le (A_bound := A_logM ^ 2 * (1 + w₁₁ ^ (3 * n - 1)))
          (by positivity : 0 < c_n / 2) fun k ↦ ?_).trans_eq ?_
        · rw [mul_pow, Real.sq_sqrt (hWi_pos k).le]
          exact mul_le_mul_of_nonneg_left ((hW_le k).trans hw1_le) (sq_nonneg _)
        · dsimp only [C_logM_young]; rw [show 4 * (c_n / 2) = 2 * c_n by ring]; ring
      linarith
    rw [hsplit_M]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hM_rem_tot hM_T2_tot).trans_eq (by ring)
  have hq_quad' : |w₁₁⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (-otMixedHessian c x₀ (T x₀))⁻¹ i a *
        fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) a b) x₀ (eB i₀) *
      (-otMixedHessian c x₀ (T x₀))⁻¹ b j *
        fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) j i) x₀ (eB i₀)| ≤
      C_logM_1 * (1 + w₁₁ ^ (3 * n - 1)) := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hw11_pos)]
  linarith [(abs_le.mp hq_quad').2, (abs_le.mp hd2_M).1]

private lemma jacobi_gT_upper {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 M_g1 M_g2 c_n w₁₁ : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3)
    (hM_g1 : 0 ≤ M_g1) (hM_g2 : 0 ≤ M_g2)
    (hc_pos : 0 < c_n) (hw11_pos : 0 < w₁₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n}
    (hT : ContDiffAt ℝ 2 T x₀) (hg : ContDiffAt ℝ 2 g (T x₀))
    (hg1 : ‖iteratedFDeriv ℝ 1 g (T x₀)‖ ≤ M_g1) (hg2 : ‖iteratedFDeriv ℝ 2 g (T x₀)‖ ≤ M_g2)
    (hw11_eq : otKimMcCannHessian u c T x₀ i₀ i₀ = w₁₁)
    (hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i)
    (hW_le : ∀ i : Fin n, otKimMcCannHessian u c T x₀ i i ≤ w₁₁)
    (hW_inv_le : ∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤ w₁₁ ^ (n - 1) / m_det)
    (hd1T_abs : ∀ s k : Fin n, |fderiv ℝ (fun y ↦ T y s) x₀ (eB k)| ≤ M_mix_inv * w₁₁)
    {h : Fin n → Fin n → Fin n → ℝ}
    (hd2T_abs : ∀ s : Fin n,
      |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| ≤
        (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
          M_mix_inv * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|) :
    let C_g2 : ℝ := (n : ℝ) * M_g2 * M_mix_inv ^ 2;
    let C_g1_Minv : ℝ :=
      (n : ℝ) ^ 3 * M_g1 * M_mix_inv ^ 2 * M_c3 + (n : ℝ) ^ 4 * M_g1 * M_mix_inv ^ 3 * M_c3;
    let A_g1 : ℝ := (n : ℝ) * M_g1 * M_mix_inv;
    let C_g1_young : ℝ := (n : ℝ) * (1 / (2 * c_n)) * A_g1 ^ 2;
    w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ g (T x))) x₀ (eB i₀) (eB i₀) ≤
      (C_g2 + C_g1_Minv + C_g1_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
  intro C_g2 C_g1_Minv A_g1 C_g1_young
  obtain ⟨_, hw_sq_inv, _⟩ := w11_inv_monomial_bounds' hn hw11_pos hm_det (hw11_eq ▸ hW_inv_le i₀)
  have h1_le : 1 ≤ 1 + w₁₁ ^ (3 * n - 1) := by linarith [pow_nonneg hw11_pos.le (3 * n - 1)]
  have hw1_le : w₁₁ ≤ 1 + w₁₁ ^ (3 * n - 1) := by
    simpa using pow_le_one_add_pow_of_le' hw11_pos.le (k := 1) (m := 3 * n - 1) (by omega)
  change w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (g ∘ T)) x₀ (eB i₀) (eB i₀) ≤ _
  rw [TauCeti.fderiv_fderiv_comp_apply hg hT (eB i₀) (eB i₀), mul_add]
  have hDT_norm_sq : ‖fderiv ℝ T x₀ (eB i₀)‖ ^ 2 ≤ (n : ℝ) * M_mix_inv ^ 2 * w₁₁ ^ 2 := by
    have hin : (fderiv ℝ T x₀ (eB i₀)).ofLp ⬝ᵥ (fderiv ℝ T x₀ (eB i₀)).ofLp =
        ‖fderiv ℝ T x₀ (eB i₀)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [show ‖fderiv ℝ T x₀ (eB i₀)‖ ^ 2 = ∑ s : Fin n, (fderiv ℝ T x₀ (eB i₀) s) ^ 2 by
      simpa [dotProduct, sq] using hin.symm]
    calc ∑ s : Fin n, (fderiv ℝ T x₀ (eB i₀) s) ^ 2
        = ∑ s : Fin n, (fderiv ℝ (fun y ↦ T y s) x₀ (eB i₀)) ^ 2 :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [DifferentiableAt.fderiv_piLp_apply (hT.differentiableAt two_ne_zero) s (eB i₀)]
      _ ≤ ∑ _s : Fin n, (M_mix_inv * w₁₁) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd1T_abs s i₀) 2
      _ = (n : ℝ) * M_mix_inv ^ 2 * w₁₁ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpart_g2 : w₁₁⁻¹ * |fderiv ℝ (fderiv ℝ g) (T x₀) (fderiv ℝ T x₀ (eB i₀))
      (fderiv ℝ T x₀ (eB i₀))| ≤ C_g2 * (1 + w₁₁ ^ (3 * n - 1)) := by
    have h1 := abs_fderiv₂_le_mul_norm_sq' (v := fderiv ℝ T x₀ (eB i₀)) hg2
    calc w₁₁⁻¹ * |fderiv ℝ (fderiv ℝ g) (T x₀) (fderiv ℝ T x₀ (eB i₀)) (fderiv ℝ T x₀ (eB i₀))|
        ≤ w₁₁⁻¹ * (M_g2 * ((n : ℝ) * M_mix_inv ^ 2 * w₁₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hDT_norm_sq hM_g2))
            (inv_nonneg.mpr hw11_pos.le)
      _ = C_g2 * (w₁₁⁻¹ * w₁₁ ^ 2) := by dsimp only [C_g2]; ring
      _ ≤ C_g2 * (1 + w₁₁ ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left hw_sq_inv (by dsimp only [C_g2]; positivity)
  have hpart_g1 : w₁₁⁻¹ * |fderiv ℝ g (T x₀) (fderiv ℝ (fderiv ℝ T) x₀ (eB i₀) (eB i₀))| ≤
      (C_g1_Minv + C_g1_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
    rw [fderiv₂_piLp_basis' hT (eB i₀), map_sum]
    have hg1_s : ∀ s : Fin n, |fderiv ℝ g (T x₀) (eB s)| ≤ M_g1 := fun s ↦ by
      rw [show fderiv ℝ g (T x₀) (eB s) = iteratedFDeriv ℝ 1 g (T x₀) ![eB s] by
        simp [iteratedFDeriv_one_apply]]
      exact abs_iteratedFDeriv_apply_le' hg1 fun m ↦ by
        fin_cases m; simp [eB, PiLp.norm_single]
    have hterm_s : ∀ s : Fin n,
        |fderiv ℝ g (T x₀) (fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀) • eB s)| ≤
          M_g1 * |fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| := fun s ↦ by
      rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg1_s s) (abs_nonneg _)
    have hsum_s : w₁₁⁻¹ * |∑ s : Fin n,
        fderiv ℝ g (T x₀) (fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀) • eB s)| ≤
        (n : ℝ) * M_g1 * ((n : ℝ) ^ 2 * M_mix_inv ^ 2 *
            (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) +
          A_g1 * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀| := by
      calc w₁₁⁻¹ * |∑ s : Fin n, _|
          ≤ w₁₁⁻¹ * ∑ s : Fin n,
              M_g1 * |fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun s _ ↦ hterm_s s)) (inv_nonneg.mpr hw11_pos.le)
        _ = M_g1 * ∑ s : Fin n,
              |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [abs_mul, abs_of_pos (inv_pos.mpr hw11_pos)]; ring
        _ ≤ M_g1 * ∑ _s : Fin n,
              ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
                M_mix_inv * ∑ k : Fin n,
                  Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hd2T_abs s) hM_g1
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              A_g1]; ring
    have hp1 : (n : ℝ) * M_g1 *
        ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) ≤
        C_g1_Minv * (1 + w₁₁ ^ (3 * n - 1)) := by
      have heq : (n : ℝ) * M_g1 *
          ((n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) =
          ((n : ℝ) ^ 3 * M_g1 * M_mix_inv ^ 2 * M_c3) * 1 +
            ((n : ℝ) ^ 4 * M_g1 * M_mix_inv ^ 3 * M_c3) * w₁₁ := by ring
      rw [heq]
      refine (affine_poly_le (by positivity) (by positivity) h1_le hw1_le).trans_eq ?_
      dsimp only [C_g1_Minv]; ring
    have hp2 : A_g1 * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀| ≤
        C_g1_young * (1 + w₁₁ ^ (3 * n - 1)) + (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 := by
      rw [Finset.mul_sum]
      have hrew : ∑ k : Fin n, A_g1 * (Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
            |h k i₀ i₀|) =
          ∑ k : Fin n, (A_g1 * Real.sqrt (otKimMcCannHessian u c T x₀ k k)) * |h k i₀ i₀| :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      refine (young_abs_sum_le (A_bound := A_g1 ^ 2 * (1 + w₁₁ ^ (3 * n - 1)))
        (by positivity : 0 < c_n / 2) fun k ↦ ?_).trans_eq ?_
      · rw [mul_pow, Real.sq_sqrt (hWi_pos k).le]
        exact mul_le_mul_of_nonneg_left ((hW_le k).trans hw1_le) (sq_nonneg _)
      · dsimp only [C_g1_young]; rw [show 4 * (c_n / 2) = 2 * c_n by ring]; ring
    linarith
  have hg2_bd : w₁₁⁻¹ * fderiv ℝ (fderiv ℝ g) (T x₀) (fderiv ℝ T x₀ (eB i₀))
      (fderiv ℝ T x₀ (eB i₀)) ≤ C_g2 * (1 + w₁₁ ^ (3 * n - 1)) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hw11_pos.le)).trans hpart_g2
  have hg1_bd : w₁₁⁻¹ * fderiv ℝ g (T x₀) (fderiv ℝ (fderiv ℝ T) x₀ (eB i₀) (eB i₀)) ≤
      (C_g1_Minv + C_g1_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        (c_n / 2) * ∑ k : Fin n, (h k i₀ i₀) ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hw11_pos.le)).trans hpart_g1
  linarith

private lemma jacobi_comm_h_bound {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 c_n w₁₁ : ℝ}
    (hm_det : 0 < m_det)
    (hc_pos : 0 < c_n) (hc_lt : c_n < 1) (hw11_pos : 0 < w₁₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n}
    (hu : ContDiffAt ℝ 4 u x₀)
    (hCxx_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ cSlice c T x i j) x₀)
    (hd1_Cxx : ∀ i j k : Fin n,
      |fderiv ℝ (fun x ↦ cSlice c T x i j) x₀ (eB k)| ≤
        M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)
    (hw11_eq : otKimMcCannHessian u c T x₀ i₀ i₀ = w₁₁)
    (hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i)
    (hW_inv_le : ∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤ w₁₁ ^ (n - 1) / m_det) :
    let d1W : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
      fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i j) x₀ (eB k)
    let h : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
      Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        Real.sqrt (otKimMcCannHessian u c T x₀ j j)⁻¹ *
        Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹ * d1W i j k
    let K₁_const : ℝ := (1 / (2 * c_n * (1 - c_n))) * 8 *
      (M_c3 ^ 2 / m_det ^ 3 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det)
    ∀ i : Fin n, (h i₀ i₀ i) ^ 2 ≤
      K₁_const * (1 + w₁₁ ^ (3 * n - 1)) + ((1 + c_n) / (1 - c_n)) * (h i i₀ i₀) ^ 2 := by
  intro d1W h K₁_const i
  have hsqrt_sq : ∀ k : Fin n,
      (Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹) ^ 2 =
        (otKimMcCannHessian u c T x₀ k k)⁻¹ := fun k ↦
    Real.sq_sqrt (inv_nonneg.mpr (hWi_pos k).le)
  have hwn1_le : w₁₁ ^ (n - 1) ≤ 1 + w₁₁ ^ (3 * n - 1) :=
    pow_le_one_add_pow_of_le' hw11_pos.le (by omega)
  obtain ⟨_, _, hmono_z⟩ := w11_inv_monomial_bounds' hn hw11_pos hm_det
    (hw11_eq ▸ hW_inv_le i₀)
  have hdiff_d1 : |d1W i₀ i₀ i - d1W i i₀ i₀| ≤
      2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := by
    have hu_d : ∀ p q : Fin n, DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB p) (eB q)) x₀ := fun p q ↦
      (((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
        (by norm_num)).clm_apply contDiffAt_const).clm_apply
          contDiffAt_const).differentiableAt two_ne_zero)
    have hd1_eq : ∀ p q k : Fin n, d1W p q k =
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB p) (eB q)) x₀ (eB k) +
          fderiv ℝ (fun x ↦ cSlice c T x p q) x₀ (eB k) := fun p q k ↦ by
      dsimp only [d1W]
      rw [show (fun x ↦ otKimMcCannHessian u c T x p q) =
        fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB p) (eB q) + cSlice c T x p q from
          funext fun x ↦ otKimMcCannHessian_apply u c T x p q,
        fderiv_fun_add (hu_d p q) ((hCxx_c2 p q).differentiableAt two_ne_zero), add_apply]
    have hsym_u : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB i₀) (eB i₀)) x₀ (eB i) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB i) (eB i₀)) x₀ (eB i₀) := by
      have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x₀ :=
        (((hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_right (m := 2)
          (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt
      have hval : ∀ p q r : EuclideanSpace ℝ (Fin n),
          fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y p q) x₀ r =
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x₀ r p q := fun p q r ↦ by
        rw [TauCeti.fderiv_clm_apply_const_apply (hd2.clm_apply (differentiableAt_const p)) q r,
          TauCeti.fderiv_clm_apply_const_apply hd2 p r]
      have hu3 : ContDiffAt ℝ 3 u x₀ := hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
      have hfb : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (eB i₀)) x₀ :=
        (hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      rw [hval (eB i₀) (eB i₀) (eB i), hval (eB i) (eB i₀) (eB i₀),
        ← TauCeti.fderiv_fderiv_fderiv_apply hu3 (eB i₀) (eB i) (eB i₀),
        hfb.isSymmSndFDerivAt (by norm_num) (eB i) (eB i₀),
        TauCeti.fderiv_fderiv_fderiv_apply hu3 (eB i₀) (eB i₀) (eB i)]
    rw [hd1_eq i₀ i₀ i, hd1_eq i i₀ i₀, hsym_u]
    have hsub : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB i) (eB i₀)) x₀ (eB i₀) +
        fderiv ℝ (fun x ↦ cSlice c T x i₀ i₀) x₀ (eB i) -
        (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB i) (eB i₀)) x₀ (eB i₀) +
          fderiv ℝ (fun x ↦ cSlice c T x i i₀) x₀ (eB i₀)) =
        fderiv ℝ (fun x ↦ cSlice c T x i₀ i₀) x₀ (eB i) -
          fderiv ℝ (fun x ↦ cSlice c T x i i₀) x₀ (eB i₀) := by ring
    rw [hsub]
    linarith [(abs_sub _ _).trans (add_le_add (hd1_Cxx i₀ i₀ i) (hd1_Cxx i i₀ i₀))]
  have hdiff_h : (h i₀ i₀ i - h i i₀ i₀) ^ 2 ≤
      8 * (M_c3 ^ 2 / m_det ^ 3 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det) *
        (1 + w₁₁ ^ (3 * n - 1)) := by
    have hab : h i₀ i₀ i - h i i₀ i₀ =
        Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ * (d1W i₀ i₀ i - d1W i i₀ i₀) := by
      dsimp only [h]
      have h1 : Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ *
          Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ = w₁₁⁻¹ := by
        rw [← sq, hsqrt_sq i₀, hw11_eq]
      calc Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ *
              Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ *
              Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ * d1W i₀ i₀ i -
            Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ *
              Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ *
              Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ * d1W i i₀ i₀
          = Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ *
              (Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹ *
                Real.sqrt (otKimMcCannHessian u c T x₀ i₀ i₀)⁻¹) *
              (d1W i₀ i₀ i - d1W i i₀ i₀) := by ring
        _ = Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ *
              (d1W i₀ i₀ i - d1W i i₀ i₀) := by rw [h1]
    have hsq_ab : (h i₀ i₀ i - h i i₀ i₀) ^ 2 ≤
        (8 * M_c3 ^ 2) * (w₁₁⁻¹ ^ 2 * (otKimMcCannHessian u c T x₀ i i)⁻¹) +
          (8 * (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2) *
            (otKimMcCannHessian u c T x₀ i i)⁻¹ := by
      rw [hab, mul_pow, mul_pow, hsqrt_sq i]
      have hsq1 : (d1W i₀ i₀ i - d1W i i₀ i₀) ^ 2 ≤
          8 * (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
        have h1 : (d1W i₀ i₀ i - d1W i i₀ i₀) ^ 2 ≤
            4 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 := by
          rw [← sq_abs (d1W i₀ i₀ i - d1W i i₀ i₀)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_d1 2).trans_eq (by ring)
        have h2 : (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 ≤
            2 * (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) := by
          have hs := sq_nonneg (M_c3 - (n : ℝ) * M_c3 * M_mix_inv * w₁₁)
          linarith only [hs, show (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 +
              (M_c3 - (n : ℝ) * M_c3 * M_mix_inv * w₁₁) ^ 2 =
              2 * (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2) by ring]
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hsq1
        (mul_nonneg (inv_nonneg.mpr (hWi_pos i).le) (sq_nonneg w₁₁⁻¹))
      refine hmul.trans_eq ?_
      have hwcan : w₁₁⁻¹ ^ 2 * w₁₁ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hw11_pos.ne', one_pow]
      calc (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ ^ 2 *
              (8 * (M_c3 ^ 2 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 * w₁₁ ^ 2))
          = (8 * M_c3 ^ 2) * (w₁₁⁻¹ ^ 2 * (otKimMcCannHessian u c T x₀ i i)⁻¹) +
              (8 * (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2) *
                ((w₁₁⁻¹ ^ 2 * w₁₁ ^ 2) * (otKimMcCannHessian u c T x₀ i i)⁻¹) := by ring
        _ = (8 * M_c3 ^ 2) * (w₁₁⁻¹ ^ 2 * (otKimMcCannHessian u c T x₀ i i)⁻¹) +
              (8 * (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2) *
                (otKimMcCannHessian u c T x₀ i i)⁻¹ := by rw [hwcan, one_mul]
    have hmz := hmono_z _ (hWi_pos i) (hW_inv_le i)
    have hzi_inv : (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤ (1 / m_det) * (1 + w₁₁ ^ (3 * n - 1)) :=
      (hW_inv_le i).trans (by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul_of_nonneg_left hwn1_le (by positivity))
    refine hsq_ab.trans
      ((affine_poly_le (by positivity) (by positivity) hmz.2.2 hzi_inv).trans_eq ?_)
    ring
  have hy := sq_comm_young_eps (a := h i₀ i₀ i) (b := h i i₀ i₀) hc_pos hc_lt
  have hmul := mul_le_mul_of_nonneg_left hdiff_h
    (by
      have hsub : 0 < 1 - c_n := sub_pos.mpr hc_lt
      positivity : 0 ≤ 1 / (2 * c_n * (1 - c_n)))
  have hK_eq : (1 / (2 * c_n * (1 - c_n))) *
        (8 * (M_c3 ^ 2 / m_det ^ 3 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det) *
          (1 + w₁₁ ^ (3 * n - 1))) =
      K₁_const * (1 + w₁₁ ^ (3 * n - 1)) := by dsimp only [K₁_const]; ring
  linarith only [hy, hmul, hK_eq]

end Helpers

/-! ### Section 2: Diagonalized Jacobi lower bound for `log w₁₁` -/

section DiagonalJacobi

/-- Pointwise diagonalized Jacobi lower bound on `V x = exp (c_n * log (W x 0 0))` for
`c_n = 1 / (11 * n)` in coordinates where `W = otKimMcCannHessian u c T x₀` is diagonal with
maximal eigenvalue `w₁₁ = W 0 0` and `m_det ≤ W.det`. -/
theorem ot_diagonal_jacobi_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 M_c4 M_f1 M_f2 M_g1 M_g2 : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4)
    (hM_f1 : 0 ≤ M_f1) (hM_f2 : 0 ≤ M_f2) (hM_g1 : 0 ≤ M_g1) (hM_g2 : 0 ≤ M_g2) :
    ∃ C_jac ≥ 0,
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)},
      ContDiffAt ℝ 4 u x₀ → ContDiffAt ℝ 2 T x₀ → ContDiffAt ℝ 4 c (x₀, T x₀) →
      ContDiffAt ℝ 2 f x₀ → ContDiffAt ℝ 2 g (T x₀) →
      ‖iteratedFDeriv ℝ 3 c (x₀, T x₀)‖ ≤ M_c3 →
      ‖iteratedFDeriv ℝ 4 c (x₀, T x₀)‖ ≤ M_c4 →
      ‖iteratedFDeriv ℝ 1 f x₀‖ ≤ M_f1 → ‖iteratedFDeriv ℝ 2 f x₀‖ ≤ M_f2 →
      ‖iteratedFDeriv ℝ 1 g (T x₀)‖ ≤ M_g1 → ‖iteratedFDeriv ℝ 2 g (T x₀)‖ ≤ M_g2 →
      ((fun x ↦ otKimMcCannHessian u c T x) =ᶠ[𝓝 x₀] fun x ↦ -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) →
      ((fun x ↦ Real.log (otKimMcCannHessian u c T x).det) =ᶠ[𝓝 x₀]
        fun x ↦ Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) →
      0 < (-otMixedHessian c x₀ (T x₀)).det →
      (∀ s i : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s i| ≤ M_mix_inv) →
      (otKimMcCannHessian u c T x₀).PosDef → 0 < (otKimMcCannHessian u c T x₀).det →
      (∀ i j : Fin n, i ≠ j → otKimMcCannHessian u c T x₀ i j = 0) →
      (∀ i j : Fin n, i ≠ j → (otKimMcCannHessian u c T x₀)⁻¹ i j = 0) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i i = (otKimMcCannHessian u c T x₀ i i)⁻¹) →
      (∀ i : Fin n,
        otKimMcCannHessian u c T x₀ i i ≤ otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
        (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (n - 1) / m_det) →
      let c_n : ℝ := 1 / (11 * (n : ℝ))
      let V : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ Real.exp (c_n * Real.log (otKimMcCannHessian u c T x ⟨0, hn⟩ ⟨0, hn⟩))
      ContDiffAt ℝ 2 V x₀ ∧ 0 < V x₀ ∧
      -(C_jac * (1 + (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (3 * n - 1))) * V x₀ ≤
        ∑ i : Fin n, ∑ j : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i j *
            fderiv ℝ (fderiv ℝ V) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          (2 / V x₀) * ∑ i : Fin n, ∑ j : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i j *
            fderiv ℝ V x₀ (EuclideanSpace.single i 1) *
            fderiv ℝ V x₀ (EuclideanSpace.single j 1) := by
  classical
  obtain ⟨B_log0, hB_log0, B_log1, hB_log1, h_jet1⟩ :=
    ot_diagonal_first_order_jet hn hM_mix_inv hM_c3 hM_f1 hM_g1
  obtain ⟨K_tr2, hK_tr2, h_jet2⟩ :=
    ot_diagonal_d2T_and_jet2_bounds hn hm_det hM_mix_inv hM_c3 hM_c4 hB_log0 hB_log1
  let c_n : ℝ := 1 / (11 * (n : ℝ))
  have hc_pos : 0 < c_n := by dsimp only [c_n]; positivity
  have hc_lt : c_n < 1 := by
    dsimp only [c_n]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let C_comm_rem : ℝ :=
    4 * (n : ℝ) * M_c4 * (1 / m_det ^ 2 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 / m_det)
  let C_comm_T2 : ℝ := (n : ℝ) * M_c3 * K_tr2
  let C_comm_Minv : ℝ :=
    (n : ℝ) ^ 4 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det +
      (n : ℝ) ^ 5 * M_c3 ^ 2 * M_mix_inv ^ 3 / m_det
  let A_comm : ℝ := (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det
  let C_comm_young : ℝ := (n : ℝ) * (1 / (4 * c_n)) * A_comm ^ 2
  let C_logM_1 : ℝ :=
    2 * (n : ℝ) ^ 4 * M_mix_inv ^ 2 *
      (M_c3 ^ 2 / m_det + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2)
  let C_logM_rem : ℝ :=
    2 * (n : ℝ) ^ 2 * M_mix_inv * M_c4 * (1 / m_det + (n : ℝ) ^ 2 * M_mix_inv ^ 2)
  let C_logM_Minv : ℝ :=
    (n : ℝ) ^ 5 * M_mix_inv ^ 3 * M_c3 ^ 2 + (n : ℝ) ^ 6 * M_mix_inv ^ 4 * M_c3 ^ 2
  let A_logM : ℝ := (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3
  let C_logM_young : ℝ := (n : ℝ) * (1 / (2 * c_n)) * A_logM ^ 2
  let C_f2 : ℝ := M_f2 / m_det
  let C_g2 : ℝ := (n : ℝ) * M_g2 * M_mix_inv ^ 2
  let C_g1_Minv : ℝ :=
    (n : ℝ) ^ 3 * M_g1 * M_mix_inv ^ 2 * M_c3 +
      (n : ℝ) ^ 4 * M_g1 * M_mix_inv ^ 3 * M_c3
  let A_g1 : ℝ := (n : ℝ) * M_g1 * M_mix_inv
  let C_g1_young : ℝ := (n : ℝ) * (1 / (2 * c_n)) * A_g1 ^ 2
  let K₁_const : ℝ :=
    (1 / (2 * c_n * (1 - c_n))) * 8 *
      (M_c3 ^ 2 / m_det ^ 3 + (n : ℝ) ^ 2 * M_c3 ^ 2 * M_mix_inv ^ 2 / m_det)
  let C_tr_abs : ℝ :=
    (n : ℝ) * (1 + c_n) * K₁_const + (2 / (n : ℝ)) * (B_log0 ^ 2 / m_det + B_log1 ^ 2)
  let C_inner : ℝ :=
    C_comm_rem + C_comm_T2 + C_comm_Minv + C_comm_young +
    C_logM_1 + C_logM_rem + C_logM_Minv + C_logM_young +
    C_f2 + C_g2 + C_g1_Minv + C_g1_young + C_tr_abs
  have hC_inner_nn : 0 ≤ C_inner := by
    dsimp only [C_inner, C_comm_rem, C_comm_T2, C_comm_Minv, C_comm_young, A_comm,
      C_logM_1, C_logM_rem, C_logM_Minv, C_logM_young, A_logM, C_f2, C_g2, C_g1_Minv,
      C_g1_young, A_g1, C_tr_abs, K₁_const]
    have hsub : 0 < 1 - c_n := sub_pos.mpr hc_lt
    positivity
  refine ⟨c_n * C_inner, mul_nonneg hc_pos.le hC_inner_nn, ?_⟩
  intro u c T f g x₀ hu hT hc hf hg hc3 hc4 hf1 hf2 hg1 hg2 h_jac h_mae hM_det_pos hM_inv
    hW_pd hW_det_pos hW_diag hW_inv_diag hW_inv_eq hW_le hW_inv_le
  dsimp only
  let i₀ : Fin n := ⟨0, hn⟩
  set w₁₁ : ℝ := otKimMcCannHessian u c T x₀ i₀ i₀
  have hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i := fun i ↦ by
    have hp := hW_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
      (Pi.single i 1 : Fin n → ℝ) ≠ 0)
    rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
  have hw11_pos : 0 < w₁₁ := hWi_pos i₀
  obtain ⟨hW_c2, hM_c2_at, hDT_ev, hd1T_abs, hd1_Cxx, hd1_M, hlogW_abs⟩ :=
    h_jet1 hu hT hc hf hg hc3 hf1 hg1 h_jac h_mae hM_det_pos hM_inv hW_pd hW_det_pos
      hW_diag hW_le
  obtain ⟨htr_d2T, hd2T_eq, hd_Minv_abs, hjet2_bound⟩ :=
    h_jet2 hu hT hc hc4 hM_det_pos hM_inv hW_pd hW_det_pos hW_diag hW_inv_diag hW_inv_eq
      hW_inv_le hW_c2 hM_c2_at hDT_ev hd1T_abs hd1_Cxx hd1_M hlogW_abs
  obtain ⟨hw_inv1, hw_sq_inv, hmono_z⟩ := w11_inv_monomial_bounds' hn hw11_pos hm_det (hW_inv_le i₀)
  have hwn1_le : w₁₁ ^ (n - 1) ≤ 1 + w₁₁ ^ (3 * n - 1) :=
    pow_le_one_add_pow_of_le' hw11_pos.le (by omega)
  let d1W : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
    fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i j) x₀ (eB k)
  let d2W : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
    fderiv ℝ (fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i j)) x₀ (eB k) (eB k)
  let h : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
    Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹ *
      Real.sqrt (otKimMcCannHessian u c T x₀ j j)⁻¹ *
      Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹ * d1W i j k
  have hW_symm_nhds : ∀ i j : Fin n,
      (fun x ↦ otKimMcCannHessian u c T x i j) =ᶠ[𝓝 x₀]
        fun x ↦ otKimMcCannHessian u c T x j i := fun i j ↦ by
    have hgraph_c2 : ContDiffAt ℝ 2 (fun x ↦ (x, T x)) x₀ := contDiffAt_id.prodMk hT
    have hc_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 c (x, T x) :=
      hgraph_c2.continuousAt.eventually ((hc.of_le (by norm_num)).eventually (by norm_num))
    filter_upwards [(hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num),
      hc_ev] with x hux hcx
    rw [otKimMcCannHessian_apply, otKimMcCannHessian_apply,
      hux.isSymmSndFDerivAt (by norm_num) (eB i) (eB j)]
    have hcx_slice : ContDiffAt ℝ 2 (fun z ↦ c (z, T x)) x :=
      hcx.comp x (contDiffAt_id.prodMk contDiffAt_const)
    rw [hcx_slice.isSymmSndFDerivAt (by norm_num) (eB i) (eB j)]
  have hd1W_symm : ∀ i j k : Fin n, d1W i j k = d1W j i k := fun i j k ↦ by
    dsimp only [d1W]; rw [(hW_symm_nhds i j).fderiv_eq]
  have hh_symm : ∀ i j k : Fin n, h i j k = h j i k := fun i j k ↦ by
    dsimp only [h]; rw [hd1W_symm i j k]; ring
  have hsqrt_sq : ∀ i : Fin n,
      (Real.sqrt (otKimMcCannHessian u c T x₀ i i)⁻¹) ^ 2 =
        (otKimMcCannHessian u c T x₀ i i)⁻¹ := fun i ↦
    Real.sq_sqrt (inv_nonneg.mpr (hWi_pos i).le)
  have hlog_pow := korevaar_logarithmic_power_identity
    (otKimMcCannHessian u c T x₀)⁻¹ c_n (hW_c2 i₀ i₀) hw11_pos
  refine ⟨hlog_pow.2.1, Real.exp_pos _, ?_⟩
  have hdiag_V :
      ∑ i : Fin n, ∑ j : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun x ↦ Real.exp (c_n * Real.log (otKimMcCannHessian u c T x i₀ i₀))))
            x₀ (eB i) (eB j) -
        (2 / Real.exp (c_n * Real.log w₁₁)) * ∑ i : Fin n, ∑ j : Fin n,
          (otKimMcCannHessian u c T x₀)⁻¹ i j *
            fderiv ℝ (fun x ↦ Real.exp (c_n * Real.log (otKimMcCannHessian u c T x i₀ i₀)))
              x₀ (eB i) *
            fderiv ℝ (fun x ↦ Real.exp (c_n * Real.log (otKimMcCannHessian u c T x i₀ i₀)))
              x₀ (eB j) =
      c_n * Real.exp (c_n * Real.log w₁₁) *
        (w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i₀ i₀ i) -
          (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2) := by
    rw [hlog_pow.2.2.1]
    congr 1
    have hs1 : ∑ i : Fin n, ∑ j : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x i₀ i₀))) x₀
          (eB i) (eB j) =
        ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (w₁₁⁻¹ * d2W i₀ i₀ i - w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hW_inv_diag i j hji.symm, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hW_inv_eq i, (hlog_pow.2.2.2 i i).2]; ring
    have hs2 : ∑ i : Fin n, ∑ j : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i j *
        fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB i) *
        fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x i₀ i₀)) x₀ (eB j) =
        ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hW_inv_diag i j hji.symm, zero_mul, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hW_inv_eq i, (hlog_pow.2.2.2 i i).1]; ring
    have hhi : ∀ i : Fin n, (h i₀ i₀ i) ^ 2 =
        (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2 := fun i ↦ by
      dsimp only [h]
      rw [mul_pow, mul_pow, mul_pow, hsqrt_sq i₀, hsqrt_sq i]; ring
    rw [hs1, hs2]
    have hrew : (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (w₁₁⁻¹ * d2W i₀ i₀ i - w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2)) -
        c_n * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2 =
        w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i₀ i₀ i) -
          (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have ha : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * (w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2) =
          ∑ i : Fin n, (h i₀ i₀ i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hhi i]; ring
      have hc_sum : ∑ i : Fin n,
            (otKimMcCannHessian u c T x₀ i i)⁻¹ * w₁₁⁻¹ ^ 2 * (d1W i₀ i₀ i) ^ 2 =
          ∑ i : Fin n, (h i₀ i₀ i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (hhi i).symm
      have hb : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * (w₁₁⁻¹ * d2W i₀ i₀ i) =
          w₁₁⁻¹ * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i₀ i₀ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [ha, hc_sum, hb]; ring
    exact hrew
  obtain ⟨hd1_logW, hd2_logW⟩ := fderiv_and_fderiv_fderiv_log_det hW_c2 hW_det_pos
  have hlogW_d2_eq : w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det))
      x₀ (eB i₀) (eB i₀) =
      w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i i i₀) -
        ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 := by
    rw [hd2_logW (eB i₀), mul_sub]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hW_inv_diag i j hji.symm, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hW_inv_eq i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i (fun a _ hai ↦ by
        rw [Finset.sum_eq_zero fun b _ ↦ by
          rw [hW_inv_diag i a hai.symm, zero_mul, zero_mul, zero_mul]])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single j (fun b _ hbj ↦ by
        rw [hW_inv_diag b j hbj, mul_zero, zero_mul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      rw [hW_inv_eq i, hW_inv_eq j]
      dsimp only [h]; rw [mul_pow, mul_pow, mul_pow, hsqrt_sq i, hsqrt_sq j, hsqrt_sq i₀]
      change w₁₁⁻¹ * ((otKimMcCannHessian u c T x₀ i i)⁻¹ * d1W i j i₀ *
        (otKimMcCannHessian u c T x₀ j j)⁻¹ * d1W j i i₀) = _
      rw [hd1W_symm j i i₀]; ring
  have hw_d1_decomp : ∀ k : Fin n, w₁₁⁻¹ * d1W k i₀ i₀ =
      Real.sqrt (otKimMcCannHessian u c T x₀ k k) * h k i₀ i₀ := fun k ↦ by
    dsimp only [h]
    have hmul_sq : Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
        Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹ = 1 := by
      rw [← Real.sqrt_mul (hWi_pos k).le, mul_inv_cancel₀ (hWi_pos k).ne', Real.sqrt_one]
    calc w₁₁⁻¹ * d1W k i₀ i₀
        = 1 * (w₁₁⁻¹ * d1W k i₀ i₀) := (one_mul _).symm
      _ = (Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
            Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹) *
            ((Real.sqrt w₁₁⁻¹ * Real.sqrt w₁₁⁻¹) * d1W k i₀ i₀) := by
          rw [hmul_sq, ← sq, hsqrt_sq i₀]
      _ = Real.sqrt (otKimMcCannHessian u c T x₀ k k) *
            (Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹ *
              Real.sqrt w₁₁⁻¹ * Real.sqrt w₁₁⁻¹ * d1W k i₀ i₀) := by ring
  obtain ⟨hCxx_ev, hmix_ev, _, _⟩ := ot_cost_graph_jet_formulas hc hT
  have hCxx_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ cSlice c T x i j) x₀ := fun i j ↦ by
    have hB := ot_cost_graph_jet_formulas hc hT
    exact (hB.2.2.2 (eB i, 0) (eB j, 0)).1.congr_of_eventuallyEq (hCxx_ev i j)
  have hcomm_diff : ∀ i : Fin n,
      d2W i₀ i₀ i - d2W i i i₀ =
        fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i₀ i₀)) x₀ (eB i) (eB i) -
          fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x i i)) x₀ (eB i₀) (eB i₀) := fun i ↦ by
    have hu_c2 : ∀ p q : Fin n, ContDiffAt ℝ 2
        (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB p) (eB q)) x₀ := fun p q ↦
      ((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
        (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    have hsplit : ∀ p q k : Fin n, d2W p q k =
        fderiv ℝ (fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB p) (eB q))) x₀ (eB k) (eB k) +
          fderiv ℝ (fderiv ℝ (fun x ↦ cSlice c T x p q)) x₀ (eB k) (eB k) := fun p q k ↦ by
      dsimp only [d2W]
      have hev : (fun x ↦ otKimMcCannHessian u c T x p q) =
          fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB p) (eB q) + cSlice c T x p q :=
        funext fun x ↦ otKimMcCannHessian_apply u c T x p q
      rw [hev]
      have hfd1 :
          fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eB p) (eB q) + cSlice c T x p q) =ᶠ[𝓝 x₀]
          fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eB p) (eB q)) x +
            fderiv ℝ (fun y ↦ cSlice c T y p q) x := by
        filter_upwards [((hu_c2 p q).eventually (by norm_num)).mono fun _ hx ↦
            hx.differentiableAt two_ne_zero,
          ((hCxx_c2 p q).eventually (by norm_num)).mono fun _ hx ↦
            hx.differentiableAt two_ne_zero] with _ h1 h2
        exact fderiv_fun_add h1 h2
      rw [hfd1.fderiv_eq, fderiv_fun_add ((hu_c2 p q).hasFDerivAt_fderiv le_rfl).differentiableAt
        ((hCxx_c2 p q).hasFDerivAt_fderiv le_rfl).differentiableAt, add_apply, add_apply]
    rw [hsplit i₀ i₀ i, hsplit i i i₀, fourth_partial_self_comm hu]; ring
  have hD3c_bound : ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖u₁‖ ≤ 1 → ‖u₂‖ ≤ 1 → ‖u₃‖ ≤ 1 →
      |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![u₁, u₂, u₃]| ≤ M_c3 := fun u₁ u₂ u₃ hu₁ hu₂ hu₃ ↦
    abs_iteratedFDeriv_apply_le' hc3 fun m ↦ by
      fin_cases m <;> [exact hu₁; exact hu₂; exact hu₃]
  have hw11_d2T_split : ∀ s : Fin n,
      w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀) =
        fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i₀) x₀ (eB i₀) +
          ∑ k : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s k *
            (Real.sqrt (otKimMcCannHessian u c T x₀ k k) * h k i₀ i₀) := fun s ↦ by
    rw [hd2T_eq s, mul_add, ← mul_assoc, mul_comm w₁₁⁻¹ _, mul_assoc,
      inv_mul_cancel₀ hw11_pos.ne', mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hw_d1_decomp k]; ring
  have hd2T_abs : ∀ s : Fin n,
      |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eB i₀) (eB i₀)| ≤
        (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) +
          M_mix_inv * ∑ k : Fin n, Real.sqrt (otKimMcCannHessian u c T x₀ k k) * |h k i₀ i₀| :=
    fun s ↦ w11_inv_d2T_entry_abs_le hM_inv (hw11_d2T_split s) (hd_Minv_abs s)
  have hcomm_lower := jacobi_commutator_lower hn hm_det hM_mix_inv hM_c3 hM_c4 hc_pos
    hw11_pos rfl hWi_pos hW_le hW_inv_le hCxx_ev hcomm_diff hD3c_bound htr_d2T hd2T_abs hjet2_bound
  have hlogM_lower := jacobi_logM_lower hn hm_det hM_mix_inv hM_c3 hM_c4 hc_pos hw11_pos rfl
    hWi_pos hW_le hW_inv_le hM_det_pos hM_inv hM_c2_at hmix_ev hd1_M hD3c_bound hd2T_abs
    hjet2_bound
  have hf_lower : -C_f2 * (1 + w₁₁ ^ (3 * n - 1)) ≤
      w₁₁⁻¹ * fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀) := by
    have h1 : |fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀)| ≤ M_f2 := by
      simpa using abs_fderiv₂_le_mul_norm_sq' (v := eB i₀) hf2
    have h2 : |w₁₁⁻¹ * fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀)| ≤
        C_f2 * (1 + w₁₁ ^ (3 * n - 1)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hw11_pos)]
      calc w₁₁⁻¹ * |fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀)|
          ≤ w₁₁⁻¹ * M_f2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw11_pos.le)
        _ ≤ ((1 / m_det) * (1 + w₁₁ ^ (3 * n - 1))) * M_f2 :=
            mul_le_mul_of_nonneg_right hw_inv1 hM_f2
        _ = C_f2 * (1 + w₁₁ ^ (3 * n - 1)) := by dsimp only [C_f2]; ring
    linarith only [(abs_le.mp h2).1]
  have hgT_upper := jacobi_gT_upper hn hm_det hM_mix_inv hM_c3 hM_g1 hM_g2 hc_pos hw11_pos hT hg
    hg1 hg2 rfl hWi_pos hW_le hW_inv_le hd1T_abs hd2T_abs
  have hmae_d2 :
      fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det)) x₀ (eB i₀) (eB i₀) =
        fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det)) x₀ (eB i₀) (eB i₀) +
          fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀) -
          fderiv ℝ (fderiv ℝ (fun x ↦ g (T x))) x₀ (eB i₀) (eB i₀) := by
    have hlogM_c2 : ContDiffAt ℝ 2 (fun x ↦ Real.log (-otMixedHessian c x (T x)).det) x₀ := by
      open scoped Matrix.Norms.Operator in
      let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
          cont := by
            simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
              Matrix.coe_ofLinearEquiv, id_eq] using
              (continuous_id : Continuous (fun A : Fin n → Fin n → ℝ ↦ A)).matrixOf }
      exact (Matrix.contDiff_det.contDiffAt.comp x₀ (rowsToMatrix.contDiff.contDiffAt.comp x₀
        (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun s ↦ hM_c2_at i s))).log
          hM_det_pos.ne'
    have hgT_c2 : ContDiffAt ℝ 2 (fun x ↦ g (T x)) x₀ := hg.comp x₀ hT
    have hev1 : fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) =ᶠ[𝓝 x₀]
        fun x ↦ fderiv ℝ (fun y ↦ Real.log (-otMixedHessian c y (T y)).det) x +
          fderiv ℝ f x - fderiv ℝ (fun y ↦ g (T y)) x := by
      filter_upwards [(hlogM_c2.eventually (by norm_num)).mono fun _ hx ↦
          hx.differentiableAt two_ne_zero,
        (hf.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero,
        (hgT_c2.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero]
        with _ h1 h2 h3
      rw [fderiv_fun_sub (h1.fun_add h2) h3, fderiv_fun_add h1 h2]
    rw [fderiv₂_eventuallyEq' h_mae (eB i₀) (eB i₀), hev1.fderiv_eq,
      fderiv_fun_sub ((hlogM_c2.hasFDerivAt_fderiv le_rfl).differentiableAt.fun_add
        (hf.hasFDerivAt_fderiv le_rfl).differentiableAt)
        (hgT_c2.hasFDerivAt_fderiv le_rfl).differentiableAt,
      fderiv_fun_add (hlogM_c2.hasFDerivAt_fderiv le_rfl).differentiableAt
        (hf.hasFDerivAt_fderiv le_rfl).differentiableAt, sub_apply, sub_apply, add_apply, add_apply]
  have hcomm_h := jacobi_comm_h_bound hn hm_det hc_pos hc_lt hw11_pos hu
    hCxx_c2 hd1_Cxx rfl hWi_pos hW_inv_le
  let R_tr : ℝ := Real.sqrt w₁₁⁻¹ * (B_log0 + B_log1 * w₁₁)
  have htr_bound : |∑ k : Fin n, h k k i₀| ≤ R_tr := by
    have hsum_tr : ∑ k : Fin n, h k k i₀ =
        Real.sqrt w₁₁⁻¹ *
          fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀ (eB i₀) := by
      rw [hd1_logW (eB i₀), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hW_inv_diag k j hjk.symm, zero_mul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), hW_inv_eq k]
      dsimp only [h]
      rw [mul_assoc, mul_comm (Real.sqrt (otKimMcCannHessian u c T x₀ k k)⁻¹), ← mul_assoc,
        ← mul_assoc, ← sq, hsqrt_sq k]
      dsimp only [d1W]; ring
    rw [hsum_tr, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hlogW_abs i₀) (Real.sqrt_nonneg _)
  have htr_abs := korevaar_third_order_trace_absorption hn h hh_symm hcomm_h htr_bound
  have hRtr_sq : (1 / (n : ℝ)) * R_tr ^ 2 ≤
      ((2 / (n : ℝ)) * (B_log0 ^ 2 / m_det + B_log1 ^ 2)) * (1 + w₁₁ ^ (3 * n - 1)) := by
    dsimp only [R_tr]
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hw11_pos.le), ← mul_assoc]
    have hsq : (B_log0 + B_log1 * w₁₁) ^ 2 ≤ 2 * (B_log0 ^ 2 + B_log1 ^ 2 * w₁₁ ^ 2) := by
      linarith only [sq_nonneg (B_log0 - B_log1 * w₁₁),
        show (B_log0 + B_log1 * w₁₁) ^ 2 + (B_log0 - B_log1 * w₁₁) ^ 2 =
          2 * (B_log0 ^ 2 + B_log1 ^ 2 * w₁₁ ^ 2) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / (n : ℝ)) * w₁₁⁻¹)
    have heq : (1 / (n : ℝ)) * w₁₁⁻¹ * (2 * (B_log0 ^ 2 + B_log1 ^ 2 * w₁₁ ^ 2)) =
        ((2 / (n : ℝ)) * B_log0 ^ 2) * w₁₁⁻¹ +
          ((2 / (n : ℝ)) * B_log1 ^ 2) * (w₁₁⁻¹ * w₁₁ ^ 2) := by ring
    rw [heq] at hmul
    refine hmul.trans ((affine_poly_le (by positivity) (by positivity) hw_inv1 hw_sq_inv).trans_eq
      ?_)
    ring
  have hinner_ge : -(C_inner * (1 + w₁₁ ^ (3 * n - 1))) ≤
      w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i₀ i₀ i) -
        (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 := by
    have hsum_comm : w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i₀ i₀ i) =
        w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * (d2W i₀ i₀ i - d2W i i i₀)) +
          w₁₁⁻¹ * (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ * d2W i i i₀) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hmae_mul :
        w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det))
          x₀ (eB i₀) (eB i₀) =
        w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det))
            x₀ (eB i₀) (eB i₀) +
          w₁₁⁻¹ * fderiv ℝ (fderiv ℝ f) x₀ (eB i₀) (eB i₀) -
          w₁₁⁻¹ * fderiv ℝ (fderiv ℝ (fun x ↦ g (T x))) x₀ (eB i₀) (eB i₀) := by
      rw [hmae_d2]; ring
    have htr_sub : -(C_tr_abs * (1 + w₁₁ ^ (3 * n - 1))) ≤
        ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
          2 * c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 - (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 := by
      have h1 : -(n : ℝ) * (1 + c_n) * (K₁_const * (1 + w₁₁ ^ (3 * n - 1))) -
            (1 / (n : ℝ)) * R_tr ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, (h i j i₀) ^ 2 -
            2 * c_n * ∑ k : Fin n, (h k i₀ i₀) ^ 2 - (1 + c_n) * ∑ i : Fin n, (h i₀ i₀ i) ^ 2 :=
        htr_abs.2
      have hC_tr_eq : C_tr_abs * (1 + w₁₁ ^ (3 * n - 1)) =
          (n : ℝ) * (1 + c_n) * (K₁_const * (1 + w₁₁ ^ (3 * n - 1))) +
            ((2 / (n : ℝ)) * (B_log0 ^ 2 / m_det + B_log1 ^ 2)) * (1 + w₁₁ ^ (3 * n - 1)) := by
        dsimp only [C_tr_abs]; ring
      linarith only [h1, hRtr_sq, hC_tr_eq]
    have hC_eq : C_inner * (1 + w₁₁ ^ (3 * n - 1)) =
        (C_comm_rem + C_comm_T2 + C_comm_Minv + C_comm_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        (C_logM_1 + C_logM_rem + C_logM_Minv + C_logM_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        C_f2 * (1 + w₁₁ ^ (3 * n - 1)) +
        (C_g2 + C_g1_Minv + C_g1_young) * (1 + w₁₁ ^ (3 * n - 1)) +
        C_tr_abs * (1 + w₁₁ ^ (3 * n - 1)) := by dsimp only [C_inner]; ring
    linarith only [hsum_comm, hlogW_d2_eq, hmae_mul, hcomm_lower, hlogM_lower, hf_lower,
      hgT_upper, htr_sub, hC_eq]
  rw [hdiag_V]
  have hmul := mul_le_mul_of_nonneg_left hinner_ge
    (mul_nonneg hc_pos.le (Real.exp_pos (c_n * Real.log w₁₁)).le)
  refine le_trans (le_of_eq ?_) hmul
  dsimp only [c_n]; ring

end DiagonalJacobi

end TauCeti.PDE
