/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PolynomialDichotomy
public import PaperLib.Analysis.PDE.MongeAmpere.KorevaarEstimate

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Diagonalized Korevaar Jet Bounds and Orthogonal Covariance for Optimal-Transport Monge–Ampère

Orthogonal covariance of `korevaarQuad`, `korevaarCutoff`, `otKimMcCannHessian`, and
`otMixedHessian` under linear isometries
`Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, together with diagonalized
pointwise first- and second-order jet estimates, cutoff elliptic lower
bounds, and `D²T` trace/commutator bounds in coordinates where `otKimMcCannHessian` is diagonal
with maximal eigenvalue in the `(0, 0)` entry.

## Main declarations

* `TauCeti.PDE.korevaarQuad_comp_linearIsometryEquiv`,
  `TauCeti.PDE.korevaarCutoff_comp_linearIsometryEquiv`,
  `TauCeti.PDE.otKimMcCannHessian_comp_linearIsometryEquiv`,
  `TauCeti.PDE.otMixedHessian_comp_linearIsometryEquiv`.
* `TauCeti.PDE.ot_diagonal_first_order_jet`,
  `TauCeti.PDE.ot_diagonal_cutoff_elliptic_lower`,
  `TauCeti.PDE.ot_diagonal_d2T_and_jet2_bounds`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere
open Filter InnerProductSpace Matrix Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Polynomial interpolation, derivative bounds, and orthogonal covariance -/

section OrthogonalCovariance

private lemma pow_le_one_add_pow_of_le {r : ℝ} (hr : 0 ≤ r) {k m : ℕ} (hkm : k ≤ m) :
    r ^ k ≤ 1 + r ^ m := by
  rcases le_or_gt r 1 with hr1 | hr1
  · linarith [pow_le_one₀ hr hr1 (n := k), pow_nonneg hr m]
  · linarith [pow_le_pow_right₀ hr1.le hkm]

private lemma abs_iteratedFDeriv_apply_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {f : E → ℝ} {x : E}
    {m : Fin k → E} {M : ℝ} (hM : ‖iteratedFDeriv ℝ k f x‖ ≤ M) (hm : ∀ i : Fin k, ‖m i‖ ≤ 1) :
    |iteratedFDeriv ℝ k f x m| ≤ M := by
  have hprod : ∏ i : Fin k, ‖m i‖ ≤ 1 :=
    (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (m i)) fun i _ ↦ hm i).trans_eq
      Finset.prod_const_one
  exact ((Real.norm_eq_abs _).symm.le.trans ((iteratedFDeriv ℝ k f x).le_opNorm m)).trans
    ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by rwa [mul_one]))

private lemma abs_fderiv_le_of_norm_iteratedFDeriv_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 1 f x‖ ≤ M) (hv : ‖v‖ ≤ 1) : |fderiv ℝ f x v| ≤ M := by
  rw [show fderiv ℝ f x v = iteratedFDeriv ℝ 1 f x ![v] by simp [iteratedFDeriv_one_apply]]
  exact abs_iteratedFDeriv_apply_le hM fun i ↦ by fin_cases i; simpa using hv

private lemma abs_fderiv₂_le_of_norm_iteratedFDeriv_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x v₁ v₂ : E} {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ f) x v₁ v₂| ≤ M := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    TauCeti.continuousMultilinearCurryFin2_apply]
  exact abs_iteratedFDeriv_apply_le hM fun i ↦ by fin_cases i <;> simpa using ‹_›

private lemma abs_fderiv₂_le_mul_norm_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) :
    |fderiv ℝ (fderiv ℝ f) x v v| ≤ M * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := abs_fderiv₂_le_of_norm_iteratedFDeriv_two hM hunit hunit
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
    calc |fderiv ℝ (fderiv ℝ f) x v v|
        = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * |fderiv ℝ (fderiv ℝ f) x v v|)) := by
            field_simp [hn.ne']
      _ ≤ ‖v‖ ^ 2 * M := hmul
      _ = M * ‖v‖ ^ 2 := mul_comm _ _

private lemma entry_abs_le_of_mulVec_norm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hA : ∀ v : EuclideanSpace ℝ (Fin n), ‖(WithLp.toLp 2 (A *ᵥ v.ofLp))‖ ≤ M * ‖v‖)
    (i j : Fin n) : |A i j| ≤ M := by
  let e_j : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have he_j : ‖e_j‖ = 1 := by simp [e_j, PiLp.norm_single]
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ e_j.ofLp)
  have hcoord : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hwi : w i = A i j := by simp [w, e_j, Matrix.mulVec_single]
  exact (hwi ▸ hcoord).trans ((hA e_j).trans_eq (by rw [he_j, mul_one]))

private lemma third_partial_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y c)) x a b =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y a b) x c ∧
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y a b) x c =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y c b) x a := by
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
  refine ⟨?_, ?_⟩
  · rw [TauCeti.fderiv_fderiv_fderiv_apply hu c a b, hval a b c, h13]
  · rw [hval a b c, hval c b a,
      ← TauCeti.fderiv_fderiv_fderiv_apply hu b c a,
      ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).isSymmSndFDerivAt
        (by norm_num) c a,
      TauCeti.fderiv_fderiv_fderiv_apply hu b a c]

private lemma fderiv_comp_linearIsometryEquiv_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] F) (φ : F → G) (x v : E) :
    fderiv ℝ (φ ∘ L) x v = fderiv ℝ φ (L x) (L v) := by
  have h := congrArg (fun M ↦ M ![v]) (L.toContinuousLinearEquiv.iteratedFDeriv_comp_right φ x 1)
  simpa [iteratedFDeriv_one_apply] using h

private lemma norm_iteratedFDeriv_comp_linearIsometryEquiv_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] F) (φ : F → G) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (φ ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k φ (L x)‖ := by
  have hop : ‖(L.toContinuousLinearEquiv : E →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  calc ‖iteratedFDeriv ℝ k (φ ∘ L.toContinuousLinearEquiv) x‖
      ≤ ‖(L.toContinuousLinearEquiv : E →L[ℝ] F)‖ ^ k * ‖iteratedFDeriv ℝ k φ (L x)‖ :=
        L.toContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le φ x k
    _ ≤ 1 * ‖iteratedFDeriv ℝ k φ (L x)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hop) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k φ (L x)‖ := one_mul _

private lemma linearIsometryEquiv_apply_single_sum {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {O : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ x : EuclideanSpace ℝ (Fin n), (Q x).ofLp = O *ᵥ x.ofLp) (i : Fin n) :
    Q (EuclideanSpace.single i 1) = ∑ a : Fin n, O a i • EuclideanSpace.single a 1 := by
  ext a
  have h1 := congrFun (hQ (EuclideanSpace.single i 1)) a
  rw [show (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i 1 by simp,
    Matrix.mulVec_single_one, Matrix.col_apply] at h1
  simpa [Finset.sum_apply, Pi.single_apply] using h1

/-- Invariance of `korevaarQuad` under any linear isometry equivalence `Q` of `ℝⁿ`. -/
theorem korevaarQuad_comp_linearIsometryEquiv {n : ℕ} (α δ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    korevaarQuad α δ₀ (u ∘ Q) y = korevaarQuad α δ₀ u (Q y) := by
  have hgrad_eq : ∇ (u ∘ Q) y = Q.symm (∇ u (Q y)) := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, fderiv_comp_linearIsometryEquiv_apply Q u y v,
      ← inner_gradient_left, ← Q.inner_map_map (Q.symm (∇ u (Q y))) v, Q.apply_symm_apply]
  rw [korevaarQuad_apply, korevaarQuad_apply, hgrad_eq, Q.symm.norm_map, Q.norm_map]

/-- Invariance of `korevaarCutoff` under any linear isometry equivalence `Q` of `ℝⁿ`. -/
theorem korevaarCutoff_comp_linearIsometryEquiv {n : ℕ} (α δ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    korevaarCutoff α δ₀ (u ∘ Q) y = korevaarCutoff α δ₀ u (Q y) := by
  rw [korevaarCutoff_apply, korevaarCutoff_apply, korevaarQuad_comp_linearIsometryEquiv]

/-- Orthogonal covariance of `otKimMcCannHessian` under simultaneous source-target rotation `Q`. -/
theorem otKimMcCannHessian_comp_linearIsometryEquiv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {O : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ x : EuclideanSpace ℝ (Fin n), (Q x).ofLp = O *ᵥ x.ofLp)
    (y : EuclideanSpace ℝ (Fin n)) :
    otKimMcCannHessian (u ∘ Q) (fun p ↦ c (Q p.1, Q p.2)) (Q.symm ∘ T ∘ Q) y =
      Oᵀ * otKimMcCannHessian u c T (Q y) * O := by
  ext i j
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun a ↦ EuclideanSpace.single a 1
  have hQi := linearIsometryEquiv_apply_single_sum Q hQ i
  have hQj := linearIsometryEquiv_apply_single_sum Q hQ j
  have hu2 : fderiv ℝ (fderiv ℝ (u ∘ Q)) y (e i) (e j) =
      fderiv ℝ (fderiv ℝ u) (Q y) (Q (e i)) (Q (e j)) :=
    Q.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply u y (e i) (e j)
  have hc_fun : (fun z ↦ c (Q z, Q ((Q.symm ∘ T ∘ Q) y))) = (fun x ↦ c (x, T (Q y))) ∘ Q := by
    funext z; simp
  have hc2 : fderiv ℝ (fderiv ℝ (fun z ↦ c (Q z, Q ((Q.symm ∘ T ∘ Q) y)))) y (e i) (e j) =
      fderiv ℝ (fderiv ℝ (fun x ↦ c (x, T (Q y)))) (Q y) (Q (e i)) (Q (e j)) := by
    rw [hc_fun]
    exact Q.toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply _ y (e i) (e j)
  have hlhs : otKimMcCannHessian (u ∘ Q) (fun p ↦ c (Q p.1, Q p.2)) (Q.symm ∘ T ∘ Q) y i j =
      ∑ a : Fin n, ∑ b : Fin n, O a i * otKimMcCannHessian u c T (Q y) a b * O b j := by
    rw [otKimMcCannHessian_apply, hu2, hc2, hQi, hQj]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [otKimMcCannHessian_apply]; ring
  have hrhs : (Oᵀ * otKimMcCannHessian u c T (Q y) * O) i j =
      ∑ a : Fin n, ∑ b : Fin n, O a i * otKimMcCannHessian u c T (Q y) a b * O b j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  exact hlhs.trans hrhs.symm

/-- Orthogonal covariance of `otMixedHessian` under simultaneous source-target rotation `Q`. -/
theorem otMixedHessian_comp_linearIsometryEquiv {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {O : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ x : EuclideanSpace ℝ (Fin n), (Q x).ofLp = O *ᵥ x.ofLp)
    {y w : EuclideanSpace ℝ (Fin n)} (hc : ContDiffAt ℝ 2 c (Q y, Q w)) :
    otMixedHessian (fun p ↦ c (Q p.1, Q p.2)) y w =
      Oᵀ * otMixedHessian c (Q y) (Q w) * O := by
  ext i s
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun a ↦ EuclideanSpace.single a 1
  have hQi := linearIsometryEquiv_apply_single_sum Q hQ i
  have hQs := linearIsometryEquiv_apply_single_sum Q hQ s
  let ψ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun a u ↦ fderiv ℝ (fun x ↦ c (x, u)) (Q y) (e a)
  have hinner : ∀ w' : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z ↦ c (Q z, Q w')) y (e i) = ∑ a : Fin n, O a i * ψ a (Q w') := fun w' ↦ by
    have hv := fderiv_comp_linearIsometryEquiv_apply Q (fun x ↦ c (x, Q w')) y (e i)
    change fderiv ℝ ((fun x ↦ c (x, Q w')) ∘ Q) y (e i) = _
    rw [hv, hQi, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hψ_diff : ∀ a : Fin n, DifferentiableAt ℝ (fun w' ↦ ψ a (Q w')) w := fun a ↦ by
    have hslice_ev : ψ a =ᶠ[𝓝 (Q w)] fun u ↦ fderiv ℝ c (Q y, u) (e a, 0) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        ((hc.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt two_ne_zero)]
        with u hu
      have hu' : DifferentiableAt ℝ c (Q y, u) := hu
      have hc_sl := (hu'.hasFDerivAt.comp (Q y) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (Q y) u)).fderiv
      change fderiv ℝ (c ∘ fun x ↦ (x, u)) (Q y) (e a) = _
      simpa using congrArg (fun L ↦ L (e a)) hc_sl
    have h1 : DifferentiableAt ℝ (fun u ↦ fderiv ℝ c (Q y, u) (e a, 0)) (Q w) :=
      (((hc.hasFDerivAt_fderiv le_rfl).comp (Q w)
        (hasFDerivAt_prodMk_right (Q y) (Q w))).clm_apply
          (hasFDerivAt_const _ _)).differentiableAt
    exact (hslice_ev.symm.differentiableAt_iff.mp h1).comp w Q.differentiableAt
  have hterm : ∀ a : Fin n, fderiv ℝ (fun w' ↦ O a i * ψ a (Q w')) w (e s) =
      ∑ b : Fin n, O a i * otMixedHessian c (Q y) (Q w) a b * O b s := fun a ↦ by
    rw [fderiv_const_mul (hψ_diff a), smul_apply, smul_eq_mul]
    have hv := fderiv_comp_linearIsometryEquiv_apply Q (ψ a) w (e s)
    change O a i * fderiv ℝ (ψ a ∘ Q) w (e s) = _
    rw [hv, hQs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul, otMixedHessian_apply]; dsimp only [ψ]; ring
  have hlhs : otMixedHessian (fun p ↦ c (Q p.1, Q p.2)) y w i s =
      ∑ a : Fin n, ∑ b : Fin n, O a i * otMixedHessian c (Q y) (Q w) a b * O b s := by
    rw [otMixedHessian_apply, show (fun w' ↦ fderiv ℝ (fun z ↦ c (Q z, Q w')) y (e i)) =
        fun w' ↦ ∑ a : Fin n, O a i * ψ a (Q w') from funext hinner,
      fderiv_fun_sum (u := Finset.univ) (A := fun a w' ↦ O a i * ψ a (Q w'))
        (fun a _ ↦ (hψ_diff a).const_mul _), sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  have hrhs : (Oᵀ * otMixedHessian c (Q y) (Q w) * O) i s =
      ∑ a : Fin n, ∑ b : Fin n, O a i * otMixedHessian c (Q y) (Q w) a b * O b s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  exact hlhs.trans hrhs.symm

end OrthogonalCovariance

/-! ### Section 2: Pointwise Korevaar estimate in diagonalized coordinates -/

section DiagonalPointwise

open scoped Matrix.Norms.Operator in
private lemma differentiableAt_and_fderiv_matrix_inv_apply {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hdet : 0 < (A x₀).det) :
    (∀ᶠ x in 𝓝 x₀, 0 < (A x).det) ∧
    (∀ i j : Fin n, DifferentiableAt ℝ (fun x ↦ (A x)⁻¹ i j) x₀) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v =
        -∑ a : Fin n, ∑ b : Fin n,
          (A x₀)⁻¹ i a * fderiv ℝ (fun y ↦ A y a b) x₀ v * (A x₀)⁻¹ b j) := by
  classical
  have hdet_pos_ev : ∀ᶠ x in 𝓝 x₀, 0 < (A x).det :=
    (Matrix.differentiable_det.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hA i j).continuousAt)).eventually
      (isOpen_Ioi.mem_nhds hdet)
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hinv_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun x ↦ (A x)⁻¹ i j) x₀ := fun i j ↦ by
    have hev_inv : (fun x ↦ (A x)⁻¹ i j) =ᶠ[𝓝 x₀]
        fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j := by
      filter_upwards [hdet_pos_ev] with x _
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    have hadj := Matrix.differentiableAt_adjugate_apply A x₀
      (fun a b ↦ (hA a b).differentiableAt two_ne_zero) i j
    have hD₀ : HasFDerivAt (fun y a b ↦ A y a b)
        (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun b ↦
          fderiv ℝ (fun y ↦ A y a b) x₀) x₀ :=
      hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_pi.mpr fun b ↦
        ((hA a b).differentiableAt two_ne_zero).hasFDerivAt
    have hdet_d : DifferentiableAt ℝ (fun x ↦ (A x).det) x₀ :=
      ((Matrix.differentiable_det (A x₀)).hasFDerivAt.comp x₀
        (rowsToMatrix.hasFDerivAt.comp x₀ hD₀)).differentiableAt
    exact (hev_inv.symm.differentiableAt_iff).mp ((hdet_d.inv hdet.ne').mul hadj)
  refine ⟨hdet_pos_ev, hinv_diff, fun v i j ↦ ?_⟩
  have hmul_one : ∀ a : Fin n,
      (fun x ↦ ∑ b : Fin n, A x a b * (A x)⁻¹ b j) =ᶠ[𝓝 x₀]
        Function.const _ ((1 : Matrix (Fin n) (Fin n) ℝ) a j) := fun a ↦
    hdet_pos_ev.mono fun x hx ↦ by
      simpa [Matrix.mul_apply] using
        congrArg (fun M ↦ M a j) (Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr hx.ne'))
  have hprod_d : ∀ a : Fin n, ∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
      fderiv ℝ (fun y ↦ A y a b) x₀ v * (A x₀)⁻¹ b j) = 0 := fun a ↦ by
    have h0 : fderiv ℝ (fun x ↦ ∑ b : Fin n, A x a b * (A x)⁻¹ b j) x₀ v = 0 := by
      rw [(hmul_one a).fderiv_eq, fderiv_const]; rfl
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun b x ↦ A x a b * (A x)⁻¹ b j)
      (fun b _ ↦ ((hA a b).differentiableAt two_ne_zero).mul (hinv_diff b j)), sum_apply] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmv := congrArg (fun L ↦ L v)
      (fderiv_fun_mul ((hA a b).differentiableAt two_ne_zero) (hinv_diff b j))
    simp only [add_apply, smul_apply, smul_eq_mul] at hmv; linarith
  have hlin : ∑ a : Fin n, (A x₀)⁻¹ i a *
      (∑ b : Fin n, A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v) =
      fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v := by
    calc ∑ a : Fin n, (A x₀)⁻¹ i a *
            (∑ b : Fin n, A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v)
        = ∑ b : Fin n, ((A x₀)⁻¹ * A x₀) i b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v := by
          simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v := by
          rw [Matrix.nonsing_inv_mul (A x₀) (isUnit_iff_ne_zero.mpr hdet.ne')]
          simp [Matrix.one_apply]
  have hzero_sum : ∑ a : Fin n, (A x₀)⁻¹ i a *
      (∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
        fderiv ℝ (fun y ↦ A y a b) x₀ v * (A x₀)⁻¹ b j)) = 0 := by simp [hprod_d]
  have hsplit : ∑ a : Fin n, (A x₀)⁻¹ i a *
      (∑ b : Fin n, (A x₀ a b * fderiv ℝ (fun x ↦ (A x)⁻¹ b j) x₀ v +
        fderiv ℝ (fun y ↦ A y a b) x₀ v * (A x₀)⁻¹ b j)) =
      fderiv ℝ (fun x ↦ (A x)⁻¹ i j) x₀ v +
        ∑ a : Fin n, ∑ b : Fin n,
          (A x₀)⁻¹ i a * fderiv ℝ (fun y ↦ A y a b) x₀ v * (A x₀)⁻¹ b j := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, hlin]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma w11_inv_monomial_bounds {n : ℕ} (hn : 1 ≤ n) {w m_det : ℝ}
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
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le hw_nn (by omega)) (by positivity)
  have h2 : w⁻¹ * w ^ 2 ≤ 1 + w ^ (3 * n - 1) := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    simpa using pow_le_one_add_pow_of_le hw_nn (k := 1) (m := 3 * n - 1) (by omega)
  refine ⟨h1, h2, fun z hz hzinv ↦ ⟨?_, ?_, ?_⟩⟩
  · calc w⁻¹ * z⁻¹ ≤ (w ^ (n - 1) / m_det) * (w ^ (n - 1) / m_det) :=
          mul_le_mul hwinv hzinv (inv_nonneg.mpr hz.le) (by positivity)
      _ = (1 / m_det ^ 2) * w ^ (2 * n - 2) := by
          rw [div_mul_div_comm, ← pow_add, show n - 1 + (n - 1) = 2 * n - 2 by omega, sq]
          ring
      _ ≤ (1 / m_det ^ 2) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le hw_nn (by omega)) (by positivity)
  · calc w⁻¹ * z⁻¹ * w ^ 2 = z⁻¹ * w := by field_simp [hw.ne']
      _ ≤ (w ^ (n - 1) / m_det) * w := mul_le_mul_of_nonneg_right hzinv hw_nn
      _ = (1 / m_det) * w ^ n := by
          rw [div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel hn, div_eq_mul_inv, mul_comm,
            one_div]
      _ ≤ (1 / m_det) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le hw_nn (by omega)) (by positivity)
  · have hwinv_sq : w⁻¹ ^ 2 ≤ (w ^ (n - 1) / m_det) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hw_nn) hwinv 2
    calc w⁻¹ ^ 2 * z⁻¹ ≤ (w ^ (n - 1) / m_det) ^ 2 * (w ^ (n - 1) / m_det) :=
          mul_le_mul hwinv_sq hzinv (inv_nonneg.mpr hz.le) (by positivity)
      _ = (1 / m_det ^ 3) * w ^ (3 * n - 3) := by
          rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add,
            show (n - 1) * 2 + (n - 1) = 3 * n - 3 by omega]
          ring
      _ ≤ (1 / m_det ^ 3) * (1 + w ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le hw_nn (by omega)) (by positivity)

private abbrev eBasis {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

private abbrev costSliceHess {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x (eBasis i) (eBasis j)

/-- Pointwise diagonalized first-order jet bounds for the optimal-transport map `T`, cost-slice
Hessian, mixed Hessian, and `log det W` from the Monge–Ampère Jacobian and determinant
identities. -/
theorem ot_diagonal_first_order_jet {n : ℕ} (hn : 1 ≤ n)
    {M_mix_inv M_c3 M_f1 M_g1 : ℝ}
    (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3) (hM_f1 : 0 ≤ M_f1) (hM_g1 : 0 ≤ M_g1) :
    ∃ B_log0 ≥ 0, ∃ B_log1 ≥ 0,
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)},
      ContDiffAt ℝ 4 u x₀ → ContDiffAt ℝ 2 T x₀ → ContDiffAt ℝ 4 c (x₀, T x₀) →
      ContDiffAt ℝ 2 f x₀ → ContDiffAt ℝ 2 g (T x₀) →
      ‖iteratedFDeriv ℝ 3 c (x₀, T x₀)‖ ≤ M_c3 →
      ‖iteratedFDeriv ℝ 1 f x₀‖ ≤ M_f1 → ‖iteratedFDeriv ℝ 1 g (T x₀)‖ ≤ M_g1 →
      ((fun x ↦ otKimMcCannHessian u c T x) =ᶠ[𝓝 x₀] fun x ↦ -(otMixedHessian c x (T x)) *
        Matrix.of (fun s j ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single j 1))) →
      ((fun x ↦ Real.log (otKimMcCannHessian u c T x).det) =ᶠ[𝓝 x₀]
        fun x ↦ Real.log (-otMixedHessian c x (T x)).det + f x - g (T x)) →
      0 < (-otMixedHessian c x₀ (T x₀)).det →
      (∀ s i : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s i| ≤ M_mix_inv) →
      (otKimMcCannHessian u c T x₀).PosDef → 0 < (otKimMcCannHessian u c T x₀).det →
      (∀ i j : Fin n, i ≠ j → otKimMcCannHessian u c T x₀ i j = 0) →
      (∀ i : Fin n,
        otKimMcCannHessian u c T x₀ i i ≤ otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ otKimMcCannHessian u c T x i j) x₀) ∧
      (∀ i s : Fin n, ContDiffAt ℝ 2 (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀) ∧
      (∀ s k : Fin n, (fun x ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single k 1)) =ᶠ[𝓝 x₀]
        fun x ↦ ∑ a : Fin n, (-otMixedHessian c x (T x))⁻¹ s a * otKimMcCannHessian u c T x a k) ∧
      (∀ s k : Fin n, |fderiv ℝ (fun y ↦ T y s) x₀ (EuclideanSpace.single k 1)| ≤
        M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ∧
      (∀ i j k : Fin n,
        |fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x₀ (EuclideanSpace.single k 1)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ∧
      (∀ i s k : Fin n,
        |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀ (EuclideanSpace.single k 1)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ∧
      (∀ k : Fin n,
        |fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀
          (EuclideanSpace.single k 1)| ≤
          B_log0 + B_log1 * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) := by
  classical
  refine ⟨(n : ℝ) ^ 2 * M_mix_inv * M_c3 + M_f1, by positivity,
    (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 + (n : ℝ) * M_g1 * M_mix_inv, by positivity, ?_⟩
  intro u c T f g x₀ hu hT hc hf hg hc3 hf1 hg1 h_jac h_mae hM_det_pos hM_inv hW_pd _hW_det_pos
    hW_diag hW_le
  have hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i := fun i ↦ by
    have hp := hW_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
      (Pi.single i 1 : Fin n → ℝ) ≠ 0)
    rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
  have hw11_nn : 0 ≤ otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := (hWi_pos ⟨0, hn⟩).le
  have hinl_norm : ∀ i : Fin n, ‖(eBasis i, (0 : EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    fun i ↦ by simp [eBasis, PiLp.norm_single]
  have hinr_norm : ∀ s : Fin n, ‖((0 : EuclideanSpace ℝ (Fin n)), eBasis s)‖ ≤ 1 :=
    fun s ↦ by simp [eBasis, PiLp.norm_single]
  have he_norm : ∀ i : Fin n, ‖eBasis i‖ ≤ 1 := fun i ↦ by simp [eBasis, PiLp.norm_single]
  obtain ⟨hCxx_ev, hmix_ev, _, hB2_jet⟩ := ot_cost_graph_jet_formulas hc hT
  have hCxx_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ costSliceHess c T x i j) x₀ := fun i j ↦
    (hB2_jet (eBasis i, 0) (eBasis j, 0)).1.congr_of_eventuallyEq (hCxx_ev i j)
  have hW_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ otKimMcCannHessian u c T x i j) x₀ :=
    fun i j ↦ by
      have hu_ij : ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eBasis i) (eBasis j)) x₀ :=
        ((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
          (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
      exact (hu_ij.add (hCxx_c2 i j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ otKimMcCannHessian_apply u c T x i j)
  have hM_c2_at : ∀ i s : Fin n, ContDiffAt ℝ 2 (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀ :=
    fun i s ↦ ((hB2_jet (0, eBasis s) (eBasis i, 0)).1.congr_of_eventuallyEq (hmix_ev i s)).neg
  obtain ⟨hM_det_ev, _, _⟩ := differentiableAt_and_fderiv_matrix_inv_apply
    (A := fun x ↦ -otMixedHessian c x (T x)) hM_c2_at hM_det_pos
  have hDT_ev : ∀ s k : Fin n, (fun x ↦ fderiv ℝ (fun y ↦ T y s) x (eBasis k)) =ᶠ[𝓝 x₀]
      fun x ↦ ∑ a : Fin n, (-otMixedHessian c x (T x))⁻¹ s a * otKimMcCannHessian u c T x a k :=
    fun s k ↦ by
      filter_upwards [hM_det_ev, h_jac] with x hx_det hx_jac
      have hmul := congrArg
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ((-otMixedHessian c x (T x))⁻¹ * A) s k) hx_jac
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx_det.ne'),
        Matrix.one_mul, Matrix.of_apply, Matrix.mul_apply] at hmul
      exact hmul.symm
  have hd1T_abs : ∀ s k : Fin n, |fderiv ℝ (fun y ↦ T y s) x₀ (eBasis k)| ≤
      M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := fun s k ↦ by
    have h0 : fderiv ℝ (fun y ↦ T y s) x₀ (eBasis k) =
        ∑ a : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s a * otKimMcCannHessian u c T x₀ a k :=
      (hDT_ev s k).self_of_nhds
    rw [h0, Finset.sum_eq_single k (fun a _ hak ↦ by rw [hW_diag a k hak, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), abs_mul, abs_of_pos (hWi_pos k)]
    exact mul_le_mul (hM_inv s k) (hW_le k) (hWi_pos k).le hM_mix_inv
  have hjet1_bound : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ∀ k : Fin n,
        |fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂]) x₀ (eBasis k)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ :=
    fun v₁ v₂ hv₁ hv₂ k ↦ by
      have hjet_k : fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂]) x₀ (eBasis k) =
          iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(eBasis k, 0), v₁, v₂] +
            ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eBasis s), v₁, v₂] *
              fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k) := (hB2_jet v₁ v₂).2.1 k
      rw [hjet_k]
      have h1 : |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(eBasis k, 0), v₁, v₂]| ≤ M_c3 :=
        abs_iteratedFDeriv_apply_le hc3 fun m ↦ by
          fin_cases m
          · exact hinl_norm k
          · simpa using hv₁
          · simpa using hv₂
      have h2 : |∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eBasis s), v₁, v₂] *
          fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| ≤
          (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := by
        calc |∑ s : Fin n, _|
            ≤ ∑ s : Fin n, |iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eBasis s), v₁, v₂]| *
                |fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
          _ ≤ ∑ _s : Fin n, M_c3 * (M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul
                (abs_iteratedFDeriv_apply_le hc3 fun m ↦ by
                  fin_cases m
                  · exact hinr_norm s
                  · simpa using hv₁
                  · simpa using hv₂)
                (hd1T_abs s k) (abs_nonneg _) hM_c3
          _ = (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hd1_Cxx : ∀ i j k : Fin n, |fderiv ℝ (fun x ↦ costSliceHess c T x i j) x₀ (eBasis k)| ≤
      M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ :=
    fun i j k ↦ by
      have hfd : fderiv ℝ (fun x ↦ costSliceHess c T x i j) x₀ =
          fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![(eBasis i, 0), (eBasis j, 0)]) x₀ :=
        (hCxx_ev i j).fderiv_eq
      rw [hfd]; exact hjet1_bound _ _ (hinl_norm i) (hinl_norm j) k
  have hd1_M : ∀ i s k : Fin n,
      |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀ (eBasis k)| ≤
        M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ :=
    fun i s k ↦ by
      have hfd : fderiv ℝ (fun x ↦ otMixedHessian c x (T x) i s) x₀ =
          fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![(0, eBasis s), (eBasis i, 0)]) x₀ :=
        (hmix_ev i s).fderiv_eq
      rw [show (fun x ↦ (-otMixedHessian c x (T x)) i s) = fun x ↦ -(otMixedHessian c x (T x) i s)
        from funext fun x ↦ Matrix.neg_apply _ i s, fderiv_fun_neg, neg_apply, hfd, abs_neg]
      exact hjet1_bound _ _ (hinr_norm s) (hinl_norm i) k
  obtain ⟨hd1_logM, _⟩ := fderiv_and_fderiv_fderiv_log_det
    (A := fun x ↦ -otMixedHessian c x (T x)) hM_c2_at hM_det_pos
  refine ⟨hW_c2, hM_c2_at, hDT_ev, hd1T_abs, hd1_Cxx, hd1_M, fun k ↦ ?_⟩
  have hlogM_diff : DifferentiableAt ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det) x₀ := by
    open scoped Matrix.Norms.Operator in
    let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
        cont := by
          simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
            Matrix.coe_ofLinearEquiv, id_eq] using
            (continuous_id : Continuous (fun A : Fin n → Fin n → ℝ ↦ A)).matrixOf }
    exact ((Matrix.contDiff_det.contDiffAt.comp x₀ (rowsToMatrix.contDiff.contDiffAt.comp x₀
      (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun s ↦ hM_c2_at i s))).log
        hM_det_pos.ne').differentiableAt two_ne_zero
  have hf_diff : DifferentiableAt ℝ f x₀ := hf.differentiableAt two_ne_zero
  have hgT_diff : DifferentiableAt ℝ (fun x ↦ g (T x)) x₀ :=
    (hg.differentiableAt two_ne_zero).comp x₀ (hT.differentiableAt two_ne_zero)
  have hmae_k : fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀ (eBasis k) =
      fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det) x₀ (eBasis k) +
        fderiv ℝ f x₀ (eBasis k) - fderiv ℝ (fun x ↦ g (T x)) x₀ (eBasis k) := by
    rw [h_mae.fderiv_eq, fderiv_fun_sub (hlogM_diff.fun_add hf_diff) hgT_diff,
      fderiv_fun_add hlogM_diff hf_diff, sub_apply, add_apply]
  have hlogM_k : |fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det) x₀ (eBasis k)| ≤
      (n : ℝ) ^ 2 * M_mix_inv *
        (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) := by
    rw [hd1_logM (eBasis k)]
    calc |∑ i : Fin n, ∑ s : Fin n, _|
        ≤ ∑ i : Fin n, ∑ s : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ i s| *
            |fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) s i) x₀ (eBasis k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _)))
      _ ≤ ∑ _i : Fin n, ∑ _s : Fin n, M_mix_inv *
            (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦
            mul_le_mul (hM_inv i s) (hd1_M s i k) (abs_nonneg _) hM_mix_inv
      _ = (n : ℝ) ^ 2 * M_mix_inv *
            (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hf_k : |fderiv ℝ f x₀ (eBasis k)| ≤ M_f1 :=
    abs_fderiv_le_of_norm_iteratedFDeriv_one hf1 (he_norm k)
  have hgT_k : |fderiv ℝ (fun x ↦ g (T x)) x₀ (eBasis k)| ≤
      (n : ℝ) * M_g1 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := by
    have hT_vec : fderiv ℝ T x₀ (eBasis k) =
        ∑ s : Fin n, fderiv ℝ (fun y ↦ T y s) x₀ (eBasis k) • eBasis s := by
      ext s
      rw [← DifferentiableAt.fderiv_piLp_apply (hT.differentiableAt two_ne_zero) s (eBasis k)]
      simp [eBasis, Pi.single_apply, Finset.sum_apply]
    change |fderiv ℝ (g ∘ T) x₀ (eBasis k)| ≤ _
    rw [fderiv_comp x₀ (hg.differentiableAt two_ne_zero) (hT.differentiableAt two_ne_zero),
      ContinuousLinearMap.comp_apply, hT_vec, map_sum]
    calc |∑ s : Fin n, _|
        ≤ ∑ s : Fin n, |fderiv ℝ (fun y ↦ T y s) x₀ (eBasis k)| *
            |fderiv ℝ g (T x₀) (eBasis s)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
            rw [map_smul, smul_eq_mul, abs_mul])
      _ ≤ ∑ _s : Fin n,
            (M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) * M_g1 :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul (hd1T_abs s k)
            (abs_fderiv_le_of_norm_iteratedFDeriv_one hg1 (he_norm s)) (abs_nonneg _)
            (mul_nonneg hM_mix_inv hw11_nn)
      _ = (n : ℝ) * M_g1 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hmae_k]
  linarith [(abs_sub (fderiv ℝ (fun x ↦ Real.log (-otMixedHessian c x (T x)).det) x₀ (eBasis k) +
      fderiv ℝ f x₀ (eBasis k)) (fderiv ℝ (fun x ↦ g (T x)) x₀ (eBasis k))).trans
    (add_le_add (abs_add_le _ _) le_rfl)]

/-- Pointwise diagonalized elliptic lower bound on `korevaarQuad 2 δ₀ u` under `w₁₁ ≥ 4 * n * M_c2`
and the gradient bound `‖∇ u x₀‖ ≤ (11 / 10) * δ₀`. -/
theorem ot_diagonal_cutoff_elliptic_lower {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 B_log0 B_log1 : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3)
    (hB_log0 : 0 ≤ B_log0) (hB_log1 : 0 ≤ B_log1) :
    ∃ K_quad ≥ 0,
      ∀ {δ₀ M_c2 : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {x₀ : EuclideanSpace ℝ (Fin n)},
      0 < δ₀ → ContDiffAt ℝ 4 u x₀ → ContDiffAt ℝ 2 T x₀ → ContDiffAt ℝ 4 c (x₀, T x₀) →
      ‖iteratedFDeriv ℝ 2 c (x₀, T x₀)‖ ≤ M_c2 →
      (otKimMcCannHessian u c T x₀).PosDef → 0 < (otKimMcCannHessian u c T x₀).det →
      (∀ i j : Fin n, i ≠ j → otKimMcCannHessian u c T x₀ i j = 0) →
      (∀ i j : Fin n, i ≠ j → (otKimMcCannHessian u c T x₀)⁻¹ i j = 0) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i i = (otKimMcCannHessian u c T x₀ i i)⁻¹) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
        (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (n - 1) / m_det) →
      4 * (n : ℝ) * M_c2 ≤ otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ →
      ‖∇ u x₀‖ ≤ (11 / 10) * δ₀ →
      (∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ otKimMcCannHessian u c T x i j) x₀) →
      (∀ i j k : Fin n,
        |fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x₀ (EuclideanSpace.single k 1)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ k : Fin n,
        |fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀
          (EuclideanSpace.single k 1)| ≤
          B_log0 + B_log1 * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      ContDiffAt ℝ 2 (korevaarQuad 2 δ₀ u) x₀ ∧
      otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ / (2 * δ₀ ^ 2) -
          K_quad * (1 + (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (3 * n - 1)) ≤
        ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (korevaarQuad 2 δ₀ u)) x₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  classical
  let B_R : ℝ := B_log0 + B_log1 + (n : ℝ) * M_c3 / m_det + (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det
  have hBR_nn : 0 ≤ B_R := by dsimp only [B_R]; positivity
  refine ⟨4 * (n : ℝ) / m_det + (242 / 50 : ℝ) * (n : ℝ) * B_R ^ 2 * (1 / m_det + 1),
    by positivity, ?_⟩
  intro δ₀ M_c2 u c T x₀ hδ₀ hu hT hc hc2 hW_pd hW_det_pos hW_diag hW_inv_diag hW_inv_eq
    hW_inv_le hw11_ge hgrad_at hW_c2 hd1_Cxx hlogW_abs
  have hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i := fun i ↦ by
    have hp := hW_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
      (Pi.single i 1 : Fin n → ℝ) ≠ 0)
    rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
  set w₁₁ : ℝ := otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩
  have hw11_pos : 0 < w₁₁ := hWi_pos ⟨0, hn⟩
  obtain ⟨hCxx_ev, _, _, hB2_jet⟩ := ot_cost_graph_jet_formulas hc hT
  have hCxx_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ costSliceHess c T x i j) x₀ := fun i j ↦
    (hB2_jet (eBasis i, 0) (eBasis j, 0)).1.congr_of_eventuallyEq (hCxx_ev i j)
  obtain ⟨hd1_logW, _⟩ := fderiv_and_fderiv_fderiv_log_det hW_c2 hW_det_pos
  let R_third : ℝ := B_R * (1 + w₁₁ ^ n)
  have hR_nn : 0 ≤ R_third := by dsimp only [R_third]; positivity
  have hthird_at : ∀ k : Fin n, |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (eBasis k))) x₀ (eBasis i) (eBasis i)| ≤
      R_third := fun k ↦ by
    have hlogW_diag : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fun y ↦ otKimMcCannHessian u c T y i i) x₀ (eBasis k) =
        fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀ (eBasis k) := by
      rw [hd1_logW (eBasis k)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hW_inv_diag i j hji.symm, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hW_inv_eq i]
    have hsplit_i : ∀ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (eBasis k))) x₀ (eBasis i) (eBasis i) =
          fderiv ℝ (fun y ↦ otKimMcCannHessian u c T y i i) x₀ (eBasis k) -
            fderiv ℝ (fun y ↦ costSliceHess c T y i i) x₀ (eBasis k) := fun i ↦ by
      rw [(third_partial_symm (hu.of_le (by norm_num)) (eBasis i) (eBasis i) (eBasis k)).1]
      have hu_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eBasis i) (eBasis i)) x₀ :=
        (((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
          (by norm_num)).clm_apply contDiffAt_const).clm_apply
            contDiffAt_const).differentiableAt two_ne_zero)
      rw [show (fun y ↦ otKimMcCannHessian u c T y i i) =
          fun y ↦ fderiv ℝ (fderiv ℝ u) y (eBasis i) (eBasis i) + costSliceHess c T y i i from
        funext fun y ↦ otKimMcCannHessian_apply u c T y i i]
      have hd := congrArg (fun L ↦ L (eBasis k))
        (fderiv_fun_add hu_d ((hCxx_c2 i i).differentiableAt two_ne_zero))
      simp only [add_apply] at hd; linarith
    have hC_sum : |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fun y ↦ costSliceHess c T y i i) x₀ (eBasis k)| ≤
        (n : ℝ) * (w₁₁ ^ (n - 1) / m_det) * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := by
      calc |∑ i : Fin n, _|
          ≤ ∑ i : Fin n, |(otKimMcCannHessian u c T x₀ i i)⁻¹| *
              |fderiv ℝ (fun y ↦ costSliceHess c T y i i) x₀ (eBasis k)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
        _ ≤ ∑ _i : Fin n, (w₁₁ ^ (n - 1) / m_det) * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_of_pos (inv_pos.mpr (hWi_pos i))]
              exact mul_le_mul (hW_inv_le i) (hd1_Cxx i i k) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (w₁₁ ^ (n - 1) / m_det) * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [hsplit_i, mul_sub, Finset.sum_sub_distrib, hlogW_diag]
    have hp0 : (1 : ℝ) ≤ 1 + w₁₁ ^ n := by linarith [pow_nonneg hw11_pos.le n]
    have hp1 : w₁₁ ≤ 1 + w₁₁ ^ n := by
      simpa using pow_le_one_add_pow_of_le hw11_pos.le (k := 1) (m := n) hn
    have hpn1 : w₁₁ ^ (n - 1) ≤ 1 + w₁₁ ^ n := pow_le_one_add_pow_of_le hw11_pos.le (Nat.sub_le n 1)
    have hpn : w₁₁ ^ (n - 1) * w₁₁ = w₁₁ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hpn_le : w₁₁ ^ n ≤ 1 + w₁₁ ^ n := by linarith
    have hexp_C : (n : ℝ) * (w₁₁ ^ (n - 1) / m_det) * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) =
        ((n : ℝ) * M_c3 / m_det) * w₁₁ ^ (n - 1) +
          ((n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det) * w₁₁ ^ n := by rw [← hpn]; ring
    refine ((abs_sub _ _).trans (add_le_add (hlogW_abs k) (hC_sum.trans_eq hexp_C))).trans ?_
    dsimp only [R_third, B_R]
    nlinarith [mul_le_mul_of_nonneg_left hp0 hB_log0, mul_le_mul_of_nonneg_left hp1 hB_log1,
      mul_le_mul_of_nonneg_left hpn1 (by positivity : 0 ≤ (n : ℝ) * M_c3 / m_det),
      mul_le_mul_of_nonneg_left hpn_le (by positivity : 0 ≤ (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det)]
  have hC_bound : ∀ i j : Fin n, |costSliceHess c T x₀ i j| ≤ M_c2 := fun i j ↦ by
    have heq : costSliceHess c T x₀ i j =
        iteratedFDeriv ℝ 2 c (x₀, T x₀) ![(eBasis i, 0), (eBasis j, 0)] :=
      (hCxx_ev i j).self_of_nhds
    rw [heq]
    exact abs_iteratedFDeriv_apply_le hc2 fun m ↦ by fin_cases m <;> simp [eBasis, PiLp.norm_single]
  obtain ⟨hquad_c2, hquad_low⟩ := korevaarQuad_elliptic_lower_bound (α := 2) (M := 11 / 10)
    hn hδ₀ hR_nn (hu.of_le (by norm_num)) hW_pd hW_diag
    (fun i j ↦ by linarith [otKimMcCannHessian_apply u c T x₀ i j])
    hC_bound hw11_ge hgrad_at hthird_at
  refine ⟨hquad_c2, ?_⟩
  have hinv_sum : 4 * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
      (4 * (n : ℝ) / m_det) * (1 + w₁₁ ^ (3 * n - 1)) := by
    have hs : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
        (n : ℝ) * (w₁₁ ^ (n - 1) / m_det) :=
      (Finset.sum_le_sum fun i _ ↦ hW_inv_le i).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc 4 * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹
        ≤ 4 * ((n : ℝ) * (w₁₁ ^ (n - 1) / m_det)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = (4 * (n : ℝ) / m_det) * w₁₁ ^ (n - 1) := by ring
      _ ≤ (4 * (n : ℝ) / m_det) * (1 + w₁₁ ^ (3 * n - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_one_add_pow_of_le hw11_pos.le (by omega))
            (by positivity)
  have hR_div : ((121 / 50 : ℝ) * (n : ℝ) * R_third ^ 2) / w₁₁ ≤
      ((242 / 50 : ℝ) * (n : ℝ) * B_R ^ 2 * (1 / m_det + 1)) * (1 + w₁₁ ^ (3 * n - 1)) := by
    have hsq2 : R_third ^ 2 ≤ 2 * B_R ^ 2 * (1 + w₁₁ ^ (2 * n)) := by
      dsimp only [R_third]
      have h1 : (1 + w₁₁ ^ n) ^ 2 ≤ 2 * (1 + w₁₁ ^ (2 * n)) := by
        rw [show w₁₁ ^ (2 * n) = (w₁₁ ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
        nlinarith [sq_nonneg (1 - w₁₁ ^ n)]
      calc (B_R * (1 + w₁₁ ^ n)) ^ 2 = B_R ^ 2 * (1 + w₁₁ ^ n) ^ 2 := mul_pow _ _ 2
        _ ≤ B_R ^ 2 * (2 * (1 + w₁₁ ^ (2 * n))) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 2 * B_R ^ 2 * (1 + w₁₁ ^ (2 * n)) := by ring
    have hdiv_step : (1 + w₁₁ ^ (2 * n)) / w₁₁ ≤
        (1 / m_det + 1) * (1 + w₁₁ ^ (3 * n - 1)) := by
      have hexp : (1 + w₁₁ ^ (2 * n)) / w₁₁ = w₁₁⁻¹ + w₁₁ ^ (2 * n - 1) := by
        rw [add_div, one_div]; congr 1
        rw [show w₁₁ ^ (2 * n) = w₁₁ ^ (2 * n - 1) * w₁₁ by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)],
          mul_div_cancel_right₀ _ hw11_pos.ne']
      rw [hexp]
      linarith [(w11_inv_monomial_bounds hn hw11_pos hm_det (hW_inv_le ⟨0, hn⟩)).1,
        pow_le_one_add_pow_of_le hw11_pos.le (k := 2 * n - 1) (m := 3 * n - 1) (by omega)]
    calc ((121 / 50 : ℝ) * (n : ℝ) * R_third ^ 2) / w₁₁
        ≤ ((121 / 50 : ℝ) * (n : ℝ) * (2 * B_R ^ 2 * (1 + w₁₁ ^ (2 * n)))) / w₁₁ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by positivity)) hw11_pos.le
      _ = ((242 / 50 : ℝ) * (n : ℝ) * B_R ^ 2) * ((1 + w₁₁ ^ (2 * n)) / w₁₁) := by ring
      _ ≤ ((242 / 50 : ℝ) * (n : ℝ) * B_R ^ 2) * ((1 / m_det + 1) * (1 + w₁₁ ^ (3 * n - 1))) :=
          mul_le_mul_of_nonneg_left hdiv_step (by positivity)
      _ = ((242 / 50 : ℝ) * (n : ℝ) * B_R ^ 2 * (1 / m_det + 1)) * (1 + w₁₁ ^ (3 * n - 1)) := by
          ring
  have hgoal : w₁₁ / (2 * δ₀ ^ 2) - 4 * ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ -
      (121 / 50 : ℝ) * (n : ℝ) * R_third ^ 2 / w₁₁ ≤
      ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (korevaarQuad 2 δ₀ u)) x₀ (eBasis i) (eBasis i) := by
    have hlow : w₁₁ / (2 * δ₀ ^ 2) - (2 * (2 : ℝ)) *
        (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹) -
        (2 * (11 / 10 : ℝ) ^ 2 * (n : ℝ) * R_third ^ 2) / w₁₁ ≤
        ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (korevaarQuad 2 δ₀ u)) x₀ (eBasis i) (eBasis i) := hquad_low
    have hnorm1 : (2 * (2 : ℝ)) = 4 := by norm_num
    have hnorm2 : (2 * (11 / 10 : ℝ) ^ 2) = 121 / 50 := by norm_num
    rw [hnorm1, hnorm2] at hlow
    exact hlow
  linarith

private lemma fderiv₂_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : E → F} {x₀ : E} (h : a =ᶠ[𝓝 x₀] b) (v w : E) :
    fderiv ℝ (fderiv ℝ a) x₀ v w = fderiv ℝ (fderiv ℝ b) x₀ v w := by
  have hev : fderiv ℝ a =ᶠ[𝓝 x₀] fderiv ℝ b := h.eventuallyEq_nhds.mono fun _ hx ↦ hx.fderiv_eq
  rw [hev.fderiv_eq]

private lemma fderiv₂_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℝ) (x₀ v w : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ -a x)) x₀ v w = -fderiv ℝ (fderiv ℝ a) x₀ v w := by
  have h1 : fderiv ℝ (fun x ↦ -a x) = fun x ↦ -fderiv ℝ a x := funext fun _ ↦ fderiv_fun_neg
  rw [h1, fderiv_fun_neg, neg_apply, neg_apply]

private lemma fderiv₂_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x₀ : E} (ha : ContDiffAt ℝ 2 a x₀) (hb : ContDiffAt ℝ 2 b x₀) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ a x + b x)) x₀ v w =
      fderiv ℝ (fderiv ℝ a) x₀ v w + fderiv ℝ (fderiv ℝ b) x₀ v w := by
  have hev : fderiv ℝ (fun x ↦ a x + b x) =ᶠ[𝓝 x₀] fun x ↦ fderiv ℝ a x + fderiv ℝ b x := by
    filter_upwards [(ha.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero,
      (hb.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt two_ne_zero] with _ hax hbx
    exact fderiv_fun_add hax hbx
  rw [hev.fderiv_eq, fderiv_fun_add (ha.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hb.hasFDerivAt_fderiv le_rfl).differentiableAt, add_apply, add_apply]

private lemma fderiv₂_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x₀ : E} (ha : ContDiffAt ℝ 2 a x₀) (hb : ContDiffAt ℝ 2 b x₀) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ a x - b x)) x₀ v w =
      fderiv ℝ (fderiv ℝ a) x₀ v w - fderiv ℝ (fderiv ℝ b) x₀ v w := by
  simp only [sub_eq_add_neg]; rw [fderiv₂_add_apply ha hb.neg, fderiv₂_neg_apply]

private lemma fderiv₂_piLp_basis {n : ℕ} {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hT : ContDiffAt ℝ 2 T x₀) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ T) x₀ v v =
      ∑ s : Fin n, fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ v v • eBasis s := by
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
  simp [eBasis, Pi.single_apply, Finset.sum_apply]

/-- Pointwise diagonalized second-order `T`-trace bound, `∂₀² T` decomposition,
`∂₀((-otMixedHessian)⁻¹)` bound, and second-order cost-graph jet remainder estimate. -/
theorem ot_diagonal_d2T_and_jet2_bounds {n : ℕ} (hn : 1 ≤ n)
    {m_det M_mix_inv M_c3 M_c4 B_log0 B_log1 : ℝ}
    (hm_det : 0 < m_det) (hM_mix_inv : 0 ≤ M_mix_inv) (hM_c3 : 0 ≤ M_c3) (hM_c4 : 0 ≤ M_c4)
    (hB_log0 : 0 ≤ B_log0) (hB_log1 : 0 ≤ B_log1) :
    ∃ K_tr2 ≥ 0,
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {x₀ : EuclideanSpace ℝ (Fin n)},
      ContDiffAt ℝ 4 u x₀ → ContDiffAt ℝ 2 T x₀ → ContDiffAt ℝ 4 c (x₀, T x₀) →
      ‖iteratedFDeriv ℝ 4 c (x₀, T x₀)‖ ≤ M_c4 →
      0 < (-otMixedHessian c x₀ (T x₀)).det →
      (∀ s i : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s i| ≤ M_mix_inv) →
      (otKimMcCannHessian u c T x₀).PosDef → 0 < (otKimMcCannHessian u c T x₀).det →
      (∀ i j : Fin n, i ≠ j → otKimMcCannHessian u c T x₀ i j = 0) →
      (∀ i j : Fin n, i ≠ j → (otKimMcCannHessian u c T x₀)⁻¹ i j = 0) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀)⁻¹ i i = (otKimMcCannHessian u c T x₀ i i)⁻¹) →
      (∀ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
        (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (n - 1) / m_det) →
      (∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ otKimMcCannHessian u c T x i j) x₀) →
      (∀ i s : Fin n, ContDiffAt ℝ 2 (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀) →
      (∀ s k : Fin n, (fun x ↦ fderiv ℝ (fun y ↦ T y s) x (EuclideanSpace.single k 1)) =ᶠ[𝓝 x₀]
        fun x ↦ ∑ a : Fin n, (-otMixedHessian c x (T x))⁻¹ s a * otKimMcCannHessian u c T x a k) →
      (∀ s k : Fin n, |fderiv ℝ (fun y ↦ T y s) x₀ (EuclideanSpace.single k 1)| ≤
        M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ i j k : Fin n,
        |fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ c (z, T x))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x₀ (EuclideanSpace.single k 1)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ i s k : Fin n,
        |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x)) i s) x₀ (EuclideanSpace.single k 1)| ≤
          M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ k : Fin n,
        |fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀
          (EuclideanSpace.single k 1)| ≤
          B_log0 + B_log1 * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) →
      (∀ s : Fin n, (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩)⁻¹ *
        |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤
        K_tr2 * (1 + (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ (3 * n - 1))) ∧
      (∀ s : Fin n, fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀
          (EuclideanSpace.single ⟨0, hn⟩ 1) (EuclideanSpace.single ⟨0, hn⟩ 1) =
        fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s ⟨0, hn⟩) x₀
            (EuclideanSpace.single ⟨0, hn⟩ 1) *
          otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩ +
        ∑ k : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s k *
          fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x k ⟨0, hn⟩) x₀
            (EuclideanSpace.single ⟨0, hn⟩ 1)) ∧
      (∀ s : Fin n, |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s ⟨0, hn⟩) x₀
          (EuclideanSpace.single ⟨0, hn⟩ 1)| ≤ (n : ℝ) ^ 2 * M_mix_inv ^ 2 *
        (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩)) ∧
      (∀ v₁ v₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ∀ k : Fin n,
          |fderiv ℝ (fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂])) x₀
              (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
            ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀)
                ![(0, EuclideanSpace.single s 1), v₁, v₂] *
              fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀
                (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
          2 * M_c4 *
            (1 + (n : ℝ) ^ 2 * M_mix_inv ^ 2 *
              (otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩) ^ 2)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 / m_det + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 +
      (n : ℝ) * M_mix_inv * (B_log0 / m_det + B_log1 +
        2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det),
    by positivity, ?_⟩
  intro u c T x₀ hu hT hc hc4 hM_det_pos hM_inv hW_pd hW_det_pos hW_diag hW_inv_diag hW_inv_eq
    hW_inv_le hW_c2 hM_c2_at hDT_ev hd1T_abs hd1_Cxx hd1_M hlogW_abs
  have hWi_pos : ∀ i : Fin n, 0 < otKimMcCannHessian u c T x₀ i i := fun i ↦ by
    have hp := hW_pd.re_dotProduct_pos (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
      (Pi.single i 1 : Fin n → ℝ) ≠ 0)
    rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
  set w₁₁ : ℝ := otKimMcCannHessian u c T x₀ ⟨0, hn⟩ ⟨0, hn⟩
  have hw11_pos : 0 < w₁₁ := hWi_pos ⟨0, hn⟩
  obtain ⟨hw_inv1, _, hmono_z⟩ := w11_inv_monomial_bounds hn hw11_pos hm_det (hW_inv_le ⟨0, hn⟩)
  obtain ⟨_, hinv_diff, hinv_fderiv⟩ := differentiableAt_and_fderiv_matrix_inv_apply
    (A := fun x ↦ -otMixedHessian c x (T x)) hM_c2_at hM_det_pos
  have hd_Minv_abs : ∀ s i k : Fin n,
      |fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i) x₀ (eBasis k)| ≤
        (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := fun s i k ↦ by
    rw [hinv_fderiv (eBasis k) s i, abs_neg]
    calc |∑ a : Fin n, ∑ b : Fin n, _|
        ≤ ∑ a : Fin n, ∑ b : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s a| *
            |fderiv ℝ (fun y ↦ (-otMixedHessian c y (T y)) a b) x₀ (eBasis k)| *
            |(-otMixedHessian c x₀ (T x₀))⁻¹ b i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
              rw [abs_mul, abs_mul]))
      _ ≤ ∑ _a : Fin n, ∑ _b : Fin n,
            M_mix_inv * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) * M_mix_inv :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul (mul_le_mul (hM_inv s a) (hd1_M a b k) (abs_nonneg _) hM_mix_inv)
              (hM_inv b i) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hd2T_eq : ∀ s k : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eBasis k) (eBasis k) =
        fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s k) x₀ (eBasis k) *
          otKimMcCannHessian u c T x₀ k k +
        ∑ a : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s a *
          fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a k) x₀ (eBasis k) := fun s k ↦ by
    let proj_s : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj s).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    have hTs_c2 : ContDiffAt ℝ 2 (fun y ↦ T y s) x₀ := proj_s.contDiff.contDiffAt.comp x₀ hT
    rw [← TauCeti.fderiv_clm_apply_const_apply
      (hTs_c2.hasFDerivAt_fderiv le_rfl).differentiableAt (eBasis k) (eBasis k),
      (hDT_ev s k).fderiv_eq, fderiv_fun_sum (u := Finset.univ)
        (A := fun a x ↦ (-otMixedHessian c x (T x))⁻¹ s a * otKimMcCannHessian u c T x a k)
        (fun a _ ↦ (hinv_diff s a).mul ((hW_c2 a k).differentiableAt two_ne_zero)), sum_apply]
    have hterm : ∀ a : Fin n,
        fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s a * otKimMcCannHessian u c T x a k) x₀
          (eBasis k) =
        fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s a) x₀ (eBasis k) *
          otKimMcCannHessian u c T x₀ a k +
        (-otMixedHessian c x₀ (T x₀))⁻¹ s a *
          fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a k) x₀ (eBasis k) := fun a ↦ by
      have hm := congrArg (fun L ↦ L (eBasis k))
        (fderiv_fun_mul (hinv_diff s a) ((hW_c2 a k).differentiableAt two_ne_zero))
      simp only [add_apply, smul_apply, smul_eq_mul] at hm; linarith
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    exact Finset.sum_eq_single k (fun a _ hak ↦ by rw [hW_diag a k hak, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)
  obtain ⟨hCxx_ev, _, _, hB2_jet⟩ := ot_cost_graph_jet_formulas hc hT
  have hCxx_c2 : ∀ i j : Fin n, ContDiffAt ℝ 2 (fun x ↦ costSliceHess c T x i j) x₀ := fun i j ↦
    (hB2_jet (eBasis i, 0) (eBasis j, 0)).1.congr_of_eventuallyEq (hCxx_ev i j)
  obtain ⟨hd1_logW, _⟩ := fderiv_and_fderiv_fderiv_log_det hW_c2 hW_det_pos
  have htr_d2T : ∀ s : Fin n, w₁₁⁻¹ * |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
      fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eBasis i) (eBasis i)| ≤
      ((n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 / m_det + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 +
        (n : ℝ) * M_mix_inv * (B_log0 / m_det + B_log1 +
          2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det)) *
        (1 + w₁₁ ^ (3 * n - 1)) := fun s ↦ by
    have hsum_split : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eBasis i) (eBasis i) =
        (∑ i : Fin n, fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i) x₀ (eBasis i)) +
        ∑ a : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s a *
          (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
            fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i)) := by
      simp_rw [hd2T_eq s, mul_add, Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, mul_comm _ (fderiv ℝ _ x₀ (eBasis i)), mul_assoc,
            inv_mul_cancel₀ (hWi_pos i).ne', mul_one]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hp1 : w₁₁⁻¹ * |∑ i : Fin n, fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i) x₀
        (eBasis i)| ≤
        ((n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 / m_det + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3) *
          (1 + w₁₁ ^ (3 * n - 1)) := by
      have hs1 : |∑ i : Fin n, fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i) x₀ (eBasis i)| ≤
          (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 * w₁₁ := by
        calc |∑ i : Fin n, _| ≤ ∑ i : Fin n, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n,
                (n : ℝ) ^ 2 * M_mix_inv ^ 2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) :=
              Finset.sum_le_sum fun i _ ↦ hd_Minv_abs s i i
          _ = (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 * w₁₁ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hm := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hw11_pos.le)
      have hm' : w₁₁⁻¹ * |∑ i : Fin n, fderiv ℝ (fun x ↦ (-otMixedHessian c x (T x))⁻¹ s i) x₀
          (eBasis i)| ≤
          (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 * w₁₁⁻¹ + (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 := by
        refine hm.trans_eq ?_
        have hcan : w₁₁⁻¹ * ((n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 * w₁₁) =
            (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 := by field_simp [hw11_pos.ne']
        rw [mul_add, hcan]; ring
      have h1_le : 1 ≤ 1 + w₁₁ ^ (3 * n - 1) := by linarith [pow_nonneg hw11_pos.le (3 * n - 1)]
      have hm1 : (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 * w₁₁⁻¹ ≤
          ((n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3 / m_det) * (1 + w₁₁ ^ (3 * n - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hw_inv1
          (by positivity : 0 ≤ (n : ℝ) ^ 3 * M_mix_inv ^ 2 * M_c3)
        refine hmul.trans_eq ?_; ring
      have hm2 : (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3 ≤
          ((n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3) * (1 + w₁₁ ^ (3 * n - 1)) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1_le
          (by positivity : 0 ≤ (n : ℝ) ^ 4 * M_mix_inv ^ 3 * M_c3)
      rw [add_mul]; linarith
    have ha_inner : ∀ a : Fin n, w₁₁⁻¹ * |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
        fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i)| ≤
        (B_log0 / m_det + B_log1 +
          2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det) *
          (1 + w₁₁ ^ (3 * n - 1)) := fun a ↦ by
      have hcomm_ai : ∀ i : Fin n,
          fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i) =
            fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i) x₀ (eBasis a) +
            (fderiv ℝ (fun x ↦ costSliceHess c T x a i) x₀ (eBasis i) -
              fderiv ℝ (fun x ↦ costSliceHess c T x i i) x₀ (eBasis a)) := fun i ↦ by
        have hu_d : ∀ p q : Fin n, DifferentiableAt ℝ
            (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eBasis p) (eBasis q)) x₀ := fun p q ↦
          (((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
            (by norm_num)).clm_apply contDiffAt_const).clm_apply
              contDiffAt_const).differentiableAt two_ne_zero)
        have hd_ai : fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i) =
            fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eBasis a) (eBasis i)) x₀ (eBasis i) +
            fderiv ℝ (fun x ↦ costSliceHess c T x a i) x₀ (eBasis i) := by
          rw [show (fun x ↦ otKimMcCannHessian u c T x a i) = _ from
            funext fun x ↦ otKimMcCannHessian_apply u c T x a i,
            fderiv_fun_add (hu_d a i) ((hCxx_c2 a i).differentiableAt two_ne_zero), add_apply]
        have hd_ii : fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x i i) x₀ (eBasis a) =
            fderiv ℝ (fun x ↦ fderiv ℝ (fderiv ℝ u) x (eBasis i) (eBasis i)) x₀ (eBasis a) +
            fderiv ℝ (fun x ↦ costSliceHess c T x i i) x₀ (eBasis a) := by
          rw [show (fun x ↦ otKimMcCannHessian u c T x i i) = _ from
            funext fun x ↦ otKimMcCannHessian_apply u c T x i i,
            fderiv_fun_add (hu_d i i) ((hCxx_c2 i i).differentiableAt two_ne_zero), add_apply]
        linarith [(third_partial_symm (hu.of_le (by norm_num)) (eBasis a) (eBasis i) (eBasis i)).2]
      have hlogW_a : ∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fun y ↦ otKimMcCannHessian u c T y i i) x₀ (eBasis a) =
          fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀ (eBasis a) := by
        rw [hd1_logW (eBasis a)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hW_inv_diag i j hji.symm, zero_mul])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), hW_inv_eq i]
      simp_rw [hcomm_ai, mul_add, Finset.sum_add_distrib, hlogW_a]
      have hb_log : w₁₁⁻¹ * |fderiv ℝ (fun x ↦ Real.log (otKimMcCannHessian u c T x).det) x₀
          (eBasis a)| ≤ (B_log0 / m_det + B_log1) * (1 + w₁₁ ^ (3 * n - 1)) := by
        have hm := mul_le_mul_of_nonneg_left (hlogW_abs a) (inv_nonneg.mpr hw11_pos.le)
        rw [mul_add, ← mul_assoc, mul_comm w₁₁⁻¹ B_log1, mul_assoc,
          inv_mul_cancel₀ hw11_pos.ne', mul_one] at hm
        have h1_le : 1 ≤ 1 + w₁₁ ^ (3 * n - 1) := by linarith [pow_nonneg hw11_pos.le (3 * n - 1)]
        have h0 : w₁₁⁻¹ * B_log0 ≤ (B_log0 / m_det) * (1 + w₁₁ ^ (3 * n - 1)) := by
          have hmul := mul_le_mul_of_nonneg_right hw_inv1 hB_log0
          refine hmul.trans_eq ?_; ring
        have h1 : B_log1 ≤ B_log1 * (1 + w₁₁ ^ (3 * n - 1)) := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left h1_le hB_log1
        rw [add_mul]; linarith
      have hb_diff : ∀ i : Fin n, w₁₁⁻¹ * |(otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (fderiv ℝ (fun x ↦ costSliceHess c T x a i) x₀ (eBasis i) -
            fderiv ℝ (fun x ↦ costSliceHess c T x i i) x₀ (eBasis a))| ≤
          (2 * M_c3 / m_det ^ 2 + 2 * (n : ℝ) * M_c3 * M_mix_inv / m_det) *
            (1 + w₁₁ ^ (3 * n - 1)) := fun i ↦ by
        have hd_sub : |fderiv ℝ (fun x ↦ costSliceHess c T x a i) x₀ (eBasis i) -
            fderiv ℝ (fun x ↦ costSliceHess c T x i i) x₀ (eBasis a)| ≤
            2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁) := by
          linarith [(abs_sub _ _).trans (add_le_add (hd1_Cxx a i i) (hd1_Cxx i i a))]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hWi_pos i)), ← mul_assoc]
        have hm := mul_le_mul_of_nonneg_left hd_sub
          (mul_nonneg (inv_nonneg.mpr hw11_pos.le) (inv_nonneg.mpr (hWi_pos i).le))
        rw [show w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹ *
            (2 * (M_c3 + (n : ℝ) * M_c3 * M_mix_inv * w₁₁)) =
            2 * M_c3 * (w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹) +
            2 * (n : ℝ) * M_c3 * M_mix_inv * (otKimMcCannHessian u c T x₀ i i)⁻¹ by
          field_simp [hw11_pos.ne']] at hm
        have hzi := (hmono_z _ (hWi_pos i) (hW_inv_le i)).1
        have hzi_inv : (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
            (1 / m_det) * (1 + w₁₁ ^ (3 * n - 1)) :=
          (hW_inv_le i).trans (by
            rw [div_eq_mul_inv, mul_comm, ← one_div]
            exact mul_le_mul_of_nonneg_left
              (pow_le_one_add_pow_of_le hw11_pos.le (by omega)) (by positivity))
        have hz1 : 2 * M_c3 * (w₁₁⁻¹ * (otKimMcCannHessian u c T x₀ i i)⁻¹) ≤
            (2 * M_c3 / m_det ^ 2) * (1 + w₁₁ ^ (3 * n - 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hzi (by positivity : 0 ≤ 2 * M_c3)
          refine hmul.trans_eq ?_; ring
        have hz2 : 2 * (n : ℝ) * M_c3 * M_mix_inv * (otKimMcCannHessian u c T x₀ i i)⁻¹ ≤
            (2 * (n : ℝ) * M_c3 * M_mix_inv / m_det) * (1 + w₁₁ ^ (3 * n - 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hzi_inv
            (by positivity : 0 ≤ 2 * (n : ℝ) * M_c3 * M_mix_inv)
          refine hmul.trans_eq ?_; ring
        rw [add_mul]; linarith
      have hb_sum : w₁₁⁻¹ * |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          (fderiv ℝ (fun x ↦ costSliceHess c T x a i) x₀ (eBasis i) -
            fderiv ℝ (fun x ↦ costSliceHess c T x i i) x₀ (eBasis a))| ≤
          (2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det) *
            (1 + w₁₁ ^ (3 * n - 1)) := by
        calc w₁₁⁻¹ * |∑ i : Fin n, _|
            ≤ w₁₁⁻¹ * ∑ i : Fin n, |(otKimMcCannHessian u c T x₀ i i)⁻¹ * _| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hw11_pos.le)
          _ = ∑ i : Fin n, w₁₁⁻¹ * |(otKimMcCannHessian u c T x₀ i i)⁻¹ * _| := Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin n, (2 * M_c3 / m_det ^ 2 + 2 * (n : ℝ) * M_c3 * M_mix_inv / m_det) *
                (1 + w₁₁ ^ (3 * n - 1)) := Finset.sum_le_sum fun i _ ↦ hb_diff i
          _ = (2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det) *
                (1 + w₁₁ ^ (3 * n - 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hw11_pos.le)).trans ?_
      rw [mul_add]; linarith
    have hp2 : w₁₁⁻¹ * |∑ a : Fin n, (-otMixedHessian c x₀ (T x₀))⁻¹ s a *
        (∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
          fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i))| ≤
        ((n : ℝ) * M_mix_inv * (B_log0 / m_det + B_log1 +
          2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det)) *
          (1 + w₁₁ ^ (3 * n - 1)) := by
      calc w₁₁⁻¹ * |∑ a : Fin n, _|
          ≤ w₁₁⁻¹ * ∑ a : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s a| *
              |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
                fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))) (inv_nonneg.mpr hw11_pos.le)
        _ = ∑ a : Fin n, |(-otMixedHessian c x₀ (T x₀))⁻¹ s a| *
              (w₁₁⁻¹ * |∑ i : Fin n, (otKimMcCannHessian u c T x₀ i i)⁻¹ *
                fderiv ℝ (fun x ↦ otKimMcCannHessian u c T x a i) x₀ (eBasis i)|) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ _a : Fin n, M_mix_inv * ((B_log0 / m_det + B_log1 +
              2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det) *
              (1 + w₁₁ ^ (3 * n - 1))) :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul (hM_inv s a) (ha_inner a) (by positivity) hM_mix_inv
        _ = ((n : ℝ) * M_mix_inv * (B_log0 / m_det + B_log1 +
              2 * (n : ℝ) * M_c3 / m_det ^ 2 + 2 * (n : ℝ) ^ 2 * M_c3 * M_mix_inv / m_det)) *
              (1 + w₁₁ ^ (3 * n - 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_split]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hw11_pos.le)).trans ?_
    rw [mul_add]; linarith
  refine ⟨htr_d2T, fun s ↦ hd2T_eq s ⟨0, hn⟩, fun s ↦ hd_Minv_abs s ⟨0, hn⟩ ⟨0, hn⟩,
    fun v₁ v₂ hv₁ hv₂ k ↦ ?_⟩
  have hjet2 : fderiv ℝ (fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 c (x, T x) ![v₁, v₂])) x₀
      (eBasis k) (eBasis k) =
      iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (eBasis k, 0), v₁, v₂] +
        2 * ∑ s : Fin n, iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (0, eBasis s), v₁, v₂] *
          fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k) +
        ∑ s : Fin n, ∑ p : Fin n,
          iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(0, eBasis p), (0, eBasis s), v₁, v₂] *
            fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k) * fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k) +
        ∑ s : Fin n, iteratedFDeriv ℝ 3 c (x₀, T x₀) ![(0, eBasis s), v₁, v₂] *
          fderiv ℝ (fderiv ℝ (fun y ↦ T y s)) x₀ (eBasis k) (eBasis k) :=
    (hB2_jet v₁ v₂).2.2 k
  rw [hjet2, add_sub_cancel_right]
  have hinl : ∀ i : Fin n, ‖(eBasis i, (0 : EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
    fun i ↦ by simp [eBasis, PiLp.norm_single]
  have hinr : ∀ s : Fin n, ‖((0 : EuclideanSpace ℝ (Fin n)), eBasis s)‖ ≤ 1 :=
    fun s ↦ by simp [eBasis, PiLp.norm_single]
  have hq0 : |iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (eBasis k, 0), v₁, v₂]| ≤ M_c4 :=
    abs_iteratedFDeriv_apply_le hc4 fun m ↦ by
      fin_cases m
      · exact hinl k
      · exact hinl k
      · simpa using hv₁
      · simpa using hv₂
  have hq1 : |∑ s : Fin n, iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (0, eBasis s), v₁, v₂] *
      fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| ≤ (n : ℝ) * M_c4 * M_mix_inv * w₁₁ := by
    calc |∑ s : Fin n, _|
        ≤ ∑ s : Fin n, |iteratedFDeriv ℝ 4 c (x₀, T x₀) _| *
            |fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
      _ ≤ ∑ _s : Fin n, M_c4 * (M_mix_inv * w₁₁) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul
            (abs_iteratedFDeriv_apply_le hc4 fun m ↦ by
              fin_cases m
              · exact hinl k
              · exact hinr s
              · simpa using hv₁
              · simpa using hv₂)
            (hd1T_abs s k) (abs_nonneg _) hM_c4
      _ = (n : ℝ) * M_c4 * M_mix_inv * w₁₁ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hq2 : |∑ s : Fin n, ∑ p : Fin n,
      iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(0, eBasis p), (0, eBasis s), v₁, v₂] *
        fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k) * fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| ≤
      (n : ℝ) ^ 2 * M_c4 * M_mix_inv ^ 2 * w₁₁ ^ 2 := by
    calc |∑ s : Fin n, ∑ p : Fin n, _|
        ≤ ∑ s : Fin n, ∑ p : Fin n, |iteratedFDeriv ℝ 4 c (x₀, T x₀) _| *
            |fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k)| *
            |fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
              rw [abs_mul, abs_mul]))
      _ ≤ ∑ _s : Fin n, ∑ _p : Fin n, M_c4 * (M_mix_inv * w₁₁) * (M_mix_inv * w₁₁) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun p _ ↦ mul_le_mul
            (mul_le_mul (abs_iteratedFDeriv_apply_le hc4 fun m ↦ by
              fin_cases m
              · exact hinr p
              · exact hinr s
              · simpa using hv₁
              · simpa using hv₂)
              (hd1T_abs p k) (abs_nonneg _) hM_c4)
            (hd1T_abs s k) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * M_c4 * M_mix_inv ^ 2 * w₁₁ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htri : |iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (eBasis k, 0), v₁, v₂] +
      2 * ∑ s : Fin n, iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (0, eBasis s), v₁, v₂] *
        fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k) +
      ∑ s : Fin n, ∑ p : Fin n,
        iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(0, eBasis p), (0, eBasis s), v₁, v₂] *
          fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k) * fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| ≤
      M_c4 * (1 + (n : ℝ) * M_mix_inv * w₁₁) ^ 2 := by
    have ha : |iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (eBasis k, 0), v₁, v₂] +
        2 * ∑ s : Fin n, iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (0, eBasis s), v₁, v₂] *
          fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k) +
        ∑ s : Fin n, ∑ p : Fin n,
          iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(0, eBasis p), (0, eBasis s), v₁, v₂] *
            fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k) * fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| ≤
        |iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (eBasis k, 0), v₁, v₂]| +
        |2 * ∑ s : Fin n, iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(eBasis k, 0), (0, eBasis s), v₁, v₂] *
          fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| +
        |∑ s : Fin n, ∑ p : Fin n,
          iteratedFDeriv ℝ 4 c (x₀, T x₀) ![(0, eBasis p), (0, eBasis s), v₁, v₂] *
            fderiv ℝ (fun x ↦ T x p) x₀ (eBasis k) * fderiv ℝ (fun x ↦ T x s) x₀ (eBasis k)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha; nlinarith
  exact htri.trans (by nlinarith [sq_nonneg (1 - (n : ℝ) * M_mix_inv * w₁₁)])

end DiagonalPointwise

end TauCeti.PDE
