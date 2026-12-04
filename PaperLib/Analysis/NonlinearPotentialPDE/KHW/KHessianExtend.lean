/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCone

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral

/-!
# Global Smooth $k$-Admissible Extension

Extends a $C^4$ $k$-admissible function $v$ on an open set $U$ with $\overline{U}$ compact,
$\overline{U} \subseteq D \cap B(x_0, R_0)$ ($R_0 > 0$), $\mathrm{vol}(\partial U) = 0$, and
$v \ge m$ on $\partial U$ to a global $C^3$ function $W$ on $\mathbb{R}^N$ that is strictly
$k$-admissible on $B(x_0, R_0 + \sigma)$, satisfies $W \le m$ on $\overline{B(x_0, R_0)}$,
$W \ge m - \delta$ on $\partial B(x_0, R_0)$, $W \le v$ on $U$, and controls the
$k$-Hessian integral on every concentric ball $B(x_0, r)$ ($0 < r \le R_0$) up to an arbitrary
tolerance $\eta > 0$.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_global_extension_approx`

## References

* D. A. Labutin (2002), Potential estimates for a class of fully nonlinear elliptic equations,
  Duke Math. J. 111, 1–49.
* L. Caffarelli, L. Nirenberg, and J. Spruck (1985), The Dirichlet problem for nonlinear second
  order elliptic equations, III: Functions of the eigenvalues of the Hessian, Acta Math. 155,
  261–301.
* T. Aubin (1982), Nonlinear Analysis on Manifolds. Monge-Ampère Equations, Springer.
* D. Gilbarg and N. S. Trudinger (2001), Elliptic Partial Differential Equations of Second Order,
  Springer.
-/

noncomputable section

namespace PaperLib.Analysis.NonlinearPotentialPDE.KHW

open Filter Function MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator RealInnerProductSpace

/-! ### 1. Private Helpers for Global Smooth Extension -/

section Helpers

variable {N : ℕ}

private lemma isHermitian_smul_one_ext (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    star_trivial, eq_comm]

private lemma contDiff_norm_sq_sub_ext (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
      fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i (x - x₀)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

private lemma contDiff_kHessianOp_of_contDiff {j n : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ (n + 2 : ℕ) v) :
    ContDiff ℝ (n : ℕ) (fun x ↦ kHessianOp j v x) := by
  have heq : (fun x ↦ kHessianOp j v x) = elemSymmMatrix j ∘ euclidHessian v :=
    funext fun x ↦ kHessianOp_def j v x
  rw [heq]
  have hhess : ContDiff ℝ (n : ℕ) (euclidHessian v) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_hessianMatrix (n := n) isOpen_univ hv.contDiffOn
  exact (contDiff_elemSymmMatrix (r := (n : ℕ)) j).comp hhess

private lemma continuous_kHessianOp_of_contDiff2 {j : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (fun x ↦ kHessianOp j v x) :=
  (contDiff_kHessianOp_of_contDiff (j := j) (n := 0) hv).continuous

private lemma cauchy_schwarz_dot_sq_ext (x x₀ : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ) :
    ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 ≤ ‖x - x₀‖ ^ 2 * (ξ ⬝ᵥ ξ) := by
  let vξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
  have h1 : (x - x₀).ofLp ⬝ᵥ ξ = ⟪x - x₀, vξ⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h2 : ξ ⬝ᵥ ξ = ‖vξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [h1, h2]
  calc ⟪x - x₀, vξ⟫ ^ 2 ≤ (‖x - x₀‖ * ‖vξ‖) ^ 2 := by
          rw [← sq_abs ⟪x - x₀, vξ⟫]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x - x₀) vξ) 2
    _ = ‖x - x₀‖ ^ 2 * ‖vξ‖ ^ 2 := mul_pow _ _ _

private lemma radial_hessian_quad_ext {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x₀ x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ (euclidHessian (fun y ↦ g (‖y - x₀‖ ^ 2)) x *ᵥ ξ) =
      (2 * deriv g (‖x - x₀‖ ^ 2)) * (ξ ⬝ᵥ ξ) +
        (4 * deriv (deriv g) (‖x - x₀‖ ^ 2)) * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
  rw [hessianMatrix_comp_norm_sq x₀ x hg.contDiffAt, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  calc ∑ i : Fin N, ∑ j : Fin N, ξ i * ((x - x₀).ofLp i * (x - x₀).ofLp j * ξ j)
      = (∑ i : Fin N, (x - x₀).ofLp i * ξ i) * (∑ j : Fin N, (x - x₀).ofLp j * ξ j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := (sq _).symm

private lemma extend_sv_bound {k : ℕ} (hkN : k ≤ N)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUcomp : IsCompact (closure U)) (hUsubD : closure U ⊆ D)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x)) :
    ∃ Sv : ℝ, 0 < Sv ∧ ∀ x ∈ closure U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      elemSymmMatrix k (euclidHessian v x + t • 1) ≤ kHessianOp k v x + Sv * t := by
  have hSjv_cont : ∀ j : ℕ, Continuous (fun x ↦ kHessianOp j v x) :=
    fun j ↦ continuous_kHessianOp_of_contDiff2 hv_cd
  have hcont_sum : Continuous (fun x ↦ ∑ j ∈ Finset.range k,
      (Nat.choose (N - j) (k - j) : ℝ) * |kHessianOp j v x|) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hSjv_cont j).abs
  obtain ⟨Ms, hMs⟩ := hUcomp.exists_bound_of_continuousOn hcont_sum.continuousOn
  refine ⟨max Ms 0 + 1, by positivity, fun x hx t ht0 ht1 ↦ ?_⟩
  rw [kw_elemSymm_add_smul_one hkN (euclidHessian v x) t, Finset.sum_range_succ]
  have hlast : (Nat.choose (N - k) (k - k) : ℝ) * t ^ (k - k) *
      elemSymmMatrix k (euclidHessian v x) = kHessianOp k v x := by
    simp [kHessianOp_def]
  rw [hlast, add_comm]
  refine add_le_add le_rfl ?_
  have hsum_le : ∑ m ∈ Finset.range k,
        (Nat.choose (N - m) (k - m) : ℝ) * t ^ (k - m) * elemSymmMatrix m (euclidHessian v x) ≤
      (∑ m ∈ Finset.range k, (Nat.choose (N - m) (k - m) : ℝ) * |kHessianOp m v x|) * t := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    have hpow : t ^ (k - m) ≤ t := by
      calc t ^ (k - m) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 (by omega)
        _ = t := pow_one t
    have hSm_nn : 0 ≤ elemSymmMatrix m (euclidHessian v x) := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x (hUsubD hx))).2 m (by omega) hmk.le
    rw [kHessianOp_def, abs_of_nonneg hSm_nn]
    have hmul : (Nat.choose (N - m) (k - m) : ℝ) * t ^ (k - m) *
          elemSymmMatrix m (euclidHessian v x) ≤
        (Nat.choose (N - m) (k - m) : ℝ) * t * elemSymmMatrix m (euclidHessian v x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hSm_nn
    linarith
  have hMs_x : ∑ m ∈ Finset.range k, (Nat.choose (N - m) (k - m) : ℝ) * |kHessianOp m v x| ≤
      max Ms 0 + 1 := by
    have hb := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hMs x hx)
    linarith [le_max_left Ms 0]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hMs_x ht0)

private lemma extend_lower_barrier_cond {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₁ Rsq δ_b β η_R Cs C_ψ ε γ₀ Λ Smax : ℝ}
    (hδb : 0 < δ_b) (hβ_pos : 0 < β) (hηR_pos : 0 < η_R) (hε_pos : 0 < ε) (hγ₀_pos : 0 < γ₀)
    (hΛ_pos : 0 < Λ) (hRsq_def : Rsq = R₁ ^ 2 + 4 * η_R / β)
    (hCψ_def : C_ψ = β ^ 2 * Cs * (Rsq + 2 * η_R / β)) (hΛδ : C_ψ + β ≤ Λ * δ_b)
    (hβ_pow : Smax + 3 ≤ (Nat.choose N k : ℝ) * β ^ k)
    (hCs_bd : ∀ t : ℝ, deriv (smoothStep η_R) t ≤ Cs)
    (hCs_lo : ∀ t < -η_R, deriv (smoothStep η_R) t = 0)
    (hCs_hi : ∀ t : ℝ, η_R < t → deriv (smoothStep η_R) t = 0)
    {c f Fpow : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_lo : ∀ x, γ₀ ≤ c x) (hc_out : ∀ x, R₁ < ‖x - x₀‖ → c x = γ₀ + Λ)
    (hf_pow : ∀ x, f x ^ k = Fpow x) (hFpow_le : ∀ x, Fpow x ≤ Smax + 3)
    (x : EuclideanSpace ℝ (Fin N)) :
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ -smoothPosPart η_R ((β / 2) * (Rsq - ‖y - x₀‖ ^ 2)) - δ_b
    IsKAdmissibleMatrix k (euclidHessian ψ x + (ε - c x * ψ x) • 1) ∧
    f x ^ k ≤ elemSymmMatrix k (euclidHessian ψ x + (ε - c x * ψ x) • 1) := by
  intro ψ
  let g_ψ : ℝ → ℝ := fun s ↦ -smoothPosPart η_R ((β / 2) * (Rsq - s)) - δ_b
  have hgψ_cd : ContDiff ℝ 2 g_ψ :=
    ((contDiff_smoothPosPart η_R).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg.sub contDiff_const
  have hψ_cd : ContDiff ℝ 2 ψ := hgψ_cd.comp (contDiff_norm_sq_sub_ext 2 x₀)
  have hψ_le_neg : ψ x ≤ -δ_b := by
    dsimp only [ψ]; linarith [smoothPosPart_nonneg hηR_pos ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2))]
  have hgψ_d1 : ∀ s : ℝ, deriv g_ψ s = (β / 2) * smoothStep η_R ((β / 2) * (Rsq - s)) := fun s ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ (β / 2) * (Rsq - t)) ((β / 2) * (-1)) s :=
      ((hasDerivAt_id s).const_sub Rsq).const_mul (β / 2)
    have h2 : HasDerivAt g_ψ
        (-(smoothStep η_R ((β / 2) * (Rsq - s)) * ((β / 2) * (-1)))) s :=
      ((hasDerivAt_smoothPosPart η_R _).comp s haff).neg.sub_const δ_b
    rw [h2.deriv]; ring
  have hgψ_d2 : ∀ s : ℝ, deriv (deriv g_ψ) s =
      -((β / 2) ^ 2 * deriv (smoothStep η_R) ((β / 2) * (Rsq - s))) := fun s ↦ by
    have hfun : deriv g_ψ = fun t ↦ (β / 2) * smoothStep η_R ((β / 2) * (Rsq - t)) :=
      funext hgψ_d1
    rw [hfun]
    have haff : HasDerivAt (fun t : ℝ ↦ (β / 2) * (Rsq - t)) ((β / 2) * (-1)) s :=
      ((hasDerivAt_id s).const_sub Rsq).const_mul (β / 2)
    have hst : HasDerivAt (smoothStep η_R) (deriv (smoothStep η_R) ((β / 2) * (Rsq - s)))
        ((β / 2) * (Rsq - s)) :=
      ((contDiff_smoothStep η_R).differentiable (by simp) _).hasDerivAt
    have h1 : HasDerivAt (fun t ↦ (β / 2) * smoothStep η_R ((β / 2) * (Rsq - t)))
        ((β / 2) * (deriv (smoothStep η_R) ((β / 2) * (Rsq - s)) * ((β / 2) * (-1)))) s :=
      (hst.comp s haff).const_mul (β / 2)
    rw [h1.deriv]; ring
  set Aψ : Matrix (Fin N) (Fin N) ℝ := euclidHessian ψ x + (ε - c x * ψ x) • 1
  have hAψ_ge_β : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ ((Aψ - β • 1) *ᵥ ξ) := fun ξ ↦ by
    have hξnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
    have hAψ_q : ξ ⬝ᵥ ((Aψ - β • 1) *ᵥ ξ) =
        ξ ⬝ᵥ (euclidHessian ψ x *ᵥ ξ) + (ε - c x * ψ x - β) * (ξ ⬝ᵥ ξ) := by
      dsimp only [Aψ]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hAψ_q, show euclidHessian ψ x = euclidHessian (fun y ↦ g_ψ (‖y - x₀‖ ^ 2)) x from rfl,
      radial_hessian_quad_ext hgψ_cd, hgψ_d1, hgψ_d2]
    by_cases hx : ‖x - x₀‖ ≤ R₁
    · have harg_gt : η_R < (β / 2) * (Rsq - ‖x - x₀‖ ^ 2) := by
        have hsq : ‖x - x₀‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        have h1 : (β / 2) * (Rsq - R₁ ^ 2) = 2 * η_R := by
          rw [hRsq_def]; field_simp [hβ_pos.ne']; ring
        have h2 : (β / 2) * (Rsq - R₁ ^ 2) ≤ (β / 2) * (Rsq - ‖x - x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      rw [smoothStep_eq_one_of_le hηR_pos harg_gt.le, hCs_hi _ harg_gt]
      have hcw : 0 ≤ -(c x * ψ x) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ((hc_lo x).trans' hγ₀_pos.le)
          (hψ_le_neg.trans (by linarith)))
      nlinarith
    · push Not at hx
      have hcx : c x = γ₀ + Λ := hc_out x hx
      have hstep_nn : 0 ≤ smoothStep η_R ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) :=
        (smoothStep_mem_Icc η_R _).1
      have hneg_cψ : Λ * δ_b ≤ -c x * ψ x := by rw [hcx]; nlinarith [hγ₀_pos, hΛ_pos, hψ_le_neg]
      have hCs_nn : 0 ≤ Cs := (deriv_smoothStep_nonneg hηR_pos 0).trans (hCs_bd 0)
      have hRsq_nn : 0 ≤ Rsq := by rw [hRsq_def]; positivity
      have hCψ_nn : 0 ≤ C_ψ := by rw [hCψ_def]; positivity
      have h2nd_bd : -(C_ψ * (ξ ⬝ᵥ ξ)) ≤
          4 * -((β / 2) ^ 2 * deriv (smoothStep η_R) ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2))) *
            ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
        by_cases hfar : (β / 2) * (Rsq - ‖x - x₀‖ ^ 2) < -η_R
        · rw [hCs_lo _ hfar]; nlinarith [hCψ_nn, hξnn]
        · push Not at hfar
          have hnsq_le : ‖x - x₀‖ ^ 2 ≤ Rsq + 2 * η_R / β := by
            have h1 : -η_R / (β / 2) ≤ Rsq - ‖x - x₀‖ ^ 2 :=
              (div_le_iff₀' (half_pos hβ_pos)).mpr hfar
            have h2 : -η_R / (β / 2) = -(2 * η_R / β) := by field_simp [hβ_pos.ne']
            linarith
          have hcs := cauchy_schwarz_dot_sq_ext x x₀ ξ
          have hderiv_le : deriv (smoothStep η_R) ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) ≤ Cs :=
            hCs_bd _
          have hderiv_nn : 0 ≤ deriv (smoothStep η_R) ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) :=
            deriv_smoothStep_nonneg hηR_pos _
          have hprod : β ^ 2 * deriv (smoothStep η_R) ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) *
              ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 ≤ C_ψ * (ξ ⬝ᵥ ξ) := by
            calc β ^ 2 * deriv (smoothStep η_R) ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) *
                    ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2
                ≤ β ^ 2 * Cs * (‖x - x₀‖ ^ 2 * (ξ ⬝ᵥ ξ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hderiv_le (sq_nonneg β)) hcs
                    (sq_nonneg _) (by positivity)
              _ ≤ β ^ 2 * Cs * ((Rsq + 2 * η_R / β) * (ξ ⬝ᵥ ξ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnsq_le hξnn)
                    (by positivity)
              _ = C_ψ * (ξ ⬝ᵥ ξ) := by rw [hCψ_def]; ring
          linarith
      have h1st_nn : 0 ≤ 2 * (β / 2 * smoothStep η_R ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2))) *
          (ξ ⬝ᵥ ξ) := by positivity
      have h3 : (C_ψ + β) * (ξ ⬝ᵥ ξ) ≤ (-c x * ψ x) * (ξ ⬝ᵥ ξ) :=
        mul_le_mul_of_nonneg_right (hΛδ.trans hneg_cψ) hξnn
      have h4 : 0 ≤ ε * (ξ ⬝ᵥ ξ) := mul_nonneg hε_pos.le hξnn
      linarith
  have hAψ_eq : Aψ = β • 1 + (Aψ - β • 1) := by abel
  have hdiff_herm : (Aψ - β • 1).IsHermitian :=
    ((isHermitian_hessianMatrix_of_contDiffAt hψ_cd.contDiffAt).add
      (isHermitian_smul_one_ext _)).sub (isHermitian_smul_one_ext β)
  have hres := elemSymmMatrix_le_add_posSemidef hkN
    (isStrictKAdmissibleMatrix_smul_one hkN hβ_pos).isKAdmissibleMatrix hdiff_herm hAψ_ge_β
  rw [← hAψ_eq] at hres
  refine ⟨hres.1, ?_⟩
  have hge := hres.2 k hk1 le_rfl
  rw [elemSymmMatrix_smul_one hkN β] at hge
  rw [hf_pow x]
  exact (hFpow_le x).trans (hβ_pow.trans hge)

private lemma extend_integral_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R_supp R₀ R_star α ε γ₀ η₀_pow ε_pow η Bsum M_star r : ℝ}
    (hRsupp_le : R_supp ≤ R₀) (hR₀_lt_star : R₀ < R_star)
    (hα_pos : 0 < α) (hα1 : α ≤ 1) (hαB : α * Bsum ≤ η / 4)
    (hε_pos : 0 < ε) (hγ₀_pos : 0 < γ₀) (hη₀_pos : 0 < η₀_pow) (hεpow_pos : 0 < ε_pow)
    (hε_pow_le : (Nat.choose N k : ℝ) * ε ^ k ≤ ε_pow)
    (h2η : 2 * η₀_pow * (volume.real (Metric.ball x₀ R₀) + 1) ≤ η / 4)
    (hεv : ε_pow * (volume.real (Metric.ball x₀ R₀) + 1) ≤ η / 4)
    (hrR₀ : r ≤ R₀)
    {v χU c W Wtilde f Fpow : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    (hSkv_cont : Continuous (fun x ↦ kHessianOp k v x))
    (hχU_cont : Continuous χU) (hχU_01 : ∀ x, 0 ≤ χU x ∧ χU x ≤ 1)
    (hχU_one : ∀ x ∈ closure U, χU x = 1)
    (hχU_zero : ∀ x ∉ D ∩ Metric.ball x₀ R_supp, χU x = 0)
    (hχU_outer : (∫ x in Uᶜ, χU x * kHessianOp k v x) ≤ η / 4)
    (hc_on_star : ∀ x ∈ Metric.closedBall x₀ R_star, c x = γ₀)
    (hW_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian W x + (ε - c x * W x) • 1))
    (hW_eq : ∀ x, kHessianRpow k (euclidHessian W x + (ε - c x * W x) • 1) = f x)
    (hW_le0 : ∀ x, W x ≤ 0) (hW_ge : ∀ x, -M_star ≤ W x)
    (hα_def : α = 2 * (ε + γ₀ * M_star))
    (hFpow_def : ∀ x, Fpow x = χU x * kHessianOp k v x + 2 * η₀_pow * χU x +
      (Nat.choose N k : ℝ) * ε ^ k)
    (hFpow_cont : Continuous Fpow) (hf_pow : ∀ x, f x ^ k = Fpow x)
    (hWtilde_cd3 : ContDiff ℝ 3 Wtilde)
    (hWtilde_hess : ∀ x, euclidHessian Wtilde x = euclidHessian W x + α • 1)
    (hWtilde_strict : ∀ x ∈ Metric.ball x₀ R_star,
      IsStrictKAdmKW k (euclidHessian Wtilde x))
    (hW₀_int : ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) *
      (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x) ≤ Bsum) :
    (∫ x in Metric.ball x₀ r, kHessianOp k Wtilde x) ≤
      (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + η := by
  have hsub_R₀ : Metric.ball x₀ r ⊆ Metric.ball x₀ R₀ := Metric.ball_subset_ball hrR₀
  have hsub_star : Metric.ball x₀ r ⊆ Metric.ball x₀ R_star :=
    hsub_R₀.trans (Metric.ball_subset_ball hR₀_lt_star.le)
  have hcont_op : ∀ j : ℕ, Continuous (fun x ↦ kHessianOp j Wtilde x) :=
    fun j ↦ continuous_kHessianOp_of_contDiff2 (hWtilde_cd3.of_le (by norm_num))
  have hint_W : ∀ j : ℕ, IntegrableOn (fun x ↦ kHessianOp j Wtilde x) (Metric.ball x₀ R₀) :=
    fun j ↦ ((hcont_op j).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R₀)).mono_set Metric.ball_subset_closedBall
  have hpt : ∀ x ∈ Metric.ball x₀ r,
      kHessianOp k Wtilde x ≤ Fpow x +
        ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
          kHessianOp j Wtilde x := fun x hx ↦ by
    have hcx : c x = γ₀ := hc_on_star x (Metric.ball_subset_closedBall (hsub_star hx))
    set Aw : Matrix (Fin N) (Fin N) ℝ := euclidHessian W x + (ε - c x * W x) • 1
    set θ : ℝ := α - (ε - c x * W x)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]; rw [hα_def, hcx]
      have h1 : γ₀ * (-M_star) ≤ γ₀ * W x := mul_le_mul_of_nonneg_left (hW_ge x) hγ₀_pos.le
      linarith
    have hθ_le : θ ≤ α := by
      dsimp only [θ]; rw [hcx]
      have h1 : 0 ≤ -(γ₀ * W x) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hγ₀_pos.le (hW_le0 x))
      linarith
    have hsplit : euclidHessian Wtilde x = Aw + θ • 1 := by
      rw [hWtilde_hess x]; dsimp only [Aw, θ]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    have hSk_Aw : elemSymmMatrix k Aw = Fpow x := by
      have hSk_nn : 0 ≤ elemSymmMatrix k Aw :=
        ((isKAdmissibleMatrix_iff k Aw).mp (hW_adm x)).2 k hk1 le_rfl
      have h := congrArg (fun t : ℝ ↦ t ^ k) (hW_eq x)
      rw [kHessianRpow_def, ← Real.rpow_natCast, ← Real.rpow_mul hSk_nn,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, hf_pow x] at h
      exact h
    rw [kHessianOp_def, hsplit, kw_elemSymm_add_smul_one hkN Aw θ, Finset.sum_range_succ]
    have hlast : (Nat.choose (N - k) (k - k) : ℝ) * θ ^ (k - k) *
        elemSymmMatrix k Aw = Fpow x := by simp [hSk_Aw]
    rw [hlast, add_comm]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hSj_le : elemSymmMatrix j Aw ≤ kHessianOp j Wtilde x := by
      by_cases hj0 : j = 0
      · subst hj0; simp [kHessianOp_zero_deg]
      · rw [kHessianOp_def, hsplit]
        exact (elemSymmMatrix_le_add_posSemidef hkN (hW_adm x) (isHermitian_smul_one_ext θ)
          (fun ξ ↦ by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
            exact mul_nonneg hθ_pos.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)))).2
          j (by omega) hjk.le
    have hSj_nn : 0 ≤ elemSymmMatrix j Aw := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · exact ((isKAdmissibleMatrix_iff k Aw).mp (hW_adm x)).2 j (by omega) hjk.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ_pos.le hθ_le _)
      (Nat.cast_nonneg _)) hSj_le hSj_nn (by positivity)
  have hint_Fpow : IntegrableOn Fpow (Metric.ball x₀ r) :=
    (hFpow_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R₀)).mono_set (hsub_R₀.trans Metric.ball_subset_closedBall)
  have hint_err : IntegrableOn (fun x ↦ ∑ j ∈ Finset.range k,
      (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
        kHessianOp j Wtilde x) (Metric.ball x₀ r) :=
    ((continuous_finsetSum (Finset.range k)
      fun j _ ↦ continuous_const.mul (hcont_op j)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R₀)).mono_set (hsub_R₀.trans Metric.ball_subset_closedBall)
  have hstep1 : (∫ x in Metric.ball x₀ r, kHessianOp k Wtilde x) ≤
      (∫ x in Metric.ball x₀ r, Fpow x) +
        ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
          (∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x) := by
    have h1 := setIntegral_mono_on ((hint_W k).mono_set hsub_R₀)
      (hint_Fpow.add hint_err) measurableSet_ball hpt
    change (∫ x in Metric.ball x₀ r, kHessianOp k Wtilde x) ≤
      ∫ x in Metric.ball x₀ r, Fpow x +
        ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
          kHessianOp j Wtilde x at h1
    rw [integral_add hint_Fpow hint_err,
      integral_finsetSum (Finset.range k)
        fun j _ ↦ ((hint_W j).mono_set hsub_R₀).const_mul _] at h1
    simpa only [integral_const_mul] using h1
  have herr_le : ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
      (∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x) ≤ η / 4 := by
    calc ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
            (∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x)
        ≤ ∑ j ∈ Finset.range k, α * ((Nat.choose (N - j) (k - j) : ℝ) *
            (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hpow : α ^ (k - j) ≤ α := by
            calc α ^ (k - j) ≤ α ^ 1 := pow_le_pow_of_le_one hα_pos.le hα1 (by omega)
              _ = α := pow_one α
          have hSj_nn : ∀ x ∈ Metric.ball x₀ R₀, 0 ≤ kHessianOp j Wtilde x := fun x hx ↦ by
            by_cases hj0 : j = 0
            · subst hj0; simp [kHessianOp_zero_deg]
            · rw [kHessianOp_def]
              exact ((isStrictKAdmKW_iff k _).mp
                (hWtilde_strict x (Metric.ball_subset_ball hR₀_lt_star.le hx))).2 j
                (by omega) hjk.le |>.le
          have hint_mono : (∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x) ≤
              ∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x :=
            setIntegral_mono_set (hint_W j)
              ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hSj_nn))
              (Eventually.of_forall hsub_R₀)
          have hint_nn : 0 ≤ ∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x :=
            setIntegral_nonneg measurableSet_ball fun x hx ↦ hSj_nn x (hsub_R₀ hx)
          calc (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
                  (∫ x in Metric.ball x₀ r, kHessianOp j Wtilde x)
              ≤ (Nat.choose (N - j) (k - j) : ℝ) * α ^ (k - j) *
                  (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x) :=
                mul_le_mul_of_nonneg_left hint_mono
                  (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα_pos.le _))
            _ ≤ (Nat.choose (N - j) (k - j) : ℝ) * α *
                  (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
                  (hint_nn.trans hint_mono)
            _ = α * ((Nat.choose (N - j) (k - j) : ℝ) *
                  (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x)) := by ring
      _ = α * ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) *
            (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x) := (Finset.mul_sum _ _ _).symm
      _ ≤ α * Bsum := mul_le_mul_of_nonneg_left hW₀_int hα_pos.le
      _ ≤ η / 4 := hαB
  have hFpow_int_le : (∫ x in Metric.ball x₀ r, Fpow x) ≤
      (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + 3 * η / 4 := by
    have hint1 : IntegrableOn (fun x ↦ χU x * kHessianOp k v x) (Metric.ball x₀ r) :=
      ((hχU_cont.mul hSkv_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R₀)).mono_set (hsub_R₀.trans Metric.ball_subset_closedBall)
    have hint2 : IntegrableOn (fun x ↦ 2 * η₀_pow * χU x + (Nat.choose N k : ℝ) * ε ^ k)
        (Metric.ball x₀ r) :=
      (((continuous_const.mul hχU_cont).add continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R₀)).mono_set (hsub_R₀.trans Metric.ball_subset_closedBall)
    have hfun : Fpow = fun x ↦ (χU x * kHessianOp k v x) +
        (2 * η₀_pow * χU x + (Nat.choose N k : ℝ) * ε ^ k) :=
      funext fun x ↦ by rw [hFpow_def x]; ring
    rw [hfun, integral_add hint1 hint2]
    have hterm2 : (∫ x in Metric.ball x₀ r, (2 * η₀_pow * χU x + (Nat.choose N k : ℝ) * ε ^ k)) ≤
        η / 2 := by
      have hle_const := setIntegral_mono_on hint2 (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball (g := fun _ ↦ 2 * η₀_pow + ε_pow) fun x _ ↦ by
          have h1 : 2 * η₀_pow * χU x ≤ 2 * η₀_pow := by
            have := mul_le_mul_of_nonneg_left (hχU_01 x).2 (by positivity : (0 : ℝ) ≤ 2 * η₀_pow)
            linarith
          linarith [hε_pow_le]
      rw [setIntegral_const, smul_eq_mul] at hle_const
      have hvol_le : volume.real (Metric.ball x₀ r) ≤ volume.real (Metric.ball x₀ R₀) :=
        measureReal_mono hsub_R₀ measure_ball_lt_top.ne
      calc ∫ x in Metric.ball x₀ r, (2 * η₀_pow * χU x + (Nat.choose N k : ℝ) * ε ^ k)
          ≤ volume.real (Metric.ball x₀ r) * (2 * η₀_pow + ε_pow) := hle_const
        _ ≤ (volume.real (Metric.ball x₀ R₀) + 1) * (2 * η₀_pow + ε_pow) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ η / 2 := by linarith
    have hterm1 : (∫ x in Metric.ball x₀ r, χU x * kHessianOp k v x) ≤
        (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + η / 4 := by
      have hdisj : Disjoint (Metric.ball x₀ r ∩ U) (Metric.ball x₀ r ∩ Uᶜ) :=
        Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have hunion : Metric.ball x₀ r = (Metric.ball x₀ r ∩ U) ∪ (Metric.ball x₀ r ∩ Uᶜ) := by
        ext x; simp
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
        (measurableSet_ball.inter hUo.isClosed_compl.measurableSet)
        (hint1.mono_set Set.inter_subset_left) (hint1.mono_set Set.inter_subset_left)]
      have hpart1 : (∫ x in Metric.ball x₀ r ∩ U, χU x * kHessianOp k v x) =
          ∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x :=
        setIntegral_congr_fun (measurableSet_ball.inter hUo.measurableSet) fun x hx ↦ by
          rw [hχU_one x (subset_closure hx.2), one_mul]
      have hint_compl : IntegrableOn (fun x ↦ χU x * kHessianOp k v x) Uᶜ := by
        have hsupp : Integrable (fun x ↦ χU x * kHessianOp k v x) volume := by
          refine (hχU_cont.mul hSkv_cont).integrable_of_hasCompactSupport ?_
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R₀)
            fun x hx ↦ ?_
          by_contra hnot
          apply hx
          have hnotV : x ∉ D ∩ Metric.ball x₀ R_supp := fun h ↦
            hnot (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball hRsupp_le h.2))
          change χU x * kHessianOp k v x = 0
          rw [hχU_zero x hnotV, zero_mul]
        exact hsupp.integrableOn
      have hnn_all : ∀ x, 0 ≤ χU x * kHessianOp k v x := fun x ↦ by
        by_cases hx : x ∈ D ∩ Metric.ball x₀ R_supp
        · rw [kHessianOp_def]
          exact mul_nonneg (hχU_01 x).1
            (((isKAdmissibleMatrix_iff k _).mp (hv_adm x hx.1)).2 k hk1 le_rfl)
        · rw [hχU_zero x hx, zero_mul]
      have hpart2 : (∫ x in Metric.ball x₀ r ∩ Uᶜ, χU x * kHessianOp k v x) ≤
          ∫ x in Uᶜ, χU x * kHessianOp k v x :=
        setIntegral_mono_set hint_compl (Eventually.of_forall hnn_all)
          (Eventually.of_forall Set.inter_subset_right)
      rw [hpart1]; linarith [hχU_outer]
    linarith
  linarith

private lemma extend_local_le_v {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUcomp : IsCompact (closure U))
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ R_star α_max ε γ₀ M_star Mv Sv η₀_pow : ℝ}
    (hR₀_lt_star : R₀ < R_star) (hU_sub_ballR₀ : U ⊆ Metric.ball x₀ R₀)
    (hαmax_pos : 0 < α_max) (hαmax_le1 : α_max ≤ 1)
    (hαmax_sv : α_max ≤ η₀_pow / Sv) (hε_pos : 0 < ε) (hε_le : ε ≤ α_max / 4)
    (hγ₀_pos : 0 < γ₀) (hγ₀_def : γ₀ = α_max / (4 * (M_star + Mv)))
    (hMstar_pos : 0 < M_star) (hMv_pos : 0 < Mv) (hSv_pos : 0 < Sv) (hη₀_pos : 0 < η₀_pow)
    {v χU c W f Fpow : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiff ℝ 2 v) (hv_bdry : ∀ x ∈ frontier U, 0 ≤ v x)
    (hv_le_Mv : ∀ x ∈ closure U, |v x| ≤ Mv)
    (hSv_bd : ∀ x ∈ closure U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      elemSymmMatrix k (euclidHessian v x + t • 1) ≤ kHessianOp k v x + Sv * t)
    (hχU_one : ∀ x ∈ closure U, χU x = 1)
    (hc_lo : ∀ x, γ₀ ≤ c x) (hc_on_star : ∀ x ∈ Metric.closedBall x₀ R_star, c x = γ₀)
    (hW_cd2 : ContDiff ℝ 2 W) (hW_le0 : ∀ x, W x ≤ 0)
    (hW_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian W x + (ε - c x * W x) • 1))
    (hW_eq : ∀ x, kHessianRpow k (euclidHessian W x + (ε - c x * W x) • 1) = f x)
    (hFpow_def : ∀ x, Fpow x = χU x * kHessianOp k v x + 2 * η₀_pow * χU x +
      (Nat.choose N k : ℝ) * ε ^ k)
    (hf_pow : ∀ x, f x ^ k = Fpow x) :
    ∀ x ∈ U, W x ≤ v x := by
  refine local_kHessian_le_on_open hk1 hkN hUo hUcomp (q := fun _ ↦ 0)
    (fun x _ ↦ lt_of_lt_of_le hγ₀_pos (hc_lo x)) hW_cd2 hv_cd
    (fun x hx ↦ (hW_le0 x).trans (hv_bdry x hx))
    (fun x _ ↦ by simpa using hW_adm x) (fun x _ ↦ by simpa using hW_eq x)
    fun x hx hAv_adm ↦ ?_
  have hx_cl : x ∈ closure U := subset_closure hx
  have hx_star : x ∈ Metric.closedBall x₀ R_star :=
    Metric.ball_subset_closedBall
      ((Metric.ball_subset_ball hR₀_lt_star.le) (hU_sub_ballR₀ hx))
  have hcx : c x = γ₀ := hc_on_star x hx_star
  set t : ℝ := ε + γ₀ * Mv
  have ht_nn : 0 ≤ t := by positivity
  have ht_half : t ≤ α_max / 2 := by
    have h2 : γ₀ * Mv ≤ α_max / 4 := by
      rw [hγ₀_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmv : 4 * Mv ≤ 4 * (M_star + Mv) := by linarith only [hMstar_pos]
      have := mul_le_mul_of_nonneg_left hmv hαmax_pos.le
      linarith only [this]
    dsimp only [t]; linarith only [hε_le, h2]
  have ht_le1 : t ≤ 1 := ht_half.trans (by linarith only [hαmax_le1, hαmax_pos])
  have ht_le_Sv : Sv * t ≤ η₀_pow := by
    have h4 : Sv * α_max ≤ η₀_pow := (le_div_iff₀' hSv_pos).mp hαmax_sv
    have h5 : Sv * t ≤ Sv * (α_max / 2) := mul_le_mul_of_nonneg_left ht_half hSv_pos.le
    linarith only [h4, h5, hη₀_pos]
  have hdiff_nn : 0 ≤ t - (ε - c x * v x) := by
    rw [hcx]
    have hv_ge : -Mv ≤ v x := (abs_le.mp (hv_le_Mv x hx_cl)).1
    have hmul : γ₀ * (-Mv) ≤ γ₀ * v x := mul_le_mul_of_nonneg_left hv_ge hγ₀_pos.le
    dsimp only [t]; linarith only [hmul]
  have hAv_adm' : IsKAdmissibleMatrix k (euclidHessian v x + (ε - c x * v x) • 1) := by
    simpa only [add_zero] using hAv_adm
  have hsplit : euclidHessian v x + t • 1 =
      (euclidHessian v x + (ε - c x * v x) • 1) +
        (t - (ε - c x * v x)) • 1 := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hmono := (elemSymmMatrix_le_add_posSemidef hkN hAv_adm' (isHermitian_smul_one_ext _)
    (fun ξ ↦ by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hdiff_nn
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)))).2 k hk1 le_rfl
  rw [← hsplit] at hmono
  have hup := hSv_bd x hx_cl t ht_nn ht_le1
  rw [hf_pow x, hFpow_def x, hχU_one x hx_cl, one_mul, mul_one]
  have hεk_nn : 0 ≤ (Nat.choose N k : ℝ) * ε ^ k := by positivity
  simp only [add_zero]
  linarith only [hmono, hup, ht_le_Sv, hη₀_pos, hεk_nn]

private lemma extend_shift_properties {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin N)}
    {R_supp R₀ R_star τ α ε γ₀ η₀_pow ε_pow η Bsum M_star δ : ℝ}
    (_hR₀_pos : 0 < R₀) (hRsupp_le : R_supp ≤ R₀) (hτ_pos : 0 < τ)
    (hR₀_lt_star : R₀ < R_star) (hRstar_eq : R_star = R₀ + τ)
    (hU_sub_ballR₀ : U ⊆ Metric.ball x₀ R₀)
    (hα_pos : 0 < α) (hα1 : α ≤ 1) (hα_def : α = 2 * (ε + γ₀ * M_star))
    (hαB : α * Bsum ≤ η / 4)
    (hε_pos : 0 < ε) (hγ₀_pos : 0 < γ₀) (hMstar_pos : 0 < M_star)
    (hη₀_pos : 0 < η₀_pow) (hεpow_pos : 0 < ε_pow)
    (hε_pow_le : (Nat.choose N k : ℝ) * ε ^ k ≤ ε_pow)
    (h2η : 2 * η₀_pow * (volume.real (Metric.ball x₀ R₀) + 1) ≤ η / 4)
    (hεv : ε_pow * (volume.real (Metric.ball x₀ R₀) + 1) ≤ η / 4)
    {v χU c W f Fpow : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    (hSkv_cont : Continuous (fun x ↦ kHessianOp k v x))
    (hχU_cont : Continuous χU) (hχU_01 : ∀ x, 0 ≤ χU x ∧ χU x ≤ 1)
    (hχU_one : ∀ x ∈ closure U, χU x = 1)
    (hχU_zero : ∀ x ∉ D ∩ Metric.ball x₀ R_supp, χU x = 0)
    (hχU_outer : (∫ x in Uᶜ, χU x * kHessianOp k v x) ≤ η / 4)
    (hc_on_star : ∀ x ∈ Metric.closedBall x₀ R_star, c x = γ₀)
    (hW_cd3 : ContDiff ℝ 3 W)
    (hW_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian W x + (ε - c x * W x) • 1))
    (hW_eq : ∀ x, kHessianRpow k (euclidHessian W x + (ε - c x * W x) • 1) = f x)
    (hW_le0 : ∀ x, W x ≤ 0) (hW_ge : ∀ x, -M_star ≤ W x)
    (hW_sphere : ∀ x ∈ Metric.sphere x₀ R₀, -δ ≤ W x)
    (hW_le_v : ∀ x ∈ U, W x ≤ v x)
    (hFpow_def : ∀ x, Fpow x = χU x * kHessianOp k v x + 2 * η₀_pow * χU x +
      (Nat.choose N k : ℝ) * ε ^ k)
    (hFpow_cont : Continuous Fpow) (hf_pow : ∀ x, f x ^ k = Fpow x)
    (hBsum_bd : ∀ W₀ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 3 W₀ →
      (∀ x ∈ Metric.ball x₀ R_star, IsKAdmissibleMatrix k (euclidHessian W₀ x)) →
      (∀ x ∈ Metric.ball x₀ R_star, W₀ x ≤ 0) →
      (∀ x ∈ Metric.ball x₀ R_star, -(M_star + R_star ^ 2) ≤ W₀ x) →
      ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) *
        (∫ x in Metric.ball x₀ R₀, kHessianOp j W₀ x) ≤ Bsum) :
    ∃ (σ : ℝ) (Wtilde : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < σ ∧
      ContDiff ℝ 3 Wtilde ∧
      (∀ x ∈ Metric.ball x₀ (R₀ + σ), IsStrictKAdmKW k (euclidHessian Wtilde x)) ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, Wtilde x ≤ 0) ∧
      (∀ x ∈ Metric.sphere x₀ R₀, -δ ≤ Wtilde x) ∧
      (∀ x ∈ U, Wtilde x ≤ v x) ∧
      (∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ x in Metric.ball x₀ r, kHessianOp k Wtilde x) ≤
          (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + η) := by
  let Wtilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ W x + (α / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2)
  have hquad_cd3 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) :=
    contDiff_norm_sq_sub_ext 3 x₀
  have hWtilde_cd3 : ContDiff ℝ 3 Wtilde :=
    hW_cd3.add (contDiff_const.mul (hquad_cd3.sub contDiff_const))
  have hW_cd2 : ContDiff ℝ 2 W := hW_cd3.of_le (by norm_num)
  have hWtilde_hess : ∀ x, euclidHessian Wtilde x = euclidHessian W x + α • 1 := fun x ↦ by
    have hq_hess : euclidHessian (fun y ↦ (α / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x = α • 1 := by
      let gq : ℝ → ℝ := fun s ↦ (α / 2) * (s - R₀ ^ 2)
      have h1 := hessianMatrix_comp_norm_sq (g := gq) x₀ x
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffAt)
      have hd1 : deriv gq = fun _ ↦ α / 2 := funext fun s ↦ by
        have hd : HasDerivAt gq ((α / 2) * 1) s :=
          ((hasDerivAt_id s).sub_const (R₀ ^ 2)).const_mul (α / 2)
        rw [hd.deriv, mul_one]
      have hd2 : deriv (deriv gq) (‖x - x₀‖ ^ 2) = 0 := by rw [hd1, deriv_const]
      rw [hd2, hd1] at h1
      change euclidHessian (fun y ↦ gq (‖y - x₀‖ ^ 2)) x = α • 1
      rw [h1, mul_zero, zero_smul, add_zero, show 2 * (α / 2) = α by ring]
    have h1 : euclidHessian Wtilde x =
        euclidHessian W x + euclidHessian (fun y ↦ (α / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x :=
      hessianMatrix_add_of_contDiffAt (x := x) hW_cd2.contDiffAt
        ((contDiff_const.mul (hquad_cd3.sub contDiff_const)).of_le (by norm_num)).contDiffAt
    rw [h1, hq_hess]
  have hWtilde_strict : ∀ x ∈ Metric.ball x₀ R_star,
      IsStrictKAdmKW k (euclidHessian Wtilde x) := fun x hx ↦ by
    have hcx : c x = γ₀ := hc_on_star x (Metric.ball_subset_closedBall hx)
    set θ : ℝ := α - (ε - c x * W x)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]; rw [hα_def, hcx]
      have h1 : γ₀ * (-M_star) ≤ γ₀ * W x := mul_le_mul_of_nonneg_left (hW_ge x) hγ₀_pos.le
      have h2 : 0 ≤ γ₀ * M_star := mul_nonneg hγ₀_pos.le hMstar_pos.le
      rw [mul_neg] at h1
      linarith only [h1, h2, hε_pos]
    have hsplit : euclidHessian Wtilde x =
        (euclidHessian W x + (ε - c x * W x) • 1) + θ • 1 := by
      rw [hWtilde_hess x]; dsimp only [θ]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsplit]
    exact isStrictKAdmissibleMatrix_add_smul_one hkN (hW_adm x) hθ_pos
  have hW₀_int : ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) *
      (∫ x in Metric.ball x₀ R₀, kHessianOp j Wtilde x) ≤ Bsum := by
    let W₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Wtilde x - (α / 2) * (R_star ^ 2 - R₀ ^ 2)
    have hW₀_hess : ∀ x, euclidHessian W₀ x = euclidHessian Wtilde x := fun x ↦ by
      have h : euclidHessian W₀ x =
          euclidHessian Wtilde x -
            euclidHessian (fun _ : EuclideanSpace ℝ (Fin N) ↦
              (α / 2) * (R_star ^ 2 - R₀ ^ 2)) x :=
        hessianMatrix_sub_of_contDiffAt (x := x) (hWtilde_cd3.of_le (by norm_num)).contDiffAt
          (contDiff_const (c := (α / 2) * (R_star ^ 2 - R₀ ^ 2))).contDiffAt
      rw [h, euclidHessian_const, sub_zero]
    have hW₀_op : ∀ j x, kHessianOp j W₀ x = kHessianOp j Wtilde x := fun j x ↦ by
      simp [kHessianOp_def, hW₀_hess x]
    simp_rw [← hW₀_op]
    refine hBsum_bd W₀ (hWtilde_cd3.sub contDiff_const)
      (fun x hx ↦ by rw [hW₀_hess x]; exact (hWtilde_strict x hx).isKAdmissibleMatrix)
      (fun x hx ↦ by
        have hlt : ‖x - x₀‖ < R_star := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
        have hsq : ‖x - x₀‖ ^ 2 ≤ R_star ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        have hq : (α / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) - (α / 2) * (R_star ^ 2 - R₀ ^ 2) =
            (α / 2) * (‖x - x₀‖ ^ 2 - R_star ^ 2) := by ring
        have hnp : (α / 2) * (‖x - x₀‖ ^ 2 - R_star ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (half_pos hα_pos).le (sub_nonpos.mpr hsq)
        dsimp only [W₀, Wtilde]; linarith only [hW_le0 x, hq, hnp])
      (fun x _ ↦ by
        have hq : (α / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) - (α / 2) * (R_star ^ 2 - R₀ ^ 2) =
            (α / 2) * ‖x - x₀‖ ^ 2 - (α / 2) * R_star ^ 2 := by ring
        have h2 : 0 ≤ (α / 2) * ‖x - x₀‖ ^ 2 := mul_nonneg (half_pos hα_pos).le (sq_nonneg _)
        have h3 : (α / 2) * R_star ^ 2 ≤ R_star ^ 2 := by
          have : α / 2 ≤ 1 := by linarith only [hα1]
          calc (α / 2) * R_star ^ 2 ≤ 1 * R_star ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = R_star ^ 2 := one_mul _
        dsimp only [W₀, Wtilde]; linarith only [hW_ge x, hq, h2, h3])
  refine ⟨τ, Wtilde, hτ_pos, hWtilde_cd3, fun x hx ↦ hWtilde_strict x (hRstar_eq ▸ hx),
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun r _hr hrR₀ ↦ ?_⟩
  · have hnorm : ‖x - x₀‖ ≤ R₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hq : (α / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (half_pos hα_pos).le (sub_nonpos.mpr hsq)
    dsimp only [Wtilde]; linarith only [hW_le0 x, hq]
  · have hnorm : ‖x - x₀‖ = R₀ := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
    dsimp only [Wtilde]; rw [hnorm, sub_self, mul_zero, add_zero]
    exact hW_sphere x hx
  · have hnorm : ‖x - x₀‖ < R₀ := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp (hU_sub_ballR₀ hx)
    have hsq : ‖x - x₀‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2
    have hq : (α / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (half_pos hα_pos).le (sub_nonpos.mpr hsq)
    dsimp only [Wtilde]; linarith only [hW_le_v x hx, hq]
  · exact extend_integral_bound hk1 hkN hUo hRsupp_le hR₀_lt_star hα_pos hα1 hαB
      hε_pos hγ₀_pos hη₀_pos hεpow_pos hε_pow_le h2η hεv hrR₀ hv_adm hSkv_cont hχU_cont
      hχU_01 hχU_one hχU_zero hχU_outer hc_on_star hW_adm hW_eq hW_le0 hW_ge hα_def hFpow_def
      hFpow_cont hf_pow hWtilde_cd3 hWtilde_hess hWtilde_strict hW₀_int

end Helpers

/-! ### 2. Global Smooth $k$-Admissible Extension -/

section GlobalExtension

variable {N : ℕ}

private theorem exists_global_extension_approx_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hDo : IsOpen D)
    (hUcomp : IsCompact (closure U)) (hUsubD : closure U ⊆ D)
    (hfr : volume (frontier U) = 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiff ℝ 4 v)
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    (hv_bdry : ∀ x ∈ frontier U, 0 ≤ v x)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hU_sub : closure U ⊆ Metric.ball x₀ R₀)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (σ : ℝ) (W : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < σ ∧
      ContDiff ℝ 3 W ∧
      (∀ x ∈ Metric.ball x₀ (R₀ + σ), IsStrictKAdmKW k (euclidHessian W x)) ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, W x ≤ 0) ∧
      (∀ x ∈ Metric.sphere x₀ R₀, -δ ≤ W x) ∧
      (∀ x ∈ U, W x ≤ v x) ∧
      (∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ x in Metric.ball x₀ r, kHessianOp k W x) ≤
          (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + η) := by
  have hU_sub_ballR₀ : U ⊆ Metric.ball x₀ R₀ := subset_closure.trans hU_sub
  -- Step 1: Smooth cutoff `χU` with support in `D ∩ B(x₀, R₀)` and small outer `S_k(D^2 v)` mass.
  have hv_cd4 : ContDiff ℝ (2 + 2 : ℕ) v := hv_cd
  have hSkv_cd2 : ContDiff ℝ (2 : ℕ) (fun x ↦ kHessianOp k v x) :=
    contDiff_kHessianOp_of_contDiff hv_cd4
  let D' : Set (EuclideanSpace ℝ (Fin N)) := D ∩ Metric.ball x₀ R₀
  have hD'o : IsOpen D' := hDo.inter isOpen_ball
  have hUsubD' : closure U ⊆ D' := Set.subset_inter hUsubD hU_sub
  have hcl_ball : closure U ⊆ Metric.ball x₀ (3 * R₀ / 2) :=
    hU_sub.trans (Metric.ball_subset_ball (by linarith))
  obtain ⟨χU, hχU_cd, hχU_01, hχU_one, hχU_zero_raw, hχU_outer⟩ :=
    exists_smooth_cutoff_small_outer hUo hD'o hUcomp hUsubD' hfr hR₀_pos hcl_ball
      hSkv_cd2.continuous
      (fun x hxD ↦ by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x hxD.1)).2 k hk1 le_rfl)
      (show 0 < η / 4 by linarith)
  have hχU_zero : ∀ x ∉ D ∩ Metric.ball x₀ R₀, χU x = 0 := fun x hx ↦
    hχU_zero_raw x fun h ↦ hx h.1
  -- Step 2: Uniform bounds on `|v|`, `S_k(D^2 v)`, and `Sv`.
  obtain ⟨Mv_raw, hMv_raw⟩ := hUcomp.exists_bound_of_continuousOn hv_cd.continuous.continuousOn
  set Mv : ℝ := max Mv_raw 0 + 1
  have hMv_pos : 0 < Mv := by positivity
  have hv_le_Mv : ∀ x ∈ closure U, |v x| ≤ Mv := fun x hx ↦
    ((Real.norm_eq_abs (v x)) ▸ hMv_raw x hx).trans (by linarith [le_max_left Mv_raw 0])
  obtain ⟨Smax_raw, hSmax_raw⟩ :=
    (isCompact_closedBall x₀ R₀).exists_bound_of_continuousOn hSkv_cd2.continuous.continuousOn
  set Smax : ℝ := max Smax_raw 0 + 1
  have hSmax_pos : 0 < Smax := by positivity
  have hχSk_le : ∀ x, χU x * kHessianOp k v x ≤ Smax := fun x ↦ by
    by_cases hx : x ∈ D ∩ Metric.ball x₀ R₀
    · have hnn : 0 ≤ kHessianOp k v x := by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x hx.1)).2 k hk1 le_rfl
      have hmem : x ∈ Metric.closedBall x₀ R₀ := Metric.ball_subset_closedBall hx.2
      have hb := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hSmax_raw x hmem)
      calc χU x * kHessianOp k v x ≤ 1 * kHessianOp k v x :=
            mul_le_mul_of_nonneg_right (hχU_01 x).2 hnn
        _ = kHessianOp k v x := one_mul _
        _ ≤ Smax := by linarith [le_max_left Smax_raw 0]
    · rw [hχU_zero x hx, zero_mul]; exact hSmax_pos.le
  have hv_cd2 : ContDiff ℝ 2 v := hv_cd.of_le (by norm_num)
  obtain ⟨Sv, hSv_pos, hSv_bd⟩ := extend_sv_bound hkN hUcomp hUsubD hv_cd2 hv_adm
  -- Step 3: Geometry of the outer barrier `ψ`.
  set δ_b : ℝ := δ / 3
  have hδb : 0 < δ_b := by positivity
  set ck : ℝ := (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹)
  have hck_pos : 0 < ck := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) _
  have hck_pow : ck ^ k = (Nat.choose N k : ℝ) := by
    dsimp only [ck]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  set β : ℝ := (Smax + 3) ^ ((k : ℝ)⁻¹) / ck + 1
  have hβ_pos : 0 < β := by positivity
  have hβ_pow : Smax + 3 ≤ (Nat.choose N k : ℝ) * β ^ k := by
    have h1 : (Smax + 3) ^ ((k : ℝ)⁻¹) / ck ≤ β := by dsimp only [β]; linarith
    have h2 : (Smax + 3) ^ ((k : ℝ)⁻¹) ≤ ck * β := (div_le_iff₀' hck_pos).mp h1
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h2 k
    have hlhs : ((Smax + 3) ^ ((k : ℝ)⁻¹)) ^ k = Smax + 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hlhs, mul_pow, hck_pow] at h3
    exact h3
  set η_R : ℝ := δ_b / 2
  have hηR_pos : 0 < η_R := half_pos hδb
  set τ : ℝ := min (R₀ / 2) (δ_b / (β * (3 * R₀)))
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  set R_star : ℝ := R₀ + τ
  set R₁ : ℝ := R₀ + 2 * τ
  have hR₀_lt_star : R₀ < R_star := by dsimp only [R_star]; linarith
  have hstar_lt_R₁ : R_star < R₁ := by dsimp only [R_star, R₁]; linarith
  have hR₁_sq_diff : (β / 2) * (R₁ ^ 2 - R₀ ^ 2) ≤ δ_b := by
    have hτ1 : τ ≤ R₀ / 2 := min_le_left _ _
    have hτ2 : τ ≤ δ_b / (β * (3 * R₀)) := min_le_right _ _
    have hfac : R₁ ^ 2 - R₀ ^ 2 = 2 * τ * (2 * R₀ + 2 * τ) := by dsimp only [R₁]; ring
    have hbound : 2 * R₀ + 2 * τ ≤ 3 * R₀ := by linarith
    have hprod : β * τ * (3 * R₀) ≤ δ_b := by
      have h := (le_div_iff₀ (by positivity : 0 < β * (3 * R₀))).mp hτ2
      linarith
    rw [hfac]
    have h1 : β * τ * (2 * R₀ + 2 * τ) ≤ β * τ * (3 * R₀) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    linarith
  set Rsq : ℝ := R₁ ^ 2 + 4 * η_R / β
  have hRsq_pos : 0 < Rsq := by positivity
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ -smoothPosPart η_R ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) - δ_b
  have hψ_cd : ContDiff ℝ 2 ψ :=
    ((contDiff_smoothPosPart η_R).comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq_sub_ext 2 x₀)))).neg.sub
      contDiff_const
  have hψ_le_neg : ∀ x, ψ x ≤ -δ_b := fun x ↦ by
    dsimp only [ψ]; linarith [smoothPosPart_nonneg hηR_pos ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2))]
  set M_star : ℝ := (β / 2) * Rsq + η_R + δ_b
  have hMstar_pos : 0 < M_star := by positivity
  have hψ_ge_Mstar : ∀ x, -M_star ≤ ψ x := fun x ↦ by
    dsimp only [ψ, M_star]
    have hsp := smoothPosPart_le_max_add hηR_pos (t := (β / 2) * (Rsq - ‖x - x₀‖ ^ 2))
    have hmax : max 0 ((β / 2) * (Rsq - ‖x - x₀‖ ^ 2)) ≤ (β / 2) * Rsq :=
      max_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x - x₀‖])
        (by positivity))
    linarith
  have hψ_sphere : ∀ x ∈ Metric.sphere x₀ R₀, -δ ≤ ψ x := fun x hx ↦ by
    have hnorm : ‖x - x₀‖ = R₀ := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
    have hge_η : η_R ≤ (β / 2) * (Rsq - ‖x - x₀‖ ^ 2) := by
      rw [hnorm]
      have h1 : R₀ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ hR₀_pos.le (by dsimp only [R₁]; linarith) 2
      have h2 : (β / 2) * (Rsq - R₁ ^ 2) = 2 * η_R := by
        dsimp only [Rsq]; field_simp [hβ_pos.ne']; ring
      have h3 : (β / 2) * (Rsq - R₁ ^ 2) ≤ (β / 2) * (Rsq - R₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    dsimp only [ψ]
    rw [smoothPosPart_eq_self_of_le hηR_pos hge_η, hnorm]
    have hdiff : (β / 2) * (Rsq - R₀ ^ 2) = (β / 2) * (R₁ ^ 2 - R₀ ^ 2) + 2 * η_R := by
      dsimp only [Rsq]; field_simp [hβ_pos.ne']; ring
    rw [hdiff]; dsimp only [η_R, δ_b] at *; linarith
  obtain ⟨Cs, hCs_nn, hCs_bd, hCs_lo, hCs_hi⟩ := exists_deriv_smoothStep_bound hηR_pos
  set C_ψ : ℝ := β ^ 2 * Cs * (Rsq + 2 * η_R / β)
  have hCψ_nn : 0 ≤ C_ψ := by positivity
  set Λ : ℝ := (C_ψ + β) / δ_b + 1
  have hΛ_pos : 0 < Λ := by positivity
  -- Step 4: Uniform integral bound `Bsum` via `integral_kHessianOp_ball_le_of_lt`.
  have hBj_exists : ∃ Bsum : ℝ, 0 < Bsum ∧
      ∀ (W₀ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 3 W₀ →
        (∀ x ∈ Metric.ball x₀ R_star, IsKAdmissibleMatrix k (euclidHessian W₀ x)) →
        (∀ x ∈ Metric.ball x₀ R_star, W₀ x ≤ 0) →
        (∀ x ∈ Metric.ball x₀ R_star, -(M_star + R_star ^ 2) ≤ W₀ x) →
        ∑ j ∈ Finset.range k, (Nat.choose (N - j) (k - j) : ℝ) *
          (∫ x in Metric.ball x₀ R₀, kHessianOp j W₀ x) ≤ Bsum := by
    have hCj : ∀ j : Fin k, ∃ Cj : ℝ, 0 < Cj ∧
        ∀ (W₀ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 3 W₀ →
          (∀ x ∈ Metric.ball x₀ R_star, IsKAdmissibleMatrix k (euclidHessian W₀ x)) →
          (∀ x ∈ Metric.ball x₀ R_star, W₀ x ≤ 0) →
          (∀ x ∈ Metric.ball x₀ R_star, -(M_star + R_star ^ 2) ≤ W₀ x) →
          (∫ x in Metric.ball x₀ R₀, kHessianOp j.1 W₀ x) ≤ Cj := fun j ↦ by
      obtain ⟨C, hC_pos, hC⟩ := integral_kHessianOp_ball_le_of_lt N j.1 (by omega)
      refine ⟨C * R_star ^ N * ((R_star - R₀) ^ (2 * j.1))⁻¹ * (M_star + R_star ^ 2) ^ j.1,
        by positivity, fun W₀ hW₀_cd hW₀_adm hW₀_np hW₀_lo ↦
          hC (by omega) hkN x₀ hR₀_pos hR₀_lt_star isOpen_univ (Set.subset_univ _)
            hW₀_cd.contDiffOn hW₀_adm hW₀_np hW₀_lo⟩
    choose Cj hCj_pos hCj_bd using hCj
    have hsum_nn : 0 ≤ ∑ j : Fin k, (Nat.choose (N - j.1) (k - j.1) : ℝ) * Cj j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCj_pos j).le
    refine ⟨(∑ j : Fin k, (Nat.choose (N - j.1) (k - j.1) : ℝ) * Cj j) + 1, by linarith,
      fun W₀ hW₀_cd hW₀_adm hW₀_np hW₀_lo ↦ ?_⟩
    rw [← Finset.sum_coe_sort (Finset.range k)]
    have hbij : ∑ j : {x // x ∈ Finset.range k},
          (Nat.choose (N - j.1) (k - j.1) : ℝ) * (∫ x in Metric.ball x₀ R₀, kHessianOp j.1 W₀ x) =
        ∑ j : Fin k,
          (Nat.choose (N - j.1) (k - j.1) : ℝ) * (∫ x in Metric.ball x₀ R₀, kHessianOp j.1 W₀ x) :=
      Fintype.sum_equiv (Equiv.ofBijective (fun j : {x // x ∈ Finset.range k} ↦
          ⟨j.1, Finset.mem_range.mp j.2⟩)
        ⟨fun a b h ↦ Subtype.ext (congrArg Fin.val h),
         fun b ↦ ⟨⟨b.1, Finset.mem_range.mpr b.2⟩, rfl⟩⟩) _ _ fun _ ↦ rfl
    rw [hbij]
    calc ∑ j : Fin k, (Nat.choose (N - j.1) (k - j.1) : ℝ) *
            (∫ x in Metric.ball x₀ R₀, kHessianOp j.1 W₀ x)
        ≤ ∑ j : Fin k, (Nat.choose (N - j.1) (k - j.1) : ℝ) * Cj j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hCj_bd j W₀ hW₀_cd hW₀_adm hW₀_np hW₀_lo) (Nat.cast_nonneg _)
      _ ≤ (∑ j : Fin k, (Nat.choose (N - j.1) (k - j.1) : ℝ) * Cj j) + 1 := by linarith
  obtain ⟨Bsum, hBsum_pos, hBsum_bd⟩ := hBj_exists
  -- Step 5: Pick small parameters `η₀_pow, ε, γ₀, α`.
  set volR₀ : ℝ := volume.real (Metric.ball x₀ R₀)
  have hvolR₀_nn : 0 ≤ volR₀ := measureReal_nonneg
  set η₀_pow : ℝ := min (1 / 2) (η / (8 * (volR₀ + 1)))
  have hη₀_pow_pos : 0 < η₀_pow := lt_min (by norm_num) (by positivity)
  set α_max : ℝ := min 1 (min (η / (4 * Bsum)) (η₀_pow / Sv))
  have hαmax_pos : 0 < α_max := lt_min one_pos (lt_min (by positivity) (by positivity))
  set ε_pow : ℝ := min 1 (η / (4 * (volR₀ + 1)))
  have hεpow_pos : 0 < ε_pow := lt_min one_pos (by positivity)
  set ε : ℝ := min ((ε_pow / (Nat.choose N k : ℝ)) ^ ((k : ℝ)⁻¹)) (α_max / 4)
  have hε_pos : 0 < ε := lt_min (Real.rpow_pos_of_pos (div_pos hεpow_pos
    (Nat.cast_pos.mpr (Nat.choose_pos hkN))) _) (by positivity)
  set γ₀ : ℝ := α_max / (4 * (M_star + Mv))
  have hγ₀_pos : 0 < γ₀ := by positivity
  set α : ℝ := 2 * (ε + γ₀ * M_star)
  have hα_pos : 0 < α := by positivity
  have hα_le_max : α ≤ α_max := by
    have h1 : ε ≤ α_max / 4 := min_le_right _ _
    have h2 : γ₀ * M_star ≤ α_max / 4 := by
      dsimp only [γ₀]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 4 * (α_max * M_star) ≤ α_max * (4 * (M_star + Mv)) := by
        have := mul_le_mul_of_nonneg_left (show 4 * M_star ≤ 4 * (M_star + Mv) by linarith)
          hαmax_pos.le
        linarith
      linarith
    dsimp only [α]; linarith
  have hε_pow_le : (Nat.choose N k : ℝ) * ε ^ k ≤ ε_pow := by
    have h1 : ε ≤ (ε_pow / (Nat.choose N k : ℝ)) ^ ((k : ℝ)⁻¹) := min_le_left _ _
    have h2 := pow_le_pow_left₀ hε_pos.le h1 k
    have hrhs : ((ε_pow / (Nat.choose N k : ℝ)) ^ ((k : ℝ)⁻¹)) ^ k =
        ε_pow / (Nat.choose N k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hεpow_pos
        (Nat.cast_pos.mpr (Nat.choose_pos hkN))).le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hrhs] at h2
    exact (le_div_iff₀' (Nat.cast_pos.mpr (Nat.choose_pos hkN))).mp h2
  -- Step 6: Define `c, q, f` and solve globally.
  let c : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ γ₀ + Λ * (1 - lpvRadCut x₀ R_star R₁ x)
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ 0
  let Fpow : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    χU x * kHessianOp k v x + 2 * η₀_pow * χU x + (Nat.choose N k : ℝ) * ε ^ k
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (Fpow x) ^ ((k : ℝ)⁻¹)
  have hFpow_ge : ∀ x, (Nat.choose N k : ℝ) * ε ^ k ≤ Fpow x := fun x ↦ by
    dsimp only [Fpow]
    have h1 : 0 ≤ χU x * kHessianOp k v x := by
      by_cases hx : x ∈ D ∩ Metric.ball x₀ R₀
      · rw [kHessianOp_def]
        exact mul_nonneg (hχU_01 x).1
          (((isKAdmissibleMatrix_iff k _).mp (hv_adm x hx.1)).2 k hk1 le_rfl)
      · rw [hχU_zero x hx, zero_mul]
    have h2 : 0 ≤ 2 * η₀_pow * χU x := mul_nonneg (by positivity) (hχU_01 x).1
    linarith only [h1, h2]
  have hFpow_pos : ∀ x, 0 < Fpow x := fun x ↦
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) (pow_pos hε_pos k)) (hFpow_ge x)
  have hFpow_le : ∀ x, Fpow x ≤ Smax + 3 := fun x ↦ by
    dsimp only [Fpow]
    have h1 := hχSk_le x
    have h2 : 2 * η₀_pow * χU x ≤ 1 := by
      have hηle : 2 * η₀_pow ≤ 1 := by
        linarith only [min_le_left (1 / 2 : ℝ) (η / (8 * (volR₀ + 1)))]
      calc 2 * η₀_pow * χU x ≤ 2 * η₀_pow * 1 :=
            mul_le_mul_of_nonneg_left (hχU_01 x).2 (by positivity)
        _ = 2 * η₀_pow := mul_one _
        _ ≤ 1 := hηle
    have h3 : (Nat.choose N k : ℝ) * ε ^ k ≤ 1 := hε_pow_le.trans (min_le_left _ _)
    linarith only [h1, h2, h3]
  have hf_pow : ∀ x, f x ^ k = Fpow x := fun x ↦ by
    dsimp only [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hFpow_pos x).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hf_lo : ∀ x, ck * ε ≤ f x := fun x ↦ by
    dsimp only [f]
    have h1 : (Nat.choose N k : ℝ) * ε ^ k = (ck * ε) ^ k := by
      rw [mul_pow, hck_pow]
    have h2 : (ck * ε) ^ k ≤ Fpow x := h1 ▸ hFpow_ge x
    have h3 := Real.rpow_le_rpow (pow_nonneg (by positivity) k) h2
      (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h3
  have hc_cd : ContDiff ℝ 2 c :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      ((lpv_cd_radCut x₀ R_star R₁ (⊤ : ℕ∞)).of_le (by simp))))
  have hc_lo : ∀ x, γ₀ ≤ c x := fun x ↦ by
    dsimp only [c]
    have hle := sub_nonneg.mpr (lpvRadCut_le_one x₀ R_star R₁ x)
    linarith only [mul_nonneg hΛ_pos.le hle]
  have hc_out : ∀ x, R₁ < ‖x - x₀‖ → c x = γ₀ + Λ := fun x hx ↦ by
    dsimp only [c]
    have h0 : lpvRadCut x₀ R_star R₁ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hb := tsupport_radialCutoff_subset_ball x₀
          (lt_trans hR₀_pos hR₀_lt_star) hstar_lt_R₁ hmem
        rw [Metric.mem_ball, dist_eq_norm] at hb; linarith
    rw [h0, sub_zero, mul_one]
  have hχU_cd2 : ContDiff ℝ 2 χU := hχU_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hFpow_cd : ContDiff ℝ 2 Fpow :=
    ((hχU_cd2.mul hSkv_cd2).add (contDiff_const.mul hχU_cd2)).add contDiff_const
  have hf_cd : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_rpow_const (Or.inl (hFpow_pos x).ne')).comp x hFpow_cd.contDiffAt
  have hf_out : ∀ x, R₀ < ‖x - x₀‖ → f x = ((Nat.choose N k : ℝ) * ε ^ k) ^ ((k : ℝ)⁻¹) :=
      fun x hx ↦ by
    dsimp only [f, Fpow]
    have hnot : x ∉ D ∩ Metric.ball x₀ R₀ := fun h ↦ by
      have hb := Metric.mem_ball.mp h.2; rw [dist_eq_norm] at hb; linarith
    rw [hχU_zero x hnot, zero_mul, mul_zero, zero_add, zero_add]
  obtain ⟨Bc0, Bc1, Bc2, hBc0, hBc1, hBc2, hc0, hc1, hc2⟩ :=
    exists_c2_bounds_of_eq_const_outside_ball hc_cd hc_out
  obtain ⟨Bf0, Bf1, Bf2, -, -, -, hf0, hf1, hf2⟩ :=
    exists_c2_bounds_of_eq_const_outside_ball hf_cd hf_out
  obtain ⟨W, hW_cd3, hW_bdd, hW_strict, hW_eq⟩ := exists_global_c3_kHessian_solution hk1 hkN
    hε_pos hγ₀_pos (le_trans hBc0 (le_max_left _ _)) (le_trans hBc1 (le_max_left _ _))
    (le_trans hBc2 (le_max_left _ _)) c q f hc_cd contDiff_const hf_cd hc_lo hf_lo
    (fun x ↦ (hc0 x).trans (le_max_left _ _)) (fun x ↦ (hc1 x).trans (le_max_left _ _))
    (fun x ↦ (hc2 x).trans (le_max_left _ _))
    (fun _ ↦ by dsimp only [q]; rw [abs_zero]; exact le_trans hBc0 (le_max_left _ _))
    (fun _ ↦ by
      dsimp only [q]; rw [fderiv_const_apply, norm_zero]
      exact le_trans hBc1 (le_max_left _ _))
    (fun _ ↦ by
      have h0 : fderiv ℝ q = fun _ ↦ 0 :=
        funext fun _ ↦ by dsimp only [q]; exact fderiv_const_apply _
      rw [h0, fderiv_const_apply, norm_zero]
      exact le_trans hBc2 (le_max_left _ _))
    (fun x ↦ (hf0 x).trans (le_max_right _ _)) (fun x ↦ (hf1 x).trans (le_max_right _ _))
    (fun x ↦ (hf2 x).trans (le_max_right _ _))
  have hW_cd2 : ContDiff ℝ 2 W := hW_cd3.of_le (by norm_num)
  have hW_adm_q : ∀ x, IsKAdmissibleMatrix k (euclidHessian W x + (ε - c x * W x + q x) • 1) :=
    fun x ↦ (hW_strict x).isKAdmissibleMatrix
  have hW_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian W x + (ε - c x * W x) • 1) :=
    fun x ↦ by simpa [q] using hW_adm_q x
  have hW_eq' : ∀ x, kHessianRpow k (euclidHessian W x + (ε - c x * W x) • 1) = f x :=
    fun x ↦ by simpa [q] using hW_eq x
  -- Step 7: Upper barrier `0` gives `W ≤ 0` globally.
  have hW_le0 : ∀ x, W x ≤ 0 := global_kHessian_le_of_upper_barrier hk1 hkN hγ₀_pos hc_lo
    (fun x ↦ Real.rpow_nonneg (hFpow_pos x).le _) hW_cd2 contDiff_const hW_bdd
    ⟨0, fun _ ↦ by simp⟩ hW_adm_q hW_eq fun x _ ↦ by
      rw [euclidHessian_const, mul_zero, sub_zero, zero_add,
        show q x = 0 from rfl, add_zero, elemSymmMatrix_smul_one hkN ε, hf_pow x]
      exact hFpow_ge x
  -- Step 8: Lower barrier `ψ` gives `ψ ≤ W` globally.
  have hΛδ : C_ψ + β ≤ Λ * δ_b := by
    dsimp only [Λ]
    have h1 : ((C_ψ + β) / δ_b) * δ_b = C_ψ + β := div_mul_cancel₀ _ hδb.ne'
    have h2 : ((C_ψ + β) / δ_b + 1) * δ_b = (C_ψ + β) + δ_b := by rw [add_mul, h1, one_mul]
    linarith only [h2, hδb]
  have hlo_cond := fun x ↦ extend_lower_barrier_cond hk1 hkN hδb hβ_pos hηR_pos hε_pos hγ₀_pos
    hΛ_pos rfl rfl hΛδ hβ_pow hCs_bd hCs_lo hCs_hi hc_lo hc_out hf_pow hFpow_le x
  have hW_ge_ψ : ∀ x, ψ x ≤ W x := global_kHessian_ge_of_lower_barrier hk1 hkN hγ₀_pos hc_lo
    hW_cd2 hψ_cd hW_bdd
    ⟨M_star, fun x ↦ abs_le.mpr
      ⟨hψ_ge_Mstar x, (hψ_le_neg x).trans (by linarith only [hδb, hMstar_pos])⟩⟩
    hW_adm_q hW_eq
    (fun x ↦ by simpa [q] using (hlo_cond x).1)
    (fun x ↦ by simpa [q] using (hlo_cond x).2)
  -- Step 9: Local comparison on `U` gives `W ≤ v` on `U`.
  have hc_on_star : ∀ x ∈ Metric.closedBall x₀ R_star, c x = γ₀ := fun x hx ↦ by
    dsimp only [c]
    rw [radialCutoff_eq_one_of_mem_closedBall x₀ (lt_trans hR₀_pos hR₀_lt_star) hstar_lt_R₁ hx,
      sub_self, mul_zero, add_zero]
  have hW_le_v : ∀ x ∈ U, W x ≤ v x := extend_local_le_v hk1 hkN hUo hUcomp hR₀_lt_star
    hU_sub_ballR₀ hαmax_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    hε_pos (min_le_right _ _) hγ₀_pos rfl hMstar_pos hMv_pos hSv_pos hη₀_pow_pos
    hv_cd2 hv_bdry hv_le_Mv hSv_bd hχU_one
    hc_lo hc_on_star hW_cd2 hW_le0 hW_adm hW_eq' (fun _ ↦ rfl) hf_pow
  -- Step 10: Shift `Wtilde(x) = W(x) + (α / 2) * (‖x - x₀‖^2 - R₀^2)` and verify properties.
  have hαB : α * Bsum ≤ η / 4 := by
    have h1 : α ≤ η / (4 * Bsum) := hα_le_max.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * Bsum)).mp h1
    linarith only [h2]
  have h2η : 2 * η₀_pow * (volR₀ + 1) ≤ η / 4 := by
    have h1 : η₀_pow ≤ η / (8 * (volR₀ + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * (volR₀ + 1))).mp h1
    linarith only [h2]
  have hεv : ε_pow * (volR₀ + 1) ≤ η / 4 := by
    have h1 : ε_pow ≤ η / (4 * (volR₀ + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (volR₀ + 1))).mp h1
    linarith only [h2]
  exact extend_shift_properties hk1 hkN hUo hR₀_pos le_rfl hτ_pos hR₀_lt_star rfl hU_sub_ballR₀
    hα_pos (hα_le_max.trans (min_le_left _ _)) rfl hαB hε_pos hγ₀_pos hMstar_pos
    hη₀_pow_pos hεpow_pos hε_pow_le h2η hεv hv_adm hSkv_cd2.continuous hχU_cd.continuous
    hχU_01 hχU_one hχU_zero hχU_outer hc_on_star hW_cd3 hW_adm hW_eq' hW_le0
    (fun x ↦ (hψ_ge_Mstar x).trans (hW_ge_ψ x))
    (fun x hx ↦ (hψ_sphere x hx).trans (hW_ge_ψ x))
    hW_le_v (fun _ ↦ rfl) hFpow_cd.continuous hf_pow hBsum_bd

/-- **Global smooth $k$-admissible extension**: given $1 \le k \le N$, open sets $U, D \subseteq
\mathbb{R}^N$ with $\overline{U}$ compact, $\overline{U} \subseteq D \cap B(x_0, R_0)$ ($R_0 > 0$),
and $\mathrm{vol}(\partial U) = 0$, a function $v \in C^4(\mathbb{R}^N)$ with
$D^2 v \in \overline{\Gamma}_k$ on $D$ and $v \ge m$ on $\partial U$, and tolerances
$\delta, \eta > 0$, there exist $\sigma > 0$ and $W \in C^3(\mathbb{R}^N)$ such that:
1. $D^2 W \in \Gamma_k$ on $B(x_0, R_0 + \sigma)$,
2. $W \le m$ on $\overline{B(x_0, R_0)}$ and $W \ge m - \delta$ on $\partial B(x_0, R_0)$,
3. $W \le v$ on $U$,
4. $\int_{B(x_0, r)} S_k(D^2 W) \le \int_{B(x_0, r) \cap U} S_k(D^2 v) + \eta$ for all
   $r \in (0, R_0]$. -/
public theorem exists_global_extension_approx {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U D : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hDo : IsOpen D)
    (hUcomp : IsCompact (closure U)) (hUsubD : closure U ⊆ D)
    (hfr : volume (frontier U) = 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiff ℝ 4 v)
    (hv_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v x))
    {m : ℝ} (hv_bdry : ∀ x ∈ frontier U, m ≤ v x)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hU_sub : closure U ⊆ Metric.ball x₀ R₀)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (σ : ℝ) (W : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < σ ∧
      ContDiff ℝ 3 W ∧
      (∀ x ∈ Metric.ball x₀ (R₀ + σ), IsStrictKAdmKW k (euclidHessian W x)) ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, W x ≤ m) ∧
      (∀ x ∈ Metric.sphere x₀ R₀, m - δ ≤ W x) ∧
      (∀ x ∈ U, W x ≤ v x) ∧
      (∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ x in Metric.ball x₀ r, kHessianOp k W x) ≤
          (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) + η) := by
  let v₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ v x - m
  have hv₀_eq : v₀ = fun x ↦ v x + (-m) := funext fun x ↦ sub_eq_add_neg (v x) m
  have hv₀_cd : ContDiff ℝ 4 v₀ := hv_cd.sub contDiff_const
  have hv₀_hess : ∀ x, euclidHessian v₀ x = euclidHessian v x := fun x ↦ by
    rw [hv₀_eq, euclidHessian_add_const]
  have hv₀_adm : ∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian v₀ x) := fun x hx ↦ by
    rw [hv₀_hess x]; exact hv_adm x hx
  have hv₀_bdry : ∀ x ∈ frontier U, 0 ≤ v₀ x := fun x hx ↦
    sub_nonneg.mpr (hv_bdry x hx)
  obtain ⟨σ, W₀, hσ, hW₀_cd, hW₀_strict, hW₀_le0, hW₀_sph, hW₀_le_v, hW₀_mass⟩ :=
    exists_global_extension_approx_zero hk1 hkN hUo hDo hUcomp hUsubD hfr hv₀_cd hv₀_adm
      hv₀_bdry hR₀ hU_sub hδ hη
  let W : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ W₀ x + m
  have hW_hess : ∀ x, euclidHessian W x = euclidHessian W₀ x := fun x ↦
    euclidHessian_add_const W₀ m x
  refine ⟨σ, W, hσ, hW₀_cd.add contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hW_hess x]; exact hW₀_strict x hx
  · intro x hx; dsimp only [W]; linarith [hW₀_le0 x hx]
  · intro x hx; dsimp only [W]; linarith [hW₀_sph x hx]
  · intro x hx; dsimp only [W, v₀] at *; linarith [hW₀_le_v x hx]
  · intro r hr hrR₀
    have hL : (∫ x in Metric.ball x₀ r, kHessianOp k W x) =
        ∫ x in Metric.ball x₀ r, kHessianOp k W₀ x :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        simp only [kHessianOp_def, hW_hess x]
    have hR : (∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v x) =
        ∫ x in Metric.ball x₀ r ∩ U, kHessianOp k v₀ x :=
      setIntegral_congr_fun (measurableSet_ball.inter hUo.measurableSet) fun x _ ↦ by
        simp only [kHessianOp_def, hv₀_hess x]
    rw [hL, hR]
    exact hW₀_mass r hr hrR₀

end GlobalExtension

end PaperLib.Analysis.NonlinearPotentialPDE.KHW
