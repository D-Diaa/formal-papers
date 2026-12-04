/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCompare
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack

/-!
# Almost-$k$-Harmonic Replacement on Balls

Given a smooth $k$-admissible function $W \in C^3(\mathbb{R}^N)$ with
$D^2 W \in \overline{\Gamma}_k$ on $B(x_0, R_0 + \sigma)$ and $W \le 0$ on
$\overline{B(x_0, R_0)}$, constructs a global $C^3$ almost-$k$-harmonic replacement $h$ satisfying:

* $D^2 h(x) \in \Gamma_k$ and $D^2 h(x) - \delta_h I \notin \Gamma_k$ on $B(x_0, R_0)$,
* $W(x) - \delta_h \le h(x) \le 0$ on $\overline{B(x_0, R_0)}$, and
* $h(x) \le W(x) + \delta_h$ on $\partial B(x_0, R_0)$.

## Main declarations

* `TauCeti.PDE.exists_approx_kHarmonic_replacement`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Private Helpers for Almost-$k$-Harmonic Replacement -/

section Helpers

variable {N : ℕ}

private lemma isHermitian_smul_one (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    star_trivial, eq_comm]

private lemma contDiff_norm_sq_sub (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
      fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i (x - x₀)) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2

private lemma hessianMatrix_const_eq_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := by
  ext i j
  simp [euclidHessian_apply]

private lemma hessianMatrix_eq_of_eq_on_closedBall {What W : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (heq : ∀ y ∈ Metric.closedBall x₀ R, What y = W y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball x₀ R) :
    euclidHessian What x = euclidHessian W x := by
  have hfd_eq : fderiv ℝ What =ᶠ[𝓝 x] fderiv ℝ W := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hev : What =ᶠ[𝓝 y] W := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact heq z (Metric.ball_subset_closedBall hz)
    exact hev.fderiv_eq
  ext i j
  simp only [euclidHessian_apply]
  have hpart : (fun y ↦ fderiv ℝ What y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ W y (EuclideanSpace.single j 1) :=
    hfd_eq.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [hpart.fderiv_eq]

private lemma exists_collar_radius {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ σ δ : ℝ}
    (hR₀ : 0 < R₀) (hσ : 0 < σ) (hδ : 0 < δ)
    {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW_cont : Continuous W)
    (hW_np : ∀ x ∈ Metric.closedBall x₀ R₀, W x ≤ 0) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ 4 * τ₁ < σ ∧
      ∀ x ∈ Metric.closedBall x₀ (R₀ + 4 * τ₁), W x ≤ δ / 2 := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin N) | W x < δ / 2} :=
    isOpen_lt hW_cont continuous_const
  have hsub : Metric.closedBall x₀ R₀ ⊆ {x | W x < δ / 2} := fun x hx ↦ by
    change W x < δ / 2; linarith [hW_np x hx]
  have hball : ∃ r > 0, Metric.thickening r (Metric.closedBall x₀ R₀) ⊆ {x | W x < δ / 2} := by
    have hsep : ∀ x ∈ Metric.closedBall x₀ R₀, ∃ r > 0, Metric.ball x r ⊆ {y | W y < δ / 2} :=
      fun x hx ↦ Metric.isOpen_iff.mp hopen x (hsub hx)
    choose r hr_pos hr_sub using hsep
    obtain ⟨s, hs_sub⟩ := (isCompact_closedBall x₀ R₀).elim_finite_subcover
      (fun x : Metric.closedBall x₀ R₀ ↦ Metric.ball x.1 (r x.1 x.2 / 2))
      (fun _ ↦ isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨y, hy_s, _⟩ := Set.mem_iUnion₂.mp (hs_sub (Metric.mem_closedBall_self hR₀.le))
      exact ⟨y, hy_s⟩
    set rmin : ℝ := s.inf' hs_ne fun y ↦ r y.1 y.2 / 2
    have hrmin_pos : 0 < rmin := by
      rw [Finset.lt_inf'_iff]; intro y _; exact half_pos (hr_pos y.1 y.2)
    refine ⟨rmin, hrmin_pos, fun z hz ↦ ?_⟩
    obtain ⟨x, hx_cl, hzx⟩ := Metric.mem_thickening_iff.mp hz
    obtain ⟨y, hy_s, hxy⟩ := Set.mem_iUnion₂.mp (hs_sub hx_cl)
    have hle : rmin ≤ r y.1 y.2 / 2 := Finset.inf'_le _ hy_s
    have hzy : dist z y.1 < r y.1 y.2 :=
      lt_of_le_of_lt (dist_triangle z x y.1) (by linarith [Metric.mem_ball.mp hxy])
    exact hr_sub y.1 y.2 (Metric.mem_ball.mpr hzy)
  obtain ⟨r, hr_pos, hr_thick⟩ := hball
  refine ⟨min (r / 8) (σ / 8), lt_min (by positivity) (by positivity),
    by linarith [min_le_right (r / 8) (σ / 8)], fun x hx ↦ ?_⟩
  by_cases hx0 : x ∈ Metric.closedBall x₀ R₀
  · exact (hW_np x hx0).trans (by positivity)
  · have hnorm_gt : R₀ < ‖x - x₀‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx0; exact hx0
    have hnorm_le : ‖x - x₀‖ ≤ R₀ + 4 * min (r / 8) (σ / 8) := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
    let y : EuclideanSpace ℝ (Fin N) := x₀ + (R₀ / ‖x - x₀‖) • (x - x₀)
    have hy_cl : y ∈ Metric.closedBall x₀ R₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
    have hxy : dist x y < r := by
      have hsub_y : x - y = (1 - R₀ / ‖x - x₀‖) • (x - x₀) := by
        dsimp only [y]; rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, hsub_y, norm_smul, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hnorm_gt.le)]
      have hcalc : (1 - R₀ / ‖x - x₀‖) * ‖x - x₀‖ = ‖x - x₀‖ - R₀ := by
        field_simp [(by linarith : ‖x - x₀‖ ≠ 0)]
      rw [hcalc]
      linarith [min_le_left (r / 8) (σ / 8)]
    exact (hr_thick (Metric.mem_thickening_iff.mpr ⟨y, hy_cl, hxy⟩)).le

private lemma cauchy_schwarz_dot_sq (x x₀ : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ) :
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

private lemma radial_hessian_quad {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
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

private lemma replace_lower_barrier_cond {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ R₁ τ₁ σ δ ε γ₀ Λ C_What : ℝ}
    (hR₁_lt : R₁ < R₀ + 3 * τ₁) (h4τ₁_lt : 4 * τ₁ < σ) (hτ₁_pos : 0 < τ₁)
    (hδ_pos : 0 < δ) (hε_pos : 0 < ε) (hγ₀_pos : 0 < γ₀)
    (hΛδ : C_What ≤ Λ * δ)
    {W What c q f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hWhat_cd2 : ContDiff ℝ 2 What)
    (hW_adm : ∀ x ∈ Metric.ball x₀ (R₀ + σ), IsKAdmissibleMatrix k (euclidHessian W x))
    (hWhat_eq_W : ∀ x ∈ Metric.closedBall x₀ (R₀ + 3 * τ₁), What x = W x)
    (hWhat_hess_bd : ∀ x (ξ : Fin N → ℝ),
      |ξ ⬝ᵥ (euclidHessian What x *ᵥ ξ)| ≤ C_What * (ξ ⬝ᵥ ξ))
    (hc_lo : ∀ x, γ₀ ≤ c x) (hc_out : ∀ x, R₁ < ‖x - x₀‖ → c x = γ₀ + Λ)
    (hq_def : ∀ x, q x = c x * What x)
    (hfk : ∀ x, f x ^ k = (Nat.choose N k : ℝ) * ε ^ k) (x : EuclideanSpace ℝ (Fin N)) :
    IsKAdmissibleMatrix k
      (euclidHessian (fun y ↦ What y - δ) x + (ε - c x * (What x - δ) + q x) • 1) ∧
    f x ^ k ≤ elemSymmMatrix k
      (euclidHessian (fun y ↦ What y - δ) x + (ε - c x * (What x - δ) + q x) • 1) := by
  have hhess : euclidHessian (fun y ↦ What y - δ) x = euclidHessian What x := by
    rw [hessianMatrix_sub_of_contDiffAt hWhat_cd2.contDiffAt contDiff_const.contDiffAt,
      hessianMatrix_const_eq_zero, sub_zero]
  have hcoeff : ε - c x * (What x - δ) + q x = ε + c x * δ := by rw [hq_def x]; ring
  rw [hhess, hcoeff, hfk x]
  by_cases hx : ‖x - x₀‖ ≤ R₁
  · have hx_ball : x ∈ Metric.ball x₀ (R₀ + 3 * τ₁) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    rw [hessianMatrix_eq_of_eq_on_closedBall hWhat_eq_W hx_ball]
    have hx_σ : x ∈ Metric.ball x₀ (R₀ + σ) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hcδ_pos : 0 < ε + c x * δ := by nlinarith [hc_lo x, hγ₀_pos, hδ_pos, hε_pos]
    refine ⟨(isStrictKAdmissibleMatrix_add_smul_one hkN
      (hW_adm x hx_σ) hcδ_pos).isKAdmissibleMatrix, ?_⟩
    have hge := elemSymmMatrix_add_smul_one_ge hk1 hkN (hW_adm x hx_σ) hcδ_pos.le
    have hSk_nn : 0 ≤ elemSymmMatrix k (euclidHessian W x) :=
      ((isKAdmissibleMatrix_iff k _).mp (hW_adm x hx_σ)).2 k hk1 le_rfl
    have hpow_le : ε ^ k ≤ (ε + c x * δ) ^ k :=
      pow_le_pow_left₀ hε_pos.le (by nlinarith [hc_lo x, hγ₀_pos, hδ_pos]) k
    have hmul_le := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (α := ℝ) (Nat.choose N k))
    linarith
  · push Not at hx
    have hcx : c x = γ₀ + Λ := hc_out x hx
    have hsplit : euclidHessian What x + (ε + c x * δ) • 1 =
        ε • 1 + (euclidHessian What x + (c x * δ) • 1) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsplit]
    have hherm : (euclidHessian What x + (c x * δ) • 1).IsHermitian :=
      (isHermitian_hessianMatrix_of_contDiffAt hWhat_cd2.contDiffAt).add (isHermitian_smul_one _)
    have hpsd : ∀ ξ : Fin N → ℝ,
        0 ≤ ξ ⬝ᵥ ((euclidHessian What x + (c x * δ) • 1) *ᵥ ξ) := fun ξ ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 := (abs_le.mp (hWhat_hess_bd x ξ)).1
      have hξnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
      have h2 : C_What ≤ (γ₀ + Λ) * δ := by nlinarith [hγ₀_pos, hδ_pos]
      have h3 : C_What * (ξ ⬝ᵥ ξ) ≤ c x * δ * (ξ ⬝ᵥ ξ) := by
        rw [hcx]; exact mul_le_mul_of_nonneg_right h2 hξnn
      linarith
    have hres := elemSymmMatrix_le_add_posSemidef hkN
      (isStrictKAdmissibleMatrix_smul_one hkN hε_pos).isKAdmissibleMatrix hherm hpsd
    refine ⟨hres.1, ?_⟩
    have hge := hres.2 k hk1 le_rfl
    rwa [elemSymmMatrix_smul_one hkN] at hge

private lemma replace_upper_barrier_cond {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₁ Rsq δ ε γ₀ Λ C_What β_p η_p Cp C_plus : ℝ}
    (hδ_pos : 0 < δ) (hγ₀_pos : 0 < γ₀) (hΛ_pos : 0 < Λ) (hβp_pos : 0 < β_p)
    (hηp_pos : 0 < η_p) (hRsq_def : Rsq = R₁ ^ 2 + 2 * η_p) (hβp_def : β_p = C_What + 1)
    (hCplus_def : C_plus = C_What + 2 * β_p * Cp * (Rsq + η_p)) (hΛδ : C_plus ≤ Λ * δ)
    (hCp_bd : ∀ t : ℝ, deriv (smoothStep η_p) t ≤ Cp)
    (hCp_lo : ∀ t < -η_p, deriv (smoothStep η_p) t = 0)
    (hCp_hi : ∀ t : ℝ, η_p < t → deriv (smoothStep η_p) t = 0)
    {What c q f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hWhat_cd2 : ContDiff ℝ 2 What)
    (hWhat_hess_bd : ∀ x (ξ : Fin N → ℝ),
      |ξ ⬝ᵥ (euclidHessian What x *ᵥ ξ)| ≤ C_What * (ξ ⬝ᵥ ξ))
    (hc_lo : ∀ x, γ₀ ≤ c x) (hc_out : ∀ x, R₁ < ‖x - x₀‖ → c x = γ₀ + Λ)
    (hq_def : ∀ x, q x = c x * What x)
    (hfk : ∀ x, f x ^ k = (Nat.choose N k : ℝ) * ε ^ k)
    (x : EuclideanSpace ℝ (Fin N))
    (hA_adm : IsKAdmissibleMatrix k
      (euclidHessian (fun y ↦ What y + δ + (β_p / 2) * smoothPosPart η_p (Rsq - ‖y - x₀‖ ^ 2)) x +
        (ε - c x * (What x + δ + (β_p / 2) * smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2)) + q x) • 1)) :
    elemSymmMatrix k
      (euclidHessian (fun y ↦ What y + δ + (β_p / 2) * smoothPosPart η_p (Rsq - ‖y - x₀‖ ^ 2)) x +
        (ε - c x * (What x + δ + (β_p / 2) * smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2)) + q x) • 1) ≤
      f x ^ k := by
  let g_p : ℝ → ℝ := fun s ↦ (β_p / 2) * smoothPosPart η_p (Rsq - s)
  let ψ_p : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ What y + δ + g_p (‖y - x₀‖ ^ 2)
  have hgp_cd : ContDiff ℝ 2 g_p :=
    contDiff_const.mul ((contDiff_smoothPosPart η_p).comp (contDiff_const.sub contDiff_id))
  have hψp_cd : ContDiff ℝ 2 ψ_p :=
    (hWhat_cd2.add contDiff_const).add (hgp_cd.comp (contDiff_norm_sq_sub 2 x₀))
  have hgp_d1 : ∀ s : ℝ, deriv g_p s = -(β_p / 2) * smoothStep η_p (Rsq - s) := fun s ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ Rsq - t) (-1) s := (hasDerivAt_id s).const_sub Rsq
    have h1 : HasDerivAt g_p ((β_p / 2) * (smoothStep η_p (Rsq - s) * (-1))) s :=
      ((hasDerivAt_smoothPosPart η_p _).comp s haff).const_mul (β_p / 2)
    rw [h1.deriv]; ring
  have hgp_d2 : ∀ s : ℝ, deriv (deriv g_p) s =
      (β_p / 2) * deriv (smoothStep η_p) (Rsq - s) := fun s ↦ by
    have hfun : deriv g_p = fun t ↦ -(β_p / 2) * smoothStep η_p (Rsq - t) := funext hgp_d1
    rw [hfun]
    have haff : HasDerivAt (fun t : ℝ ↦ Rsq - t) (-1) s := (hasDerivAt_id s).const_sub Rsq
    have hst : HasDerivAt (smoothStep η_p) (deriv (smoothStep η_p) (Rsq - s)) (Rsq - s) :=
      ((contDiff_smoothStep η_p).differentiable (by simp) _).hasDerivAt
    have h1 : HasDerivAt (fun t ↦ -(β_p / 2) * smoothStep η_p (Rsq - t))
        (-(β_p / 2) * (deriv (smoothStep η_p) (Rsq - s) * (-1))) s :=
      (hst.comp s haff).const_mul (-(β_p / 2))
    rw [h1.deriv]; ring
  set Ap : Matrix (Fin N) (Fin N) ℝ := euclidHessian ψ_p x + (ε - c x * ψ_p x + q x) • 1
  have hAp_le_ε : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ ((ε • 1 - Ap) *ᵥ ξ) := fun ξ ↦ by
    have hξnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
    have hhess_p : euclidHessian ψ_p x =
        euclidHessian What x + euclidHessian (fun y ↦ g_p (‖y - x₀‖ ^ 2)) x := by
      have h1 : euclidHessian ψ_p x =
          euclidHessian (fun y ↦ What y + δ) x +
            euclidHessian (fun y ↦ g_p (‖y - x₀‖ ^ 2)) x :=
        hessianMatrix_add_of_contDiffAt (x := x)
          (hWhat_cd2.add (contDiff_const (c := δ))).contDiffAt
          (hgp_cd.comp (contDiff_norm_sq_sub 2 x₀)).contDiffAt
      have h2 := hessianMatrix_add_of_contDiffAt (x := x) hWhat_cd2.contDiffAt
        (contDiff_const (c := δ)).contDiffAt
      rw [h1, h2, hessianMatrix_const_eq_zero, add_zero]
    have hdiff_q : ξ ⬝ᵥ ((ε • 1 - Ap) *ᵥ ξ) =
        c x * (ψ_p x - What x) * (ξ ⬝ᵥ ξ) - ξ ⬝ᵥ (euclidHessian What x *ᵥ ξ) -
          ξ ⬝ᵥ (euclidHessian (fun y ↦ g_p (‖y - x₀‖ ^ 2)) x *ᵥ ξ) := by
      dsimp only [Ap]
      rw [hq_def x, hhess_p, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hdiff_q, radial_hessian_quad hgp_cd, hgp_d1, hgp_d2]
    have hW_bd := (abs_le.mp (hWhat_hess_bd x ξ)).2
    have hψ_ge_δ : δ ≤ ψ_p x - What x := by
      dsimp only [ψ_p, g_p]
      nlinarith [smoothPosPart_nonneg hηp_pos (Rsq - ‖x - x₀‖ ^ 2), hβp_pos]
    by_cases hx : ‖x - x₀‖ ≤ R₁
    · have harg_gt : η_p < Rsq - ‖x - x₀‖ ^ 2 := by
        have hsq : ‖x - x₀‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        linarith
      rw [smoothStep_eq_one_of_le hηp_pos harg_gt.le, hCp_hi _ harg_gt]
      have hc_nn : 0 ≤ c x * (ψ_p x - What x) :=
        mul_nonneg (hγ₀_pos.le.trans (hc_lo x)) (hδ_pos.le.trans hψ_ge_δ)
      nlinarith
    · push Not at hx
      have hcx : c x = γ₀ + Λ := hc_out x hx
      have h2nd_bd : 4 * ((β_p / 2) * deriv (smoothStep η_p) (Rsq - ‖x - x₀‖ ^ 2)) *
          ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 ≤ (2 * β_p * Cp * (Rsq + η_p)) * (ξ ⬝ᵥ ξ) := by
        by_cases hfar : Rsq - ‖x - x₀‖ ^ 2 < -η_p
        · rw [hCp_lo _ hfar]; simp only [mul_zero, zero_mul]
          have hCp_nn : 0 ≤ Cp := by
            have := deriv_smoothStep_nonneg hηp_pos 0
            linarith [hCp_bd 0]
          have hRsq_nn : 0 ≤ Rsq := by rw [hRsq_def]; positivity
          positivity
        · push Not at hfar
          have hnsq_le : ‖x - x₀‖ ^ 2 ≤ Rsq + η_p := by linarith
          have hcs := cauchy_schwarz_dot_sq x x₀ ξ
          have hderiv_nn : 0 ≤ deriv (smoothStep η_p) (Rsq - ‖x - x₀‖ ^ 2) :=
            deriv_smoothStep_nonneg hηp_pos _
          have hCp_nn : 0 ≤ Cp := hderiv_nn.trans (hCp_bd _)
          calc 4 * ((β_p / 2) * deriv (smoothStep η_p) (Rsq - ‖x - x₀‖ ^ 2)) *
                  ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2
              = 2 * β_p * deriv (smoothStep η_p) (Rsq - ‖x - x₀‖ ^ 2) *
                  ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by ring
            _ ≤ 2 * β_p * Cp * (‖x - x₀‖ ^ 2 * (ξ ⬝ᵥ ξ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hCp_bd _) (by positivity)) hcs
                  (sq_nonneg _) (by positivity)
            _ ≤ 2 * β_p * Cp * ((Rsq + η_p) * (ξ ⬝ᵥ ξ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnsq_le hξnn)
                  (by positivity)
            _ = (2 * β_p * Cp * (Rsq + η_p)) * (ξ ⬝ᵥ ξ) := by ring
      have hstep_nn : 0 ≤ smoothStep η_p (Rsq - ‖x - x₀‖ ^ 2) := (smoothStep_mem_Icc η_p _).1
      have h1 : C_plus ≤ c x * (ψ_p x - What x) := by rw [hcx]; nlinarith [hγ₀_pos, hδ_pos, hΛ_pos]
      have h2 : C_plus * (ξ ⬝ᵥ ξ) ≤ c x * (ψ_p x - What x) * (ξ ⬝ᵥ ξ) :=
        mul_le_mul_of_nonneg_right h1 hξnn
      have h3 : 0 ≤ 2 * (β_p / 2) * smoothStep η_p (Rsq - ‖x - x₀‖ ^ 2) * (ξ ⬝ᵥ ξ) := by
        positivity
      rw [hCplus_def] at h2
      linarith
  have hsplit : ε • (1 : Matrix (Fin N) (Fin N) ℝ) = Ap + (ε • 1 - Ap) := by abel
  have hdiff_herm : (ε • (1 : Matrix (Fin N) (Fin N) ℝ) - Ap).IsHermitian :=
    (isHermitian_smul_one ε).sub
      ((isHermitian_hessianMatrix_of_contDiffAt hψp_cd.contDiffAt).add (isHermitian_smul_one _))
  have hmono := (elemSymmMatrix_le_add_posSemidef hkN hA_adm hdiff_herm hAp_le_ε).2 k hk1 le_rfl
  rw [← hsplit, elemSymmMatrix_smul_one hkN] at hmono
  rwa [hfk x]

end Helpers

/-! ### 2. Almost-$k$-Harmonic Replacement on Balls -/

section AlmostKHarmonicReplacement

variable {N : ℕ}

/-- **Almost-$k$-harmonic replacement**: given $1 \le k \le N$, $R_0 > 0$, $\sigma > 0$,
$W \in C^3(\mathbb{R}^N)$ with $D^2 W \in \overline{\Gamma}_k$ on $B(x_0, R_0 + \sigma)$ and
$W \le 0$ on $\overline{B(x_0, R_0)}$, and any tolerance $\delta_h > 0$, there exists
$h \in C^3(\mathbb{R}^N)$ such that:
1. $D^2 h(x) \in \Gamma_k$ on $B(x_0, R_0)$,
2. $D^2 h(x) - \delta_h I \notin \Gamma_k$ on $B(x_0, R_0)$,
3. $W(x) - \delta_h \le h(x) \le 0$ on $\overline{B(x_0, R_0)}$,
4. $h(x) \le W(x) + \delta_h$ on $\partial B(x_0, R_0)$. -/
theorem exists_approx_kHarmonic_replacement {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ σ : ℝ} (hR₀ : 0 < R₀) (hσ : 0 < σ)
    {W : EuclideanSpace ℝ (Fin N) → ℝ} (hW_cd : ContDiff ℝ 3 W)
    (hW_adm : ∀ x ∈ Metric.ball x₀ (R₀ + σ), IsKAdmissibleMatrix k (euclidHessian W x))
    (hW_np : ∀ x ∈ Metric.closedBall x₀ R₀, W x ≤ 0)
    {δ_h : ℝ} (hδh : 0 < δ_h) :
    ∃ h : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 3 h ∧
      (∀ x ∈ Metric.ball x₀ R₀, IsStrictKAdmKW k (euclidHessian h x)) ∧
      (∀ x ∈ Metric.ball x₀ R₀, ¬ IsStrictKAdmKW k (euclidHessian h x - δ_h • 1)) ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, h x ≤ 0) ∧
      (∀ x ∈ Metric.closedBall x₀ R₀, W x - δ_h ≤ h x) ∧
      (∀ x ∈ Metric.sphere x₀ R₀, h x ≤ W x + δ_h) := by
  set δ : ℝ := min (δ_h / 6) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le : 6 * δ ≤ δ_h := by have h1 : δ ≤ δ_h / 6 := min_le_left _ _; linarith only [h1]
  -- Step 1: Choose `τ₁ ∈ (0, σ / 4)` so `W ≤ δ / 2` on `closedBall x₀ (R₀ + 4 * τ₁)`.
  obtain ⟨τ₁, hτ₁_pos, h4τ₁_lt, hW_le_δ⟩ :=
    exists_collar_radius hR₀ hσ hδ_pos hW_cd.continuous hW_np
  -- Step 2: Compactly supported cutoff `What = lpvRadCut * W` with `What ≤ δ / 2` globally.
  let η₀ : EuclideanSpace ℝ (Fin N) → ℝ := lpvRadCut x₀ (R₀ + 3 * τ₁) (R₀ + 4 * τ₁)
  let What : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η₀ x * W x
  have hWhat_cd3 : ContDiff ℝ 3 What :=
    ((lpv_cd_radCut x₀ (R₀ + 3 * τ₁) (R₀ + 4 * τ₁) (⊤ : ℕ∞)).of_le (by simp)).mul hW_cd
  have hWhat_cd2 : ContDiff ℝ 2 What := hWhat_cd3.of_le (by norm_num)
  have hWhat_eq_W : ∀ x ∈ Metric.closedBall x₀ (R₀ + 3 * τ₁), What x = W x := fun x hx ↦ by
    dsimp only [What, η₀]
    rw [radialCutoff_eq_one_of_mem_closedBall x₀ (by linarith only [hR₀, hτ₁_pos])
      (by linarith only [hτ₁_pos]) hx, one_mul]
  have hWhat_zero_out : ∀ x, R₀ + 4 * τ₁ < ‖x - x₀‖ → What x = 0 := fun x hx ↦ by
    dsimp only [What, η₀]
    have h0 : lpvRadCut x₀ (R₀ + 3 * τ₁) (R₀ + 4 * τ₁) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hb := tsupport_radialCutoff_subset_ball x₀ (by linarith only [hR₀, hτ₁_pos])
          (by linarith only [hτ₁_pos]) hmem
        rw [Metric.mem_ball, dist_eq_norm] at hb; linarith only [hb, hx]
    rw [h0, zero_mul]
  have hWhat_le_half : ∀ x, What x ≤ δ / 2 := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ (R₀ + 4 * τ₁)
    · have hW := hW_le_δ x hx
      have h0 := lpvRadCut_nonneg x₀ (R₀ + 3 * τ₁) (R₀ + 4 * τ₁) x
      have h1 := lpvRadCut_le_one x₀ (R₀ + 3 * τ₁) (R₀ + 4 * τ₁) x
      dsimp only [What, η₀]
      by_cases hsign : 0 ≤ W x
      · exact (mul_le_mul_of_nonneg_right h1 hsign).trans (by linarith only [hW])
      · exact (mul_nonpos_of_nonneg_of_nonpos h0 (not_le.mp hsign).le).trans (by positivity)
    · have hgt : R₀ + 4 * τ₁ < ‖x - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
      rw [hWhat_zero_out x hgt]; positivity
  obtain ⟨MWhat, -, CWhat_raw, hMWhat_nn, -, -, hWhat0, -, hWhat2⟩ :=
    exists_c2_bounds_of_eq_const_outside_ball hWhat_cd2 hWhat_zero_out
  set C_What : ℝ := CWhat_raw + 1
  have hWhat_hess_bd : ∀ x (ξ : Fin N → ℝ),
      |ξ ⬝ᵥ (euclidHessian What x *ᵥ ξ)| ≤ C_What * (ξ ⬝ᵥ ξ) := fun x ξ ↦ by
    let vξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
    have hξsq : ξ ⬝ᵥ ξ = ‖vξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← fderiv_fderiv_eq_dotProduct_hessianMatrix hWhat_cd2.contDiffAt, ← Real.norm_eq_abs, hξsq]
    calc ‖fderiv ℝ (fderiv ℝ What) x vξ vξ‖
        ≤ ‖fderiv ℝ (fderiv ℝ What) x vξ‖ * ‖vξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ What) x‖ * ‖vξ‖) * ‖vξ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (CWhat_raw * ‖vξ‖) * ‖vξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hWhat2 x) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ C_What * ‖vξ‖ ^ 2 := by dsimp only [C_What]; nlinarith only [sq_nonneg ‖vξ‖]
  -- Step 3: Geometry of upper barrier `ψ_p`.
  set β_p : ℝ := C_What + 1
  have hβp_pos : 0 < β_p := by
    have hnn : 0 ≤ CWhat_raw := (norm_nonneg _).trans (hWhat2 x₀)
    dsimp only [β_p, C_What]; linarith only [hnn]
  set η_p : ℝ := δ / (2 * β_p + 1)
  have hηp_pos : 0 < η_p := by positivity
  set τ : ℝ := min τ₁ (δ / (2 * β_p * (4 * R₀ + 4 * τ₁)))
  have hτ_pos : 0 < τ := lt_min hτ₁_pos (by positivity)
  have hτ_le_τ₁ : τ ≤ τ₁ := min_le_left _ _
  set R_star : ℝ := R₀ + τ
  set R₁ : ℝ := R₀ + 2 * τ
  have hR₀_lt_star : R₀ < R_star := by dsimp only [R_star]; linarith only [hτ_pos]
  have hstar_lt_R₁ : R_star < R₁ := by dsimp only [R_star, R₁]; linarith only [hτ_pos]
  have hR₁_lt_3τ₁ : R₁ < R₀ + 3 * τ₁ := by dsimp only [R₁]; linarith only [hτ_pos, hτ_le_τ₁]
  set Rsq : ℝ := R₁ ^ 2 + 2 * η_p
  have hRsq_pos : 0 < Rsq := by positivity
  let ψ_p : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ What x + δ + (β_p / 2) * smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2)
  have hψp_cd : ContDiff ℝ 2 ψ_p :=
    (hWhat_cd2.add contDiff_const).add (contDiff_const.mul
      ((contDiff_smoothPosPart η_p).comp (contDiff_const.sub (contDiff_norm_sq_sub 2 x₀))))
  obtain ⟨Cp, -, hCp_bd, hCp_lo, hCp_hi⟩ := exists_deriv_smoothStep_bound hηp_pos
  set C_plus : ℝ := C_What + 2 * β_p * Cp * (Rsq + η_p)
  set Λ : ℝ := max (C_What / δ) (C_plus / δ) + 1
  have hCWhat_pos : 0 < C_What := by
    have hnn : 0 ≤ CWhat_raw := (norm_nonneg _).trans (hWhat2 x₀)
    dsimp only [C_What]; linarith only [hnn]
  have hCp_nn : 0 ≤ Cp := (deriv_smoothStep_nonneg hηp_pos 0).trans (hCp_bd 0)
  have hCplus_nn : 0 ≤ C_plus := by positivity
  have hΛ_pos : 0 < Λ := by
    have hnn : 0 ≤ max (C_What / δ) (C_plus / δ) :=
      (div_nonneg hCWhat_pos.le hδ_pos.le).trans (le_max_left _ _)
    dsimp only [Λ]; exact add_pos_of_nonneg_of_pos hnn one_pos
  -- Step 4: Choose small `ε, γ₀`, and `α_h = 3 * ε`.
  set M₀ : ℝ := 2 * MWhat + 2 * δ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  set ε : ℝ := min (min 1 (δ_h / 6)) (δ / (3 * R₀ ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  set γ₀ : ℝ := ε / M₀
  have hγ₀_pos : 0 < γ₀ := div_pos hε_pos hM₀_pos
  set α_h : ℝ := 3 * ε
  have hαh_pos : 0 < α_h := by positivity
  set ck : ℝ := (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹)
  -- Step 5: Define `c, q, f` and invoke `exists_global_c3_kHessian_solution`.
  let c : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ γ₀ + Λ * (1 - lpvRadCut x₀ R_star R₁ x)
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ c x * What x
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ ck * ε
  have hc_cd : ContDiff ℝ 2 c :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      ((lpv_cd_radCut x₀ R_star R₁ (⊤ : ℕ∞)).of_le (by simp))))
  have hc_lo : ∀ x, γ₀ ≤ c x := fun x ↦ by
    dsimp only [c]; nlinarith only [lpvRadCut_le_one x₀ R_star R₁ x, hΛ_pos]
  have hc_out : ∀ x, R₁ < ‖x - x₀‖ → c x = γ₀ + Λ := fun x hx ↦ by
    dsimp only [c]
    have h0 : lpvRadCut x₀ R_star R₁ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hb := tsupport_radialCutoff_subset_ball x₀ (by linarith only [hR₀, hR₀_lt_star])
          hstar_lt_R₁ hmem
        rw [Metric.mem_ball, dist_eq_norm] at hb; linarith only [hb, hx]
    rw [h0, sub_zero, mul_one]
  have hq_cd : ContDiff ℝ 2 q := hc_cd.mul hWhat_cd2
  have hq_out : ∀ x, R₀ + 4 * τ₁ < ‖x - x₀‖ → q x = 0 := fun x hx ↦ by
    dsimp only [q]; rw [hWhat_zero_out x hx, mul_zero]
  obtain ⟨Bc0, Bc1, Bc2, hBc0, hBc1, hBc2, hc0, hc1, hc2⟩ :=
    exists_c2_bounds_of_eq_const_outside_ball hc_cd hc_out
  obtain ⟨Bq0, Bq1, Bq2, -, -, -, hq0, hq1, hq2⟩ :=
    exists_c2_bounds_of_eq_const_outside_ball hq_cd hq_out
  obtain ⟨u, hu_cd3, hu_bdd, hu_strict, hu_eq⟩ := exists_global_c3_kHessian_solution hk1 hkN
    hε_pos hγ₀_pos (le_trans (le_trans hBc0 (le_max_left _ _)) (le_max_left _ _))
    (le_trans hBc1 (le_max_left _ _)) (le_trans hBc2 (le_max_left _ _))
    c q f hc_cd hq_cd contDiff_const hc_lo (fun _ ↦ le_rfl)
    (fun x ↦ (hc0 x).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x ↦ (hc1 x).trans (le_max_left _ _)) (fun x ↦ (hc2 x).trans (le_max_left _ _))
    (fun x ↦ (hq0 x).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun x ↦ (hq1 x).trans (le_max_right _ _)) (fun x ↦ (hq2 x).trans (le_max_right _ _))
    (fun _ ↦ by dsimp only [f]; exact le_max_right _ _)
    (fun _ ↦ by
      dsimp only [f]; rw [fderiv_const_apply, norm_zero]
      exact le_trans hBc1 (le_max_left _ _))
    (fun _ ↦ by
      have h0 : fderiv ℝ f = fun _ ↦ 0 :=
        funext fun _ ↦ by dsimp only [f]; exact fderiv_const_apply _
      rw [h0, fderiv_const_apply, norm_zero]
      exact le_trans hBc2 (le_max_left _ _))
  have hu_cd2 : ContDiff ℝ 2 u := hu_cd3.of_le (by norm_num)
  have hu_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + q x) • 1) :=
    fun x ↦ (hu_strict x).isKAdmissibleMatrix
  have hfk : ∀ x, f x ^ k = (Nat.choose N k : ℝ) * ε ^ k := fun _ ↦ by
    dsimp only [f, ck]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  -- Step 6: Upper barrier `δ / 2` gives `u ≤ δ / 2` globally.
  have hu_le_half : ∀ x, u x ≤ δ / 2 := global_kHessian_le_of_upper_barrier hk1 hkN hγ₀_pos hc_lo
    (fun _ ↦ by dsimp only [f, ck]; positivity) hu_cd2 contDiff_const hu_bdd
    ⟨δ / 2, fun _ ↦ by rw [abs_of_nonneg (by positivity)]⟩ hu_adm hu_eq fun x hA_adm ↦ by
      rw [hessianMatrix_const_eq_zero, zero_add] at hA_adm ⊢
      have ht_le : ε - c x * (δ / 2) + q x ≤ ε := by
        dsimp only [q]
        nlinarith only [hγ₀_pos.le.trans (hc_lo x), sub_nonneg.mpr (hWhat_le_half x)]
      have hsplit : ε • (1 : Matrix (Fin N) (Fin N) ℝ) =
          (ε - c x * (δ / 2) + q x) • 1 + (ε - (ε - c x * (δ / 2) + q x)) • 1 := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      have hmono := (elemSymmMatrix_le_add_posSemidef hkN hA_adm (isHermitian_smul_one _)
        (fun ξ ↦ by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (sub_nonneg.mpr ht_le)
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)))).2 k hk1 le_rfl
      calc elemSymmMatrix k ((ε - c x * (δ / 2) + q x) • 1)
          ≤ elemSymmMatrix k (ε • 1) := by rwa [← hsplit] at hmono
        _ = (Nat.choose N k : ℝ) * ε ^ k := elemSymmMatrix_smul_one hkN ε
        _ = f x ^ k := (hfk x).symm
  -- Step 7: Lower barrier `What - δ` gives `What - δ ≤ u` globally.
  have hΛδ_w : C_What ≤ Λ * δ :=
    (div_le_iff₀ hδ_pos).mp
      ((le_max_left _ _).trans (by dsimp only [Λ]; exact le_add_of_nonneg_right zero_le_one))
  have hlo_cond := fun x ↦ replace_lower_barrier_cond hk1 hkN hR₁_lt_3τ₁ h4τ₁_lt hτ₁_pos
    hδ_pos hε_pos hγ₀_pos hΛδ_w hWhat_cd2 hW_adm hWhat_eq_W hWhat_hess_bd hc_lo hc_out
    (fun _ ↦ rfl) hfk x
  have hu_ge_lo : ∀ x, What x - δ ≤ u x := global_kHessian_ge_of_lower_barrier hk1 hkN hγ₀_pos hc_lo
    hu_cd2 (hWhat_cd2.sub contDiff_const) hu_bdd
    ⟨MWhat + δ, fun x ↦ (abs_sub _ _).trans
      (by rw [abs_of_pos hδ_pos]; linarith only [hWhat0 x])⟩
    hu_adm hu_eq (fun x ↦ (hlo_cond x).1) (fun x ↦ (hlo_cond x).2)
  -- Step 8: Upper barrier `ψ_p` gives `u ≤ ψ_p` globally.
  have hψp_bdd : ∃ M : ℝ, ∀ x, |ψ_p x| ≤ M := by
    refine ⟨MWhat + δ + (β_p / 2) * (Rsq + η_p), fun x ↦ ?_⟩
    have hsp_nn : 0 ≤ smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2) := smoothPosPart_nonneg hηp_pos _
    have hsp_le : smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2) ≤ Rsq + η_p := by
      have h1 := smoothPosPart_le_max_add hηp_pos (t := Rsq - ‖x - x₀‖ ^ 2)
      have h2 : max 0 (Rsq - ‖x - x₀‖ ^ 2) ≤ Rsq :=
        max_le hRsq_pos.le (by linarith only [sq_nonneg ‖x - x₀‖])
      linarith only [h1, h2]
    dsimp only [ψ_p]; rw [abs_le]
    have hW0 := abs_le.mp (hWhat0 x)
    have hbp_nn : 0 ≤ (β_p / 2) * smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2) :=
      mul_nonneg (half_pos hβp_pos).le hsp_nn
    have hbp_le : (β_p / 2) * smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2) ≤ (β_p / 2) * (Rsq + η_p) :=
      mul_le_mul_of_nonneg_left hsp_le (half_pos hβp_pos).le
    have hRsq_nn : 0 ≤ (β_p / 2) * (Rsq + η_p) := by positivity
    constructor <;> linarith only [hW0.1, hW0.2, hδ_pos, hbp_nn, hbp_le, hRsq_nn]
  have hΛδ_p : C_plus ≤ Λ * δ :=
    (div_le_iff₀ hδ_pos).mp
      ((le_max_right _ _).trans (by dsimp only [Λ]; exact le_add_of_nonneg_right zero_le_one))
  have hu_le_ψp : ∀ x, u x ≤ ψ_p x := global_kHessian_le_of_upper_barrier hk1 hkN hγ₀_pos hc_lo
    (fun _ ↦ by dsimp only [f, ck]; positivity) hu_cd2 hψp_cd hu_bdd hψp_bdd hu_adm hu_eq
    fun x hA_adm ↦ replace_upper_barrier_cond hk1 hkN hδ_pos hγ₀_pos hΛ_pos hβp_pos hηp_pos rfl
      rfl rfl hΛδ_p hCp_bd hCp_lo hCp_hi hWhat_cd2 hWhat_hess_bd hc_lo hc_out (fun _ ↦ rfl) hfk
      x hA_adm
  -- Step 9: Define `h(x) = u(x) + (α_h / 2) * (‖x - x₀‖^2 - R₀^2) - δ / 2` and verify properties.
  let h : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    u x + (α_h / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) - δ / 2
  have hquad_cd3 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) :=
    contDiff_norm_sq_sub 3 x₀
  have hh_cd3 : ContDiff ℝ 3 h :=
    (hu_cd3.add (contDiff_const.mul (hquad_cd3.sub contDiff_const))).sub contDiff_const
  have hh_hess : ∀ x, euclidHessian h x = euclidHessian u x + α_h • 1 := fun x ↦ by
    have hq_hess : euclidHessian (fun y ↦ (α_h / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x = α_h • 1 := by
      let gq : ℝ → ℝ := fun s ↦ (α_h / 2) * (s - R₀ ^ 2)
      have h1 := hessianMatrix_comp_norm_sq (g := gq) x₀ x
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffAt)
      have hd1 : deriv gq = fun _ ↦ α_h / 2 := funext fun s ↦ by
        have hd : HasDerivAt gq ((α_h / 2) * 1) s :=
          ((hasDerivAt_id s).sub_const (R₀ ^ 2)).const_mul (α_h / 2)
        rw [hd.deriv, mul_one]
      have hd2 : deriv (deriv gq) (‖x - x₀‖ ^ 2) = 0 := by rw [hd1, deriv_const]
      rw [hd2, hd1] at h1
      change euclidHessian (fun y ↦ gq (‖y - x₀‖ ^ 2)) x = α_h • 1
      rw [h1, mul_zero, zero_smul, add_zero, show 2 * (α_h / 2) = α_h by ring]
    have h1 : euclidHessian h x =
        euclidHessian (fun y ↦ u y + (α_h / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x -
          euclidHessian (fun _ : EuclideanSpace ℝ (Fin N) ↦ δ / 2) x :=
      hessianMatrix_sub_of_contDiffAt (x := x)
        (hu_cd2.add
          (contDiff_const.mul ((hquad_cd3.of_le (by norm_num)).sub contDiff_const))).contDiffAt
        (contDiff_const (c := δ / 2)).contDiffAt
    have h2 : euclidHessian (fun y ↦ u y + (α_h / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x =
        euclidHessian u x + euclidHessian (fun y ↦ (α_h / 2) * (‖y - x₀‖ ^ 2 - R₀ ^ 2)) x :=
      hessianMatrix_add_of_contDiffAt (x := x) hu_cd2.contDiffAt
        (contDiff_const.mul ((hquad_cd3.of_le (by norm_num)).sub contDiff_const)).contDiffAt
    rw [h1, h2, hq_hess, hessianMatrix_const_eq_zero, sub_zero]
  have hu_diff_bd : ∀ x, |u x - What x| ≤ M₀ := fun x ↦ by
    rw [abs_le]
    have hW0 := abs_le.mp (hWhat0 x)
    dsimp only [M₀]
    constructor <;> linarith only [hW0.1, hW0.2, hu_ge_lo x, hu_le_half x, hMWhat_nn, hδ_pos]
  have hγ₀M₀ : γ₀ * M₀ = ε := div_mul_cancel₀ ε hM₀_pos.ne'
  have hc_on_R₀ : ∀ x ∈ Metric.ball x₀ R₀, c x = γ₀ := fun x hx ↦ by
    dsimp only [c]
    have hcl : x ∈ Metric.closedBall x₀ R_star :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hR₀_lt_star.le hx)
    rw [radialCutoff_eq_one_of_mem_closedBall x₀ (by linarith only [hR₀, hR₀_lt_star])
      hstar_lt_R₁ hcl, sub_self, mul_zero, add_zero]
  refine ⟨h, hh_cd3, fun x hx ↦ ?_, fun x hx hbad ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hcx := hc_on_R₀ x hx
    set θ : ℝ := α_h - (ε - c x * u x + q x)
    have hθ_pos : 0 < θ := by
      dsimp only [θ, α_h, q]; rw [hcx]
      have h1 := (abs_le.mp (hu_diff_bd x)).1
      have h2 : γ₀ * (-M₀) ≤ γ₀ * (u x - What x) := mul_le_mul_of_nonneg_left h1 hγ₀_pos.le
      linarith only [h2, hγ₀M₀, hε_pos]
    have hsplit : euclidHessian h x = (euclidHessian u x + (ε - c x * u x + q x) • 1) + θ • 1 := by
      rw [hh_hess x]; dsimp only [θ]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsplit]
    exact isStrictKAdmissibleMatrix_add_smul_one hkN (hu_adm x) hθ_pos
  · have hcx := hc_on_R₀ x hx
    set M : Matrix (Fin N) (Fin N) ℝ := euclidHessian h x - δ_h • 1
    set t : ℝ := δ_h - α_h + (ε - c x * u x + q x)
    have ht_gt : ε < t := by
      have hε_le : ε ≤ δ_h / 6 := (min_le_left _ _).trans (min_le_right _ _)
      have h1 := (abs_le.mp (hu_diff_bd x)).2
      have h2 : γ₀ * (u x - What x) ≤ γ₀ * M₀ := mul_le_mul_of_nonneg_left h1 hγ₀_pos.le
      dsimp only [t, α_h, q]; rw [hcx]; linarith only [hε_le, h2, hγ₀M₀, hε_pos]
    have hsplit : euclidHessian u x + (ε - c x * u x + q x) • 1 = M + t • 1 := by
      dsimp only [M, t]; rw [hh_hess x]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    have hSk_eq : elemSymmMatrix k (M + t • 1) = (Nat.choose N k : ℝ) * ε ^ k := by
      rw [← hsplit]
      have hSk_nn : 0 ≤ elemSymmMatrix k (euclidHessian u x + (ε - c x * u x + q x) • 1) :=
        ((isKAdmissibleMatrix_iff k _).mp (hu_adm x)).2 k hk1 le_rfl
      have h1 := congrArg (fun s : ℝ ↦ s ^ k) (hu_eq x)
      rw [kHessianRpow_def, ← Real.rpow_natCast, ← Real.rpow_mul hSk_nn,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, hfk x] at h1
      exact h1
    have hge := elemSymmMatrix_add_smul_one_ge hk1 hkN hbad.isKAdmissibleMatrix
      (hε_pos.trans ht_gt).le
    have hSkM_pos : 0 < elemSymmMatrix k M :=
      ((isStrictKAdmKW_iff k M).mp hbad).2 k hk1 le_rfl
    have hpow_lt : ε ^ k < t ^ k := pow_lt_pow_left₀ ht_gt hε_pos.le (by omega)
    have hmul_lt := mul_lt_mul_of_pos_left hpow_lt (Nat.cast_pos.mpr (Nat.choose_pos hkN))
    linarith only [hSk_eq, hge, hSkM_pos, hmul_lt]
  · have hnorm : ‖x - x₀‖ ≤ R₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hq_np : (α_h / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (half_pos hαh_pos).le (sub_nonpos.mpr hsq)
    dsimp only [h]; linarith only [hu_le_half x, hq_np]
  · have hW_eq : What x = W x :=
      hWhat_eq_W x (Metric.closedBall_subset_closedBall (by linarith only [hτ₁_pos]) hx)
    have hαR : (α_h / 2) * R₀ ^ 2 ≤ δ / 2 := by
      have h1 : ε * (3 * R₀ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have h2 : 3 * ε * R₀ ^ 2 ≤ δ := by linarith only [h1, hε_pos]
      dsimp only [α_h]; linarith only [h2]
    have hq_nn : 0 ≤ (α_h / 2) * ‖x - x₀‖ ^ 2 :=
      mul_nonneg (half_pos hαh_pos).le (sq_nonneg _)
    dsimp only [h]
    have h1 := hu_ge_lo x; rw [hW_eq] at h1
    have hsplit_q : (α_h / 2) * (‖x - x₀‖ ^ 2 - R₀ ^ 2) =
        (α_h / 2) * ‖x - x₀‖ ^ 2 - (α_h / 2) * R₀ ^ 2 := by ring
    rw [hsplit_q]
    linarith only [h1, hq_nn, hαR, hδ_le, hδ_pos]
  · have hnorm : ‖x - x₀‖ = R₀ := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
    have hW_eq : What x = W x :=
      hWhat_eq_W x (Metric.closedBall_subset_closedBall (by linarith only [hτ₁_pos])
        (Metric.sphere_subset_closedBall hx))
    have hR₁_diff : (β_p / 2) * (R₁ ^ 2 - R₀ ^ 2) ≤ δ / 2 := by
      have hτ2 : τ ≤ δ / (2 * β_p * (4 * R₀ + 4 * τ₁)) := min_le_right _ _
      have hfac : R₁ ^ 2 - R₀ ^ 2 = 2 * τ * (2 * R₀ + 2 * τ) := by dsimp only [R₁]; ring
      have hbound : 2 * R₀ + 2 * τ ≤ 4 * R₀ + 4 * τ₁ := by linarith only [hR₀, hτ_le_τ₁, hτ₁_pos]
      have hprod : 2 * β_p * τ * (4 * R₀ + 4 * τ₁) ≤ δ := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * β_p * (4 * R₀ + 4 * τ₁))).mp hτ2
        linarith only [h1]
      rw [hfac]
      have h1 : β_p * τ * (2 * R₀ + 2 * τ) ≤ β_p * τ * (4 * R₀ + 4 * τ₁) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      linarith only [h1, hprod]
    have hηp_bd : (β_p / 2) * (2 * η_p) ≤ δ / 2 := by
      dsimp only [η_p]
      have h1 : β_p / (2 * β_p + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hβp_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      have h3 : (β_p / 2) * (2 * (δ / (2 * β_p + 1))) = (β_p / (2 * β_p + 1)) * δ := by ring
      linarith only [h2, h3]
    have hsp_eq : smoothPosPart η_p (Rsq - ‖x - x₀‖ ^ 2) = Rsq - R₀ ^ 2 := by
      rw [hnorm]
      apply smoothPosPart_eq_self_of_le hηp_pos
      have hsq : R₀ ^ 2 ≤ R₁ ^ 2 :=
        pow_le_pow_left₀ hR₀.le (by dsimp only [R₁]; linarith only [hτ_pos]) 2
      dsimp only [Rsq]; linarith only [hsq, hηp_pos]
    have hu_bd : u x ≤ W x + 2 * δ := by
      have h1 := hu_le_ψp x; dsimp only [ψ_p] at h1; rw [hW_eq, hsp_eq] at h1
      have hsplit : Rsq - R₀ ^ 2 = (R₁ ^ 2 - R₀ ^ 2) + 2 * η_p := by dsimp only [Rsq]; ring
      rw [hsplit] at h1
      have hlin : (β_p / 2) * (R₁ ^ 2 - R₀ ^ 2 + 2 * η_p) =
          (β_p / 2) * (R₁ ^ 2 - R₀ ^ 2) + (β_p / 2) * (2 * η_p) := by ring
      linarith only [h1, hlin, hR₁_diff, hηp_bd]
    dsimp only [h]; rw [hnorm, sub_self, mul_zero, add_zero]
    linarith only [hu_bd, hδ_le, hδ_pos]

end AlmostKHarmonicReplacement

end TauCeti.PDE
