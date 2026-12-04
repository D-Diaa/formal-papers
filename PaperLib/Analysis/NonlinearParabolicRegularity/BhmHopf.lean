/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FermiAtlas
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Strong Parabolic Positivity and Parabolic Hopf Lemma on Smooth Cylinders

This module establishes the strong parabolic positivity principle and Parabolic Hopf lemma on
connected smooth cylinders `closure (cylDomain Ω)` (`n ≥ 2`, `Ω ⊆ ℝⁿ⁻¹` smooth connected).

The proof combines an explicit persistence barrier on interior balls, a one-step radial Gaussian
annulus barrier with general inner/outer radii `0 < ρ < R`, connectedness of `cylDomain Ω`, and
interior touching balls lifted from `exists_interiorTouchingBall_of_isSmoothBoundedDomain`.

## Main declarations

* `TauCeti.PDE.cyl_strict_pos_of_nonneg_supersol`: any nonnegative classical Neumann supersolution
  of `∂_t w + L_k w + Λ w ≥ 0` (`Λ ≥ 0`) with bounded drift that is strictly positive at one
  interior point `(t₀, x₀)` is strictly positive everywhere on `(t₀, ∞) × closure (cylDomain Ω)`.
-/

public section
noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ContDiff NNReal Laplacian

namespace TauCeti.PDE

section StrongPositivityAndHopf

variable {n : ℕ}

/-- Compact-ball persistence barrier: if `w ≥ 0` is a supersolution of `(∂_t + L_k + Λ) w ≥ 0`
on `[s₀, s₁] × closedBall x₀ r` (`r > 0`, `s₀ < s₁`) with `w s₀ ≥ η > 0` on `closedBall x₀ r`,
then `w ≥ η e^{-λ (t - s₀)} (1 - ‖x - x₀‖² / r²)²` on `[s₀, s₁] × closedBall x₀ r`. -/
private lemma ball_persistence_lower_bound {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M_k Λ s₀ s₁ r η : ℝ} (hMk : 0 ≤ M_k) (hΛ : 0 ≤ Λ) (hs : s₀ < s₁) (hr : 0 < r) (hη : 0 < η)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hk_bdd : ∀ x ∈ Metric.ball x₀ r, ‖k x‖ ≤ M_k)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc s₀ s₁ ×ˢ Metric.closedBall x₀ r))
    (hnonneg : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x₀ r, 0 ≤ w t x)
    (hdt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 (w t) x)
    (hinit : ∀ x ∈ Metric.closedBall x₀ r, η ≤ w s₀ x)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r,
      0 ≤ deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x + Λ * w t x) :
    ∃ lam > 0, ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x₀ r,
      η * Real.exp (-lam * (t - s₀)) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2) ^ 2 ≤ w t x := by
  let A : ℝ := (4 * (n : ℝ) + 4 * M_k * r) / r ^ 2
  let B : ℝ := 4 / r ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := by positivity
  let δ₀ : ℝ := min (1 / 2) (B / (A + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let lam : ℝ := Λ + A / δ₀ + 1
  have hlam_pos : 0 < lam := by positivity
  refine ⟨lam, hlam_pos, ?_⟩
  let ρ : ℝ → ℝ := fun u ↦ (1 - u / r ^ 2) ^ 2
  have hρ_cd : ContDiff ℝ 2 ρ := (contDiff_const.sub (contDiff_id.div_const (r ^ 2))).pow 2
  have hρ_d1 : ∀ u, deriv ρ u = -(2 / r ^ 2) * (1 - u / r ^ 2) := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / r ^ 2) (-(1 / r ^ 2)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const (r ^ 2))).congr_deriv
        (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).deriv
  have hρ_d2 : ∀ u, deriv (deriv ρ) u = 2 / r ^ 4 := fun u ↦ by
    have hEq : deriv ρ = fun s ↦ -(2 / r ^ 2) * (1 - s / r ^ 2) := funext hρ_d1
    rw [hEq]
    have ha : HasDerivAt (fun s : ℝ ↦ 1 - s / r ^ 2) (-(1 / r ^ 2)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const (r ^ 2))).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 / r ^ 2) * (1 - s / r ^ 2)) (2 / r ^ 4) u :=
      (ha.const_mul (-(2 / r ^ 2))).congr_deriv (by field_simp [hr.ne'])
    exact h1.deriv
  let b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ η * Real.exp (-lam * (t - s₀)) * ρ (‖x - x₀‖ ^ 2)
  let T : ℝ := s₁ - s₀
  have hT_pos : 0 < T := sub_pos.mpr hs
  let W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun τ x ↦ Real.exp (Λ * τ) * (w (s₀ + τ) x - b (s₀ + τ) x)
  have hb_cont : Continuous (Function.uncurry b) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const)))).mul
      (hρ_cd.continuous.comp ((continuous_snd.sub continuous_const).norm.pow 2))
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ Metric.closedBall x₀ r) := by
    have hshift : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s₀ + p.1, p.2))
        (Icc 0 T ×ˢ Metric.closedBall x₀ r) (Icc s₀ s₁ ×ˢ Metric.closedBall x₀ r) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have hw_sh : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w (s₀ + p.1) p.2)
        (Icc 0 T ×ˢ Metric.closedBall x₀ r) :=
      hcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hshift
    have hb_sh : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ b (s₀ + p.1) p.2) :=
      hb_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hw_sh.sub hb_sh.continuousOn)
  have hint_eq : interior (Metric.closedBall x₀ r) = Metric.ball x₀ r :=
    interior_closedBall x₀ hr.ne'
  have hb_c2 : ∀ t, ContDiff ℝ 2 (b t) := fun t ↦
    contDiff_const.mul (hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hW_ge : ∀ τ ∈ Icc 0 T, ∀ x ∈ Metric.closedBall x₀ r, 0 ≤ W τ x := by
    refine TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary
      (u := W) (b := fun _ x ↦ -k x) (m := 0) (isCompact_closedBall x₀ r) hW_cont ?_ ?_ ?_ ?_ ?_
    · intro τ hτ x hx
      rw [hint_eq] at hx
      exact contDiffAt_const.mul
        ((hc2 (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hx).sub (hb_c2 _).contDiffAt)
    · intro τ hτ x hx
      rw [hint_eq] at hx
      have h1 : DifferentiableAt ℝ (fun τ' ↦ w (s₀ + τ') x) τ :=
        (hdt (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hx).comp τ
          (differentiableAt_id.const_add s₀)
      have h2 : DifferentiableAt ℝ (fun τ' ↦ b (s₀ + τ') x) τ :=
        (((differentiableAt_id.const_add s₀ |>.sub_const s₀).const_mul (-lam)).exp.const_mul η
          |>.mul_const _)
      exact ((differentiableAt_id.const_mul Λ).exp).mul (h1.sub h2)
    · intro τ hτ x hx
      rw [hint_eq] at hx
      let t := s₀ + τ
      have ht_mem : t ∈ Ioo s₀ s₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hw_dt := (hdt t ht_mem x hx).hasDerivAt
      have hw_dt_sh : HasDerivAt (fun τ' ↦ w (s₀ + τ') x) (deriv (fun s ↦ w s x) t) τ := by
        have hc := hw_dt.comp τ ((hasDerivAt_id τ).const_add s₀)
        exact hc.congr_deriv (by ring)
      have hb_dt_sh : HasDerivAt (fun τ' ↦ b (s₀ + τ') x) (-lam * b t x) τ := by
        have hEq : (fun τ' ↦ b (s₀ + τ') x) =
            fun τ' ↦ (η * ρ (‖x - x₀‖ ^ 2)) * Real.exp (-lam * τ') :=
          funext fun τ' ↦ by dsimp only [b]; ring_nf
        rw [hEq]
        have he : HasDerivAt (fun τ' ↦ Real.exp (-lam * τ'))
            (-lam * Real.exp (-lam * τ)) τ :=
          ((hasDerivAt_id τ).const_mul (-lam)).exp.congr_deriv (by simp only [id_eq]; ring)
        exact (he.const_mul _).congr_deriv (by dsimp only [b, t]; ring_nf)
      have hW_dt : deriv (fun τ' ↦ W τ' x) τ =
          Real.exp (Λ * τ) *
            ((deriv (fun s ↦ w s x) t + Λ * w t x) - (-lam * b t x + Λ * b t x)) := by
        have he : HasDerivAt (fun τ' ↦ Real.exp (Λ * τ')) (Λ * Real.exp (Λ * τ)) τ :=
          ((hasDerivAt_id τ).const_mul Λ).exp.congr_deriv (by simp only [id_eq]; ring)
        have hprod := he.fun_mul (hw_dt_sh.fun_sub hb_dt_sh)
        rw [hprod.deriv]; ring
      have hw_c2 := hc2 t ht_mem x hx
      have hW_lap : Δ (W τ) x = Real.exp (Λ * τ) * (Δ (w t) x - Δ (b t) x) := by
        have hEq : W τ = Real.exp (Λ * τ) • (w t - b t) := rfl
        have hsub : ContDiffAt ℝ 2 (w t - b t) x := hw_c2.sub (hb_c2 t).contDiffAt
        rw [hEq, InnerProductSpace.laplacian_smul (Real.exp (Λ * τ)) hsub, smul_eq_mul,
          hw_c2.laplacian_sub (hb_c2 t).contDiffAt]
      have hW_fd : fderiv ℝ (W τ) x (-k x) =
          Real.exp (Λ * τ) *
            (-inner ℝ (k x) (gradient (w t) x) + inner ℝ (k x) (gradient (b t) x)) := by
        have hfd := (((hw_c2.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
          ((hb_c2 t).differentiable (by norm_num) x).hasFDerivAt).const_mul
          (Real.exp (Λ * τ)))
        change fderiv ℝ (fun y ↦ Real.exp (Λ * τ) * (w t y - b t y)) x (-k x) = _
        rw [hfd.fderiv]
        have hgw : fderiv ℝ (w t) x (k x) = inner ℝ (k x) (gradient (w t) x) := by
          rw [real_inner_comm (gradient (w t) x) (k x), gradient,
            InnerProductSpace.toDual_symm_apply]
        have hgb : fderiv ℝ (b t) x (k x) = inner ℝ (k x) (gradient (b t) x) := by
          rw [real_inner_comm (gradient (b t) x) (k x), gradient,
            InnerProductSpace.toDual_symm_apply]
        simp only [smul_apply, sub_apply, smul_eq_mul, map_neg, hgw, hgb]
        ring
      -- Compute `Δ(b t) x` and `∇(b t) x` via `laplacian_comp_norm_sq`.
      have hlap_b : Δ (b t) x = η * Real.exp (-lam * (t - s₀)) *
          (8 * ‖x - x₀‖ ^ 2 / r ^ 4 - 4 * (n : ℝ) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2) / r ^ 2) := by
        have hsh : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2)) x =
            Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2)) (x - x₀) := by
          have h1 := congrFun (TauCeti.laplacian_comp_add_right
            (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2)) (-x₀)) x
          simpa [sub_eq_add_neg, add_comm] using h1
        have hrc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2)) x :=
          (hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
        have hEq : b t = (η * Real.exp (-lam * (t - s₀))) •
            fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2) := rfl
        rw [hEq, InnerProductSpace.laplacian_smul _ hrc, smul_eq_mul, hsh,
          hρ_cd.laplacian_comp_norm_sq, hρ_d1, hρ_d2, finrank_euclideanSpace_fin]
        ring
      have hgr_b : gradient (b t) x =
          (η * Real.exp (-lam * (t - s₀)) * (-(4 / r ^ 2) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2))) •
            (x - x₀) := by
        have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2)
            ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
          have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
              (ContinuousLinearMap.id ℝ _) x := by
            simpa using (hasFDerivAt_id x).fun_sub (hasFDerivAt_const x₀ x)
          have h1 := (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub
          refine h1.congr_fderiv ?_
          ext v; simp [two_smul]
        have hcomp :=
          (((hρ_cd.differentiable (by norm_num) (‖x - x₀‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
            x hnsq).const_mul (η * Real.exp (-lam * (t - s₀))))
        have hEq_b : b t = fun y ↦
            η * Real.exp (-lam * (t - s₀)) * (ρ ∘ fun y ↦ ‖y - x₀‖ ^ 2) y := rfl
        apply ext_inner_right ℝ
        intro v
        rw [gradient, InnerProductSpace.toDual_symm_apply, hEq_b, hcomp.fderiv]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial,
          hρ_d1]
        ring
      -- Check subsolution inequality for `b` on `ball x₀ r`.
      have hx_lt : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_norm_le : ‖x - x₀‖ ≤ r := hx_lt.le
      let q : ℝ := 1 - ‖x - x₀‖ ^ 2 / r ^ 2
      have hq_pos : 0 < q := by
        have hsq_lt : ‖x - x₀‖ ^ 2 < r ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (x - x₀)]) hx_lt
        have hdiv_lt : ‖x - x₀‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hsq_lt
        dsimp only [q]; linarith
      have hq_le : q ≤ 1 := by
        have hdiv_nn : 0 ≤ ‖x - x₀‖ ^ 2 / r ^ 2 := by positivity
        dsimp only [q]; linarith
      have hb_sub :
          -lam * b t x - Δ (b t) x + inner ℝ (k x) (gradient (b t) x) + Λ * b t x ≤ 0 := by
        have hfac : 0 < η * Real.exp (-lam * (t - s₀)) := mul_pos hη (Real.exp_pos _)
        have hinner_bd : inner ℝ (k x) (gradient (b t) x) ≤
            η * Real.exp (-lam * (t - s₀)) * (4 * M_k * r / r ^ 2 * q) := by
          rw [hgr_b, inner_smul_right]
          have hcs : |inner ℝ (k x) (x - x₀)| ≤ M_k * r :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hk_bdd x hx) hx_norm_le (norm_nonneg _) hMk)
          have h1 : -(M_k * r) ≤ inner ℝ (k x) (x - x₀) := (abs_le.mp hcs).1
          have hcoef : 0 ≤ η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q) := by positivity
          have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hcoef
          calc η * Real.exp (-lam * (t - s₀)) * (-(4 / r ^ 2) * q) * inner ℝ (k x) (x - x₀)
              = η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q) *
                  (-inner ℝ (k x) (x - x₀)) := by ring
            _ ≤ η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q) * (- -(M_k * r)) := hmul
            _ = η * Real.exp (-lam * (t - s₀)) * (4 * M_k * r / r ^ 2 * q) := by ring
        have h1q : ‖x - x₀‖ ^ 2 / r ^ 4 = (1 - q) / r ^ 2 := by
          dsimp only [q]; field_simp [hr.ne']; ring
        have hrew_lap : Δ (b t) x = η * Real.exp (-lam * (t - s₀)) *
            (8 * (1 - q) / r ^ 2 - 4 * (n : ℝ) * q / r ^ 2) := by
          rw [hlap_b, show 8 * ‖x - x₀‖ ^ 2 / r ^ 4 = 8 * (‖x - x₀‖ ^ 2 / r ^ 4) by ring, h1q]
          dsimp only [q]; ring
        have hA_eq : 4 * (n : ℝ) * q / r ^ 2 + 4 * M_k * r / r ^ 2 * q = A * q := by
          dsimp only [A]; ring
        have hb_eq : b t x = η * Real.exp (-lam * (t - s₀)) * q ^ 2 := rfl
        have halg : -lam * b t x - Δ (b t) x + inner ℝ (k x) (gradient (b t) x) + Λ * b t x ≤
            η * Real.exp (-lam * (t - s₀)) *
              ((Λ - lam) * q ^ 2 - 8 * (1 - q) / r ^ 2 + A * q) := by
          calc -lam * b t x - Δ (b t) x + inner ℝ (k x) (gradient (b t) x) + Λ * b t x
              ≤ -lam * b t x - Δ (b t) x +
                  η * Real.exp (-lam * (t - s₀)) * (4 * M_k * r / r ^ 2 * q) + Λ * b t x := by
                linarith [hinner_bd]
            _ = η * Real.exp (-lam * (t - s₀)) *
                  ((Λ - lam) * q ^ 2 - 8 * (1 - q) / r ^ 2 +
                    (4 * (n : ℝ) * q / r ^ 2 + 4 * M_k * r / r ^ 2 * q)) := by
                rw [hb_eq, hrew_lap]; ring
            _ = η * Real.exp (-lam * (t - s₀)) *
                  ((Λ - lam) * q ^ 2 - 8 * (1 - q) / r ^ 2 + A * q) := by rw [hA_eq]
        refine halg.trans (mul_nonpos_of_nonneg_of_nonpos hfac.le ?_)
        have hΛlam : Λ - lam = -(A / δ₀ + 1) := by dsimp only [lam]; ring
        by_cases hq_sm : q ≤ δ₀
        · have h12 : q ≤ 1 / 2 := hq_sm.trans (min_le_left _ _)
          have hAB : q ≤ B / (A + 1) := hq_sm.trans (min_le_right _ _)
          have hAq : A * q ≤ B := by
            have h1 : (A + 1) * q ≤ B := (le_div_iff₀' (by positivity)).mp hAB
            linarith [hq_pos]
          have h8 : B ≤ 8 * (1 - q) / r ^ 2 := by
            dsimp only [B]; rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hr)]; linarith
          have hq2_np : (Λ - lam) * q ^ 2 ≤ 0 := by
            rw [hΛlam]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg q)
          linarith
        · push Not at hq_sm
          have hAq : A * q ≤ (A / δ₀) * q ^ 2 := by
            have h1 : A * δ₀ ≤ A * q := mul_le_mul_of_nonneg_left hq_sm.le hA_nn
            have h2 : A ≤ (A / δ₀) * q := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀_pos]; linarith
            calc A * q ≤ ((A / δ₀) * q) * q := mul_le_mul_of_nonneg_right h2 hq_pos.le
              _ = (A / δ₀) * q ^ 2 := by ring
          have h8nn : 0 ≤ 8 * (1 - q) / r ^ 2 := div_nonneg (by linarith) (sq_nonneg r)
          have hlam_q2 : (Λ - lam) * q ^ 2 = -(A / δ₀) * q ^ 2 - q ^ 2 := by rw [hΛlam]; ring
          linarith [sq_nonneg q]
      rw [hW_lap, hW_fd, hW_dt, ← mul_add]
      have hwp := hpde t ht_mem x hx
      rw [stationaryDriftOp_apply] at hwp
      have hexp_pos : 0 < Real.exp (Λ * τ) := Real.exp_pos _
      have hcomb : (Δ (w t) x - Δ (b t) x) +
          (-inner ℝ (k x) (gradient (w t) x) + inner ℝ (k x) (gradient (b t) x)) ≤
          (deriv (fun s ↦ w s x) t + Λ * w t x) - (-lam * b t x + Λ * b t x) := by
        linarith
      exact mul_le_mul_of_nonneg_left hcomb hexp_pos.le
    · intro x hx
      simp only [W, mul_zero, Real.exp_zero, one_mul, add_zero, b, sub_self]
      have hρ_le : ρ (‖x - x₀‖ ^ 2) ≤ 1 := by
        have hx_le : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have hsq : ‖x - x₀‖ ^ 2 / r ^ 2 ≤ 1 :=
          (div_le_one (sq_pos_of_pos hr)).mpr
            (sq_le_sq' (by linarith [norm_nonneg (x - x₀)]) hx_le)
        have hnn : 0 ≤ ‖x - x₀‖ ^ 2 / r ^ 2 := by positivity
        dsimp only [ρ]; nlinarith
      nlinarith [hinit x hx]
    · intro τ hτ x hx
      have hnorm_eq : ‖x - x₀‖ = r := by
        rw [frontier_closedBall x₀ hr.ne', Metric.mem_sphere, dist_eq_norm] at hx; exact hx
      have hb0 : b (s₀ + τ) x = 0 := by
        dsimp only [b, ρ]; rw [hnorm_eq, div_self (sq_pos_of_pos hr).ne']; ring
      have hx_cl : x ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm_eq]
      dsimp only [W]
      rw [hb0, sub_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (hnonneg (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hx_cl)
  intro t ht x hx
  have h1 := hW_ge (t - s₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  dsimp only [W] at h1
  rw [add_sub_cancel] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  linarith

/-- **One-step Gaussian annulus spreading & parabolic Hopf barrier** for general `0 < ρ < R`:
if `w ≥ 0` is a supersolution of `(∂_t + L_k + Λ) w ≥ 0` on `[s₀, s₁] × {ρ ≤ ‖x - x_c‖ ≤ R}`
and `w ≥ η > 0` on `[s₀, s₁] × {‖x - x_c‖ = ρ}`, then there exists `β > 0` with
`w(s₁, x) ≥ η (e^{-β ‖x - x_c‖²} - e^{-β R²})` on `{ρ ≤ ‖x - x_c‖ ≤ R}`. -/
private lemma annulus_gaussian_lower_bound
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M_k Λ s₀ s₁ ρ R η : ℝ} (hMk : 0 ≤ M_k) (hΛ : 0 ≤ Λ) (hs : s₀ < s₁)
    (hρ : 0 < ρ) (hρR : ρ < R) (hη : 0 < η) {x_c : EuclideanSpace ℝ (Fin n)}
    (hk_bdd : ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ, ‖k x‖ ≤ M_k)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w)
      (Icc s₀ s₁ ×ˢ (Metric.closedBall x_c R \ Metric.ball x_c ρ)))
    (hnonneg : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x_c R \ Metric.ball x_c ρ, 0 ≤ w t x)
    (hdt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      ContDiffAt ℝ 2 (w t) x)
    (hinner : ∀ t ∈ Icc s₀ s₁, ∀ x, ‖x - x_c‖ = ρ → η ≤ w t x)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      0 ≤ deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x + Λ * w t x) :
    ∃ β > 0, ∀ x ∈ Metric.closedBall x_c R \ Metric.ball x_c ρ,
      η * (Real.exp (-β * ‖x - x_c‖ ^ 2) - Real.exp (-β * R ^ 2)) ≤ w s₁ x := by
  have hR_pos : 0 < R := hρ.trans hρR
  let T : ℝ := s₁ - s₀
  have hT_pos : 0 < T := sub_pos.mpr hs
  let c₀ : ℝ := (R ^ 2 - ρ ^ 2) / T + 2 * ((n : ℝ) + M_k * R) + Λ + 1
  have hc₀_pos : 0 < c₀ := by
    have hRρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
    positivity
  let β : ℝ := max 1 (c₀ / (4 * ρ ^ 2))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  let α : ℝ := β * (R ^ 2 - ρ ^ 2) / T
  have hα_pos : 0 < α := by
    have hRρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
    positivity
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x_c R \ Metric.ball x_c ρ
  have hK_compact : IsCompact K := (isCompact_closedBall x_c R).diff Metric.isOpen_ball
  have hint_K : interior K ⊆ Metric.ball x_c R \ Metric.closedBall x_c ρ := by
    intro x hx
    have h1 : x ∈ interior (Metric.closedBall x_c R) :=
      interior_mono Set.sdiff_subset hx
    rw [interior_closedBall x_c hR_pos.ne'] at h1
    have h2 : x ∉ Metric.closedBall x_c ρ := by
      intro hcl
      rw [Metric.mem_closedBall] at hcl
      rcases eq_or_lt_of_le hcl with heq | hlt
      · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hsub : Metric.ball x δ ⊆ K := hδ.trans interior_subset
        let t_sm : ℝ := min (1 / 2) (δ / (2 * ρ))
        have ht_pos : 0 < t_sm := lt_min (by norm_num) (by positivity)
        let y : EuclideanSpace ℝ (Fin n) := x - t_sm • (x - x_c)
        have hy_dist : dist y x < δ := by
          rw [dist_eq_norm, show y - x = -(t_sm • (x - x_c)) by dsimp only [y]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm, heq]
          have hle : t_sm ≤ δ / (2 * ρ) := min_le_right _ _
          have hmul : t_sm * ρ ≤ δ / 2 := by
            calc t_sm * ρ ≤ (δ / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right hle hρ.le
              _ = δ / 2 := by field_simp [hρ.ne']
          linarith
        have hy_in : y ∈ Metric.ball x_c ρ := by
          rw [Metric.mem_ball, dist_eq_norm,
            show y - x_c = (1 - t_sm) • (x - x_c) by dsimp only [y]; module,
            norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [min_le_left (1 / 2) (δ / (2 * ρ))]),
            ← dist_eq_norm, heq]
          nlinarith
        exact (hsub hy_dist).2 hy_in
      · exact (interior_subset hx).2 (Metric.mem_ball.mpr hlt)
    exact ⟨h1, h2⟩
  have hfr_K : ∀ x ∈ frontier K, ‖x - x_c‖ = R ∨ ‖x - x_c‖ = ρ := fun x hx ↦ by
    have hxK : x ∈ K := hK_compact.isClosed.closure_eq ▸ hx.1
    have hleR : ‖x - x_c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxK.1
    have hgeρ : ρ ≤ ‖x - x_c‖ := by
      have := hxK.2; rw [Metric.mem_ball, dist_eq_norm, not_lt] at this; exact this
    by_contra hneither
    push Not at hneither
    have hltR : ‖x - x_c‖ < R := lt_of_le_of_ne hleR hneither.1
    have hgtρ : ρ < ‖x - x_c‖ := lt_of_le_of_ne hgeρ (Ne.symm hneither.2)
    have hopen : IsOpen (Metric.ball x_c R \ Metric.closedBall x_c ρ) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hsub : Metric.ball x_c R \ Metric.closedBall x_c ρ ⊆ K := fun y hy ↦
      ⟨Metric.ball_subset_closedBall hy.1, fun hb ↦ hy.2 (Metric.ball_subset_closedBall hb)⟩
    have hx_int : x ∈ interior K :=
      interior_maximal hsub hopen ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]),
        fun hcl ↦ by rw [Metric.mem_closedBall, dist_eq_norm] at hcl; linarith⟩
    exact hx.2 hx_int
  let E : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ Real.exp (-β * ‖x - x_c‖ ^ 2 - α * (s₁ - t))
  let b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ η * (E t x - Real.exp (-β * R ^ 2))
  let W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun τ x ↦ Real.exp (Λ * τ) * (w (s₀ + τ) x - b (s₀ + τ) x)
  have hE_cont : Continuous (Function.uncurry E) := Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_snd.sub continuous_const).norm.pow 2)).sub
      (continuous_const.mul (continuous_const.sub continuous_fst)))
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ K) := by
    have hshift : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s₀ + p.1, p.2))
        (Icc 0 T ×ˢ K) (Icc s₀ s₁ ×ˢ K) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have hw_sh := hcont.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hshift
    have hb_sh : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ b (s₀ + p.1) p.2) :=
      (continuous_const.mul ((hE_cont.comp ((continuous_const.add continuous_fst).prodMk
        continuous_snd)).sub continuous_const))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hw_sh.sub hb_sh.continuousOn)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-β * u)
  have hg_cd : ContDiff ℝ 2 g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hE_split : ∀ t x, E t x = Real.exp (-α * (s₁ - t)) * g (‖x - x_c‖ ^ 2) := fun t x ↦ by
    dsimp only [E, g]
    rw [show -β * ‖x - x_c‖ ^ 2 - α * (s₁ - t) = -α * (s₁ - t) + (-β * ‖x - x_c‖ ^ 2) by ring,
      Real.exp_add]
  have hb_split : ∀ t, b t = fun x ↦ (η * Real.exp (-α * (s₁ - t))) * g (‖x - x_c‖ ^ 2) -
      η * Real.exp (-β * R ^ 2) := fun t ↦ funext fun x ↦ by
    dsimp only [b]; rw [hE_split t x]; ring
  have hb_c2 : ∀ t, ContDiff ℝ 2 (b t) := fun t ↦ by
    rw [hb_split t]
    exact (contDiff_const.mul (hg_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sub
      contDiff_const
  have hW_ge : ∀ τ ∈ Icc 0 T, ∀ x ∈ K, 0 ≤ W τ x := by
    refine TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary
      (u := W) (b := fun _ x ↦ -k x) (m := 0) hK_compact hW_cont ?_ ?_ ?_ ?_ ?_
    · intro τ hτ x hx
      exact contDiffAt_const.mul
        ((hc2 (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x (hint_K hx)).sub
          (hb_c2 _).contDiffAt)
    · intro τ hτ x hx
      have h1 : DifferentiableAt ℝ (fun τ' ↦ w (s₀ + τ') x) τ :=
        (hdt (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x (hint_K hx)).comp τ
          (differentiableAt_id.const_add s₀)
      have h2 : DifferentiableAt ℝ (fun τ' ↦ b (s₀ + τ') x) τ :=
        (((((differentiableAt_const _).sub (differentiableAt_id.const_add s₀)).const_mul α
          |>.const_sub _).exp.sub_const _).const_mul η)
      exact ((differentiableAt_id.const_mul Λ).exp).mul (h1.sub h2)
    · intro τ hτ x hx
      have hx_open := hint_K hx
      let t := s₀ + τ
      have ht_mem : t ∈ Ioo s₀ s₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hw_dt := (hdt t ht_mem x hx_open).hasDerivAt
      have hw_dt_sh : HasDerivAt (fun τ' ↦ w (s₀ + τ') x) (deriv (fun s ↦ w s x) t) τ :=
        (hw_dt.comp τ ((hasDerivAt_id τ).const_add s₀)).congr_deriv (by ring)
      have hb_dt_sh : HasDerivAt (fun τ' ↦ b (s₀ + τ') x) (η * α * E t x) τ := by
        have hlin : HasDerivAt (fun τ' : ℝ ↦ -β * ‖x - x_c‖ ^ 2 - α * (s₁ - (s₀ + τ'))) α τ := by
          have h1 : HasDerivAt (fun τ' : ℝ ↦ s₁ - (s₀ + τ')) (-1) τ :=
            ((hasDerivAt_const τ s₁).fun_sub ((hasDerivAt_id τ).const_add s₀)).congr_deriv
              (by ring)
          exact ((hasDerivAt_const τ (-β * ‖x - x_c‖ ^ 2)).fun_sub (h1.const_mul α)).congr_deriv
            (by ring)
        exact (((hlin.exp).sub_const _).const_mul η).congr_deriv (by dsimp only [E, t]; ring)
      have hW_dt : deriv (fun τ' ↦ W τ' x) τ =
          Real.exp (Λ * τ) *
            ((deriv (fun s ↦ w s x) t + Λ * w t x) - (η * α * E t x + Λ * b t x)) := by
        have he : HasDerivAt (fun τ' ↦ Real.exp (Λ * τ')) (Λ * Real.exp (Λ * τ)) τ :=
          ((hasDerivAt_id τ).const_mul Λ).exp.congr_deriv (by simp only [id_eq]; ring)
        rw [(he.fun_mul (hw_dt_sh.fun_sub hb_dt_sh)).deriv]; ring
      have hw_c2 := hc2 t ht_mem x hx_open
      have hW_lap : Δ (W τ) x = Real.exp (Λ * τ) * (Δ (w t) x - Δ (b t) x) := by
        have hEq : W τ = Real.exp (Λ * τ) • (w t - b t) := rfl
        have hsub : ContDiffAt ℝ 2 (w t - b t) x := hw_c2.sub (hb_c2 t).contDiffAt
        rw [hEq, InnerProductSpace.laplacian_smul (Real.exp (Λ * τ)) hsub, smul_eq_mul,
          hw_c2.laplacian_sub (hb_c2 t).contDiffAt]
      have hW_fd : fderiv ℝ (W τ) x (-k x) =
          Real.exp (Λ * τ) *
            (-inner ℝ (k x) (gradient (w t) x) + inner ℝ (k x) (gradient (b t) x)) := by
        have hfd := (((hw_c2.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
          ((hb_c2 t).differentiable (by norm_num) x).hasFDerivAt).const_mul
          (Real.exp (Λ * τ)))
        change fderiv ℝ (fun y ↦ Real.exp (Λ * τ) * (w t y - b t y)) x (-k x) = _
        rw [hfd.fderiv]
        have hgw : fderiv ℝ (w t) x (k x) = inner ℝ (k x) (gradient (w t) x) := by
          rw [real_inner_comm (gradient (w t) x) (k x), gradient,
            InnerProductSpace.toDual_symm_apply]
        have hgb : fderiv ℝ (b t) x (k x) = inner ℝ (k x) (gradient (b t) x) := by
          rw [real_inner_comm (gradient (b t) x) (k x), gradient,
            InnerProductSpace.toDual_symm_apply]
        simp only [smul_apply, sub_apply, smul_eq_mul, map_neg, hgw, hgb]
        ring
      have hg_d1 : ∀ u, deriv g u = -β * g u := fun u ↦
        (((hasDerivAt_id u).const_mul (-β)).exp.congr_deriv
          (by dsimp only [g]; simp only [id_eq]; ring)).deriv
      have hg_d2 : ∀ u, deriv (deriv g) u = β ^ 2 * g u := fun u ↦ by
        rw [show deriv g = fun s ↦ -β * g s from funext hg_d1]
        exact ((((hasDerivAt_id u).const_mul (-β)).exp.const_mul (-β)).congr_deriv
          (by dsimp only [g]; simp only [id_eq]; ring)).deriv
      have hlap_b : Δ (b t) x = η * E t x * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (n : ℝ)) := by
        have hsh : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y - x_c‖ ^ 2)) x =
            Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) (x - x_c) := by
          have h1 := congrFun (TauCeti.laplacian_comp_add_right
            (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) (-x_c)) x
          simpa [sub_eq_add_neg, add_comm] using h1
        have hgc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y - x_c‖ ^ 2)) x :=
          (hg_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
        have hEq_sub : b t = ((η * Real.exp (-α * (s₁ - t))) •
            fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y - x_c‖ ^ 2)) -
            fun _ ↦ η * Real.exp (-β * R ^ 2) := hb_split t
        have hsm : ContDiffAt ℝ 2 ((η * Real.exp (-α * (s₁ - t))) •
            fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y - x_c‖ ^ 2)) x :=
          contDiffAt_const.smul hgc
        rw [hEq_sub, hsm.laplacian_sub contDiffAt_const]
        have hlc : Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ η * Real.exp (-β * R ^ 2)) x = 0 := by
          rw [InnerProductSpace.laplacian_const]; rfl
        rw [hlc, sub_zero, InnerProductSpace.laplacian_smul _ hgc, smul_eq_mul, hsh,
          hg_cd.laplacian_comp_norm_sq, hg_d1, hg_d2, finrank_euclideanSpace_fin, hE_split t x]
        ring
      have hgr_b : gradient (b t) x = (-2 * β * η * E t x) • (x - x_c) := by
        have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x_c‖ ^ 2)
            ((2 : ℝ) • innerSL ℝ (x - x_c)) x := by
          have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x_c)
              (ContinuousLinearMap.id ℝ _) x := by
            simpa using (hasFDerivAt_id x).fun_sub (hasFDerivAt_const x_c x)
          have h1 := (hasStrictFDerivAt_norm_sq (x - x_c)).hasFDerivAt.comp x hsub
          refine h1.congr_fderiv ?_
          ext v; simp [two_smul]
        have hfd :=
          ((((hg_cd.differentiable (by norm_num) (‖x - x_c‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
            x hnsq).const_mul (η * Real.exp (-α * (s₁ - t)))).fun_sub
              (hasFDerivAt_const (η * Real.exp (-β * R ^ 2)) x))
        dsimp only [Function.comp_def] at hfd
        apply ext_inner_right ℝ
        intro v
        rw [gradient, InnerProductSpace.toDual_symm_apply, hb_split t, hfd.fderiv]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_zero,
          inner_smul_left, conj_trivial, hg_d1, hE_split t x]
        ring
      -- Check subsolution inequality for `b` on the open annulus `{ρ < ‖x - x_c‖ < R}`.
      have hx_ltR : ‖x - x_c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx_open.1
      have hx_gtρ : ρ < ‖x - x_c‖ := by
        have := hx_open.2; rw [Metric.mem_closedBall, dist_eq_norm, not_le] at this; exact this
      have hb_le : b t x ≤ η * E t x := by
        dsimp only [b]; linarith [mul_pos hη (Real.exp_pos (-β * R ^ 2))]
      have hinner_bd : inner ℝ (k x) (gradient (b t) x) ≤ η * E t x * (2 * β * M_k * R) := by
        rw [hgr_b, inner_smul_right]
        have hcs : |inner ℝ (k x) (x - x_c)| ≤ M_k * R :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hk_bdd x hx_open) hx_ltR.le (norm_nonneg _) hMk)
        have h1 : -(M_k * R) ≤ inner ℝ (k x) (x - x_c) := (abs_le.mp hcs).1
        have hpos : 0 < 2 * β * η * E t x := by positivity
        have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hpos.le
        calc -2 * β * η * E t x * inner ℝ (k x) (x - x_c)
            = 2 * β * η * E t x * (-inner ℝ (k x) (x - x_c)) := by ring
          _ ≤ 2 * β * η * E t x * (- -(M_k * R)) := hmul
          _ = η * E t x * (2 * β * M_k * R) := by ring
      have hβ_dom : α + 2 * β * (n : ℝ) + 2 * β * M_k * R + Λ ≤ 4 * β ^ 2 * ρ ^ 2 := by
        have h1 : c₀ ≤ 4 * β * ρ ^ 2 := by
          have := le_max_right (1 : ℝ) (c₀ / (4 * ρ ^ 2))
          rw [div_le_iff₀ (by positivity)] at this
          linarith
        have h2 : c₀ * β ≤ 4 * β ^ 2 * ρ ^ 2 := by
          calc c₀ * β ≤ (4 * β * ρ ^ 2) * β := mul_le_mul_of_nonneg_right h1 hβ_pos.le
            _ = 4 * β ^ 2 * ρ ^ 2 := by ring
        have hα_eq : (R ^ 2 - ρ ^ 2) / T * β = α := by dsimp only [α]; ring
        have hΛ_le : Λ ≤ Λ * β := le_mul_of_one_le_right hΛ hβ_ge1
        have h3 : α + 2 * β * (n : ℝ) + 2 * β * M_k * R + Λ ≤ c₀ * β := by
          have hc₀β : c₀ * β = α + 2 * β * (n : ℝ) + 2 * β * M_k * R + Λ * β + β := by
            dsimp only [c₀]; rw [← hα_eq]; ring
          linarith
        linarith
      have h4sq : 4 * β ^ 2 * ρ ^ 2 ≤ 4 * β ^ 2 * ‖x - x_c‖ ^ 2 := by
        have : ρ ^ 2 ≤ ‖x - x_c‖ ^ 2 := sq_le_sq' (by linarith) hx_gtρ.le
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hb_sub :
          η * α * E t x - Δ (b t) x + inner ℝ (k x) (gradient (b t) x) + Λ * b t x ≤ 0 := by
        have hE_pos : 0 < η * E t x := mul_pos hη (Real.exp_pos _)
        have hΛ_le : Λ * b t x ≤ Λ * (η * E t x) := mul_le_mul_of_nonneg_left hb_le hΛ
        have hcoef_np :
            α - (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (n : ℝ)) + 2 * β * M_k * R + Λ ≤ 0 := by
          linarith
        calc η * α * E t x - Δ (b t) x + inner ℝ (k x) (gradient (b t) x) + Λ * b t x
            ≤ η * α * E t x - η * E t x * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (n : ℝ)) +
                η * E t x * (2 * β * M_k * R) + Λ * (η * E t x) := by
              rw [hlap_b]; linarith [hinner_bd, hΛ_le]
          _ = (η * E t x) *
                (α - (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (n : ℝ)) + 2 * β * M_k * R + Λ) := by
              ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE_pos.le hcoef_np
      rw [hW_lap, hW_fd, hW_dt, ← mul_add]
      have hwp := hpde t ht_mem x hx_open
      rw [stationaryDriftOp_apply] at hwp
      have hexp_pos : 0 < Real.exp (Λ * τ) := Real.exp_pos _
      have hcomb : (Δ (w t) x - Δ (b t) x) +
          (-inner ℝ (k x) (gradient (w t) x) + inner ℝ (k x) (gradient (b t) x)) ≤
          (deriv (fun s ↦ w s x) t + Λ * w t x) - (η * α * E t x + Λ * b t x) := by
        linarith
      exact mul_le_mul_of_nonneg_left hcomb hexp_pos.le
    · intro x hx
      have hgeρ : ρ ≤ ‖x - x_c‖ := by
        have := hx.2; rw [Metric.mem_ball, dist_eq_norm, not_lt] at this; exact this
      have hsq : ρ ^ 2 ≤ ‖x - x_c‖ ^ 2 := sq_le_sq' (by linarith) hgeρ
      have hexp_le : E s₀ x ≤ Real.exp (-β * R ^ 2) := by
        apply Real.exp_le_exp.mpr
        dsimp only [α, T]
        have hcancel : β * (R ^ 2 - ρ ^ 2) / (s₁ - s₀) * (s₁ - s₀) = β * (R ^ 2 - ρ ^ 2) :=
          div_mul_cancel₀ _ hT_pos.ne'
        nlinarith
      have hb_nonpos : b s₀ x ≤ 0 := by dsimp only [b]; nlinarith
      dsimp only [W]
      rw [mul_zero, Real.exp_zero, one_mul, add_zero]
      linarith [hnonneg s₀ ⟨le_rfl, hs.le⟩ x hx]
    · intro τ hτ x hx
      have hxK : x ∈ K := hK_compact.isClosed.closure_eq ▸ hx.1
      dsimp only [W]
      apply mul_nonneg (Real.exp_pos _).le
      rcases hfr_K x hx with hR | hρeq
      · have hle : E (s₀ + τ) x ≤ Real.exp (-β * R ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [hR]
          have : 0 ≤ α * (s₁ - (s₀ + τ)) := mul_nonneg hα_pos.le (by linarith [hτ.2])
          linarith
        have hb_np : b (s₀ + τ) x ≤ 0 := by dsimp only [b]; nlinarith
        linarith [hnonneg (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hxK]
      · have hE_le : E (s₀ + τ) x ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have h1 : 0 ≤ β * ‖x - x_c‖ ^ 2 := by positivity
          have h2 : 0 ≤ α * (s₁ - (s₀ + τ)) := mul_nonneg hα_pos.le (by linarith [hτ.2])
          linarith
        have hb_le : b (s₀ + τ) x ≤ η := by
          dsimp only [b]; nlinarith [Real.exp_pos (-β * R ^ 2)]
        linarith [hinner (s₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hρeq]
  refine ⟨β, hβ_pos, fun x hx ↦ ?_⟩
  have h1 := hW_ge T ⟨hT_pos.le, le_rfl⟩ x hx
  dsimp only [W] at h1
  rw [show s₀ + T = s₁ by dsimp only [T]; ring] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  have hb_eq : b s₁ x = η * (Real.exp (-β * ‖x - x_c‖ ^ 2) - Real.exp (-β * R ^ 2)) := by
    simp [b, E]
  linarith

/-- **Strong parabolic positivity and Parabolic Hopf lemma** on a connected smooth cylinder
`closure (cylDomain Ω)` (`n ≥ 2`, `IsSmoothConnectedDomain Ω`): for a bounded drift `‖k x‖ ≤ M_k`
on `cylDomain Ω` and `Λ ≥ 0`, any nonnegative classical supersolution `w` on
`ℝ × closure (cylDomain Ω)` satisfying `0 ≤ ∂_t w + L_k w + Λ w` on `ℝ × cylDomain Ω` and the
lateral inward-normal condition `⟪∇(w t) x, cylLiftNormal ν'⟫ ≤ 0` on `ℝ × cylLateralBoundary Ω`
that is strictly positive at one interior point `(t₀, x₀)` is strictly positive everywhere on
`(t₀, ∞) × closure (cylDomain Ω)`. -/
theorem cyl_strict_pos_of_nonneg_supersol (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k Λ t₀ : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k) (hΛ : 0 ≤ Λ)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (univ ×ˢ closure (cylDomain Ω)))
    (hnonneg : ∀ t, ∀ x ∈ closure (cylDomain Ω), 0 ≤ w t x)
    (hdt : ∀ t, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc1 : ∀ t, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (w t) x)
    (hc2 : ∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (w t) x)
    (hpde : ∀ t, ∀ x ∈ cylDomain Ω,
      0 ≤ deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x + Λ * w t x)
    (hbc : ∀ t, ∀ x ∈ cylLateralBoundary Ω,
      ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (w t) x) (cylLiftNormal ν') ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ cylDomain Ω) (hpos₀ : 0 < w t₀ x₀) :
    ∀ t > t₀, ∀ x ∈ closure (cylDomain Ω), 0 < w t x := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  have hspread : ∀ {s₀ t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {R : ℝ},
      s₀ < t → 0 < R → Metric.closedBall x R ⊆ cylDomain Ω → 0 < w s₀ x →
      ∀ y ∈ Metric.ball x R, 0 < w t y := by
    intro s₀ t x R hst hR hball hx_pos y hy
    have hcx : ContinuousAt (w s₀) x := by
      have h1 : ContinuousWithinAt (Function.uncurry w) (univ ×ˢ closure (cylDomain Ω)) (s₀, x) :=
        hcont (s₀, x) ⟨mem_univ _, subset_closure (hball (Metric.mem_closedBall_self hR.le))⟩
      have hopen : univ ×ˢ cylDomain Ω ∈ 𝓝 (s₀, x) :=
        (isOpen_univ.prod (isOpen_cylDomain hΩ.isOpen)).mem_nhds
          ⟨mem_univ _, hball (Metric.mem_closedBall_self hR.le)⟩
      have hca : ContinuousAt (Function.uncurry w) (s₀, x) :=
        h1.continuousAt (Filter.mem_of_superset hopen fun p hp ↦ ⟨hp.1, subset_closure hp.2⟩)
      exact hca.comp (continuousAt_const.prodMk continuousAt_id)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcx (w s₀ x / 2) (half_pos hx_pos)
    let r : ℝ := min (r₁ / 2) (R / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hR)
    have hr_le_R2 : r ≤ R / 2 := min_le_right _ _
    have hball_r : Metric.closedBall x r ⊆ cylDomain Ω :=
      (Metric.closedBall_subset_closedBall (hr_le_R2.trans (half_le_self hR.le))).trans hball
    have hinit_r : ∀ z ∈ Metric.closedBall x r, w s₀ x / 2 ≤ w s₀ z := fun z hz ↦ by
      have hdist : dist z x < r₁ := by
        have h1 : dist z x ≤ r := Metric.mem_closedBall.mp hz
        have h2 : r ≤ r₁ / 2 := min_le_left _ _
        linarith
      have h2 := hr₁ hdist
      rw [Real.dist_eq] at h2
      linarith [(abs_lt.mp h2).1]
    obtain ⟨lam, hlam_pos, hpers⟩ := ball_persistence_lower_bound hMk hΛ hst hr_pos
      (half_pos hx_pos) (fun z hz ↦ hk_bdd z (hball_r (Metric.ball_subset_closedBall hz)))
      (hcont.mono (prod_mono (subset_univ _) fun z hz ↦ subset_closure (hball_r hz)))
      (fun s _ z hz ↦ hnonneg s z (subset_closure (hball_r hz)))
      (fun s _ z hz ↦ hdt s z (hball_r (Metric.ball_subset_closedBall hz)))
      (fun s _ z hz ↦ hc2 s z (hball_r (Metric.ball_subset_closedBall hz)))
      hinit_r
      (fun s _ z hz ↦ hpde s z (hball_r (Metric.ball_subset_closedBall hz)))
    let ρ : ℝ := r / 2
    have hρ_pos : 0 < ρ := half_pos hr_pos
    have hρR : ρ < R := by dsimp only [ρ]; linarith
    by_cases hy_in : y ∈ Metric.ball x ρ
    · have hy_cl : y ∈ Metric.closedBall x r :=
        Metric.closedBall_subset_closedBall (half_le_self hr_pos.le)
          (Metric.ball_subset_closedBall hy_in)
      have h1 := hpers t ⟨hst.le, le_rfl⟩ y hy_cl
      have hy_lt : ‖y - x‖ < r := by
        have hmy := Metric.mem_ball.mp hy_in; rw [dist_eq_norm] at hmy
        dsimp only [ρ] at hmy; linarith
      have hq_pos : 0 < 1 - ‖y - x‖ ^ 2 / r ^ 2 := by
        have hsq : ‖y - x‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (y - x)]) hy_lt
        have : ‖y - x‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq
        linarith
      have hlb : 0 < w s₀ x / 2 * Real.exp (-lam * (t - s₀)) * (1 - ‖y - x‖ ^ 2 / r ^ 2) ^ 2 :=
        mul_pos (mul_pos (half_pos hx_pos) (Real.exp_pos _)) (sq_pos_of_pos hq_pos)
      linarith
    · let η : ℝ := w s₀ x / 2 * Real.exp (-lam * (t - s₀)) * (3 / 4) ^ 2
      have hη_pos : 0 < η := by positivity
      have hinner : ∀ s ∈ Icc s₀ t, ∀ z, ‖z - x‖ = ρ → η ≤ w s z := fun s hs z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall x r := by
          rw [Metric.mem_closedBall, dist_eq_norm, hz]; exact half_le_self hr_pos.le
        have h1 := hpers s hs z hz_cl
        have hq : 1 - ‖z - x‖ ^ 2 / r ^ 2 = 3 / 4 := by
          rw [hz]; dsimp only [ρ]; field_simp [hr_pos.ne']; ring
        have hexp : Real.exp (-lam * (t - s₀)) ≤ Real.exp (-lam * (s - s₀)) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2])
        rw [hq] at h1
        have : η ≤ w s₀ x / 2 * Real.exp (-lam * (s - s₀)) * (3 / 4) ^ 2 := by
          dsimp only [η]; nlinarith
        linarith
      obtain ⟨β, hβ_pos, hann⟩ := annulus_gaussian_lower_bound hMk hΛ hst hρ_pos hρR hη_pos
        (fun z hz ↦ hk_bdd z (hball (Metric.ball_subset_closedBall hz.1)))
        (hcont.mono (prod_mono (subset_univ _) fun z hz ↦ subset_closure (hball hz.1)))
        (fun s _ z hz ↦ hnonneg s z (subset_closure (hball hz.1)))
        (fun s _ z hz ↦ hdt s z (hball (Metric.ball_subset_closedBall hz.1)))
        (fun s _ z hz ↦ hc2 s z (hball (Metric.ball_subset_closedBall hz.1)))
        hinner
        (fun s _ z hz ↦ hpde s z (hball (Metric.ball_subset_closedBall hz.1)))
      have hy_ann : y ∈ Metric.closedBall x R \ Metric.ball x ρ :=
        ⟨Metric.ball_subset_closedBall hy, hy_in⟩
      have h1 := hann y hy_ann
      have hy_ltR : ‖y - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hsq : ‖y - x‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (y - x)]) hy_ltR
      have hexp_lt : Real.exp (-β * R ^ 2) < Real.exp (-β * ‖y - x‖ ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
  -- Step 1: `S = {x ∈ cylDomain Ω | ∀ t > t₀, 0 < w t x}` is nonempty, open, and closed in `D(Ω)`.
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ cylDomain Ω ∧ ∀ t > t₀, 0 < w t x}
  have hx₀_S : x₀ ∈ S := by
    refine ⟨hx₀, fun t ht ↦ ?_⟩
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp (isOpen_cylDomain hΩ.isOpen) x₀ hx₀
    exact hspread ht (half_pos hR_pos)
      ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR) hpos₀ x₀
      (Metric.mem_ball_self (half_pos hR_pos))
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp (isOpen_cylDomain hΩ.isOpen) x hx.1
    refine ⟨R / 2, half_pos hR_pos,
      fun y hy ↦ ⟨hR (Metric.ball_subset_ball (half_le_self hR_pos.le) hy), fun t ht ↦ ?_⟩⟩
    let s₀ : ℝ := (t₀ + t) / 2
    have hs₀_lt : s₀ < t := by dsimp only [s₀]; linarith
    have hs₀_gt : t₀ < s₀ := by dsimp only [s₀]; linarith
    exact hspread hs₀_lt (half_pos hR_pos)
      ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR)
      (hx.2 s₀ hs₀_gt) y hy
  have hS_closed_in : ∀ y ∈ cylDomain Ω, y ∈ closure S → y ∈ S := by
    intro y hy_dom hy_cl
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp (isOpen_cylDomain hΩ.isOpen) y hy_dom
    obtain ⟨x, hx_S, hx_dist⟩ := Metric.mem_closure_iff.mp hy_cl (R / 3) (by positivity)
    have hball_x : Metric.closedBall x (R / 2) ⊆ cylDomain Ω := fun z hz ↦ by
      apply hR
      rw [Metric.mem_ball]
      have h1 : dist z x ≤ R / 2 := Metric.mem_closedBall.mp hz
      have h2 : dist x y < R / 3 := by rwa [dist_comm]
      linarith [dist_triangle z x y]
    refine ⟨hy_dom, fun t ht ↦ ?_⟩
    let s₀ : ℝ := (t₀ + t) / 2
    have hs₀_lt : s₀ < t := by dsimp only [s₀]; linarith
    have hs₀_gt : t₀ < s₀ := by dsimp only [s₀]; linarith
    have hy_in : y ∈ Metric.ball x (R / 2) := by
      rw [Metric.mem_ball]
      linarith
    exact hspread hs₀_lt (half_pos hR_pos) hball_x (hx_S.2 s₀ hs₀_gt) y hy_in
  have hS_eq : S = cylDomain Ω := by
    have hconn : IsPreconnected (cylDomain Ω) :=
      (isConnected_cylDomain hn0 hΩ.isConnected).isPreconnected
    have hcompl_open : IsOpen (cylDomain Ω \ S) := by
      rw [Metric.isOpen_iff]
      intro y hy
      have hy_not_cl : y ∉ closure S := fun hcl ↦ hy.2 (hS_closed_in y hy.1 hcl)
      obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
        Metric.isOpen_iff.mp (isOpen_cylDomain hΩ.isOpen) y hy.1
      obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
        Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_cl
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun z hz ↦
        ⟨hr₁ (Metric.ball_subset_ball (min_le_left _ _) hz), fun hzS ↦
          hr₂ (Metric.ball_subset_ball (min_le_right _ _) hz) (subset_closure hzS)⟩⟩
    have hcov : cylDomain Ω ⊆ S ∪ (cylDomain Ω \ S) := fun z hz ↦ by
      by_cases h : z ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    have hdisj : (cylDomain Ω ∩ (S ∩ (cylDomain Ω \ S))).Nonempty → False := by
      rintro ⟨z, -, hzS, -, hnot⟩; exact hnot hzS
    have hne_right : ¬ (cylDomain Ω ∩ (cylDomain Ω \ S)).Nonempty := by
      intro hne
      have h1 := hconn S (cylDomain Ω \ S) hS_open hcompl_open hcov
        ⟨x₀, hx₀, hx₀_S⟩ hne
      exact hdisj h1
    ext z; constructor
    · exact fun hz ↦ hz.1
    · intro hz
      by_contra hnot
      exact hne_right ⟨z, hz, hz, hnot⟩
  -- Step 2: Interior points are in `S = cylDomain Ω`; boundary points via Parabolic Hopf.
  intro t ht x hx
  by_cases hx_dom : x ∈ cylDomain Ω
  · have hx_S : x ∈ S := by rwa [hS_eq]
    exact hx_S.2 t ht
  · have hx_fr : x ∈ cylLateralBoundary Ω := by
      rw [← frontier_cylDomain, frontier, (isOpen_cylDomain hΩ.isOpen).interior_eq]
      exact ⟨hx, hx_dom⟩
    have hΩ_bdd : IsSmoothBoundedDomain Ω := (isSmoothConnectedDomain_iff.mp hΩ).1
    have hcross_fr : cylCrossProj x ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hx_fr).2
    obtain ⟨ν', hν'⟩ :=
      exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ_bdd hcross_fr
    obtain ⟨R, hR_pos, htouch⟩ :=
      exists_interiorTouchingBall_of_isSmoothBoundedDomain hd hΩ_bdd hν'
    let ν : EuclideanSpace ℝ (Fin n) := cylLiftNormal ν'
    let x_c : EuclideanSpace ℝ (Fin n) := x + R • ν
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_cylLiftNormal hn0, (hasInwardUnitNormalAt_iff.mp hν').2.1]
    have hball_dom : Metric.ball x_c R ⊆ cylDomain Ω := fun z hz ↦ by
      refine mem_cylDomain_iff.mpr ⟨hn0, htouch ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hdiff : cylCrossProj z - (cylCrossProj x + R • ν') = cylCrossProj (z - x_c) := by
        ext j
        have hlift : (cylLiftNormal ν' : EuclideanSpace ℝ (Fin n)) ⟨j.1 + 1, by omega⟩ = ν' j := by
          rw [← cylCrossProj_apply hn0, cylCrossProj_cylLiftNormal hn0]
        simp [cylCrossProj_apply hn0, x_c, ν, hlift]
      rw [hdiff]
      have hle : ‖cylCrossProj (z - x_c)‖ ≤ ‖z - x_c‖ := by
        have hsq : ‖cylCrossProj (z - x_c)‖ ^ 2 ≤ ‖z - x_c‖ ^ 2 := by
          conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 (z - x_c)]
          rw [norm_cylCoordInsert_sq hn0]; nlinarith [sq_nonneg (axialCoord (z - x_c))]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact hle.trans_lt hz
    have hcl_sub : Metric.closedBall x_c R ⊆ closure (cylDomain Ω) := by
      rw [← closure_ball x_c hR_pos.ne']; exact closure_mono hball_dom
    let s₀ : ℝ := (t₀ + t) / 2
    have hs₀t : s₀ < t := by dsimp only [s₀]; linarith
    have hK_inner : IsCompact (Icc s₀ t ×ˢ Metric.closedBall x_c (R / 2)) :=
      isCompact_Icc.prod (isCompact_closedBall x_c (R / 2))
    have hK_sub : Icc s₀ t ×ˢ Metric.closedBall x_c (R / 2) ⊆ univ ×ˢ closure (cylDomain Ω) :=
      prod_mono (subset_univ _) fun z hz ↦ subset_closure
        (hball_dom (Metric.closedBall_subset_ball (half_lt_self hR_pos) hz))
    obtain ⟨⟨s_min, z_min⟩, hmem_min, hmin⟩ := hK_inner.exists_isMinOn
      ⟨(s₀, x_c), ⟨le_rfl, hs₀t.le⟩, Metric.mem_closedBall_self (half_pos hR_pos).le⟩
      (hcont.mono hK_sub)
    have hη_pos : 0 < w s_min z_min := by
      have hz_S : z_min ∈ S := by
        rw [hS_eq]
        exact hball_dom (Metric.closedBall_subset_ball (half_lt_self hR_pos) hmem_min.2)
      have hs_gt : t₀ < s_min := by
        have h1 : s₀ ≤ s_min := hmem_min.1.1
        dsimp only [s₀] at h1; linarith
      exact hz_S.2 s_min hs_gt
    let η : ℝ := w s_min z_min
    have hinner_bd : ∀ s ∈ Icc s₀ t, ∀ z, ‖z - x_c‖ = R / 2 → η ≤ w s z := fun s hs z hz ↦
      isMinOn_iff.mp hmin (s, z) ⟨hs, by rw [Metric.mem_closedBall, dist_eq_norm, hz]⟩
    obtain ⟨β, hβ_pos, hann⟩ := annulus_gaussian_lower_bound hMk hΛ hs₀t (half_pos hR_pos)
      (half_lt_self hR_pos) hη_pos
      (fun z hz ↦ hk_bdd z (hball_dom hz.1))
      (hcont.mono (prod_mono (subset_univ _) fun z hz ↦ hcl_sub hz.1))
      (fun s _ z hz ↦ hnonneg s z (hcl_sub hz.1))
      (fun s _ z hz ↦ hdt s z (hball_dom hz.1))
      (fun s _ z hz ↦ hc2 s z (hball_dom hz.1))
      hinner_bd
      (fun s _ z hz ↦ hpde s z (hball_dom hz.1))
    rcases eq_or_lt_of_le (hnonneg t x hx) with hw0 | hw_pos
    · exfalso
      let g_ray : ℝ → ℝ := fun r ↦ w t (x + r • ν)
      let b_ray : ℝ → ℝ := fun r ↦ η * (Real.exp (-β * (R - r) ^ 2) - Real.exp (-β * R ^ 2))
      have hge_ray : ∀ r ∈ Ioo (0 : ℝ) (R / 2), b_ray r ≤ g_ray r := fun r hr ↦ by
        have hnorm : ‖(x + r • ν) - x_c‖ = R - r := by
          rw [show (x + r • ν) - x_c = -(R - r) • ν by dsimp only [x_c]; module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hr.2]), hν_norm,
            mul_one]
        have hmem : x + r • ν ∈ Metric.closedBall x_c R \ Metric.ball x_c (R / 2) := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; linarith [hr.1]
          · rw [Metric.mem_ball, dist_eq_norm, hnorm, not_lt]; linarith [hr.2]
        simpa [g_ray, b_ray, hnorm] using hann (x + r • ν) hmem
      have hcurve : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
      have hg_d : HasDerivAt g_ray (fderiv ℝ (w t) x ν) 0 := by
        have hf : HasFDerivAt (w t) (fderiv ℝ (w t) x) ((fun r : ℝ ↦ x + r • ν) 0) := by
          simpa using ((hc1 t x hx_fr).differentiableAt one_ne_zero).hasFDerivAt
        exact hf.comp_hasDerivAt 0 hcurve
      have hb_d : HasDerivAt b_ray (2 * β * R * η * Real.exp (-β * R ^ 2)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -β * (R - r) ^ 2) (2 * β * R) 0 := by
          have ha : HasDerivAt (fun r : ℝ ↦ R - r) (-1) 0 :=
            ((hasDerivAt_const (0 : ℝ) R).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
          exact ((ha.pow 2).const_mul (-β)).congr_deriv (by ring)
        exact (((h1.exp).sub_const _).const_mul η).congr_deriv (by simp only [sub_zero]; ring)
      have hmin0 : IsLocalMinOn (fun r ↦ g_ray r - b_ray r) (Ici 0) 0 := by
        refine Filter.eventually_of_mem (Ico_mem_nhdsGE (half_pos hR_pos)) fun r hr ↦ ?_
        have h0 : g_ray 0 - b_ray 0 = 0 := by simp [g_ray, b_ray, ← hw0]
        dsimp only
        rw [h0]
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · simp [g_ray, b_ray, ← hw0]
        · linarith [hge_ray r ⟨hr_pos, hr.2⟩]
      have hderiv_nn := hmin0.hasDerivWithinAt_Ici_nonneg (hg_d.fun_sub hb_d).hasDerivWithinAt
      have hbc_le := hbc t x hx_fr ν' hν'
      rw [gradient, InnerProductSpace.toDual_symm_apply] at hbc_le
      have hpos_hopf : 0 < 2 * β * R * η * Real.exp (-β * R ^ 2) := by positivity
      linarith
    · exact hw_pos

end StrongPositivityAndHopf

end TauCeti.PDE

end
