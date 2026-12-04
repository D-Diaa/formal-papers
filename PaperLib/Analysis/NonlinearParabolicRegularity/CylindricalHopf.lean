module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryStraightening

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cylindrical Hopf Lemma and Strict Interior–Lateral Confinement

Pure-proof under standard Lean axioms of the classical Hopf boundary-point lemma on Euclidean
balls, the interior strong
minimum principle on connected cylindrical slabs `cylSlab Ω R a`, lateral-boundary strict
positivity via the interior tangent ball condition (`exists_interior_tangent_ball`), and strict
confinement `w(x) ∈ (0, 1)` for stationary mixed Dirichlet–Neumann cylindrical solutions.

## Main declarations

* `TauCeti.PDE.hopf_lemma_ball`
* `TauCeti.PDE.strict_confinement_of_stationaryCylSol`
-/

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

section LocalMinCalculus

private lemma gradient_eq_zero_of_isLocalMin {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin h p) : gradient h p = 0 := by
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma hessian_diag_nonneg_of_isLocalMin {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hh : ContDiffAt ℝ 2 h p) (hmin : IsLocalMin h p) (i : Fin d) :
    0 ≤ hessianMatrix h p i i := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => p + t • e
  let g : ℝ → ℝ := fun t => h (γ t)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ e t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const e).const_add p
    rwa [one_smul] at h1
  have hev_c2 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 h y :=
    hh.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 h (γ t) ∧ h p ≤ h (γ t) :=
    hγ_cont.continuousAt.tendsto.eventually (by rw [hγ0]; exact hev_c2.and hmin)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.1 hev_t
  have hg_d : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt g (fderiv ℝ h (γ t) e) t := fun t ht =>
    ((hδ t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
  have hg_deriv : ∀ t ∈ ball (0 : ℝ) δ, deriv g t = fderiv ℝ h (γ t) e :=
    fun t ht => (hg_d t ht).deriv
  have hg_min : IsLocalMin g 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hδ_pos) fun t ht => by
      simpa [g, hγ0] using (hδ t ht).2
  have hg_d0 : deriv g 0 = 0 := hg_min.deriv_eq_zero
  have hh' : DifferentiableAt ℝ (fderiv ℝ h) p :=
    (hh.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd_fd : HasDerivAt (fun t => fderiv ℝ h (γ t)) (fderiv ℝ (fderiv ℝ h) p e) 0 := by
    have hh'0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) p) (γ 0) :=
      hγ0.symm ▸ hh'.hasFDerivAt
    exact hh'0.comp_hasDerivAt (0 : ℝ) (hγ_d 0)
  have hd_ev : HasDerivAt (fun t => fderiv ℝ h (γ t) e) (hessianMatrix h p i i) 0 := by
    have h1 := hd_fd.clm_apply (hasDerivAt_const (0 : ℝ) e)
    simpa [hessianMatrix_apply, e] using h1
  have hd2 : HasDerivAt (deriv g) (hessianMatrix h p i i) 0 :=
    hd_ev.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 hδ_pos) fun t ht => hg_deriv t ht)
  by_contra hneg
  push Not at hneg
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (deriv g t - deriv g 0) < 0 := by
    simpa [smul_eq_mul] using hd2.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    filter_upwards [self_mem_nhdsWithin, hslope] with t ht hst
    rw [hg_d0, sub_zero] at hst
    exact (mul_neg_iff.1 hst).elim (fun h => h.2) (fun h => absurd (inv_pos.2 ht) (not_lt.2 h.1.le))
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.mem_nhdsWithin_iff.1 hneg_ev
  let ε : ℝ := min (ε₀ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hδ_pos)
  have hIcc_ball : Icc (0 : ℝ) ε ⊆ ball (0 : ℝ) δ := fun t ht => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
  have hg_cont : ContinuousOn g (Icc 0 ε) := fun t ht =>
    (hg_d t (hIcc_ball ht)).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 ε) := fun t ht =>
    (hg_d t (hIcc_ball (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hε_pos hg_cont hg_diff
  have hc_neg : deriv g c < 0 := hε₀ ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact lt_of_lt_of_le hc_mem.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)).le,
    hc_mem.1⟩
  have hg_ge : g 0 ≤ g ε := by
    simpa [g, hγ0] using (hδ ε (hIcc_ball ⟨hε_pos.le, le_rfl⟩)).2
  have hslope_nn : 0 ≤ (g ε - g 0) / (ε - 0) :=
    div_nonneg (sub_nonneg.2 hg_ge) (by linarith)
  linarith

private lemma laplacian_nonneg_of_isLocalMin {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hh : ContDiffAt ℝ 2 h p) (hmin : IsLocalMin h p) :
    0 ≤ Laplacian.laplacian h p := by
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  exact Finset.sum_nonneg fun i _ => hessian_diag_nonneg_of_isLocalMin hh hmin i

private lemma stationaryDriftOp_sub_mul {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    stationaryDriftOp k (fun x => u x - ε * v x) p =
      stationaryDriftOp k u p - ε * stationaryDriftOp k v p := by
  have hfun : (fun x => u x - ε * v x) = u + (-ε) • v := by
    ext x; simp [sub_eq_add_neg]
  have hv' : ContDiffAt ℝ 2 ((-ε) • v) p := hv.const_smul (-ε)
  have hΔ : Laplacian.laplacian (fun x => u x - ε * v x) p =
      Laplacian.laplacian u p - ε * Laplacian.laplacian v p := by
    rw [hfun, ← sum_diag_hessianMatrix_eq_laplacian, ← sum_diag_hessianMatrix_eq_laplacian,
      ← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_add hu hv',
      hessianMatrix_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hgrad : gradient (fun x => u x - ε * v x) p = gradient u p - ε • gradient v p := by
    have hdu := (hu.differentiableAt (by decide)).hasFDerivAt
    have hdv := (hv.differentiableAt (by decide)).hasFDerivAt
    have hd : HasFDerivAt (fun x => u x - ε * v x) (fderiv ℝ u p - ε • fderiv ℝ v p) p :=
      hdu.sub (hdv.const_mul ε)
    rw [gradient, gradient, gradient, hd.fderiv, map_sub, map_smul]
  rw [stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
    hΔ, hgrad, inner_sub_right, inner_smul_right]
  ring

private lemma stationaryDriftOp_const_sub {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hw : ContDiffAt ℝ 2 w p) :
    stationaryDriftOp k (fun x => c - w x) p = -stationaryDriftOp k w p := by
  have h1 := stationaryDriftOp_sub_mul (k := k) (u := fun _ => c) (v := w) (ε := 1)
    contDiffAt_const hw
  have hconst : stationaryDriftOp k (fun _ => c) p = 0 := by
    rw [stationaryDriftOp_apply, ← sum_diag_hessianMatrix_eq_laplacian]
    have hg : gradient (fun _ : EuclideanSpace ℝ (Fin d) => c) p = 0 := by
      rw [gradient, fderiv_const_apply, map_zero]
    simp [hg]
  simpa [hconst] using h1

end LocalMinCalculus

section HopfBarrier

private lemma hopfBarrier_props {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r α : ℝ) :
    let v : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)
    ContDiff ℝ 2 v ∧
    (∀ x, gradient v x = (-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) • (x - z)) ∧
    (∀ x, Laplacian.laplacian v x =
      (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * (d : ℝ) * α) * Real.exp (-α * ‖x - z‖ ^ 2)) := by
  intro v
  have hq_eq : (fun x : EuclideanSpace ℝ (Fin d) => ‖x - z‖ ^ 2) =
      fun x => ⟪x - z, x - z⟫_ℝ := funext fun x => (real_inner_self_eq_norm_sq _).symm
  have hcd_q : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) => ‖x - z‖ ^ 2) := by
    rw [hq_eq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  have hcd_v : ContDiff ℝ 2 v := ((contDiff_const.mul hcd_q).exp).sub contDiff_const
  have hfd_q : ∀ x,
      HasFDerivAt (fun y => ‖y - z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - z)) x := fun x => by
    rw [hq_eq]
    have hsub : HasFDerivAt (fun y => y - z) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const z
    refine (hsub.inner ℝ hsub).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_comm (x - z) u]
    ring
  have hfd_v : ∀ x, HasFDerivAt v
      ((-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) • innerSL ℝ (x - z)) x := fun x => by
    refine (((hfd_q x).const_mul (-α)).exp.sub_const (Real.exp (-α * r ^ 2))).congr_fderiv ?_
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hgrad_v : ∀ x, gradient v x = (-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) • (x - z) := fun x => by
    apply ext_inner_right ℝ
    intro u
    rw [gradient, InnerProductSpace.toDual_symm_apply, (hfd_v x).fderiv,
      smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := innerSL ℝ
  have hfderiv_eq : fderiv ℝ v =
      fun x => (-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) • L (x - z) :=
    funext fun x => (hfd_v x).fderiv
  have hΔ_v : ∀ x, Laplacian.laplacian v x =
      (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * (d : ℝ) * α) * Real.exp (-α * ‖x - z‖ ^ 2) := fun x => by
    have hfd_φ : HasFDerivAt (fun y => -2 * α * Real.exp (-α * ‖y - z‖ ^ 2))
        ((4 * α ^ 2 * Real.exp (-α * ‖x - z‖ ^ 2)) • innerSL ℝ (x - z)) x := by
      refine (((hfd_q x).const_mul (-α)).exp.const_mul (-2 * α)).congr_fderiv ?_
      ext u
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hfd_ψ : HasFDerivAt (fun y => L (y - z)) L x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y - z)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const z
      have h1 := (L.hasFDerivAt (x := x - z)).comp x hsub
      rwa [ContinuousLinearMap.comp_id] at h1
    have hfd2 := hfd_φ.smul hfd_ψ
    have hfd2_eq : fderiv ℝ (fun y => (-2 * α * Real.exp (-α * ‖y - z‖ ^ 2)) •
          L (y - z)) x =
        (-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) • L +
          ((4 * α ^ 2 * Real.exp (-α * ‖x - z‖ ^ 2)) • innerSL ℝ (x - z)).smulRight
            (L (x - z)) := hfd2.fderiv
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    have hdiag : ∀ i : Fin d, hessianMatrix v x i i =
        (4 * α ^ 2 * (x i - z i) ^ 2 - 2 * α) * Real.exp (-α * ‖x - z‖ ^ 2) := fun i => by
      have hL_app : ∀ a b, L a b = ⟪a, b⟫_ℝ := fun _ _ => rfl
      rw [hessianMatrix_apply, hfderiv_eq, hfd2_eq]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hL_app,
        innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, PiLp.sub_apply, PiLp.ofLp_single, Pi.single_eq_same]
      ring
    simp_rw [hdiag]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_sq : ∑ i : Fin d, (x i - z i) ^ 2 = ‖x - z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    rw [hsum_sq]
    ring
  exact ⟨hcd_v, hgrad_v, hΔ_v⟩

/-- **Classical Hopf boundary-point lemma on an open Euclidean ball:** if `r > 0`, `u > 0` on
`ball z r`, `u` is continuous on `closedBall z r`, `C²` on `ball z r`, differentiable at
`y₀ ∈ sphere z r` with `u y₀ = 0`, and `-Δ u + ⟪k, ∇ u⟫ + c₀ u ≥ 0` on `ball z r` (`c₀ ≥ 0`,
`‖k‖ ≤ M_k` with `M_k ≥ 0`), then the inward normal derivative `⟪∇ u y₀, r⁻¹ • (z - y₀)⟫` is
strictly positive. -/
public theorem hopf_lemma_ball {d : ℕ}
    {z y₀ : EuclideanSpace ℝ (Fin d)} {r M_k c₀ : ℝ}
    (hr : 0 < r) (hMk_nn : 0 ≤ M_k) (hc₀ : 0 ≤ c₀)
    (hy₀ : dist y₀ z = r)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hk_bdd : ∀ x ∈ ball z r, ‖k x‖ ≤ M_k)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedBall z r))
    (hu_c2 : ∀ x ∈ ball z r, ContDiffAt ℝ 2 u x)
    (hu_diff : DifferentiableAt ℝ u y₀)
    (hu_pos : ∀ x ∈ ball z r, 0 < u x)
    (hu_y0 : u y₀ = 0)
    (hu_pde : ∀ x ∈ ball z r, 0 ≤ stationaryDriftOp k u x + c₀ * u x) :
    0 < ⟪gradient u y₀, r⁻¹ • (z - y₀)⟫_ℝ := by
  let B : ℝ := 2 * (d : ℝ) + 2 * M_k * r + c₀ + 1
  let α : ℝ := max 1 (B / r ^ 2)
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hα_r2 : B ≤ α * r ^ 2 := by
    have h1 : B / r ^ 2 ≤ α := le_max_right _ _
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    exact (div_le_iff₀ hr2).1 h1
  let v : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)
  obtain ⟨hv_c2, hv_grad, hv_Δ⟩ := hopfBarrier_props z r α
  have hv_op_neg : ∀ x ∈ ball z r, r / 2 ≤ ‖x - z‖ →
      stationaryDriftOp k v x + c₀ * v x < 0 := by
    intro x hx hlo
    have hhi : ‖x - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
    have hv_le : v x ≤ Real.exp (-α * ‖x - z‖ ^ 2) := by
      simp only [v]; linarith [Real.exp_pos (-α * r ^ 2)]
    have hk_in : ⟪k x, gradient v x⟫_ℝ ≤
        (2 * α * M_k * r) * Real.exp (-α * ‖x - z‖ ^ 2) := by
      rw [hv_grad x, inner_smul_right]
      have hcs : |⟪k x, x - z⟫_ℝ| ≤ M_k * r :=
        (abs_real_inner_le_norm (k x) (x - z)).trans
          (mul_le_mul (hk_bdd x hx) hhi.le (norm_nonneg _) hMk_nn)
      have hneg_in : -⟪k x, x - z⟫_ℝ ≤ M_k * r := (neg_le_abs _).trans hcs
      have hcoef : 0 ≤ 2 * α * Real.exp (-α * ‖x - z‖ ^ 2) := by positivity
      calc (-2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) * ⟪k x, x - z⟫_ℝ
          = (2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) * (-⟪k x, x - z⟫_ℝ) := by ring
        _ ≤ (2 * α * Real.exp (-α * ‖x - z‖ ^ 2)) * (M_k * r) :=
            mul_le_mul_of_nonneg_left hneg_in hcoef
        _ = (2 * α * M_k * r) * Real.exp (-α * ‖x - z‖ ^ 2) := by ring
    have hsq : r ^ 2 ≤ 4 * ‖x - z‖ ^ 2 := by nlinarith
    have hΔ_ge : (α ^ 2 * r ^ 2 - 2 * (d : ℝ) * α) * Real.exp (-α * ‖x - z‖ ^ 2) ≤
        Laplacian.laplacian v x := by
      rw [hv_Δ x]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [sq_nonneg α]
    have hquad : -α ^ 2 * r ^ 2 + (2 * (d : ℝ) + 2 * M_k * r) * α + c₀ < 0 := by
      have hB : α * B ≤ α ^ 2 * r ^ 2 := by nlinarith
      dsimp only [B] at hB
      nlinarith
    have hsum : stationaryDriftOp k v x + c₀ * v x ≤
        (-α ^ 2 * r ^ 2 + (2 * (d : ℝ) + 2 * M_k * r) * α + c₀) *
          Real.exp (-α * ‖x - z‖ ^ 2) := by
      rw [stationaryDriftOp_apply]
      have hc0v : c₀ * v x ≤ c₀ * Real.exp (-α * ‖x - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hv_le hc₀
      linarith
    exact lt_of_le_of_lt hsum (mul_neg_of_neg_of_pos hquad (Real.exp_pos _))
  -- Lower bound `u` on `closedBall z (r / 2)`
  have hK_sub : closedBall z (r / 2) ⊆ ball z r := fun x hx => by
    rw [mem_ball]; rw [mem_closedBall] at hx; linarith
  obtain ⟨x_min, hx_min, hmin_u⟩ := (isCompact_closedBall z (r / 2)).exists_isMinOn
    ⟨z, mem_closedBall_self (half_pos hr).le⟩ (hu_cont.mono (hK_sub.trans ball_subset_closedBall))
  let m_u : ℝ := u x_min
  have hm_u_pos : 0 < m_u := hu_pos x_min (hK_sub hx_min)
  let ε : ℝ := m_u / 2
  have hε_pos : 0 < ε := half_pos hm_u_pos
  have hv_le1 : ∀ x, v x ≤ 1 := fun x => by
    have h1 : Real.exp (-α * ‖x - z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - z‖])
    simp only [v]; linarith [Real.exp_pos (-α * r ^ 2)]
  -- Nonnegativity of `u` on `closedBall z r`
  have hu_nn : ∀ x ∈ closedBall z r, 0 ≤ u x := by
    intro x hx
    have hx_cl : x ∈ closure (ball z r) := by rwa [closure_ball z hr.ne']
    have hmem : ∀ᶠ y in 𝓝[ball z r] x, 0 ≤ u y :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hu_pos y hy).le
    have htend : Tendsto u (𝓝[ball z r] x) (𝓝 (u x)) :=
      (hu_cont x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
    have hne : (𝓝[ball z r] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx_cl
    exact ge_of_tendsto htend hmem
  -- Minimum of `h := u - ε * v` on compact annulus `A = closedBall z r \ ball z (r / 2)`
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u x - ε * v x
  let A : Set (EuclideanSpace ℝ (Fin d)) := closedBall z r \ ball z (r / 2)
  have hA_comp : IsCompact A := (isCompact_closedBall z r).diff isOpen_ball
  have hy₀_A : y₀ ∈ A := by
    refine ⟨mem_closedBall.2 hy₀.le, ?_⟩
    rw [mem_ball, hy₀]; linarith
  have hh_cont : ContinuousOn h A :=
    (hu_cont.mono sdiff_subset).sub (continuousOn_const.mul hv_c2.continuous.continuousOn)
  obtain ⟨p, hp_A, hp_min⟩ := hA_comp.exists_isMinOn ⟨y₀, hy₀_A⟩ hh_cont
  have hh_nn : ∀ x ∈ A, 0 ≤ h x := by
    suffices h0 : 0 ≤ h p from fun x hx => h0.trans (hp_min hx)
    by_contra hp_neg
    push Not at hp_neg
    have hp_le : dist p z ≤ r := mem_closedBall.1 hp_A.1
    have hp_ge : r / 2 ≤ dist p z := not_lt.1 (by simpa [mem_ball] using hp_A.2)
    have hp_gt : r / 2 < dist p z := by
      by_contra hle
      have hp_in : p ∈ closedBall z (r / 2) := mem_closedBall.2 (not_lt.1 hle)
      have : h p ≥ m_u / 2 := by
        have h1 : m_u ≤ u p := hmin_u hp_in
        have h2 : ε * v p ≤ m_u / 2 := by
          simpa [ε] using mul_le_mul_of_nonneg_left (hv_le1 p) hε_pos.le
        simp only [h]; linarith
      linarith
    have hp_lt : dist p z < r := by
      by_contra hge
      have hp_eq : dist p z = r := le_antisymm hp_le (not_lt.1 hge)
      have hv0 : v p = 0 := by simp [v, ← dist_eq_norm, hp_eq]
      have : 0 ≤ h p := by simp [h, hv0, hu_nn p hp_A.1]
      linarith
    -- `p` is an interior local minimum of `h`
    let U : Set (EuclideanSpace ℝ (Fin d)) := ball z r \ closedBall z (r / 2)
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    have hp_U : p ∈ U := ⟨mem_ball.2 hp_lt, by simp [mem_closedBall, not_le.2 hp_gt]⟩
    have hU_A : U ⊆ A := fun x hx =>
      ⟨ball_subset_closedBall hx.1, fun hb => hx.2 (ball_subset_closedBall hb)⟩
    have hp_lmin : IsLocalMin h p :=
      Filter.eventually_of_mem (hU_open.mem_nhds hp_U) fun x hx => hp_min (hU_A hx)
    have hh_c2 : ContDiffAt ℝ 2 h p :=
      (hu_c2 p hp_U.1).sub (contDiffAt_const.mul hv_c2.contDiffAt)
    have hgrad0 : gradient h p = 0 := gradient_eq_zero_of_isLocalMin hp_lmin
    have hΔ_nn : 0 ≤ Laplacian.laplacian h p := laplacian_nonneg_of_isLocalMin hh_c2 hp_lmin
    have hop_le : stationaryDriftOp k h p + c₀ * h p ≤ 0 := by
      rw [stationaryDriftOp_apply, hgrad0, inner_zero_right, add_zero]
      have : c₀ * h p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₀ hp_neg.le
      linarith
    have hop_eq : stationaryDriftOp k h p + c₀ * h p =
        (stationaryDriftOp k u p + c₀ * u p) - ε * (stationaryDriftOp k v p + c₀ * v p) := by
      have := stationaryDriftOp_sub_mul (k := k) (ε := ε) (hu_c2 p hp_U.1) hv_c2.contDiffAt
      simp only [h] at this ⊢; linarith
    have hv_neg : stationaryDriftOp k v p + c₀ * v p < 0 :=
      hv_op_neg p hp_U.1 (by rwa [← dist_eq_norm])
    have hu_ge : 0 ≤ stationaryDriftOp k u p + c₀ * u p := hu_pde p hp_U.1
    have hpos : 0 < (stationaryDriftOp k u p + c₀ * u p) -
        ε * (stationaryDriftOp k v p + c₀ * v p) := by
      nlinarith
    linarith
  -- Compare inward normal derivatives along `γ t = y₀ + t • ν`
  let ν : EuclideanSpace ℝ (Fin d) := r⁻¹ • (z - y₀)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => y₀ + t • ν
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ_d : HasDerivAt γ ν 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y₀
    rwa [one_smul] at h1
  have hγ_A : ∀ t ∈ Ioo (0 : ℝ) (r / 2), γ t ∈ A := by
    intro t ht
    have hsub : γ t - z = (1 - t / r) • (y₀ - z) := by
      simp only [γ, ν, smul_smul]
      rw [show y₀ + (t * r⁻¹) • (z - y₀) - z = (1 - t / r) • (y₀ - z) by
        rw [sub_smul, one_smul, div_eq_mul_inv, smul_sub, smul_sub]; abel]
    have hpos_fac : 0 ≤ 1 - t / r := by
      have : t / r ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith [ht.2])
      linarith
    have hdist : dist (γ t) z = r - t := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_fac,
        ← dist_eq_norm, hy₀]
      field_simp [hr.ne']
    refine ⟨mem_closedBall.2 (by linarith [ht.1]), ?_⟩
    rw [mem_ball, hdist]; linarith [ht.2]
  have hv_y0 : v y₀ = 0 := by simp [v, ← dist_eq_norm, hy₀]
  have hdu : HasDerivAt (fun t => u (γ t)) ⟪gradient u y₀, ν⟫_ℝ 0 := by
    have hfd : HasFDerivAt u (fderiv ℝ u y₀) (γ 0) := hγ0.symm ▸ hu_diff.hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hγ_d
    refine hc.congr_deriv ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hdv : HasDerivAt (fun t => v (γ t)) ⟪gradient v y₀, ν⟫_ℝ 0 := by
    have hfd : HasFDerivAt v (fderiv ℝ v y₀) (γ 0) :=
      hγ0.symm ▸ (hv_c2.differentiable (by decide) y₀).hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hγ_d
    refine hc.congr_deriv ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (ε * v (γ t) - ε * v (γ 0)) ≤ t⁻¹ * (u (γ t) - u (γ 0)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
    have h1 : 0 ≤ h (γ t) := hh_nn (γ t) (hγ_A t ht)
    simp only [h, γ, zero_smul, add_zero, hu_y0, hv_y0, mul_zero, sub_zero] at h1 ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.1.le)
  have hlim_u : Tendsto (fun t : ℝ => t⁻¹ * (u (γ t) - u (γ 0)))
      (𝓝[>] 0) (𝓝 ⟪gradient u y₀, ν⟫_ℝ) := by
    simpa [smul_eq_mul] using hdu.tendsto_slope_zero_right
  have hlim_v : Tendsto (fun t : ℝ => t⁻¹ * (ε * v (γ t) - ε * v (γ 0)))
      (𝓝[>] 0) (𝓝 (ε * ⟪gradient v y₀, ν⟫_ℝ)) := by
    simpa [smul_eq_mul] using (hdv.const_mul ε).tendsto_slope_zero_right
  have hineq : ε * ⟪gradient v y₀, ν⟫_ℝ ≤ ⟪gradient u y₀, ν⟫_ℝ :=
    le_of_tendsto_of_tendsto hlim_v hlim_u hslope_le
  have hgv_pos : 0 < ⟪gradient v y₀, ν⟫_ℝ := by
    rw [hv_grad y₀, inner_smul_left, RCLike.conj_to_real]
    have hinner : ⟪y₀ - z, ν⟫_ℝ = -r := by
      simp only [ν, inner_smul_right]
      have hneg : z - y₀ = -(y₀ - z) := by abel
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hy₀]
      field_simp [hr.ne']
    rw [hinner]
    have heq : (-2 * α * Real.exp (-α * ‖y₀ - z‖ ^ 2)) * (-r) =
        2 * α * r * Real.exp (-α * ‖y₀ - z‖ ^ 2) := by ring
    rw [heq]
    positivity
  exact lt_of_lt_of_le (mul_pos hε_pos hgv_pos) hineq

end HopfBarrier

section CylindricalStrongMin

private lemma pos_on_slab_of_nonneg_stationaryDriftOp_ge {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {R a M_k c₀ : ℝ} (hRa : R < a) (hMk_nn : 0 ≤ M_k) (hc₀ : 0 ≤ c₀)
    {k : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))}
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k)
    {u : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hu_cont : ContinuousOn u (closure (cylSlab Ω R a)))
    (hu_c1 : ∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 u x)
    (hu_c2 : ∀ x ∈ cylSlab Ω R a, ContDiffAt ℝ 2 u x)
    (hu_nn : ∀ x ∈ closure (cylSlab Ω R a), 0 ≤ u x)
    (hu_pde : ∀ x ∈ cylSlab Ω R a, 0 ≤ stationaryDriftOp k u x + c₀ * u x)
    (hu_neu : ∀ x ∈ cylLateralSlice Ω (Ioo R a), ∀ ν' : EuclideanSpace ℝ (Fin (m + 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → ⟪gradient u x, cylLiftNormal ν'⟫_ℝ = 0)
    (hu_nontriv : ∃ x ∈ closure (cylSlab Ω R a), 0 < u x) :
    ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a → 0 < u x := by
  have hn : 0 < m + 2 := by omega
  let S : Set (EuclideanSpace ℝ (Fin (m + 2))) := cylSlab Ω R a
  have hS_open : IsOpen S := by
    simp only [S, cylSlab_def]; exact isOpen_cylSlice hΩ.isOpen isOpen_Ioo
  have hS_conn : IsConnected S := by
    simp only [S, cylSlab_def]
    exact isConnected_cylSlice hn hΩ.isConnected (isConnected_Ioo hRa)
  have hS_dom : S ⊆ closure (cylDomain Ω) :=
    fun x hx => subset_closure (mem_cylSlab_iff.1 hx).1
  -- Step 1: Interior strict positivity `∀ x ∈ S, 0 < u x`
  let P : Set (EuclideanSpace ℝ (Fin (m + 2))) := {x ∈ S | 0 < u x}
  let Z : Set (EuclideanSpace ℝ (Fin (m + 2))) := {x ∈ S | u x = 0}
  have hP_ne : P.Nonempty := by
    obtain ⟨x₁, hx₁_cl, hx₁_pos⟩ := hu_nontriv
    have hev : ∀ᶠ y in 𝓝[closure S] x₁, 0 < u y :=
      (hu_cont x₁ hx₁_cl).eventually (Ioi_mem_nhds hx₁_pos)
    obtain ⟨t, ht_open, hx₁_t, ht_sub⟩ := mem_nhdsWithin.1 hev
    obtain ⟨y, hy_t, hy_S⟩ := mem_closure_iff_nhds.1 hx₁_cl t (ht_open.mem_nhds hx₁_t)
    exact ⟨y, hy_S, ht_sub ⟨hy_t, subset_closure hy_S⟩⟩
  have hP_open : IsOpen P := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxS, hxpos⟩
    have hcont_x : ContinuousAt u x :=
      (hu_c1 x (subset_closure hxS)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.1
      (Filter.inter_mem (hS_open.mem_nhds hxS) (hcont_x.eventually (Ioi_mem_nhds hxpos)))
    exact ⟨δ, hδ_pos, fun y hy => hδ y hy⟩
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro xbar ⟨hxbar_S, hxbar_u⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hS_open xbar hxbar_S
    refine ⟨ρ / 6, by positivity, fun x hx => ?_⟩
    by_contra hx_notZ
    have hx_S : x ∈ S := hρ_sub (by
      rw [mem_ball] at hx ⊢; linarith)
    have hx_pos : 0 < u x := lt_of_le_of_ne (hu_nn x (subset_closure hx_S)) (Ne.symm fun h =>
      hx_notZ ⟨hx_S, h⟩)
    let K : Set (EuclideanSpace ℝ (Fin (m + 2))) := closedBall x (ρ / 3) ∩ {y | u y = 0}
    have hB_sub : closedBall x (ρ / 3) ⊆ S := fun y hy => hρ_sub (by
      rw [mem_ball]; rw [mem_closedBall] at hy; rw [mem_ball] at hx
      linarith [dist_triangle y x xbar])
    have hxbar_K : xbar ∈ K := ⟨mem_closedBall.2 (by
      rw [dist_comm]; rw [mem_ball] at hx; linarith), hxbar_u⟩
    have hK_closed : IsClosed K := by
      have hpre := (hu_cont.mono (hB_sub.trans subset_closure)).preimage_isClosed_of_isClosed
        isClosed_closedBall (isClosed_singleton (x := (0 : ℝ)))
      simpa [K, preimage, Set.mem_singleton_iff] using hpre
    have hK_comp : IsCompact K := (isCompact_closedBall x (ρ / 3)).of_isClosed_subset
      hK_closed inter_subset_left
    obtain ⟨y₀, hy₀_K, hy₀_min⟩ := hK_comp.exists_isMinOn ⟨xbar, hxbar_K⟩
      (continuous_id.dist continuous_const).continuousOn
    let r : ℝ := dist y₀ x
    have hr_pos : 0 < r := by
      rw [dist_pos]
      rintro rfl
      exact hx_pos.ne' hy₀_K.2
    have hr_lt : r < ρ / 3 := by
      have h1 : r ≤ dist xbar x := hy₀_min hxbar_K
      rw [dist_comm] at h1
      rw [mem_ball] at hx
      linarith
    have hBr_sub : closedBall x r ⊆ S := fun y hy => hB_sub (by
      rw [mem_closedBall] at hy ⊢; linarith)
    have hBr_pos : ∀ y ∈ ball x r, 0 < u y := fun y hy => by
      have hy_S : y ∈ S := hBr_sub (ball_subset_closedBall hy)
      refine lt_of_le_of_ne (hu_nn y (subset_closure hy_S)) (Ne.symm fun h0 => ?_)
      have hy_K : y ∈ K := ⟨mem_closedBall.2 (by rw [mem_ball] at hy; linarith), h0⟩
      have hle : r ≤ dist y x := hy₀_min hy_K
      rw [mem_ball] at hy; linarith
    have hhopf := hopf_lemma_ball hr_pos hMk_nn hc₀ rfl
      (fun y hy => hk_bdd y (hS_dom (hBr_sub (ball_subset_closedBall hy))))
      (hu_cont.mono (hBr_sub.trans subset_closure))
      (fun y hy => hu_c2 y (hBr_sub (ball_subset_closedBall hy)))
      ((hu_c1 y₀ (subset_closure (hB_sub hy₀_K.1))).differentiableAt one_ne_zero)
      hBr_pos hy₀_K.2 (fun y hy => hu_pde y (hBr_sub (ball_subset_closedBall hy)))
    have hlmin : IsLocalMin u y₀ :=
      Filter.eventually_of_mem (hS_open.mem_nhds (hB_sub hy₀_K.1)) fun y hy => by
        rw [hy₀_K.2]; exact hu_nn y (subset_closure hy)
    rw [gradient_eq_zero_of_isLocalMin hlmin, inner_zero_left] at hhopf
    exact lt_irrefl 0 hhopf
  have hS_pos : ∀ x ∈ S, 0 < u x := by
    have hsub : S ⊆ P ∪ Z := fun x hx => by
      rcases lt_or_eq_of_le (hu_nn x (subset_closure hx)) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h.symm⟩
    have hdisj : S ∩ (P ∩ Z) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hZ_empty : (S ∩ Z).Nonempty → False := fun hZne => by
      have hnot := hS_conn.isPreconnected P Z hP_open hZ_open hsub
        (let ⟨x, hx⟩ := hP_ne; ⟨x, hx.1, hx⟩) hZne
      obtain ⟨x, hx⟩ := hnot
      rw [hdisj] at hx; exact hx
    intro x hx
    rcases lt_or_eq_of_le (hu_nn x (subset_closure hx)) with h | h
    · exact h
    · exact absurd ⟨x, hx, hx, h.symm⟩ hZ_empty
  -- Step 2: Extend strict positivity to the lateral boundary via interior tangent ball
  intro x₀ hx₀_cl hRx₀ hx₀a
  let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := cylCrossProj x₀
  have hy₀_cl : y₀ ∈ closure Ω := by rwa [closure_cylDomain hn] at hx₀_cl
  by_cases hy₀_Ω : y₀ ∈ Ω
  · exact hS_pos x₀ (mem_cylSlab_iff.2 ⟨mem_cylDomain_iff.2 ⟨hn, hy₀_Ω⟩, hRx₀, hx₀a⟩)
  · have hy₀_fr : y₀ ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy₀_cl, hy₀_Ω⟩
    have hx₀_clS : x₀ ∈ closure S := by
      rw [closure_cylSlab hn Ω hRa]; exact ⟨hx₀_cl, hRx₀.le, hx₀a.le⟩
    refine lt_of_le_of_ne (hu_nn x₀ hx₀_clS) (Ne.symm fun hu0 => ?_)
    obtain ⟨ν₀, r₁, hinward, hr₁_pos, hball_Ω⟩ :=
      exists_interior_tangent_ball hΩ.isSmoothBoundedDomain hy₀_fr
    have hν₀_norm : ‖ν₀‖ = 1 := (hasInwardUnitNormalAt_iff.1 hinward).2.1
    let s₀ : ℝ := axialCoord x₀
    let r : ℝ := min r₁ (min ((s₀ - R) / 2) ((a - s₀) / 2))
    have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (by linarith) (by linarith))
    let z : EuclideanSpace ℝ (Fin (m + 2)) := x₀ + r • cylLiftNormal ν₀
    have hdist_x₀ : dist x₀ z = r := by
      rw [dist_eq_norm, show x₀ - z = -(r • cylLiftNormal ν₀) by simp [z], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr_pos, norm_cylLiftNormal hn, hν₀_norm, mul_one]
    have hball_S : ball z r ⊆ S := by
      intro x hx
      have hnorm : ‖x - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
      let yx : EuclideanSpace ℝ (Fin (m + 1)) := cylCrossProj x
      have hz_cr : (cylCrossProj z : EuclideanSpace ℝ (Fin (m + 1))) = y₀ + r • ν₀ := by
        simp only [z, y₀, cylCrossProj_add, cylCrossProj_smul, cylCrossProj_cylLiftNormal hn]
      have hcr_eq : (cylCrossProj (x - z) : EuclideanSpace ℝ (Fin (m + 1))) =
          yx - (y₀ + r • ν₀) := by
        rw [← hz_cr]; ext j; simp only [yx, cylCrossProj_apply hn, PiLp.sub_apply]
      have hcr_le : ‖yx - (y₀ + r • ν₀)‖ ≤ ‖x - z‖ := by
        rw [← hcr_eq]
        have hsq := norm_cylCoordInsert_sq hn (cylCrossProj (x - z)) (axialCoord (x - z))
        rw [cylCoordInsert_cylCrossProj_axialCoord hn] at hsq
        nlinarith [norm_nonneg (x - z), norm_nonneg (cylCrossProj (x - z)),
          sq_nonneg (axialCoord (x - z))]
      have hax_le : |axialCoord x - s₀| ≤ ‖x - z‖ := by
        have hz_ax : axialCoord z = s₀ := by
          simp only [z, s₀, axialCoord_add, axialCoord_smul, axialCoord_cylLiftNormal,
            mul_zero, add_zero]
        have hax_eq : axialCoord (x - z) = axialCoord x - s₀ := by
          rw [← hz_ax, axialCoord_of_pos hn, axialCoord_of_pos hn, axialCoord_of_pos hn,
            PiLp.sub_apply]
        rw [← hax_eq]
        have hsq := norm_cylCoordInsert_sq hn (cylCrossProj (x - z)) (axialCoord (x - z))
        rw [cylCoordInsert_cylCrossProj_axialCoord hn] at hsq
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - z))]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖cylCrossProj (x - z)‖])
      have hy_in : yx ∈ Ω := by
        apply hball_Ω
        rw [mem_ball, dist_eq_norm]
        have hsplit : yx - (y₀ + r₁ • ν₀) = (yx - (y₀ + r • ν₀)) + (r - r₁) • ν₀ := by
          rw [sub_smul]; abel
        rw [hsplit]
        have hr_le : r ≤ r₁ := min_le_left _ _
        calc ‖(yx - (y₀ + r • ν₀)) + (r - r₁) • ν₀‖
            ≤ ‖yx - (y₀ + r • ν₀)‖ + ‖(r - r₁) • ν₀‖ := norm_add_le _ _
          _ < r + |r - r₁| * ‖ν₀‖ := by
              rw [norm_smul, Real.norm_eq_abs]; linarith
          _ = r₁ := by rw [hν₀_norm, mul_one, abs_of_nonpos (by linarith)]; linarith
      have hr_s1 : r ≤ (s₀ - R) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr_s2 : r ≤ (a - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have habs := abs_lt.1 (hax_le.trans_lt hnorm)
      exact mem_cylSlab_iff.2 ⟨mem_cylDomain_iff.2 ⟨hn, hy_in⟩, by linarith, by linarith⟩
    have hcl_sub : closedBall z r ⊆ closure S := by
      rw [← closure_ball z hr_pos.ne']
      exact closure_mono hball_S
    have hhopf := hopf_lemma_ball hr_pos hMk_nn hc₀ hdist_x₀
      (fun x hx => hk_bdd x (hS_dom (hball_S hx)))
      (hu_cont.mono hcl_sub)
      (fun x hx => hu_c2 x (hball_S hx))
      ((hu_c1 x₀ hx₀_clS).differentiableAt one_ne_zero)
      (fun x hx => hS_pos x (hball_S hx)) hu0
      (fun x hx => hu_pde x (hball_S hx))
    have hvec : r⁻¹ • (z - x₀) = cylLiftNormal ν₀ := by
      simp only [z, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hvec] at hhopf
    have hneu := hu_neu x₀
      (mem_cylLateralSlice_iff.2 ⟨mem_cylLateralBoundary_iff.2 ⟨hn, hy₀_fr⟩, hRx₀, hx₀a⟩)
      ν₀ hinward
    linarith

/-- **Strict interior–lateral confinement for stationary mixed cylindrical solutions:** on a smooth
connected cross-section `Ω` with `R < a`, bounded drift `‖k‖ ≤ M_k` on `closure (cylDomain Ω)`,
and `C¹` reaction `f`, if `w` is continuous and `C¹` on `closure (cylSlab Ω R a)`, valued in
`[0, 1]` there, solves `IsStationaryCylSol Ω (Ioo R a) k f w`, satisfies `w = 0` on the left cap
`axialCoord = R` and `w = 1` on the right cap `axialCoord = a`, and `f 0 ≥ 0`, `f 1 ≤ 0`, then
`w x ∈ (0, 1)` for every `x ∈ closure (cylDomain Ω)` with `R < axialCoord x < a`. -/
public theorem strict_confinement_of_stationaryCylSol {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {k : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2))} {M_k : ℝ}
    (hk_bdd : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k)
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    {R a : ℝ} (hRa : R < a)
    {w : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hw_cont : ContinuousOn w (closure (cylSlab Ω R a)))
    (hw_c1 : ∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 w x)
    (hw_range : ∀ x ∈ closure (cylSlab Ω R a), w x ∈ Icc 0 1)
    (hw_R : ∀ x ∈ closure (cylDomain Ω), axialCoord x = R → w x = 0)
    (hw_a : ∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w x = 1)
    (hw_sol : IsStationaryCylSol Ω (Ioo R a) k f w)
    (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0) :
    ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a → w x ∈ Ioo 0 1 := by
  have hn : 0 < m + 2 := by omega
  obtain ⟨hw_c2, _, hw_pde, hw_neu⟩ := isStationaryCylSol_iff.1 hw_sol
  rw [← cylSlab_def] at hw_c2 hw_pde
  let M_k' : ℝ := max M_k 0
  have hMk'_nn : 0 ≤ M_k' := le_max_right _ _
  have hk_bdd' : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k' :=
    fun x hx => (hk_bdd x hx).trans (le_max_left _ _)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf_cd.continuous_deriv le_rfl).continuousOn
  let c₀ : ℝ := max Mf 0
  have hc₀_nn : 0 ≤ c₀ := le_max_right _ _
  have hf_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ c₀ * |s - t| := by
    intro s hs t ht
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (C := c₀)
      (fun r _ => hf_cd.differentiable one_ne_zero r)
      (fun r hr => (hMf r hr).trans (le_max_left Mf 0)) ht hs
    simpa [Real.norm_eq_abs] using h1
  obtain ⟨y_wit, hy_wit⟩ := hΩ.nonempty
  have hy_cl : y_wit ∈ closure Ω := subset_closure hy_wit
  have hpos_w : ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a → 0 < w x := by
    refine pos_on_slab_of_nonneg_stationaryDriftOp_ge hΩ hRa hMk'_nn hc₀_nn hk_bdd'
      hw_cont hw_c1 hw_c2 (fun x hx => (hw_range x hx).1) ?_ hw_neu ?_
    · intro x hx
      rw [hw_pde x hx]
      have hwx : w x ∈ Icc 0 1 := hw_range x (subset_closure hx)
      have h1 := hf_lip (w x) hwx 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, abs_of_nonneg hwx.1] at h1
      linarith [(abs_le.1 h1).1]
    · let xa : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert y_wit a
      have hxa_dom : xa ∈ closure (cylDomain Ω) := by
        rw [closure_cylDomain hn, mem_preimage, cylCrossProj_cylCoordInsert hn]; exact hy_cl
      have hxa_ax : axialCoord xa = a := axialCoord_cylCoordInsert hn y_wit a
      refine ⟨xa, ?_, by rw [hw_a xa hxa_dom hxa_ax]; norm_num⟩
      rw [closure_cylSlab hn Ω hRa]; exact ⟨hxa_dom, by rw [hxa_ax]; exact hRa.le, hxa_ax.le⟩
  have hlt1_w : ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a → w x < 1 := by
    let u : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun x => 1 - w x
    have hu_pos : ∀ x ∈ closure (cylDomain Ω), R < axialCoord x → axialCoord x < a → 0 < u x := by
      refine pos_on_slab_of_nonneg_stationaryDriftOp_ge hΩ hRa hMk'_nn hc₀_nn hk_bdd'
        (continuousOn_const.sub hw_cont)
        (fun x hx => contDiffAt_const.sub (hw_c1 x hx))
        (fun x hx => contDiffAt_const.sub (hw_c2 x hx))
        (fun x hx => sub_nonneg.2 (hw_range x hx).2) ?_ ?_ ?_
      · intro x hx
        rw [stationaryDriftOp_const_sub 1 (hw_c2 x hx), hw_pde x hx]
        have hwx : w x ∈ Icc 0 1 := hw_range x (subset_closure hx)
        have h1 := hf_lip 1 ⟨zero_le_one, le_rfl⟩ (w x) hwx
        rw [abs_of_nonneg (sub_nonneg.2 hwx.2)] at h1
        have h2 : f (w x) - f 1 ≤ c₀ * (1 - w x) := by linarith [(abs_le.1 h1).1]
        simp only [u]; linarith
      · intro x hx ν' hν'
        have hx_clS : x ∈ closure (cylSlab Ω R a) := by
          rw [closure_cylSlab hn Ω hRa]
          have hx' := mem_cylLateralSlice_iff.1 hx
          have hx_lat := mem_cylLateralBoundary_iff.1 hx'.1
          exact ⟨by rw [closure_cylDomain hn]; exact frontier_subset_closure hx_lat.2,
            hx'.2.1.le, hx'.2.2.le⟩
        have hgrad_u : gradient u x = -gradient w x := by
          have hd := (hw_c1 x hx_clS).differentiableAt one_ne_zero
          have hd' : HasFDerivAt u (-fderiv ℝ w x) x := by
            have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hd.hasFDerivAt
            rwa [zero_sub] at hsub
          rw [gradient, gradient, hd'.fderiv, map_neg]
        rw [hgrad_u, inner_neg_left, hw_neu x hx ν' hν', neg_zero]
      · let xR : EuclideanSpace ℝ (Fin (m + 2)) := cylCoordInsert y_wit R
        have hxR_dom : xR ∈ closure (cylDomain Ω) := by
          rw [closure_cylDomain hn, mem_preimage, cylCrossProj_cylCoordInsert hn]; exact hy_cl
        have hxR_ax : axialCoord xR = R := axialCoord_cylCoordInsert hn y_wit R
        refine ⟨xR, ?_, by simp only [u, hw_R xR hxR_dom hxR_ax, sub_zero]; norm_num⟩
        rw [closure_cylSlab hn Ω hRa]; exact ⟨hxR_dom, hxR_ax.ge, by rw [hxR_ax]; exact hRa.le⟩
    intro x hx hRx hxa
    have := hu_pos x hx hRx hxa
    simp only [u] at this; linarith
  intro x hx hRx hxa
  exact ⟨hpos_w x hx hRx hxa, hlt1_w x hx hRx hxa⟩

end CylindricalStrongMin

end TauCeti.PDE

end
