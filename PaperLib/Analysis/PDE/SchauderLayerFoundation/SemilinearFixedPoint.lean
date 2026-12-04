/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# A Priori Bounds and Schauder Fixed-Point Existence for Semilinear Parabolic Neumann Problems

Under standard Lean axioms, this module establishes exponential maximum-principle a priori and
Lipschitz-comparison bounds together with global-in-time `C^{2+\delta', 1+\delta'/2}` classical
existence for second-order semilinear parabolic homogeneous Neumann problems with Neumann-compatible
`C^{2,\delta'}` initial data on smooth `C^{2,\theta}` domains.

## Main results

1. `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_le_exp_of_parabolic_semilinear_growth`:
exponential `L^∞`
   a priori maximum-principle bound under at-most-linear reaction growth.
2. `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_le_exp_sub_of_parabolic_lipschitz`:
exponential Lipschitz
   comparison bound between two classical parabolic Neumann solutions.
3. `PaperLib.Analysis.PDE.SchauderLayerFoundation.isHolderRegularParabolicCoeffs_spatial`: lifting
spatial
   `C^\delta` drift coefficients to parabolic `C^{\delta',\delta'/2}` regular coefficients.
4. `PaperLib.Analysis.PDE.SchauderLayerFoundation.semilinearParabolicNeumann_exists_of_compatible`:
global
   `C^{2+\delta', 1+\delta'/2}` existence for Neumann-compatible `C^{2,\delta'}` initial data via
   reaction truncation, `TauCeti.PDE.parabolic_neumann_schauder_same_exponent`, interpolation, and
   Schauder's fixed-point theorem (`TauCeti.PDE.exists_parabolicHolderBallBCF_fixedPoint`).

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, Amer. Math. Soc., Providence, RI, 1968.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti ParabolicSpaceTime
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Gradient NNReal
  RealInnerProductSpace Laplacian

section GrowthAndComparison

private lemma gradient_sub_apply_sl {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  ext i
  rw [PiLp.sub_apply, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv,
    (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma gradient_const_mul_sl {n : ℕ} (κ : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ κ * f y) x = κ • gradient f x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, (hf.hasFDerivAt.const_mul κ).fderiv,
    smul_apply, smul_eq_mul]

private lemma le_exp_of_parabolic_affine_growth {n : ℕ} {θ T M_b M₀ A_f B_f : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b (fun _ ↦ 0) f u₀ u)
    (hMb_nn : 0 ≤ M_b) (hM₀_nn : 0 ≤ M₀) (hAf_nn : 0 ≤ A_f) (hBf_nn : 0 ≤ B_f)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hu₀_le : ∀ x ∈ closure D.interiorSet, u₀ x ≤ M₀)
    (hf_le : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
      f (ofCoords x t) ≤ A_f + B_f * |u (ofCoords x t)|) :
    ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder D.interiorSet T),
      u p ≤ (M₀ + A_f / (B_f + 1)) * Real.exp ((2 * B_f + 1) * T) := by
  set Ω := D.interiorSet
  obtain ⟨hT, hu_cont, hu_c2, hu_tdiff, hu_pde, hu_bc, hu_ic⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp hsol
  obtain ⟨ψ, hψ_c2, _, hψ_bc⟩ := TauCeti.PDE.exists_smooth_neumann_barrier hD
  have hK_cl : IsCompact (closure Ω) := hD.isBounded.isCompact_closure
  obtain ⟨B_ψ0, hB_ψ0⟩ := hK_cl.exists_bound_of_continuousOn hψ_c2.continuous.continuousOn
  obtain ⟨B_ψ1, hB_ψ1⟩ := hK_cl.exists_bound_of_continuousOn
    (TauCeti.PDE.contDiff_gradient (k := 1) hψ_c2).continuous.continuousOn
  have hlap_cont : Continuous (Δ ψ) := by
    rw [show Δ ψ = fderivDivergence (gradient ψ) from
      funext fun x ↦ (TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hψ_c2 x).symm,
      fderivDivergence_def]
    exact continuous_finsetSum _ fun j _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      (TauCeti.PDE.contDiff_gradient (k := 1) hψ_c2)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  obtain ⟨B_ψ2, hB_ψ2⟩ := hK_cl.exists_bound_of_continuousOn hlap_cont.continuousOn
  set A₀ : ℝ := max B_ψ0 0; set A₁ : ℝ := max B_ψ1 0; set A₂ : ℝ := max B_ψ2 0
  set ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x + A₀ + 1
  have hψ₁_c2 : ContDiff ℝ 2 ψ₁ := (hψ_c2.add contDiff_const).add contDiff_const
  have hψ₁_grad : ∀ x, gradient ψ₁ x = gradient ψ x := fun x ↦ by
    ext i; rw [TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv,
      (((hψ_c2.differentiable (by norm_num) x).hasFDerivAt.add_const A₀).add_const 1).fderiv]
  have hψ₁_lap : ∀ x, Δ ψ₁ x = Δ ψ x := fun x ↦ by
    rw [show ψ₁ = ψ + fun _ ↦ A₀ + 1 from funext fun y ↦ by dsimp [ψ₁]; ring,
      hψ_c2.contDiffAt.laplacian_add contDiff_const.contDiffAt, InnerProductSpace.laplacian_const]
    simp
  have hψ₁_ge1 : ∀ x ∈ closure Ω, 1 ≤ ψ₁ x := fun x hx ↦ by
    have h1 := (abs_le.mp ((Real.norm_eq_abs _ ▸ hB_ψ0 x hx).trans (le_max_left _ 0))).1
    dsimp [ψ₁]; linarith
  have hψ₁_le : ∀ x ∈ closure Ω, ψ₁ x ≤ 2 * A₀ + 1 := fun x hx ↦ by
    have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB_ψ0 x hx).trans (le_max_left _ 0))
    dsimp [ψ₁]; linarith
  set lam : ℝ := 2 * B_f + 1; set C₁ : ℝ := 2 * A₀ + 1
  have hC1_ge1 : 1 ≤ C₁ := by have : 0 ≤ A₀ := le_max_right _ _; dsimp [C₁]; linarith
  set K_op : ℝ := A₂ + M_b * A₁; set K_tot : ℝ := max C₁ K_op + 1
  have hKtot_pos : 0 < K_tot := by
    have := hC1_ge1.trans (le_max_left C₁ K_op); dsimp [K_tot]; linarith
  intro p hp
  obtain ⟨hp_sp, hp_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp
  suffices hdamped : Real.exp (-lam * p.time) * u p ≤ M₀ + A_f / (B_f + 1) by
    have h1 := mul_le_mul_of_nonneg_left hdamped (Real.exp_pos (lam * p.time)).le
    rw [← mul_assoc, ← Real.exp_add, show lam * p.time + -lam * p.time = 0 by ring,
      Real.exp_zero, one_mul] at h1
    have hexp_mono := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hp_tm.2 (show (0 : ℝ) ≤ lam by dsimp [lam]; linarith))
    exact (h1.trans (mul_le_mul_of_nonneg_right hexp_mono (by positivity))).trans_eq (mul_comm _ _)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (2 * K_tot + 2 * C₁ + 1)
  have hden_pos : 0 < 2 * K_tot + 2 * C₁ + 1 := by linarith
  have hε_pos : 0 < ε := div_pos hδ hden_pos
  let v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun q ↦ Real.exp (-lam * q.time) * u q - ε * ψ₁ q.space
  have hK_cyl : IsCompact (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
    rw [TauCeti.PDE.closure_parabolicCylinder_eq Ω hT]
    exact coordsHomeomorph.isCompact_preimage.mpr (hK_cl.prod isCompact_Icc)
  have hv_cont : ContinuousOn v (closure (TauCeti.PDE.parabolicCylinder Ω T)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_time)).continuousOn.mul hu_cont).sub
      (continuous_const.mul (hψ₁_c2.continuous.comp continuous_space)).continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hK_cyl.exists_isMaxOn ⟨p, hp⟩ hv_cont
  obtain ⟨hq₀_sp, hq₀_tm⟩ := (TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq₀_mem
  set x₀ := q₀.space; set t₀ := q₀.time
  have hq₀_eq : ofCoords x₀ t₀ = q₀ := ofCoords_space_time q₀
  have hv_le_max : v p ≤ v q₀ := isMaxOn_iff.mp hq₀_max p hp
  have hv_q₀_bound : v q₀ ≤ M₀ + A_f / (B_f + 1) + ε * K_tot := by
    rcases eq_or_lt_of_le hq₀_tm.1 with ht0 | ht_pos
    · have hu0_val : u q₀ = u₀ x₀ := by rw [← hq₀_eq, ← ht0]; exact hu_ic x₀ hq₀_sp
      dsimp only [v]
      rw [show q₀.time = 0 from ht0.symm, mul_zero, Real.exp_zero, one_mul, hu0_val]
      nlinarith [hu₀_le x₀ hq₀_sp, hψ₁_ge1 x₀ hq₀_sp, div_nonneg hAf_nn (by linarith : 0 ≤ B_f + 1)]
    · have ht₀_ioc : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht_pos, hq₀_tm.2⟩
      set E₀ := Real.exp (-lam * t₀)
      let v_slice : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (ofCoords y t₀)
      have hv_slice_eq : v_slice = fun y ↦ E₀ * u (ofCoords y t₀) - ε * ψ₁ y :=
        funext fun y ↦ by dsimp [v_slice, v, E₀]; rw [space_ofCoords, time_ofCoords]
      have hv_slice_c2 : ContDiff ℝ 2 v_slice := by
        rw [hv_slice_eq]
        exact (contDiff_const.mul (hu_c2 t₀ ht₀_ioc)).sub (contDiff_const.mul hψ₁_c2)
      have hd_u := (hu_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀
      have hd_ψ := hψ₁_c2.differentiable (by norm_num) x₀
      by_cases hx₀_bd : x₀ ∈ D.boundarySet
      · exfalso
        have hv_slice_max : IsMaxOn v_slice (closure Ω) x₀ := isMaxOn_iff.mpr fun y hy ↦ by
          dsimp only [v_slice]; rw [hq₀_eq]
          exact isMaxOn_iff.mp hq₀_max (ofCoords y t₀)
            ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mpr
              (by rw [space_ofCoords, time_ofCoords]; exact ⟨hy, hq₀_tm⟩))
        have hsign := TauCeti.PDE.nonneg_inner_outwardNormal_of_isMaxOn hD
          (hv_slice_c2.of_le (by norm_num)) hx₀_bd hv_slice_max
        rw [hv_slice_eq, gradient_sub_apply_sl (hd_u.const_mul _) (hd_ψ.const_mul _),
          gradient_const_mul_sl _ hd_u, gradient_const_mul_sl _ hd_ψ, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, hu_bc x₀ hx₀_bd t₀ ht₀_ioc, mul_zero,
          zero_sub, hψ₁_grad] at hsign
        nlinarith [hψ_bc x₀ hx₀_bd]
      · have hx₀_int : x₀ ∈ Ω := by
          by_contra hx₀_not_Ω
          exact (hD.boundarySet_eq ▸ hx₀_bd) ⟨hq₀_sp, by rwa [hD.isOpen.interior_eq]⟩
        rcases le_or_gt (v q₀) 0 with hv_nonpos | hv_pos
        · exact hv_nonpos.trans (by positivity)
        · have hE₀_pos : 0 < E₀ := Real.exp_pos _
          have hE₀_le1 : E₀ ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [lam]; nlinarith [ht_pos.le])
          have hv_at_q₀ : E₀ * u (ofCoords x₀ t₀) = v q₀ + ε * ψ₁ x₀ := by
            rw [hq₀_eq]; dsimp only [v, E₀, t₀, x₀]; ring
          have hu_pos : 0 < u (ofCoords x₀ t₀) :=
            (pos_iff_pos_of_mul_pos (hv_at_q₀ ▸ add_pos hv_pos
              (mul_pos hε_pos (by linarith [hψ₁_ge1 x₀ hq₀_sp])))).mp hE₀_pos
          have hloc_sp : IsLocalMax v_slice x₀ := by
            filter_upwards [hD.isOpen.mem_nhds hx₀_int] with y hy
            dsimp only [v_slice]; rw [hq₀_eq]
            exact isMaxOn_iff.mp hq₀_max (ofCoords y t₀)
              ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mpr
                (by rw [space_ofCoords, time_ofCoords]; exact ⟨subset_closure hy, hq₀_tm⟩))
          have hgrad_rel : E₀ • gradient (fun y ↦ u (ofCoords y t₀)) x₀ = ε • gradient ψ₁ x₀ := by
            have hg : gradient v_slice x₀ = 0 := by
              ext i; rw [PiLp.zero_apply, TauCeti.PDE.gradient_apply_eq_fderiv,
                hloc_sp.fderiv_eq_zero, zero_apply]
            rwa [hv_slice_eq, gradient_sub_apply_sl (hd_u.const_mul _) (hd_ψ.const_mul _),
              gradient_const_mul_sl _ hd_u, gradient_const_mul_sl _ hd_ψ, sub_eq_zero] at hg
          have hlap_v_nonpos :=
            TauCeti.laplacian_nonpos_of_isLocalMax hv_slice_c2.contDiffAt hloc_sp
          have hlap_rel : E₀ * Δ (fun y ↦ u (ofCoords y t₀)) x₀ ≤ ε * Δ ψ x₀ := by
            have hv_eq2 : v_slice = E₀ • (fun y ↦ u (ofCoords y t₀)) + (-ε) • ψ₁ :=
              funext fun y ↦ by rw [hv_slice_eq]; simp [smul_eq_mul]; ring
            have hadd := ((hu_c2 t₀ ht₀_ioc).const_smul E₀).contDiffAt.laplacian_add
              (hψ₁_c2.const_smul (-ε)).contDiffAt (x := x₀)
            change Δ ((E₀ • fun y ↦ u (ofCoords y t₀)) + (-ε) • ψ₁) x₀ =
              Δ (E₀ • fun y ↦ u (ofCoords y t₀)) x₀ + Δ ((-ε) • ψ₁) x₀ at hadd
            rw [InnerProductSpace.laplacian_smul E₀ (hu_c2 t₀ ht₀_ioc).contDiffAt,
              InnerProductSpace.laplacian_smul (-ε) hψ₁_c2.contDiffAt,
              smul_eq_mul, smul_eq_mul, neg_mul, hψ₁_lap x₀] at hadd
            rw [hv_eq2, hadd] at hlap_v_nonpos; linarith
          let vt : ℝ → ℝ := fun s ↦ v (ofCoords x₀ s)
          have hvt_max : IsLocalMaxOn vt (Iic t₀) t₀ := by
            filter_upwards [Icc_mem_nhdsLE ht_pos] with s hs
            dsimp only [vt]; rw [hq₀_eq]
            exact isMaxOn_iff.mp hq₀_max (ofCoords x₀ s)
              ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mpr
                (by rw [space_ofCoords, time_ofCoords]; exact ⟨hq₀_sp, hs.1, hs.2.trans hq₀_tm.2⟩))
          have hd_vt : HasDerivAt vt (-lam * (E₀ * u (ofCoords x₀ t₀)) +
              E₀ * TauCeti.PDE.parabolicTimeDeriv u (ofCoords x₀ t₀)) t₀ := by
            have hd_ut : HasDerivAt (fun s ↦ u (ofCoords x₀ s))
                (TauCeti.PDE.parabolicTimeDeriv u (ofCoords x₀ t₀)) t₀ := by
              rw [TauCeti.PDE.parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
              exact (hu_tdiff x₀ hx₀_int t₀ ht₀_ioc).hasDerivAt
            rw [show vt = fun s ↦ Real.exp (-lam * s) * u (ofCoords x₀ s) - ε * ψ₁ x₀ from
              funext fun s ↦ by dsimp [vt, v]; rw [space_ofCoords, time_ofCoords]]
            exact ((((hasDerivAt_id t₀).const_mul (-lam)).exp.mul hd_ut).sub_const
              (ε * ψ₁ x₀)).congr_deriv (by dsimp [E₀]; ring)
          have hdt_nonneg := hvt_max.hasDerivWithinAt_Iic_nonneg hd_vt.hasDerivWithinAt
          have hpde0 := hu_pde x₀ hx₀_int t₀ ht₀_ioc
          rw [TauCeti.PDE.parabolicNeumannOp_apply, TauCeti.PDE.parabolicSpatialGrad_apply,
            space_ofCoords, time_ofCoords, zero_mul, add_zero] at hpde0
          have hmul_pde : E₀ * TauCeti.PDE.parabolicTimeDeriv u (ofCoords x₀ t₀) =
              E₀ * Δ (fun y ↦ u (ofCoords y t₀)) x₀ -
                ⟪b (ofCoords x₀ t₀), E₀ • gradient (fun y ↦ u (ofCoords y t₀)) x₀⟫_ℝ +
                E₀ * f (ofCoords x₀ t₀) := by
            rw [real_inner_smul_right]; linarith [congrArg (E₀ * ·) hpde0]
          have hf_q0 : E₀ * f (ofCoords x₀ t₀) ≤ A_f + B_f * (v q₀ + ε * ψ₁ x₀) := by
            have hfle := hf_le x₀ hx₀_int t₀ ht₀_ioc; rw [abs_of_pos hu_pos] at hfle
            have h1 := mul_le_mul_of_nonneg_left hfle hE₀_pos.le
            have h2 : E₀ * A_f ≤ A_f := mul_le_of_le_one_left hAf_nn hE₀_le1
            rw [mul_add, ← mul_assoc, mul_comm E₀ B_f, mul_assoc, hv_at_q₀] at h1; linarith
          rw [hmul_pde, hgrad_rel, real_inner_smul_right, hψ₁_grad x₀, hv_at_q₀] at hdt_nonneg
          have hψ1_bd := (hB_ψ1 x₀ hq₀_sp).trans (le_max_left B_ψ1 0)
          have hψ2_bd := (Real.norm_eq_abs _ ▸ hB_ψ2 x₀ hq₀_sp).trans (le_max_left B_ψ2 0)
          have herr_bd : Δ ψ x₀ - ⟪b (ofCoords x₀ t₀), gradient ψ x₀⟫_ℝ ≤ K_op := by
            have h2 := ((neg_le_abs _).trans
              (abs_real_inner_le_norm (b (ofCoords x₀ t₀)) (gradient ψ x₀))).trans
              (mul_le_mul (hb_bd x₀ hx₀_int t₀ ht₀_ioc) hψ1_bd (norm_nonneg _) hMb_nn)
            dsimp [K_op]; linarith [(le_abs_self _).trans hψ2_bd]
          have hKop_le : K_op ≤ K_tot := (le_max_right C₁ K_op).trans (by dsimp [K_tot]; linarith)
          have hineq2 : (B_f + 1) * v q₀ ≤ A_f + ε * K_tot := by
            have : 0 ≤ ε * (B_f + 1) * ψ₁ x₀ :=
              mul_nonneg (mul_nonneg hε_pos.le (by linarith)) (by linarith [hψ₁_ge1 x₀ hq₀_sp])
            have : lam * (v q₀ + ε * ψ₁ x₀) - B_f * (v q₀ + ε * ψ₁ x₀) =
                (B_f + 1) * v q₀ + ε * (B_f + 1) * ψ₁ x₀ := by dsimp [lam]; ring
            linarith [hlap_rel, mul_le_mul_of_nonneg_left (herr_bd.trans hKop_le) hε_pos.le]
          have hBf1_pos : 0 < B_f + 1 := by linarith
          have hdiv := div_le_div_of_nonneg_right hineq2 hBf1_pos.le
          rw [mul_div_cancel_left₀ _ hBf1_pos.ne', add_div] at hdiv
          exact hdiv.trans (add_le_add (le_add_of_nonneg_left hM₀_nn)
            (div_le_self (mul_nonneg hε_pos.le hKtot_pos.le) (by linarith)))
  have hε_small : ε * (K_tot + C₁) < δ :=
    (mul_lt_mul_of_pos_left (by linarith : K_tot + C₁ < 2 * K_tot + 2 * C₁ + 1)
      hε_pos).trans_eq (div_mul_cancel₀ _ hden_pos.ne')
  linarith [mul_le_mul_of_nonneg_left (hψ₁_le p.space hp_sp) hε_pos.le]

private lemma abs_le_exp_of_parabolic_affine_abs_growth {n : ℕ} {θ T M_b M₀ A_f B_f : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b (fun _ ↦ 0) f u₀ u)
    (hMb_nn : 0 ≤ M_b) (hM₀_nn : 0 ≤ M₀) (hAf_nn : 0 ≤ A_f) (hBf_nn : 0 ≤ B_f)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hu₀_bd : ∀ x ∈ closure D.interiorSet, |u₀ x| ≤ M₀)
    (hf_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
      |f (ofCoords x t)| ≤ A_f + B_f * |u (ofCoords x t)|) :
    ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder D.interiorSet T),
      |u p| ≤ (M₀ + A_f / (B_f + 1)) * Real.exp ((2 * B_f + 1) * T) := fun p hp ↦ by
  have hup := le_exp_of_parabolic_affine_growth hD hsol hMb_nn hM₀_nn hAf_nn hBf_nn hb_bd
    (fun x hx ↦ (le_abs_self _).trans (hu₀_bd x hx))
    (fun x hx t ht ↦ (le_abs_self _).trans (hf_bd x hx t ht)) p hp
  have hlo := le_exp_of_parabolic_affine_growth hD (hsol.smul (-1)) hMb_nn hM₀_nn hAf_nn hBf_nn
    hb_bd (fun x hx ↦ by simpa using (neg_le_abs _).trans (hu₀_bd x hx))
    (fun x hx t ht ↦ by
      simp only [neg_one_mul, abs_neg]; exact (neg_le_abs _).trans (hf_bd x hx t ht)) p hp
  simp only [neg_one_mul] at hlo; exact abs_le.mpr ⟨by linarith, hup⟩

/-- **A priori `L^∞` maximum-principle bound for semilinear parabolic homogeneous Neumann
solutions**: if `u` solves `∂_t u - Δ u + ⟪b, ∇u⟫ = f` on `D × (0, T]` with homogeneous Neumann
boundary trace, `‖b‖ ≤ M_b`, `|u₀| ≤ M₀` on `closure D.interiorSet`, and
`|f(x, t)| ≤ MF (1 + |u(x, t)|)` on `D.interiorSet × (0, T]`, then
`|u(p)| ≤ (M₀ + 1) * exp ((2 * MF + 1) * T)` on `closure (parabolicCylinder D.interiorSet T)`. -/
theorem abs_le_exp_of_parabolic_semilinear_growth {n : ℕ} {θ T M_b M₀ MF : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b (fun _ ↦ 0) f u₀ u)
    (hMb_nn : 0 ≤ M_b) (hM₀_nn : 0 ≤ M₀) (hMF_nn : 0 ≤ MF)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hu₀_bd : ∀ x ∈ closure D.interiorSet, |u₀ x| ≤ M₀)
    (hf_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
      |f (ofCoords x t)| ≤ MF * (1 + |u (ofCoords x t)|)) :
    ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder D.interiorSet T),
      |u p| ≤ (M₀ + 1) * Real.exp ((2 * MF + 1) * T) := fun p hp ↦ by
  have hdiv_le1 : MF / (MF + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hbd := abs_le_exp_of_parabolic_affine_abs_growth hD hsol hMb_nn hM₀_nn hMF_nn hMF_nn
    hb_bd hu₀_bd (fun x hx t ht ↦ by linarith [hf_bd x hx t ht]) p hp
  exact hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **Exponential Lipschitz comparison bound for parabolic homogeneous Neumann solutions**: if `u₁`
and `u₂` solve `∂_t u - Δ u + ⟪b, ∇u⟫ = fᵢ` on `D × (0, T]` with `|u₀₁ - u₀₂| ≤ M₀` and
`|f₁ - f₂| ≤ K |u₁ - u₂|`, then `|u₁ - u₂| ≤ M₀ * exp ((2 * K + 1) * T)` on the closed
parabolic cylinder. -/
theorem abs_le_exp_sub_of_parabolic_lipschitz {n : ℕ} {θ T M_b M₀ K : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsol₁ : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b (fun _ ↦ 0) f₁ u₀₁ u₁)
    (hsol₂ : TauCeti.PDE.IsClassicalParabolicNeumannSolution D T b (fun _ ↦ 0) f₂ u₀₂ u₂)
    (hMb_nn : 0 ≤ M_b) (hM₀_nn : 0 ≤ M₀) (hK_nn : 0 ≤ K)
    (hb_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b)
    (hu₀_bd : ∀ x ∈ closure D.interiorSet, |u₀₁ x - u₀₂ x| ≤ M₀)
    (hf_bd : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
      |f₁ (ofCoords x t) - f₂ (ofCoords x t)| ≤ K * |u₁ (ofCoords x t) - u₂ (ofCoords x t)|) :
    ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder D.interiorSet T),
      |u₁ p - u₂ p| ≤ M₀ * Real.exp ((2 * K + 1) * T) := fun p hp ↦ by
  simpa only [zero_div, add_zero] using abs_le_exp_of_parabolic_affine_abs_growth hD
    (hsol₁.sub hsol₂) hMb_nn hM₀_nn le_rfl hK_nn hb_bd hu₀_bd
    (fun x hx t ht ↦ by simpa only [zero_add] using hf_bd x hx t ht) p hp

end GrowthAndComparison

section CompatibleFixedPoint

private lemma ofCoords_mem_closure_parabolicCylinder {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ofCoords x t ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) := by
  rw [TauCeti.PDE.mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]; exact ⟨hx,
    ht⟩

private lemma space_sub_rpow_le_dist_sl {n : ℕ} {δ' δ R_dom : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ)
    (hδ0 : 0 < δ) (hT : 0 < T) (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R_dom)
    {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T))
    (hq : q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T)) :
    ‖p.space - q.space‖ ^ δ ≤ max 1 ((2 * R_dom) ^ (δ - δ')) * dist p q ^ δ' := by
  set K_diam := max 1 ((2 * R_dom) ^ (δ - δ'))
  have hK_nn : 0 ≤ K_diam := le_max_of_le_left zero_le_one
  rcases eq_or_lt_of_le (norm_nonneg (p.space - q.space)) with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow hδ0.ne']; exact mul_nonneg hK_nn (Real.rpow_nonneg dist_nonneg _)
  · have hpx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
    have hqx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq).1
    have hdiam : ‖p.space - q.space‖ ≤ 2 * R_dom := by
      linarith [norm_sub_le p.space q.space, hΩ_R p.space hpx, hΩ_R q.space hqx]
    have hsp_le : ‖p.space - q.space‖ ≤ dist p q := by
      rw [ParabolicSpaceTime.dist_eq,
        dist_eq_norm]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hr1 : ‖p.space - q.space‖ ^ δ ≤ K_diam * ‖p.space - q.space‖ ^ δ' := by
      rcases le_or_gt ‖p.space - q.space‖ 1 with hle1 | _hgt1
      · exact (Real.rpow_le_rpow_of_exponent_ge hd_pos hle1 hδ'δ).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hd_pos.le _) (le_max_left _ _))
      · rw [show ‖p.space - q.space‖ ^ δ =
            ‖p.space - q.space‖ ^ (δ - δ') * ‖p.space - q.space‖ ^ δ' by
          rw [← Real.rpow_add hd_pos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hd_pos.le hdiam
          (sub_nonneg.mpr hδ'δ)).trans (le_max_right _ _)) (Real.rpow_nonneg hd_pos.le _)
    exact hr1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hsp_le hδ'₀.le) hK_nn)

private lemma continuousOn_of_parabolicHolder_diff_sl {n : ℕ} {δ' C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hδ'₀ : 0 < δ') (hC : 0 ≤ C) {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
        |g p - g q| ≤ C * dist p q ^ δ') :
    ContinuousOn g (closure (TauCeti.PDE.parabolicCylinder Ω T)) := by
  rw [Metric.continuousOn_iff]; intro p hp ε hε
  have hC1_pos : 0 < C + 1 := by linarith
  refine ⟨(ε / (C + 1)) ^ (1 / δ'), by positivity, fun q hq hdist ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; simpa using hε
  · rw [Real.dist_eq, abs_sub_comm]
    have hpow : ((ε / (C + 1)) ^ (1 / δ')) ^ δ' = ε / (C + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ'₀.ne', Real.rpow_one]
    have hstrict : dist p q ^ δ' < ((ε / (C + 1)) ^ (1 / δ')) ^ δ' :=
      Real.rpow_lt_rpow dist_nonneg (by rwa [dist_comm] : dist p q < _) hδ'₀
    exact (hdiff p hp q ⟨hq, hqp⟩).trans_lt ((mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg dist_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hstrict hC1_pos).trans_eq
      (by rw [hpow]; field_simp [hC1_pos.ne'])))

/-- Lifting a spatial `C^δ(\overline{Ω})` vector drift field `b` (`0 < δ' ≤ δ < 1`) and zero
potential onto `TauCeti.PDE.IsHolderRegularParabolicCoeffs δ' Ω T`. -/
theorem isHolderRegularParabolicCoeffs_spatial {n : ℕ} {δ' δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (hΩ : Bornology.IsBounded Ω)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure Ω, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ δ)) :
    TauCeti.PDE.IsHolderRegularParabolicCoeffs δ' Ω T (fun p ↦ b p.space) (fun _ ↦ 0) := by
  obtain ⟨R, _, hΩ_R⟩ := hΩ.closure.exists_pos_norm_le
  obtain ⟨Mb0, hb_bd0, hb_hol0⟩ := hb
  set Mb : ℝ := max Mb0 0; have hMb_nn : 0 ≤ Mb := le_max_right _ _
  refine TauCeti.PDE.isHolderRegularParabolicCoeffs_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · have hsup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), |b p.space i| ≤ Mb := fun p hp ↦
      (PiLp.norm_apply_le (b p.space) i).trans ((hb_bd0 p.space
        ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1).trans (le_max_left Mb0 0))
    have hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
        ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
          |b p.space i - b q.space i| ≤ (Mb * max 1 ((2 * R) ^ (δ - δ'))) * dist p q ^ δ' :=
      fun p hp q hq ↦ by
        have hpx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
        have hqx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq.1).1
        have hsub : |b p.space i - b q.space i| = ‖(b p.space - b q.space) i‖ := by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
        have hcomp : |b p.space i - b q.space i| ≤ Mb * ‖p.space - q.space‖ ^ δ :=
          (hsub ▸ PiLp.norm_apply_le _ i).trans ((hb_hol0 p.space hpx q.space hqx).trans
            (mul_le_mul_of_nonneg_right (le_max_left Mb0 0) (Real.rpow_nonneg (norm_nonneg _) _)))
        have hrpow := space_sub_rpow_le_dist_sl hδ'₀ hδ'δ (hδ'₀.trans_le hδ'δ) hT hΩ_R hp hq.1
        exact (hcomp.trans (mul_le_mul_of_nonneg_left hrpow hMb_nn)).trans_eq (by ring)
    exact TauCeti.PDE.memParabolicHolder_iff.mpr ⟨hδ'₀, hδ'δ.trans_lt hδ₁,
      continuousOn_of_parabolicHolder_diff_sl hδ'₀
        (mul_nonneg hMb_nn (le_max_of_le_left zero_le_one)) hdiff,
      (TauCeti.PDE.parabolicHolderENorm_le_of_bounds hsup hdiff).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩
  · refine TauCeti.PDE.memParabolicHolder_iff.mpr ⟨hδ'₀, hδ'δ.trans_lt hδ₁, continuousOn_const, ?_⟩
    change TauCeti.PDE.parabolicHolderENorm δ' Ω T 0 < ⊤
    rw [TauCeti.PDE.parabolicHolderENorm_zero]; exact ENNReal.zero_lt_top

private def truncClamp (R₀ r : ℝ) : ℝ := max (-R₀) (min R₀ r)

private lemma abs_truncClamp_le {R₀ r : ℝ} (hR₀ : 0 ≤ R₀) : |truncClamp R₀ r| ≤ R₀ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_truncClamp_le_abs {R₀ r : ℝ} (hR₀ : 0 ≤ R₀) : |truncClamp R₀ r| ≤ |r| := by
  rcases le_or_gt |r| R₀ with hle | hgt
  · have hbd := abs_le.mp hle; dsimp [truncClamp]; rw [min_eq_right hbd.2, max_eq_right hbd.1]
  · exact (abs_truncClamp_le hR₀).trans hgt.le

private lemma truncClamp_eq_self {R₀ r : ℝ} (hr : |r| ≤ R₀) : truncClamp R₀ r = r := by
  have hbd := abs_le.mp hr; dsimp [truncClamp]; rw [min_eq_right hbd.2, max_eq_right hbd.1]

private lemma abs_truncClamp_sub_le (R₀ r₁ r₂ : ℝ) :
    |truncClamp R₀ r₁ - truncClamp R₀ r₂| ≤ |r₁ - r₂| := by
  have hmin : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := fun c x y ↦ by
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_right hx, min_eq_left hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_right hx, min_eq_right hy]
  have hmax : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y ↦ by
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · simp [max_eq_left hx, max_eq_left hy]
  exact (hmax (-R₀) _ _).trans (hmin R₀ r₁ r₂)

private lemma memParabolicHolder_comp_trunc_of_reg {n : ℕ} {δ' δ T R_dom MF R₀ KR : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ'₀ : 0 < δ') (hδ'δ : δ' ≤ δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R_dom)
    (hMF : 0 ≤ MF) (hR₀ : 0 ≤ R₀) (hKR : 0 ≤ KR)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ∀ r₁ ∈ Icc (-R₀) R₀, ∀ r₂ ∈ Icc (-R₀) R₀,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|))
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hv : TauCeti.PDE.MemParabolicHolder δ' Ω T v) :
    let K_diam := max 1 ((2 * R_dom) ^ (δ - δ'))
    TauCeti.PDE.MemParabolicHolder δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ∧
      TauCeti.PDE.parabolicHolderNorm δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ≤
        MF * (1 + R₀) + KR * K_diam + KR * TauCeti.PDE.parabolicHolderNorm δ' Ω T v := by
  intro K_diam
  set M_v : ℝ := TauCeti.PDE.parabolicHolderNorm δ' Ω T v
  have hMv_nn : 0 ≤ M_v := by
    rw [show M_v = TauCeti.PDE.parabolicHolderNorm δ' Ω T v from rfl,
      TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hsup : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      |F p.space (truncClamp R₀ (v p))| ≤ MF * (1 + R₀) := fun p hp ↦
    (hF_lin p.space ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1 _).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_truncClamp_le (r := v p) hR₀]) hMF)
  have hdiff : ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T),
      ∀ q ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) \ {p},
        |F p.space (truncClamp R₀ (v p)) - F q.space (truncClamp R₀ (v q))| ≤
          (KR * K_diam + KR * M_v) * dist p q ^ δ' := fun p hp q hq ↦ by
    have hpx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hp).1
    have hqx := ((TauCeti.PDE.mem_closure_parabolicCylinder_iff hT).mp hq.1).1
    have hreg := hF_reg p.space hpx q.space hqx (truncClamp R₀ (v p))
      (abs_le.mp (abs_truncClamp_le hR₀)) (truncClamp R₀ (v q)) (abs_le.mp (abs_truncClamp_le hR₀))
    have hsp := space_sub_rpow_le_dist_sl hδ'₀ hδ'δ (hδ'₀.trans_le hδ'δ) hT hΩ_R hp hq.1
    have htr := (abs_truncClamp_sub_le R₀ (v p) (v q)).trans
      (TauCeti.PDE.abs_sub_le_parabolicHolderNorm hv hp hq.1)
    exact (hreg.trans (mul_le_mul_of_nonneg_left (add_le_add hsp htr) hKR)).trans_eq (by ring)
  have hen : TauCeti.PDE.parabolicHolderENorm δ' Ω T (fun p ↦ F p.space (truncClamp R₀ (v p))) ≤
      ENNReal.ofReal (MF * (1 + R₀) + (KR * K_diam + KR * M_v)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact TauCeti.PDE.parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨TauCeti.PDE.memParabolicHolder_iff.mpr ⟨hδ'₀, hδ'δ.trans_lt hδ₁,
    continuousOn_of_parabolicHolder_diff_sl hδ'₀ (by positivity) hdiff,
    hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [TauCeti.PDE.parabolicHolderNorm_apply]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hen).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_eq (by ring)

/-- Global-in-time existence of a classical `C^{2+\delta', 1+\delta'/2}` semilinear parabolic
homogeneous Neumann solution (`\delta' = \min(\delta/2, 1/4)`) on `IsSmoothNeumannDomain θ D`
for Neumann-compatible `C^{2,\delta'}(\overline{\Omega})` initial data `u₀`. -/
theorem semilinearParabolicNeumann_exists_of_compatible {n : ℕ} {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : TauCeti.PDE.IsSmoothNeumannDomain θ D)
    (hδ₀ : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure D.interiorSet, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
        ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ δ))
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧
      ∀ x ∈ closure D.interiorSet, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
        ∀ r₁ ∈ Icc (-R) R, ∀ r₂ ∈ Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ δ + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : TauCeti.PDE.MemSpatialC2Holder (min (δ / 2) (1 / 4)) D.interiorSet u₀)
    (hcompat : ∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) :
    let δ' := min (δ / 2) (1 / 4)
    ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      TauCeti.PDE.MemParabolicC21Holder δ' D.interiorSet T u ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space) (fun _ ↦ 0)
          (fun p ↦ F p.space (u p)) u₀ u := by
  classical
  intro δ'; set Ω := D.interiorSet
  have hδ₁ : δ < 1 := hδθ.trans_lt hD.theta_lt_one
  have hδ'₀ : 0 < δ' := lt_min (half_pos hδ₀) (by norm_num)
  have hδ'δ : δ' ≤ δ := (min_le_left _ _).trans (half_le_self hδ₀.le)
  have hδ'half : δ' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'₁ : δ' < 1 := hδ'half.trans (by norm_num)
  obtain ⟨R_dom, _, hΩ_R⟩ := hD.isBounded.closure.exists_pos_norm_le
  obtain ⟨Mb0, hb_bd0, hb_hol0⟩ := hb
  set M_b : ℝ := max Mb0 0; have hMb_nn : 0 ≤ M_b := le_max_right _ _
  have hb_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t).space‖ ≤ M_b := fun x hx _ _ ↦ by
    rw [space_ofCoords]; exact (hb_bd0 x (subset_closure hx)).trans (le_max_left Mb0 0)
  have hbc := isHolderRegularParabolicCoeffs_spatial hδ'₀ hδ'δ hδ₁ hT hD.isBounded
    ⟨Mb0, hb_bd0, hb_hol0⟩
  obtain ⟨C_par0, _, hsolve⟩ := TauCeti.PDE.parabolic_neumann_schauder_same_exponent
    (α := (⟨δ', hδ'₀.le⟩ : ℝ≥0)) (NNReal.coe_lt_coe.mp hδ'₀) (NNReal.coe_lt_coe.mp hδ'₁)
    hT (hD.mono_exponent hδ'₀ (hδ'δ.trans hδθ)) hbc
  set C_par : ℝ := max 1 C_par0
  obtain ⟨C_interp, _, hinterp⟩ :=
    TauCeti.PDE.parabolicHolderNorm_le_add_parabolicC21HolderNorm hD hδ'₀ hδ'half
  set M₀ : ℝ := TauCeti.PDE.spatialC2HolderNorm δ' Ω u₀
  have hM₀_nn : 0 ≤ M₀ := by
    rw [show M₀ = TauCeti.PDE.spatialC2HolderNorm δ' Ω u₀ from rfl,
      TauCeti.PDE.spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hu₀_bd : ∀ x ∈ closure Ω, |u₀ x| ≤ M₀ := fun x hx ↦
    TauCeti.PDE.abs_le_spatialC2HolderNorm hu₀ hx
  obtain ⟨MF, hMF_nn, hF_lin_bd⟩ := hF_lin
  set R₀ : ℝ := (M₀ + 1) * Real.exp ((2 * MF + 1) * T); have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨KR, hKR_nn, hF_reg_bd⟩ := hF_reg R₀ hR₀_pos
  set M_F_sup : ℝ := MF * (1 + R₀); set K_diam : ℝ := max 1 ((2 * R_dom) ^ (δ - δ'))
  set B₀ : ℝ := Real.exp T * (M₀ + M_F_sup); have hB₀_nn : 0 ≤ B₀ := by positivity
  set ε : ℝ := min 1 ((2 * C_par * KR + 1)⁻¹)
  have hε_pos : 0 < ε := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small : ε * C_par * KR ≤ 1 / 2 := by
    have h2 := (mul_le_mul_of_nonneg_right (min_le_right 1 (2 * C_par * KR + 1)⁻¹)
      (by positivity : 0 ≤ 2 * C_par * KR + 1)).trans_eq (inv_mul_cancel₀ (by positivity))
    nlinarith [mul_nonneg hε_pos.le (by positivity : 0 ≤ C_par * KR)]
  set C_base : ℝ := ε * C_par * (M₀ + (M_F_sup + KR * K_diam + KR * B₀)) + C_interp * ε⁻¹ * B₀
  set R₁ : ℝ := 2 * C_base; have hR₁_nn : 0 ≤ R₁ := by positivity
  let extBCF : (closure (TauCeti.PDE.parabolicCylinder Ω T) →ᵇ ℝ) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun w p ↦ if hp : p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T) then w ⟨p, hp⟩ else 0
  have hext_eq : ∀ w (z : closure (TauCeti.PDE.parabolicCylinder Ω T)), extBCF w z.1 = w z :=
    fun w z ↦ by dsimp only [extBCF]; rw [dite_eq_left_of_eq_true (eq_true z.2)]
  let f_of : (closure (TauCeti.PDE.parabolicCylinder Ω T) →ᵇ ℝ) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun w p ↦ F p.space (truncClamp R₀ (extBCF w p))
  have hsol_ex : ∀ w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁,
      ∃ U : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
        TauCeti.PDE.MemParabolicC21Holder δ' Ω T U ∧
          TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space) (fun _ ↦ 0)
            (f_of w) u₀ U ∧
          TauCeti.PDE.parabolicC21HolderNorm δ' Ω T U ≤
            C_par * (M₀ + (M_F_sup + KR * K_diam + KR * (B₀ + R₁))) := fun w hw ↦ by
    obtain ⟨hf_mem, hf_norm⟩ := memParabolicHolder_comp_trunc_of_reg hδ'₀ hδ'δ hδ₁ hT hΩ_R hMF_nn
      hR₀_pos.le hKR_nn hF_lin_bd hF_reg_bd
      (TauCeti.PDE.memParabolicHolder_extend_of_mem_parabolicHolderBallBCF hδ'₀ hδ'₁ hw _
        (hext_eq w))
    have hf_le := hf_norm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (TauCeti.PDE.parabolicHolderNorm_extend_le_of_mem_parabolicHolderBallBCF hB₀_nn hR₁_nn hw _
        (hext_eq w)) hKR_nn))
    obtain ⟨U, hU_c21, hU_sol, hU_est⟩ := hsolve (f_of w) u₀ hf_mem hu₀ hcompat
    have hD_nn : 0 ≤ M₀ + TauCeti.PDE.parabolicHolderNorm δ' Ω T (f_of w) := by
      have : 0 ≤ TauCeti.PDE.parabolicHolderNorm δ' Ω T (f_of w) := by
        rw [TauCeti.PDE.parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
      linarith
    exact ⟨U, hU_c21, hU_sol, hU_est.trans ((mul_le_mul_of_nonneg_right
      (le_max_right 1 C_par0) hD_nn).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hf_le) (by positivity)))⟩
  let solLift : (closure (TauCeti.PDE.parabolicCylinder Ω T) →ᵇ ℝ) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun w ↦
    if hw : w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁ then
      Classical.choose (hsol_ex w hw) else 0
  have hsolLift_spec : ∀ w, w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁ →
      TauCeti.PDE.MemParabolicC21Holder δ' Ω T (solLift w) ∧
        TauCeti.PDE.IsClassicalParabolicNeumannSolution D T (fun p ↦ b p.space) (fun _ ↦ 0)
          (f_of w) u₀ (solLift w) ∧
        TauCeti.PDE.parabolicC21HolderNorm δ' Ω T (solLift w) ≤
          C_par * (M₀ + (M_F_sup + KR * K_diam + KR * (B₀ + R₁))) := fun w hw ↦ by
    dsimp only [solLift]; rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact Classical.choose_spec (hsol_ex w hw)
  have hsolLift_sup : ∀ w, w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁ →
      ∀ p ∈ closure (TauCeti.PDE.parabolicCylinder Ω T), |solLift w p| ≤ B₀ := fun w hw p hp ↦ by
    have hbd := TauCeti.PDE.abs_le_of_isClassicalParabolicNeumannSolution hD (M_f := M_F_sup)
      (hsolLift_spec w hw).2.1 hMb_nn le_rfl hM₀_nn (by positivity) hb_bd (fun _ _ _ _ ↦ by simp)
      hu₀_bd (fun x hx t _ ↦ by
        dsimp only [f_of]; rw [space_ofCoords]
        exact (hF_lin_bd x (subset_closure hx) _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (abs_truncClamp_le (r := extBCF w (ofCoords x t)) hR₀_pos.le))
          hMF_nn)) p hp
    simpa only [zero_add, one_mul, B₀] using hbd
  let Φ : (closure (TauCeti.PDE.parabolicCylinder Ω T) →ᵇ ℝ) →
      (closure (TauCeti.PDE.parabolicCylinder Ω T) →ᵇ ℝ) := fun w ↦
    if hw : w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁ then
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z : closure (TauCeti.PDE.parabolicCylinder Ω T) ↦ solLift w z.1)
        (continuousOn_iff_continuous_domRestrict.mp
          (TauCeti.PDE.memParabolicC21Holder_iff.mp (hsolLift_spec w hw).1).2.2.2.2.2.1)
        B₀ (fun z ↦ by rw [Real.norm_eq_abs]; exact hsolLift_sup w hw z.1 z.2)
    else 0
  have hΦ_apply : ∀ w, w ∈ TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁ →
      ∀ z : closure (TauCeti.PDE.parabolicCylinder Ω T), Φ w z = solLift w z.1 :=
    fun w hw z ↦ by dsimp only [Φ]; rw [dite_eq_left_of_eq_true (eq_true hw)]; rfl
  have hΦ_maps : MapsTo Φ (TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁)
      (TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁) := fun w hw ↦ by
    rw [TauCeti.PDE.mem_parabolicHolderBallBCF_iff]
    refine ⟨fun z ↦ by rw [hΦ_apply w hw z]; exact hsolLift_sup w hw z.1 z.2, fun z y ↦ ?_⟩
    rw [hΦ_apply w hw z, hΦ_apply w hw y]
    have hU_c21 := (hsolLift_spec w hw).1
    have hinterp_U := hinterp hT hB₀_nn hε_pos hε_le1 hU_c21 (hsolLift_sup w hw)
    have hnorm_U : TauCeti.PDE.parabolicHolderNorm δ' Ω T (solLift w) ≤ R₁ := by
      have hmul := mul_le_mul_of_nonneg_left (hsolLift_spec w hw).2.2 hε_pos.le
      have : ε * (C_par * (M₀ + (M_F_sup + KR * K_diam + KR * (B₀ + R₁)))) +
          C_interp * ε⁻¹ * B₀ = R₁ / 2 + (ε * C_par * KR) * R₁ := by dsimp [R₁, C_base]; ring
      linarith [mul_le_mul_of_nonneg_right hε_small hR₁_nn]
    exact (TauCeti.PDE.abs_sub_le_parabolicHolderNorm hU_c21.memParabolicHolder z.2 y.2).trans
      (mul_le_mul_of_nonneg_right hnorm_U (Real.rpow_nonneg dist_nonneg _))
  have hΦ_cont : ContinuousOn Φ (TauCeti.PDE.parabolicHolderBallBCF δ' Ω T B₀ R₁) := by
    rw [Metric.continuousOn_iff]; intro w hw η hη
    set L_lip : ℝ := Real.exp T * KR + 1; have hL_pos : 0 < L_lip := by positivity
    refine ⟨η / L_lip, div_pos hη hL_pos, fun w' hw' hdist ↦ ?_⟩
    have hdist_le : dist (Φ w') (Φ w) ≤ (Real.exp T * KR) * dist w' w :=
        (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ by
      rw [Real.dist_eq, hΦ_apply w' hw' z, hΦ_apply w hw z]
      have hbd := TauCeti.PDE.abs_le_of_isClassicalParabolicNeumannSolution hD
        (M_f := KR * dist w' w) ((hsolLift_spec w' hw').2.1.sub (hsolLift_spec w hw).2.1)
        hMb_nn le_rfl le_rfl (mul_nonneg hKR_nn dist_nonneg) hb_bd (fun _ _ _ _ ↦ by simp)
        (fun _ _ ↦ by simp) (fun x hx t ht ↦ by
          have hp := ofCoords_mem_closure_parabolicCylinder hT (subset_closure hx) ⟨ht.1.le, ht.2⟩
          have hreg := hF_reg_bd x (subset_closure hx) x (subset_closure hx)
            (truncClamp R₀ (extBCF w' (ofCoords x t))) (abs_le.mp (abs_truncClamp_le hR₀_pos.le))
            (truncClamp R₀ (extBCF w (ofCoords x t))) (abs_le.mp (abs_truncClamp_le hR₀_pos.le))
          rw [sub_self, norm_zero, Real.zero_rpow hδ₀.ne', zero_add] at hreg
          have hval : |extBCF w' (ofCoords x t) - extBCF w (ofCoords x t)| ≤ dist w' w := by
            rw [hext_eq w' ⟨_, hp⟩, hext_eq w ⟨_, hp⟩, ← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist _
          dsimp only [f_of]; rw [space_ofCoords]
          exact hreg.trans (mul_le_mul_of_nonneg_left
            ((abs_truncClamp_sub_le R₀ _ _).trans hval) hKR_nn)) z.1 z.2
      simpa only [zero_add, one_mul, mul_assoc] using hbd
    exact (hdist_le.trans (mul_le_mul_of_nonneg_left hdist.le (by positivity))).trans_lt
      ((mul_lt_mul_of_pos_right (by dsimp [L_lip]; linarith) (div_pos hη hL_pos)).trans_eq
        (mul_div_cancel₀ η hL_pos.ne'))
  obtain ⟨uStar, huStar_mem, huStar_fp⟩ := TauCeti.PDE.exists_parabolicHolderBallBCF_fixedPoint
    hδ'₀ hT hD.isBounded hB₀_nn hR₁_nn hΦ_cont hΦ_maps
  set u := solLift uStar
  have hu_eq_uStar : ∀ z : closure (TauCeti.PDE.parabolicCylinder Ω T), u z.1 = uStar z :=
    fun z ↦ by dsimp only [u]; rw [← hΦ_apply uStar huStar_mem z, huStar_fp]
  have hf_growth : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      |f_of uStar (ofCoords x t)| ≤ MF * (1 + |u (ofCoords x t)|) := fun x hx t ht ↦ by
    have hp := ofCoords_mem_closure_parabolicCylinder hT (subset_closure hx) ⟨ht.1.le, ht.2⟩
    dsimp only [f_of]; rw [space_ofCoords, hext_eq uStar ⟨_, hp⟩, ← hu_eq_uStar ⟨_, hp⟩]
    exact (hF_lin_bd x (subset_closure hx) _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (abs_truncClamp_le_abs (r := u (ofCoords x t)) hR₀_pos.le)) hMF_nn)
  have hu_apriori :=
    abs_le_exp_of_parabolic_semilinear_growth hD (hsolLift_spec uStar huStar_mem).2.1
    hMb_nn hM₀_nn hMF_nn hb_bd hu₀_bd hf_growth
  obtain ⟨hT', hcont', hc2', htd', hpde', hbc', hic'⟩ :=
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mp (hsolLift_spec uStar huStar_mem).2.1
  refine ⟨u, (hsolLift_spec uStar huStar_mem).1,
    TauCeti.PDE.isClassicalParabolicNeumannSolution_iff.mpr
      ⟨hT', hcont', hc2', htd', fun x hx t ht ↦ ?_, hbc', hic'⟩⟩
  have hp := ofCoords_mem_closure_parabolicCylinder hT (subset_closure hx) ⟨ht.1.le, ht.2⟩
  have htr : truncClamp R₀ (extBCF uStar (ofCoords x t)) = u (ofCoords x t) := by
    rw [hext_eq uStar ⟨_, hp⟩, ← hu_eq_uStar ⟨_, hp⟩]; exact truncClamp_eq_self (hu_apriori _ hp)
  simpa only [f_of, space_ofCoords, htr] using hpde' x hx t ht

end CompatibleFixedPoint

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
