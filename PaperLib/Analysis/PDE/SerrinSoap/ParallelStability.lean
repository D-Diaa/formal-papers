module

public import PaperLib.Analysis.PDE.OverdeterminedBallDefect

import PaperLib.Analysis.PDE.SerrinSoap.HopfCoreChain
import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneCap
import PaperLib.Analysis.PDE.SerrinSoap.ParallelSeed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Quantitative Linear Stability Assembly for the Parallel-Surface Overdetermined Problem

This module proves `TauCeti.PDE.ciraolo_magnanini_sakaguchi_parallel_surface_stability_aux`,
combining `C²` parallel-collar monotonicity (`CollarSlope`), interior ball Hopf barriers on
`frontier G` and low-value gradient-trap folded collar-core Harnack propagation (`ParallelSeed`),
and two-plane reflection along the extreme normal ray (`MovingPlaneDefect`, `MovingPlaneCap`) to
give a complete standard-axiom proof of Ciraolo–Magnanini–Sakaguchi (2016), Theorem 1.1.

## Main declarations

* `TauCeti.PDE.ciraolo_magnanini_sakaguchi_parallel_surface_stability_aux`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

/-- **Constructive Ciraolo–Magnanini–Sakaguchi Linear Parallel-Surface Stability**
(CMS 2016, Theorem 1.1). -/
theorem ciraolo_magnanini_sakaguchi_parallel_surface_stability_aux {d : ℕ} (hd : 2 ≤ d)
    {α R r₀ M_bdry D_max U_max M_c2 L_f d₀ : ℝ}
    (_hα₀ : 0 < α) (_hα₁ : α < 1) (hR : 0 < R) (_hr₀ : 0 < r₀) (_hM_bdry : 0 < M_bdry)
    (hD : 0 < D_max) (_hU : 0 < U_max) (hMc2 : 0 < M_c2) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀)
    (_hR_small : R < (1 / 2 : ℝ) * d₀ * M_c2⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d)))
        (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsPreconnected G →
        G.Nonempty →
        Bornology.IsBounded G →
        HasCkHolderBoundary 2 α r₀ M_bdry G →
        Metric.diam G ≤ D_max →
        (∀ x ∈ frontier (G + ball 0 R), HasOutwardUnitNormalAt (G + ball 0 R) (ν x) x) →
        LocallyLipschitz f →
        LipschitzOnWith ⟨L_f, hLf⟩ f (Icc 0 U_max) →
        (∀ t ∈ Icc 0 U_max, |f t| ≤ L_f) →
        (∀ x ∈ closure (G + ball 0 R), ContDiffAt ℝ 2 u x) →
        (∀ x ∈ closure (G + ball 0 R),
          |u x| + ‖gradient u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M_c2) →
        (∀ x ∈ G + ball 0 R, -(Δ u x) = f (u x)) →
        (∀ x ∈ G + ball 0 R, 0 < u x) →
        (∀ x ∈ G + ball 0 R, u x ≤ U_max) →
        (∀ x ∈ frontier (G + ball 0 R), u x = 0) →
        (∀ x ∈ frontier (G + ball 0 R), d₀ ≤ -(@inner ℝ _ _ (gradient u x) (ν x))) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier G) u) →
        PaperLib.Metric.lipSeminormOn (frontier G) u < ε →
        Metric.ballDefect (G + ball 0 R) ≤ C * PaperLib.Metric.lipSeminormOn (frontier G) u := by
  cases d with
  | zero => omega
  | succ m =>
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
    have hsqrt_d : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsqrt_L : 0 < √(L_f + 1) := Real.sqrt_pos.mpr (by linarith only [hLf])
    obtain ⟨c_hopf1, hc_hopf1, hhopf1⟩ :=
      exists_hopf_ball_lower_bound (m + 1) hLf (by positivity : 0 < R / 4)
    obtain ⟨C_H, hCH_gt1, hball⟩ := exists_ball_harnack_of_abs_laplacian_le (m + 1)
    have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
    set D_tot : ℝ := D_max + 2 * R
    have hD_tot : 0 < D_tot := by positivity
    set δ : ℝ := min (R / 32) ((d₀ * R) / (16 * M_c2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le_R32 : δ ≤ R / 32 := min_le_left _ _
    have hδ_le_R8 : δ ≤ R / 8 := hδ_le_R32.trans (by linarith only [hR])
    set r_grad : ℝ := min (δ / 2) (d₀ / (8 * M_c2))
    have hr_grad_pos : 0 < r_grad := lt_min (half_pos hδ_pos) (by positivity)
    set c_0 : ℝ := (d₀ / 8) * r_grad
    have hc_0_pos : 0 < c_0 := by positivity
    set δ_small : ℝ := min (δ / 2) (c_0 / (2 * M_c2))
    have hδ_small_pos : 0 < δ_small := lt_min (half_pos hδ_pos) (by positivity)
    set r_step : ℝ :=
      min (δ_small / (36 * √((m + 1 : ℕ) : ℝ)))
        (1 / (32 * √((m + 1 : ℕ) : ℝ) * √(L_f + 1)))
    have hr_step_pos : 0 < r_step := lt_min (by positivity) (by positivity)
    set r_pad : ℝ := 18 * √((m + 1 : ℕ) : ℝ) * r_step
    have hr_pad_pos : 0 < r_pad := by positivity
    have hstep_small : 36 * √((m + 1 : ℕ) : ℝ) * r_step ≤ δ_small := by
      have hr1 : r_step ≤ δ_small / (36 * √((m + 1 : ℕ) : ℝ)) := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 36 * √((m + 1 : ℕ) : ℝ))
      have hid : 36 * √((m + 1 : ℕ) : ℝ) * (δ_small / (36 * √((m + 1 : ℕ) : ℝ))) = δ_small := by
        field_simp [hsqrt_d.ne']
      linarith only [hm, hid]
    have hr_pad_le_δ : r_pad ≤ δ := by
      have hid : 2 * r_pad = 36 * √((m + 1 : ℕ) : ℝ) * r_step := by
        dsimp only [r_pad]
        ring
      have h1 : δ_small ≤ δ / 2 := min_le_left _ _
      linarith only [hid, hstep_small, h1, hδ_pos]
    have hscale : L_f * (16 * √((m + 1 : ℕ) : ℝ) * r_step) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
      have hr2 : r_step ≤ 1 / (32 * √((m + 1 : ℕ) : ℝ) * √(L_f + 1)) := min_le_right _ _
      have h16 : 16 * √((m + 1 : ℕ) : ℝ) * r_step ≤ 1 / (2 * √(L_f + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 16 * √((m + 1 : ℕ) : ℝ))
        have hid : 16 * √((m + 1 : ℕ) : ℝ) * (1 / (32 * √((m + 1 : ℕ) : ℝ) * √(L_f + 1))) =
            1 / (2 * √(L_f + 1)) := by
          field_simp [hsqrt_d.ne', hsqrt_L.ne']
          ring
        linarith only [hm, hid]
      have hsq := pow_le_pow_left₀ (by positivity) h16 2
      have hsq_eq : (1 / (2 * √(L_f + 1))) ^ 2 = 1 / (4 * (L_f + 1)) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hLf])]
        ring
      rw [hsq_eq] at hsq
      have hm2 := mul_le_mul_of_nonneg_left hsq hLf
      have hfrac : L_f * (1 / (4 * (L_f + 1))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith only [hLf]
      linarith only [hm2, hfrac, hm1_ge1]
    set τ : ℝ := min (r_grad / 2) (r_pad / 2)
    have hτ_pos : 0 < τ := lt_min (half_pos hr_grad_pos) (half_pos hr_pad_pos)
    set C_seed : ℝ := max D_max (2 / c_hopf1) + 1
    have hC_seed : 0 < C_seed := by positivity
    set N_max : ℕ := 2 * ⌈(2 * D_tot + r_step) / r_step⌉₊ ^ (m + 1)
    set C_mult : ℝ := C_H ^ N_max * C_seed
    have hC_mult : 0 < C_mult := by positivity
    set B_trap : ℝ := min (c_0 / 2) ((d₀ / 16) * τ)
    have hB_trap : 0 < B_trap := lt_min (half_pos hc_0_pos) (by positivity)
    set ε : ℝ := min (B_trap / C_mult) ((d₀ * R) / (8 * C_mult))
    have hε_pos : 0 < ε := lt_min (div_pos hB_trap hC_mult) (by positivity)
    set C_out : ℝ := 4 * C_mult / d₀
    have hC_out : 0 < C_out := by positivity
    refine ⟨ε, hε_pos, C_out, hC_out, ?_⟩
    intro G ν f u hG_conn hG_ne hG_bdd hG_ck hG_diam hν _hf_loc hf_lip _hf_bdd
      hu_cd hu_c2 hu_pde hu_pos hu_hi hu_zero hu_slope_d0 hbdd_lip hη_lt
    let Ω : Set (EuclideanSpace ℝ (Fin (m + 1))) := G + ball 0 R
    have hG_open : IsOpen G := hG_ck.isOpen
    have hΩ_open : IsOpen Ω := hG_open.add_right
    have hΩ_bdd : Bornology.IsBounded Ω := hG_bdd.add isBounded_ball
    have ⟨g₀, hg₀⟩ := hG_ne
    have hΩ_ne : Ω.Nonempty :=
      ⟨g₀, (closure_add_ball_eq G R).2 g₀ (subset_closure hg₀) (mem_ball_self hR)⟩
    have hΩ_diam : Metric.diam Ω ≤ D_tot := by
      refine Metric.diam_le_of_forall_dist_le hD_tot.le fun x hx y hy ↦ ?_
      rcases Set.mem_add.mp hx with ⟨gx, hgx, bx, hbx, rfl⟩
      rcases Set.mem_add.mp hy with ⟨gy, hgy, by_, hby, rfl⟩
      rw [mem_ball_zero_iff] at hbx hby
      have hgg : ‖gx - gy‖ ≤ D_max := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem hG_bdd hgx hgy).trans hG_diam
      have hd : (gx + bx) - (gy + by_) = (gx - gy) + (bx - by_) := by abel
      have htri1 := norm_add_le (gx - gy) (bx - by_)
      have htri2 := norm_sub_le bx by_
      rw [dist_eq_norm, hd]
      dsimp only [D_tot]
      linarith only [htri1, htri2, hgg, hbx, hby]
    set η : ℝ := PaperLib.Metric.lipSeminormOn (frontier G) u
    have hη_nn : 0 ≤ η := PaperLib.Metric.lipSeminormOn_nonneg (frontier G) u
    have hlip_G : ∀ x ∈ frontier G, ∀ y ∈ frontier G, |u x - u y| ≤ η * dist x y :=
      (PaperLib.Metric.lipSeminormOn_le_iff_real hη_nn hbdd_lip
        (fun _ _ _ _ hd ↦ congrArg u (dist_eq_zero.mp hd))).mp le_rfl
    have hu_Icc : ∀ x ∈ Ω, u x ∈ Icc 0 U_max :=
      fun x hx ↦ ⟨(hu_pos x hx).le, hu_hi x hx⟩
    have hu_lip_lap : ∀ x ∈ Ω, ∀ y ∈ Ω, |Δ u y - Δ u x| ≤ L_f * |u y - u x| :=
      fun x hx y hy ↦ by
        have hpx := hu_pde x hx
        have hpy := hu_pde y hy
        have hdiff : Δ u y - Δ u x = f (u x) - f (u y) := by linarith only [hpx, hpy]
        rw [hdiff]
        have hl := hf_lip.dist_le_mul (u x) (hu_Icc x hx) (u y) (hu_Icc y hy)
        change |f (u x) - f (u y)| ≤ L_f * |u x - u y| at hl
        rwa [abs_sub_comm (u x) (u y)] at hl
    have hu_slope_pos : ∀ z ∈ frontier Ω, 0 < -⟪gradient u z, ν z⟫_ℝ :=
      fun z hz ↦ hd₀.trans_le (hu_slope_d0 z hz)
    obtain ⟨_, hray_inc, _⟩ :=
      collar_lower_bound_of_c2_parallel hG_open hG_ne hG_bdd hR hMc2 hd₀ _hR_small
        hν hu_cd hu_c2 hu_zero hu_slope_d0
    have hballs_R : ∀ z ∈ frontier Ω, ball (z - R • ν z) R ⊆ Ω := fun z hz ↦
      (parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hz (hν z hz)).2.1
    obtain ⟨_, hdir_min⟩ :=
      exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hR hν hballs_R
    obtain ⟨C_core, hC_open, hC_conn, hC_sub_δ, _, hC_sup_2δ⟩ :=
      exists_preconnected_collar_core_add_ball (R := R) hG_open hG_conn hG_ne hG_bdd hδ_pos
        (by linarith only [hδ_le_R32, hR])
    have hC_sub : C_core ⊆ Ω := fun _ hx ↦ (hC_sub_δ hx).1
    have hC_diam : Metric.diam C_core ≤ D_tot :=
      (Metric.diam_mono hC_sub hΩ_bdd).trans hΩ_diam
    have hC_dist : ∀ z ∈ C_core, δ ≤ infDist z (frontier Ω) := fun _ hz ↦ (hC_sub_δ hz).2.le
    have hCH_eps : C_H ^ N_max * (C_seed * η) ≤ B_trap := by
      have hid : C_H ^ N_max * (C_seed * η) = C_mult * η := by
        dsimp only [C_mult]
        ring
      rw [hid]
      have h1 : η ≤ B_trap / C_mult := hη_lt.le.trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_left h1 hC_mult.le
      rwa [mul_div_cancel₀ _ hC_mult.ne'] at hm
    have hprop_dir : ∀ {e : EuclideanSpace ℝ (Fin (m + 1))}, ‖e‖ = 1 →
        ∀ z ∈ C_core,
          (⟪z, e⟫_ℝ ≤ critLevel Ω e - r_pad →
            u (reflectPlane e (critLevel Ω e) z) - u z ≤ C_mult * η) ∧
          (critLevel Ω e + r_pad ≤ ⟪z, e⟫_ℝ →
            reflectPlane e (critLevel Ω e) z ∈ Ω ∧
            u z - u (reflectPlane e (critLevel Ω e) z) ≤ C_mult * η) := by
      intro e he z hz
      obtain ⟨y_0, hy0_Ω, hy0_dist, hy0_in, hwy_0⟩ :=
        parallel_hopf_seed hR hMc2 hLf hc_hopf1 hη_nn he hG_ne hG_bdd hG_ck hG_diam
          hν hu_cd hu_c2 hu_pos hu_zero hu_slope_pos hu_lip_lap hlip_G hhopf1
      have hy0_C : y_0 ∈ C_core :=
        hC_sup_2δ ⟨hy0_Ω, by linarith only [hy0_dist, hδ_le_R32, hR]⟩
      have hy0_pad : ⟪y_0, e⟫_ℝ ≤ critLevel Ω e - r_pad := by
        linarith only [hy0_in, hr_pad_le_δ, hδ_le_R32, hR]
      set lam : ℝ := critLevel Ω e
      obtain ⟨hw_nn, hfold_lam, hw_reg, hw_lap⟩ :=
        moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero
          hu_lip_lap he
      have hw_cd_cap : ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e lam x) - u x)
          (cap Ω e lam) :=
        (hw_reg lam).mono fun q hq ↦ ⟨(mem_cap_iff.mp hq).1, hfold_lam q hq⟩
      have hw_pde_cap : ∀ q ∈ cap Ω e lam,
          |Δ (fun y ↦ u (reflectPlane e lam y) - u y) q| ≤
            L_f * (u (reflectPlane e lam q) - u q) := fun q hq ↦ by
        have hl := hw_lap lam q ⟨(mem_cap_iff.mp hq).1, hfold_lam q hq⟩
        rwa [abs_of_nonneg (hw_nn q hq)] at hl
      have hp := parallel_folded_propagation hG_open hG_ne hG_bdd hR hD_tot hδ_pos hδ_le_R8
        hMc2 hLf hd₀ hCH_gt1 hr_step_pos (mul_nonneg hC_seed.le hη_nn) he hball
        hC_open hC_conn hC_sub hC_diam hC_dist hν hu_cd hu_c2 hu_pos hu_zero hray_inc
        hw_cd_cap hw_nn hw_pde_cap hscale hstep_small hCH_eps hy0_C hz hy0_pad hwy_0
      have hid_m : C_H ^ N_max * (C_seed * η) = C_mult * η := by
        dsimp only [C_mult]
        ring
      rwa [hid_m] at hp
    have hcoarse_sum : ∀ {e : EuclideanSpace ℝ (Fin (m + 1))}, ‖e‖ = 1 →
        infInner Ω e - infInner Ω (-e) ≤ 2 * critLevel Ω e + 4 * δ := by
      intro e he
      obtain ⟨_, ha_R_le, _, _, _⟩ := hdir_min he
      have ha_le_lam : infInner Ω e ≤ critLevel Ω e := by linarith only [ha_R_le, hR]
      have hne_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
      obtain ⟨⟨p_max, _, hp_max_eq, _, hp_max_ball⟩, _, _, _, _⟩ := hdir_min hne_neg
      let q_max : EuclideanSpace ℝ (Fin (m + 1)) := p_max - (3 * δ) • e
      have hq_ball : ball q_max (3 * δ) ⊆ Ω := fun z hz ↦ by
        apply hp_max_ball
        rw [mem_ball, dist_eq_norm] at hz ⊢
        rw [smul_neg]
        have hd_z : z - (p_max + -(R • e)) = (z - q_max) + (R - 3 * δ) • e := by
          dsimp only [q_max]
          rw [sub_smul]
          abel
        have htri := norm_add_le (z - q_max) ((R - 3 * δ) • e)
        rw [← hd_z, norm_smul, Real.norm_of_nonneg (by linarith only [hδ_le_R32, hR]),
          he, mul_one] at htri
        linarith only [htri, hz]
      have hq_C : q_max ∈ C_core := hC_sup_2δ ⟨hq_ball (mem_ball_self (by positivity)), by
        have hle := le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hq_ball
        linarith only [hle, hδ_pos]⟩
      have hq_inner : ⟪q_max, e⟫_ℝ = -infInner Ω (-e) - 3 * δ := by
        dsimp only [q_max]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        rw [inner_neg_right] at hp_max_eq
        linarith only [hp_max_eq]
      obtain ⟨_, hfold_r⟩ := hprop_dir he q_max hq_C
      by_cases hq_hi : critLevel Ω e + r_pad ≤ ⟪q_max, e⟫_ℝ
      · obtain ⟨hrefl_Ω, _⟩ := hfold_r hq_hi
        have hmin_r := (infInner_lt_of_mem_open hΩ_open hΩ_bdd he hrefl_Ω).le
        rw [reflectPlane_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he, one_pow, mul_one, hq_inner] at hmin_r
        linarith only [hmin_r, hδ_pos]
      · push Not at hq_hi
        linarith only [hq_hi, hq_inner, ha_le_lam, hr_pad_le_δ]
    have hcoarse_gap : ∀ {e : EuclideanSpace ℝ (Fin (m + 1))}, ‖e‖ = 1 →
        -critLevel Ω (-e) - critLevel Ω e ≤ R / 8 := by
      intro e he
      have h1 := hcoarse_sum he
      have h2 := hcoarse_sum (by rw [norm_neg, he] : ‖-e‖ = 1)
      rw [neg_neg] at h2
      linarith only [h1, h2, hδ_le_R32]
    have hlin_gap : ∀ e : EuclideanSpace ℝ (Fin (m + 1)), ‖e‖ = 1 →
        -critLevel Ω (-e) - critLevel Ω e ≤ (2 * C_mult / d₀) * η := by
      intro e he
      set gap : ℝ := -critLevel Ω (-e) - critLevel Ω e
      by_cases hgap_pos : 0 < gap
      · have hgap_le_R8 : gap ≤ R / 8 := hcoarse_gap he
        obtain ⟨⟨p_min, hp_min_fr, hp_min_eq, hν_pmin, hp_min_ball⟩, ha_R_le, _, _, _⟩ :=
          hdir_min he
        let z_0 : EuclideanSpace ℝ (Fin (m + 1)) := p_min + (R / 2) • e
        have hz0_ball : ball z_0 (R / 2) ⊆ Ω := fun z hz ↦ by
          apply hp_min_ball
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hd_z : z - (p_min + R • e) = (z - z_0) - (R / 2) • e := by
            dsimp only [z_0]
            module
          have htri := norm_sub_le (z - z_0) ((R / 2) • e)
          rw [← hd_z, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri
          linarith only [htri, hz]
        have hz0_Ω : z_0 ∈ Ω := hz0_ball (mem_ball_self (half_pos hR))
        have hz0_dist : R / 2 ≤ infDist z_0 (frontier Ω) :=
          le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (half_pos hR) hz0_ball
        have hz0_C : z_0 ∈ C_core :=
          hC_sup_2δ ⟨hz0_Ω, by linarith only [hz0_dist, hδ_le_R32, hR]⟩
        have hz0_in : ⟪z_0, e⟫_ℝ = infInner Ω e + R / 2 := by
          dsimp only [z_0]
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one, hp_min_eq]
        have hz0_pad : ⟪z_0, e⟫_ℝ ≤ critLevel Ω e - r_pad := by
          linarith only [hz0_in, ha_R_le, hr_pad_le_δ, hδ_le_R32, hR]
        have hw_z0 : u (reflectPlane e (critLevel Ω e) z_0) - u z_0 ≤ C_mult * η :=
          (hprop_dir he z_0 hz0_C).1 hz0_pad
        let y_refl : EuclideanSpace ℝ (Fin (m + 1)) := reflectPlane e (critLevel Ω e) z_0
        obtain ⟨hw_nn_e, hfold_e, _, _⟩ :=
          moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero
            hu_lip_lap he
        have hz0_cap : z_0 ∈ cap Ω e (critLevel Ω e) :=
          mem_cap_iff.mpr ⟨hz0_Ω, by linarith only [hz0_pad, hr_pad_pos]⟩
        have hyr_Ω : y_refl ∈ Ω := hfold_e z_0 hz0_cap
        have huz0_lo : (d₀ / 2) * (R / 2) ≤ u z_0 := by
          have hz0_ray : z_0 = p_min - (R / 2) • ν p_min := by
            dsimp only [z_0]
            rw [hν_pmin, smul_neg, sub_neg_eq_add]
          have h1 := hray_inc p_min hp_min_fr 0 (R / 2) le_rfl (by positivity)
            (by linarith only [hR])
          rw [zero_smul, sub_zero, sub_zero, hu_zero p_min hp_min_fr, sub_zero, ← hz0_ray] at h1
          exact h1
        have huyr_lo : d₀ * R / 4 ≤ u y_refl := by
          have hnn := hw_nn_e z_0 hz0_cap
          dsimp only [y_refl]
          linarith only [hnn, huz0_lo]
        have hyr_dist : 2 * δ < infDist y_refl (frontier Ω) := by
          obtain ⟨p_y, hp_y_fr, hdp_y⟩ :=
            (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
              frontier_subset_closure).exists_infDist_eq_dist ⟨p_min, hp_min_fr⟩ y_refl
          set s_y : ℝ := infDist y_refl (frontier Ω)
          by_cases hsy_R : s_y ≤ R
          · have hconv_seg : segment ℝ p_y y_refl ⊆ closure Ω := by
              have hs_pos : 0 < s_y := by
                rw [hdp_y, dist_pos]
                intro heq
                subst heq
                exact hp_y_fr.2 (by rwa [hΩ_open.interior_eq])
              have hb_y : ball y_refl s_y ⊆ Ω :=
                ball_subset_of_le_infDist_frontier hΩ_open hyr_Ω le_rfl
              rintro w ⟨a, b, ha, hb, hab, rfl⟩
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have ha1 : a = 1 := by linarith only [hab]
                rw [ha1, one_smul, zero_smul, add_zero]
                exact frontier_subset_closure hp_y_fr
              · apply subset_closure (hb_y ?_)
                rw [mem_ball, dist_eq_norm]
                have hd : (a • p_y + b • y_refl) - y_refl = a • (p_y - y_refl) := by
                  have hy1 : (a • p_y + b • y_refl) - y_refl =
                      (a • p_y + b • y_refl) - (a + b) • y_refl := by rw [hab, one_smul]
                  rw [hy1, add_smul, smul_sub]
                  abel
                rw [hd, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm, dist_comm, ← hdp_y]
                exact mul_lt_of_lt_one_left hs_pos (by linarith only [hab, hb_pos])
            have hfd_y : ∀ w ∈ segment ℝ p_y y_refl,
                HasFDerivWithinAt u (fderiv ℝ u w) (segment ℝ p_y y_refl) w ∧
                  ‖fderiv ℝ u w‖ ≤ M_c2 := by
              intro w hw
              have hw_cl := hconv_seg hw
              have hw_d := (hu_cd w hw_cl).differentiableAt two_ne_zero
              refine ⟨hw_d.hasFDerivAt.hasFDerivWithinAt, ?_⟩
              have hc2 := hu_c2 w hw_cl
              have hfn : ‖fderiv ℝ u w‖ = ‖gradient u w‖ := by
                rw [(hasGradientAt_iff_hasFDerivAt.mp hw_d.hasGradientAt).fderiv,
                  LinearIsometryEquiv.norm_map]
              rw [hfn]
              have ha0 := abs_nonneg (u w)
              have hb0 := norm_nonneg (fderiv ℝ (fderiv ℝ u) w)
              linarith only [hc2, ha0, hb0]
            have hmvt_y := (convex_segment p_y y_refl).norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun w hw ↦ (hfd_y w hw).1) (fun w hw ↦ (hfd_y w hw).2)
              (left_mem_segment ℝ p_y y_refl) (right_mem_segment ℝ p_y y_refl)
            rw [hu_zero p_y hp_y_fr, sub_zero, Real.norm_of_nonneg (hu_pos y_refl hyr_Ω).le,
              ← dist_eq_norm, ← hdp_y] at hmvt_y
            have hsy_mc2 : d₀ * R ≤ s_y * (4 * M_c2) := by
              have hid : s_y * (4 * M_c2) = 4 * (M_c2 * s_y) := by ring
              linarith only [huyr_lo, hmvt_y, hid]
            have hδ_mc2 : δ ≤ (d₀ * R) / (16 * M_c2) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at hδ_mc2
            have hlt_mul : (2 * δ) * (4 * M_c2) < s_y * (4 * M_c2) := by
              have hdR_pos : 0 < d₀ * R := by positivity
              have hid2 : δ * (16 * M_c2) = 2 * ((2 * δ) * (4 * M_c2)) := by ring
              linarith only [hδ_mc2, hsy_mc2, hdR_pos, hid2]
            exact lt_of_mul_lt_mul_right hlt_mul (by positivity)
          · push Not at hsy_R
            linarith only [hsy_R, hδ_le_R32, hR]
        have hyr_C : y_refl ∈ C_core := hC_sup_2δ ⟨hyr_Ω, hyr_dist⟩
        have hyr_in_neg : ⟪y_refl, -e⟫_ℝ ≤ critLevel Ω (-e) - r_pad := by
          dsimp only [y_refl]
          rw [reflectPlane_apply, inner_neg_right, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, hz0_in]
          dsimp only [gap] at hgap_le_R8
          linarith only [ha_R_le, hgap_le_R8, hr_pad_le_δ, hδ_le_R32, hR]
        have hne_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
        have hw_yr : u (reflectPlane (-e) (critLevel Ω (-e)) y_refl) - u y_refl ≤ C_mult * η :=
          (hprop_dir hne_neg y_refl hyr_C).1 hyr_in_neg
        let z_1 : EuclideanSpace ℝ (Fin (m + 1)) := reflectPlane (-e) (critLevel Ω (-e)) y_refl
        have hyr_in_pos : ⟪y_refl, e⟫_ℝ = 2 * critLevel Ω e - (infInner Ω e + R / 2) := by
          dsimp only [y_refl]
          rw [reflectPlane_apply, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, hz0_in]
          ring
        have hz1_eq : z_1 = p_min - (R / 2 + 2 * gap) • ν p_min := by
          dsimp only [z_1]
          rw [reflectPlane_apply, inner_neg_right, hyr_in_pos, smul_neg]
          dsimp only [y_refl]
          rw [reflectPlane_apply, hz0_in, hν_pmin, smul_neg, sub_neg_eq_add]
          dsimp only [z_0, gap]
          module
        have hz0_ray : z_0 = p_min - (R / 2) • ν p_min := by
          dsimp only [z_0]
          rw [hν_pmin, smul_neg, sub_neg_eq_add]
        have hinc_gap : d₀ * gap ≤ u z_1 - u z_0 := by
          have h1 := hray_inc p_min hp_min_fr (R / 2) (R / 2 + 2 * gap)
            (by positivity) (by linarith only [hgap_pos])
            (by linarith only [hgap_le_R8, hR])
          have hdiff : (R / 2 + 2 * gap) - R / 2 = 2 * gap := by ring
          have hlhs : (d₀ / 2) * (2 * gap) = d₀ * gap := by ring
          rw [hdiff, hlhs, ← hz1_eq, ← hz0_ray] at h1
          exact h1
        have hdiff_hi : u z_1 - u z_0 ≤ 2 * C_mult * η := by
          dsimp only [z_1, y_refl] at hw_yr hinc_gap ⊢
          linarith only [hw_z0, hw_yr]
        rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]
        have hid : gap * d₀ = d₀ * gap := mul_comm _ _
        linarith only [hinc_gap, hdiff_hi, hid]
      · push Not at hgap_pos
        exact hgap_pos.trans (by positivity)
    have hρ_small : 2 * ((2 * C_mult / d₀) * η) < R := by
      have h1 : η < (d₀ * R) / (8 * C_mult) := hη_lt.trans_le (min_le_right _ _)
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 4 * C_mult / d₀)
      have hid1 : (4 * C_mult / d₀) * ((d₀ * R) / (8 * C_mult)) = R / 2 := by
        field_simp [hC_mult.ne', hd₀.ne']
        ring
      have hid2 : (4 * C_mult / d₀) * η = 2 * ((2 * C_mult / d₀) * η) := by ring
      linarith only [hm, hid1, hid2, hR]
    have hbd := ballDefect_le_of_critLevel_gap hΩ_open hΩ_ne hΩ_bdd hR
      (by positivity : 0 ≤ (2 * C_mult / d₀) * η) hρ_small hν hballs_R hlin_gap
    have hid_out : 2 * ((2 * C_mult / d₀) * η) = C_out * η := by
      dsimp only [C_out]
      ring
    rwa [hid_out] at hbd

end TauCeti.PDE

end
