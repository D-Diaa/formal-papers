module

public import PaperLib.Analysis.PDE.SerrinSoap.HarnackPacking
public import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneCap

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple

/-!
# Quantitative Hopf Annulus Barriers and Folded Collar-Core Harnack Propagation

This module establishes the three analytic propagation tools shared by parallel-surface stability
and Serrin stability:

1. **Quantitative first-order ball Hopf barrier** (`exists_hopf_ball_lower_bound`): bounds
   `w x ≥ c_hopf1 * w y_c * (R₀ - ‖x - y_c‖)` on the outer half-annulus of `ball y_c R₀`.
2. **Unified second-order Serrin half-annulus barrier** (`exists_serrin_half_annulus_lower_bound`):
   bounds `w x ≥ c_hopf2 * w y_in * (lam - ⟪x, e⟫_ℝ) * (R₀ - ‖x - c₀‖)` on the half-annulus
   `{R₀ / 2 ≤ ‖x - c₀‖ ≤ R₀, ⟪x, e⟫_ℝ ≤ lam}` for any ball `ball c₀ R₀` with `⟪c₀, e⟫_ℝ ≤ lam`.
3. **Fold-and-shift collar-core Harnack propagation** (`exists_folded_collar_core_propagation`):
   propagates smallness of `w_e` across any preconnected collar core `C_core` even when
   `cap Ω e lam` is disconnected, via a `1`-Lipschitz fold-and-shift map `Ψ`.

## Main declarations

* `TauCeti.PDE.exists_hopf_ball_lower_bound`
* `TauCeti.PDE.exists_serrin_half_annulus_lower_bound`
* `TauCeti.PDE.exists_folded_collar_core_propagation`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma radial_exp_barrier_props {d : ℕ} {α R₀ : ℝ} (hα : 0 < α)
    (y_c : EuclideanSpace ℝ (Fin d)) :
    let g_rad : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Real.exp ((-α) * ‖x - y_c‖ ^ 2) - Real.exp ((-α) * R₀ ^ 2)
    ContDiff ℝ 2 g_rad ∧
    (∀ x, Δ g_rad x =
      (4 * α ^ 2 * ‖x - y_c‖ ^ 2 - 2 * (d : ℝ) * α) * Real.exp ((-α) * ‖x - y_c‖ ^ 2)) ∧
    (∀ x v, fderiv ℝ g_rad x v =
      (-2 * α * Real.exp ((-α) * ‖x - y_c‖ ^ 2)) * ⟪x - y_c, v⟫_ℝ) ∧
    (∀ x, ‖x - y_c‖ ≤ R₀ →
      α * R₀ * Real.exp ((-α) * R₀ ^ 2) * (R₀ - ‖x - y_c‖) ≤ g_rad x) := by
  intro g_rad
  let ρ : ℝ → ℝ := fun t ↦ Real.exp ((-α) * t) - Real.exp ((-α) * R₀ ^ 2)
  have hρ_cd : ContDiff ℝ 2 ρ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hg_eq_ρ : g_rad = fun x ↦ ρ (‖x - y_c‖ ^ 2) := rfl
  have hg_cd : ContDiff ℝ 2 g_rad :=
    hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hρ_hd : ∀ t : ℝ, HasDerivAt ρ (-α * Real.exp ((-α) * t)) t := fun t ↦ by
    have h1 := (((hasDerivAt_id t).const_mul (-α)).exp).sub_const (Real.exp ((-α) * R₀ ^ 2))
    refine h1.congr_deriv ?_
    simp only [id_eq]
    ring
  have hρ_d1 : ∀ t, deriv ρ t = -α * Real.exp ((-α) * t) := fun t ↦ (hρ_hd t).deriv
  have hρ_d2 : ∀ t, deriv (deriv ρ) t = α ^ 2 * Real.exp ((-α) * t) := fun t ↦ by
    rw [funext hρ_d1]
    have h1 := (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α)
    change deriv (fun s ↦ -α * Real.exp ((-α) * id s)) t = _
    rw [h1.deriv]
    simp only [id_eq]
    ring
  have hg_lap : ∀ x, Δ g_rad x =
      (4 * α ^ 2 * ‖x - y_c‖ ^ 2 - 2 * (d : ℝ) * α) * Real.exp ((-α) * ‖x - y_c‖ ^ 2) :=
    fun x ↦ by
      have hsh : g_rad = fun w ↦ (fun y ↦ ρ (‖y‖ ^ 2)) (w + (-y_c)) := by
        funext w
        simp only [hg_eq_ρ, sub_eq_add_neg]
      rw [hsh, congrFun (TauCeti.laplacian_comp_add_right (fun y ↦ ρ (‖y‖ ^ 2)) (-y_c)) x,
        hρ_cd.laplacian_comp_norm_sq, finrank_euclideanSpace_fin]
      simp only [sub_eq_add_neg, hρ_d1, hρ_d2]
      ring
  have hg_fd : ∀ x v, fderiv ℝ g_rad x v =
      (-2 * α * Real.exp ((-α) * ‖x - y_c‖ ^ 2)) * ⟪x - y_c, v⟫_ℝ := fun x v ↦ by
    have hsub : HasFDerivAt (fun z ↦ z - y_c) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const y_c
    have hnsq := (hsub.inner ℝ hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun z : EuclideanSpace ℝ (Fin d) ↦
        (real_inner_self_eq_norm_sq (z - y_c)).symm)
    have hcomp := (hρ_hd (‖x - y_c‖ ^ 2)).comp_hasFDerivAt x hnsq
    have hfn : g_rad = ρ ∘ fun z ↦ ‖z - y_c‖ ^ 2 := rfl
    rw [hfn, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul,
      real_inner_comm v (x - y_c)]
    ring
  have hg_lo : ∀ x, ‖x - y_c‖ ≤ R₀ →
      α * R₀ * Real.exp ((-α) * R₀ ^ 2) * (R₀ - ‖x - y_c‖) ≤ g_rad x := fun x hx ↦ by
    dsimp only [g_rad]
    have hexp_split : Real.exp ((-α) * ‖x - y_c‖ ^ 2) =
        Real.exp ((-α) * R₀ ^ 2) * Real.exp (α * (R₀ ^ 2 - ‖x - y_c‖ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    have h1 := Real.add_one_le_exp (α * (R₀ ^ 2 - ‖x - y_c‖ ^ 2))
    have hexp_pos : 0 < Real.exp ((-α) * R₀ ^ 2) := Real.exp_pos _
    have hdiff_nn : 0 ≤ R₀ - ‖x - y_c‖ := sub_nonneg.mpr hx
    have hnorm_nn : 0 ≤ ‖x - y_c‖ := norm_nonneg _
    have hsq_ge : R₀ * (R₀ - ‖x - y_c‖) ≤ R₀ ^ 2 - ‖x - y_c‖ ^ 2 := by
      have hid : (R₀ ^ 2 - ‖x - y_c‖ ^ 2) - R₀ * (R₀ - ‖x - y_c‖) =
          ‖x - y_c‖ * (R₀ - ‖x - y_c‖) := by ring
      have hprod : 0 ≤ ‖x - y_c‖ * (R₀ - ‖x - y_c‖) := mul_nonneg hnorm_nn hdiff_nn
      linarith only [hid, hprod]
    have hα_sq : α * (R₀ * (R₀ - ‖x - y_c‖)) ≤
        Real.exp (α * (R₀ ^ 2 - ‖x - y_c‖ ^ 2)) - 1 := by
      have hm := mul_le_mul_of_nonneg_left hsq_ge hα.le
      linarith only [hm, h1]
    have hmul := mul_le_mul_of_nonneg_left hα_sq hexp_pos.le
    have hid2 : Real.exp ((-α) * R₀ ^ 2) * (Real.exp (α * (R₀ ^ 2 - ‖x - y_c‖ ^ 2)) - 1) =
        Real.exp ((-α) * R₀ ^ 2) * Real.exp (α * (R₀ ^ 2 - ‖x - y_c‖ ^ 2)) -
          Real.exp ((-α) * R₀ ^ 2) := by ring
    have hid3 : Real.exp ((-α) * R₀ ^ 2) * (α * (R₀ * (R₀ - ‖x - y_c‖))) =
        α * R₀ * Real.exp ((-α) * R₀ ^ 2) * (R₀ - ‖x - y_c‖) := by ring
    linarith only [hmul, hid2, hid3]
  exact ⟨hg_cd, hg_lap, hg_fd, hg_lo⟩

/-- **Quantitative first-order ball Hopf lower bound.** -/
theorem exists_hopf_ball_lower_bound (d : ℕ) [NeZero d] {L_f R₀ : ℝ}
    (hLf : 0 ≤ L_f) (hR₀ : 0 < R₀) :
    ∃ c_hopf1 : ℝ, 0 < c_hopf1 ∧
      ∀ (y_c : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn w (closedBall y_c R₀) →
        ContDiffOn ℝ 2 w (ball y_c R₀) →
        (∀ x ∈ ball y_c R₀, 0 ≤ w x) →
        (∀ x ∈ ball y_c R₀, |Δ w x| ≤ L_f * w x) →
        ∀ x ∈ closedBall y_c R₀, R₀ / 2 ≤ ‖x - y_c‖ →
          c_hopf1 * w y_c * (R₀ - ‖x - y_c‖) ≤ w x := by
  obtain ⟨C_H, hCH_gt1, hpack⟩ := exists_volume_packing_harnack_chain d
  have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_d : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_L : 0 < √(L_f + 1) := Real.sqrt_pos.mpr (by linarith only [hLf])
  set r_rad : ℝ := min (R₀ / (68 * √(d : ℝ))) (1 / (32 * √(d : ℝ) * √(L_f + 1)))
  have hr_rad : 0 < r_rad := lt_min (by positivity) (by positivity)
  have hscale_rad : L_f * (16 * √(d : ℝ) * r_rad) ^ 2 ≤ (d : ℝ) := by
    have hr_le2 : r_rad ≤ 1 / (32 * √(d : ℝ) * √(L_f + 1)) := min_le_right _ _
    have h16 : 16 * √(d : ℝ) * r_rad ≤ 1 / (2 * √(L_f + 1)) := by
      have hm := mul_le_mul_of_nonneg_left hr_le2 (by positivity : 0 ≤ 16 * √(d : ℝ))
      have hid : 16 * √(d : ℝ) * (1 / (32 * √(d : ℝ) * √(L_f + 1))) =
          1 / (2 * √(L_f + 1)) := by
        field_simp [hsqrt_d.ne', hsqrt_L.ne']
        ring
      linarith only [hm, hid]
    have hsq : (16 * √(d : ℝ) * r_rad) ^ 2 ≤ (1 / (2 * √(L_f + 1))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h16 2
    have hsq_eq : (1 / (2 * √(L_f + 1))) ^ 2 = 1 / (4 * (L_f + 1)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hLf])]
      ring
    rw [hsq_eq] at hsq
    have hm2 := mul_le_mul_of_nonneg_left hsq hLf
    have hfrac : L_f * (1 / (4 * (L_f + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith only [hLf]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
    linarith only [hm2, hfrac, hd_ge1]
  set N_rad : ℕ := 2 * ⌈(2 * (2 * R₀) + r_rad) / r_rad⌉₊ ^ d
  set m_1 : ℝ := (C_H ^ N_rad)⁻¹
  have hm_1_pos : 0 < m_1 := inv_pos.mpr (pow_pos hCH_pos N_rad)
  set α_1 : ℝ := (2 * (d : ℝ) + 1) / R₀ ^ 2 + L_f + 1
  have hα_1_pos : 0 < α_1 := by positivity
  set b_in : ℝ := Real.exp ((-α_1) * (R₀ / 2) ^ 2) - Real.exp ((-α_1) * R₀ ^ 2)
  have hb_in_pos : 0 < b_in := by
    dsimp only [b_in]
    rw [sub_pos, Real.exp_lt_exp]
    have hlt_sq : (R₀ / 2) ^ 2 < R₀ ^ 2 := by
      have hid : R₀ ^ 2 - (R₀ / 2) ^ 2 = 3 * R₀ ^ 2 / 4 := by ring
      have hpos : 0 < 3 * R₀ ^ 2 / 4 := by positivity
      linarith only [hid, hpos]
    have hm := mul_lt_mul_of_pos_left hlt_sq hα_1_pos
    linarith only [hm]
  set c_hopf1 : ℝ := (m_1 / b_in) * (α_1 * R₀ * Real.exp ((-α_1) * R₀ ^ 2))
  have hc_hopf1_pos : 0 < c_hopf1 := by positivity
  refine ⟨c_hopf1, hc_hopf1_pos, ?_⟩
  intro y_c w hw_cont hw_cd hw_nn hw_pde x hx_cb hx_ge
  have hw_nn_cb : ∀ z ∈ closedBall y_c R₀, 0 ≤ w z := by
    have hcl_eq : closedBall y_c R₀ = closure (ball y_c R₀) := (closure_ball y_c hR₀.ne').symm
    intro z hz
    have hsub : closure (ball y_c R₀) ⊆ closedBall y_c R₀ ∩ {q | 0 ≤ w q} := by
      refine closure_minimal (fun q hq ↦ ⟨ball_subset_closedBall hq, hw_nn q hq⟩) ?_
      exact hw_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    exact (hsub (hcl_eq ▸ hz)).2
  let W_rad : Set (EuclideanSpace ℝ (Fin d)) := ball y_c (3 * R₀ / 4)
  have hW_diam : Metric.diam W_rad ≤ 2 * R₀ := by
    refine (Metric.diam_ball (x := y_c) (by positivity)).trans ?_
    linarith only [hR₀]
  have hW_balls : ∀ z ∈ W_rad, ball z (17 * √(d : ℝ) * r_rad) ⊆ ball y_c R₀ := fun z hz q hq ↦ by
    rw [mem_ball, dist_eq_norm] at hz hq ⊢
    have hr_le1 : r_rad ≤ R₀ / (68 * √(d : ℝ)) := min_le_left _ _
    have h17 : 17 * √(d : ℝ) * r_rad ≤ R₀ / 4 := by
      have hm := mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ 17 * √(d : ℝ))
      have hid : 17 * √(d : ℝ) * (R₀ / (68 * √(d : ℝ))) = R₀ / 4 := by
        field_simp [hsqrt_d.ne']
        ring
      linarith only [hm, hid]
    have htri : ‖q - y_c‖ ≤ ‖q - z‖ + ‖z - y_c‖ := by
      have hd : q - y_c = (q - z) + (z - y_c) := by abel
      rw [hd]
      exact norm_add_le _ _
    linarith only [htri, hz, hq, h17]
  have hsphere_ge : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - y_c‖ = R₀ / 2 → m_1 * w y_c ≤ w z :=
    fun z hz ↦ by
      have hz_W : z ∈ W_rad := by
        rw [mem_ball, dist_eq_norm, hz]
        linarith only [hR₀]
      have hyc_W : y_c ∈ W_rad := mem_ball_self (by positivity)
      have hle := hpack isOpen_ball isOpen_ball (convex_ball _ _).isPreconnected isBounded_ball
        hW_diam (by positivity) hLf hr_rad hscale_rad hW_balls hw_cd hw_nn hw_pde z hz_W y_c hyc_W
      dsimp only [m_1]
      exact (inv_mul_le_iff₀ (pow_pos hCH_pos N_rad)).mpr hle
  obtain ⟨hg_cd, hg_lap, _, hg_lo⟩ := radial_exp_barrier_props (d := d) (R₀ := R₀) hα_1_pos y_c
  let g_rad : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ Real.exp ((-α_1) * ‖z - y_c‖ ^ 2) - Real.exp ((-α_1) * R₀ ^ 2)
  let v_1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (m_1 * w y_c / b_in) * g_rad z
  have hv1_cd : ContDiff ℝ 2 v_1 := contDiff_const.mul hg_cd
  have hwyc_nn : 0 ≤ w y_c := hw_nn y_c (mem_ball_self hR₀)
  have hcoef_nn : 0 ≤ m_1 * w y_c / b_in := div_nonneg (mul_nonneg hm_1_pos.le hwyc_nn) hb_in_pos.le
  let K_ann : Set (EuclideanSpace ℝ (Fin d)) :=
    closedBall y_c R₀ ∩ {z | R₀ / 2 ≤ ‖z - y_c‖}
  have hKann_closed : IsClosed K_ann := isClosed_closedBall.inter
    (isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀ / 2)
      ((continuous_id.sub continuous_const).norm))
  have hKann_cpt : IsCompact K_ann :=
    (isCompact_closedBall y_c R₀).of_isClosed_subset hKann_closed inter_subset_left
  have hint_sub : interior K_ann ⊆ ball y_c R₀ := by
    have h1 : interior K_ann ⊆ interior (closedBall y_c R₀) := interior_mono inter_subset_left
    rwa [interior_closedBall y_c hR₀.ne'] at h1
  have hv1_lap : ∀ y ∈ interior K_ann, L_f * v_1 y ≤ Δ v_1 y := fun y hy ↦ by
    have hyK : y ∈ K_ann := interior_subset hy
    have hy_ge : R₀ / 2 ≤ ‖y - y_c‖ := hyK.2
    have hsq_ge : R₀ ^ 2 / 4 ≤ ‖y - y_c‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hy_ge 2
      have h2 : (R₀ / 2) ^ 2 = R₀ ^ 2 / 4 := by ring
      linarith only [h1, h2]
    have hαR : 1 ≤ α_1 * R₀ ^ 2 - 2 * (d : ℝ) := by
      have hid : α_1 * R₀ ^ 2 - 2 * (d : ℝ) = 1 + (L_f + 1) * R₀ ^ 2 := by
        dsimp only [α_1]
        field_simp [hR₀.ne']
        ring
      have hpos : 0 ≤ (L_f + 1) * R₀ ^ 2 := by positivity
      linarith only [hid, hpos]
    have hα_ge_L : L_f ≤ α_1 := by
      dsimp only [α_1]
      have hpos : 0 ≤ (2 * (d : ℝ) + 1) / R₀ ^ 2 := by positivity
      linarith only [hpos]
    have hcoef_ge : L_f ≤ 4 * α_1 ^ 2 * ‖y - y_c‖ ^ 2 - 2 * (d : ℝ) * α_1 := by
      have hm1 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 4 * α_1 ^ 2)
      have hid1 : 4 * α_1 ^ 2 * (R₀ ^ 2 / 4) - 2 * (d : ℝ) * α_1 =
          α_1 * (α_1 * R₀ ^ 2 - 2 * (d : ℝ)) := by ring
      have hm2 := mul_le_mul_of_nonneg_left hαR hα_1_pos.le
      linarith only [hm1, hid1, hm2, hα_ge_L]
    have hg_le_exp : g_rad y ≤ Real.exp ((-α_1) * ‖y - y_c‖ ^ 2) := by
      dsimp only [g_rad]
      have hexp_pos : 0 < Real.exp ((-α_1) * R₀ ^ 2) := Real.exp_pos _
      linarith only [hexp_pos]
    have hg_lap_ge : L_f * g_rad y ≤ Δ g_rad y := by
      rw [hg_lap y]
      have h1 := mul_le_mul_of_nonneg_right hcoef_ge (Real.exp_pos ((-α_1) * ‖y - y_c‖ ^ 2)).le
      have h2 := mul_le_mul_of_nonneg_left hg_le_exp hLf
      linarith only [h1, h2]
    have hsmul : Δ v_1 y = (m_1 * w y_c / b_in) * Δ g_rad y := by
      have hv1_eq : v_1 = (m_1 * w y_c / b_in) • g_rad := rfl
      rw [hv1_eq, laplacian_smul _ hg_cd.contDiffAt, smul_eq_mul]
    rw [hsmul]
    have hm := mul_le_mul_of_nonneg_left hg_lap_ge hcoef_nn
    have hid_v : (m_1 * w y_c / b_in) * (L_f * g_rad y) =
        L_f * ((m_1 * w y_c / b_in) * g_rad y) := by ring
    dsimp only [v_1]
    linarith only [hm, hid_v]
  have hv1_fr : ∀ z ∈ frontier K_ann, v_1 z ≤ w z := fun z hz ↦ by
    have hzK : z ∈ K_ann := hKann_closed.frontier_subset hz
    have hz_le : ‖z - y_c‖ ≤ R₀ := mem_closedBall_iff_norm.mp hzK.1
    have hz_ge : R₀ / 2 ≤ ‖z - y_c‖ := hzK.2
    rcases eq_or_lt_of_le hz_le with hz_eqR | hz_ltR
    · have hg0 : g_rad z = 0 := by
        dsimp only [g_rad]
        rw [hz_eqR, sub_self]
      dsimp only [v_1]
      rw [hg0, mul_zero]
      exact hw_nn_cb z hzK.1
    · rcases eq_or_lt_of_le hz_ge with hz_eqHalf | hz_gtHalf
      · have hg_b : g_rad z = b_in := by
          dsimp only [g_rad, b_in]
          rw [← hz_eqHalf]
        dsimp only [v_1]
        rw [hg_b, div_mul_cancel₀ _ hb_in_pos.ne']
        exact hsphere_ge z hz_eqHalf.symm
      · exfalso
        have hopen_mid : IsOpen {q : EuclideanSpace ℝ (Fin d) |
            ‖q - y_c‖ < R₀ ∧ R₀ / 2 < ‖q - y_c‖} :=
          (isOpen_lt ((continuous_id.sub continuous_const).norm)
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀)).inter
            (isOpen_lt
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀ / 2)
              ((continuous_id.sub continuous_const).norm))
        have hsub_int : {q : EuclideanSpace ℝ (Fin d) |
            ‖q - y_c‖ < R₀ ∧ R₀ / 2 < ‖q - y_c‖} ⊆ interior K_ann :=
          interior_maximal (fun q hq ↦ ⟨mem_closedBall_iff_norm.mpr hq.1.le, hq.2.le⟩) hopen_mid
        exact hz.2 (hsub_int ⟨hz_ltR, hz_gtHalf⟩)
  have hv1_le_w : v_1 x ≤ w x :=
    TauCeti.le_of_mul_le_laplacian_le_of_le_frontier (c := fun _ ↦ L_f) hKann_cpt
      hv1_cd.continuous.continuousOn (hw_cont.mono inter_subset_left)
      (fun _ _ ↦ hv1_cd.contDiffAt)
      (fun y hy ↦ hw_cd.contDiffAt (isOpen_ball.mem_nhds (hint_sub hy)))
      (fun _ _ ↦ hLf)
      hv1_lap
      (fun y hy ↦ (abs_le.mp (hw_pde y (hint_sub hy))).2)
      hv1_fr ⟨hx_cb, hx_ge⟩
  have hlo_x := hg_lo x (mem_closedBall_iff_norm.mp hx_cb)
  have hmul_lo := mul_le_mul_of_nonneg_left hlo_x hcoef_nn
  have hid_lo : (m_1 * w y_c / b_in) *
      (α_1 * R₀ * Real.exp ((-α_1) * R₀ ^ 2) * (R₀ - ‖x - y_c‖)) =
      c_hopf1 * w y_c * (R₀ - ‖x - y_c‖) := by
    dsimp only [c_hopf1]
    ring
  rw [hid_lo] at hmul_lo
  exact hmul_lo.trans hv1_le_w

/-- **Unified second-order Serrin half-annulus Hopf lower bound.** -/
theorem exists_serrin_half_annulus_lower_bound (d : ℕ) [NeZero d] {L_f R₀ : ℝ}
    (hLf : 0 ≤ L_f) (hR₀ : 0 < R₀) :
    ∃ c_hopf2 : ℝ, 0 < c_hopf2 ∧
      ∀ (c₀ e : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
        (w : EuclideanSpace ℝ (Fin d) → ℝ),
        ‖e‖ = 1 →
        ⟪c₀, e⟫_ℝ ≤ lam →
        lam ≤ ⟪c₀, e⟫_ℝ + 5 * R₀ / 4 →
        ContinuousOn w (closedBall c₀ R₀ ∩ {x | ⟪x, e⟫_ℝ ≤ lam}) →
        ContDiffOn ℝ 2 w (ball c₀ R₀ ∩ {x | ⟪x, e⟫_ℝ < lam}) →
        (∀ x ∈ ball c₀ R₀ ∩ {x | ⟪x, e⟫_ℝ < lam}, 0 ≤ w x) →
        (∀ x ∈ ball c₀ R₀ ∩ {x | ⟪x, e⟫_ℝ < lam}, |Δ w x| ≤ L_f * w x) →
        ∀ x ∈ closedBall c₀ R₀, ⟪x, e⟫_ℝ ≤ lam → R₀ / 2 ≤ ‖x - c₀‖ →
          c_hopf2 * w (c₀ - (5 * R₀ / 8) • e) * (lam - ⟪x, e⟫_ℝ) * (R₀ - ‖x - c₀‖) ≤ w x := by
  obtain ⟨c_h1, hc_h1_pos, hhopf1⟩ :=
    exists_hopf_ball_lower_bound d hLf (by positivity : 0 < R₀ / 8)
  obtain ⟨C_H, hCH_gt1, hpack⟩ := exists_volume_packing_harnack_chain d
  have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_d : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_L : 0 < √(L_f + 1) := Real.sqrt_pos.mpr (by linarith only [hLf])
  set r_deep : ℝ := min (R₀ / (544 * √(d : ℝ))) (1 / (32 * √(d : ℝ) * √(L_f + 1)))
  have hr_deep : 0 < r_deep := lt_min (by positivity) (by positivity)
  have hscale_deep : L_f * (16 * √(d : ℝ) * r_deep) ^ 2 ≤ (d : ℝ) := by
    have hr_le2 : r_deep ≤ 1 / (32 * √(d : ℝ) * √(L_f + 1)) := min_le_right _ _
    have h16 : 16 * √(d : ℝ) * r_deep ≤ 1 / (2 * √(L_f + 1)) := by
      have hm := mul_le_mul_of_nonneg_left hr_le2 (by positivity : 0 ≤ 16 * √(d : ℝ))
      have hid : 16 * √(d : ℝ) * (1 / (32 * √(d : ℝ) * √(L_f + 1))) =
          1 / (2 * √(L_f + 1)) := by
        field_simp [hsqrt_d.ne', hsqrt_L.ne']
        ring
      linarith only [hm, hid]
    have hsq : (16 * √(d : ℝ) * r_deep) ^ 2 ≤ (1 / (2 * √(L_f + 1))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h16 2
    have hsq_eq : (1 / (2 * √(L_f + 1))) ^ 2 = 1 / (4 * (L_f + 1)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hLf])]
      ring
    rw [hsq_eq] at hsq
    have hm2 := mul_le_mul_of_nonneg_left hsq hLf
    have hfrac : L_f * (1 / (4 * (L_f + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith only [hLf]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
    linarith only [hm2, hfrac, hd_ge1]
  set N_deep : ℕ := 2 * ⌈(2 * (2 * R₀) + r_deep) / r_deep⌉₊ ^ d
  set m_deep : ℝ := (C_H ^ N_deep)⁻¹
  have hm_deep_pos : 0 < m_deep := inv_pos.mpr (pow_pos hCH_pos N_deep)
  set m_sph : ℝ := min (m_deep / (9 * R₀ / 4)) (c_h1 * m_deep)
  have hm_sph_pos : 0 < m_sph := lt_min (by positivity) (by positivity)
  set α_2 : ℝ := (2 * (d : ℝ) + 5) / R₀ ^ 2 + L_f + 1
  have hα_2_pos : 0 < α_2 := by positivity
  set b_2 : ℝ := Real.exp ((-α_2) * (R₀ / 2) ^ 2) - Real.exp ((-α_2) * R₀ ^ 2)
  have hb_2_pos : 0 < b_2 := by
    dsimp only [b_2]
    rw [sub_pos, Real.exp_lt_exp]
    have hlt_sq : (R₀ / 2) ^ 2 < R₀ ^ 2 := by
      have hid : R₀ ^ 2 - (R₀ / 2) ^ 2 = 3 * R₀ ^ 2 / 4 := by ring
      have hpos : 0 < 3 * R₀ ^ 2 / 4 := by positivity
      linarith only [hid, hpos]
    have hm := mul_lt_mul_of_pos_left hlt_sq hα_2_pos
    linarith only [hm]
  set c_hopf2 : ℝ := (m_sph / b_2) * (α_2 * R₀ * Real.exp ((-α_2) * R₀ ^ 2))
  have hc_hopf2_pos : 0 < c_hopf2 := by positivity
  refine ⟨c_hopf2, hc_hopf2_pos, ?_⟩
  intro c₀ e lam w he hc₀_le hlam_hi hw_cont hw_cd hw_nn hw_pde x hx_cb hx_le_lam hx_ge
  let B_plus : Set (EuclideanSpace ℝ (Fin d)) := ball c₀ R₀ ∩ {z | ⟪z, e⟫_ℝ < lam}
  have hBp_open : IsOpen B_plus := isOpen_ball.inter
    (isOpen_lt (Continuous.inner continuous_id continuous_const)
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ lam))
  let y_in : EuclideanSpace ℝ (Fin d) := c₀ - (5 * R₀ / 8) • e
  have hy_in_norm : ‖y_in - c₀‖ = 5 * R₀ / 8 := by
    dsimp only [y_in]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  have hy_in_inner : ⟪y_in, e⟫_ℝ = ⟪c₀, e⟫_ℝ - 5 * R₀ / 8 := by
    dsimp only [y_in]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hy_in_Bp : y_in ∈ B_plus := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hy_in_norm]
      linarith only [hR₀]
    · change ⟪y_in, e⟫_ℝ < lam
      linarith only [hy_in_inner, hc₀_le, hR₀]
  have hw_nn_cl : ∀ z ∈ closedBall c₀ R₀ ∩ {z | ⟪z, e⟫_ℝ ≤ lam}, 0 ≤ w z := by
    intro z hz
    have hz_clBp : z ∈ closure B_plus := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set t : ℝ := min (1 / 2) (ε / (2 * R₀ + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_nn : 0 ≤ 1 - t := by linarith only [ht_lt1]
      let z_t : EuclideanSpace ℝ (Fin d) := (1 - t) • z + t • y_in
      have hzt_Bp : z_t ∈ B_plus := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have hd : z_t - c₀ = (1 - t) • (z - c₀) + t • (y_in - c₀) := by
            ext i
            simp only [z_t, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          have htri := norm_add_le ((1 - t) • (z - c₀)) (t • (y_in - c₀))
          rw [← hd, norm_smul, norm_smul, Real.norm_of_nonneg ht_nn,
            Real.norm_of_nonneg ht_pos.le, hy_in_norm] at htri
          have hz_leR : ‖z - c₀‖ ≤ R₀ := mem_closedBall_iff_norm.mp hz.1
          have hm1 := mul_le_mul_of_nonneg_left hz_leR ht_nn
          have hid : (1 - t) * R₀ + t * (5 * R₀ / 8) = R₀ - 3 * R₀ * t / 8 := by ring
          have hpos_r : 0 < 3 * R₀ * t / 8 := by positivity
          linarith only [htri, hm1, hid, hpos_r]
        · change ⟪z_t, e⟫_ℝ < lam
          dsimp only [z_t]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hy_in_inner]
          have hz2 : ⟪z, e⟫_ℝ ≤ lam := hz.2
          have hm1 := mul_le_mul_of_nonneg_left hz2 ht_nn
          have hm2 : t * (⟪c₀, e⟫_ℝ - 5 * R₀ / 8) ≤ t * (lam - 5 * R₀ / 8) :=
            mul_le_mul_of_nonneg_left (by linarith only [hc₀_le]) ht_pos.le
          have hid : (1 - t) * lam + t * (lam - 5 * R₀ / 8) = lam - 5 * R₀ * t / 8 := by ring
          have hpos_r : 0 < 5 * R₀ * t / 8 := by positivity
          linarith only [hm1, hm2, hid, hpos_r]
      refine ⟨z_t, hzt_Bp, ?_⟩
      have hd : z - z_t = t • ((z - c₀) - (y_in - c₀)) := by
        rw [sub_sub_sub_cancel_right, smul_sub]
        dsimp only [z_t]
        rw [sub_smul, one_smul]
        abel
      have htri := norm_sub_le (z - c₀) (y_in - c₀)
      have hz_leR : ‖z - c₀‖ ≤ R₀ := mem_closedBall_iff_norm.mp hz.1
      have hzy_le : ‖(z - c₀) - (y_in - c₀)‖ ≤ 2 * R₀ := by
        linarith only [htri, hz_leR, hy_in_norm, hR₀]
      rw [dist_eq_norm, hd, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le2 : t ≤ ε / (2 * R₀ + 1) := min_le_right _ _
      have hm1 := mul_le_mul ht_le2 hzy_le (norm_nonneg _) (by positivity)
      have hlt_eps : (ε / (2 * R₀ + 1)) * (2 * R₀) < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith only [hε]
      linarith only [hm1, hlt_eps]
    have hsub : closure B_plus ⊆
        (closedBall c₀ R₀ ∩ {q | ⟪q, e⟫_ℝ ≤ lam}) ∩ {q | 0 ≤ w q} := by
      refine closure_minimal
        (fun q hq ↦ ⟨⟨ball_subset_closedBall hq.1, show ⟪q, e⟫_ℝ ≤ lam from le_of_lt hq.2⟩,
          hw_nn q hq⟩) ?_
      have hcl_dom : IsClosed (closedBall c₀ R₀ ∩ {q | ⟪q, e⟫_ℝ ≤ lam}) :=
        isClosed_closedBall.inter
          (isClosed_le (Continuous.inner continuous_id continuous_const)
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ lam))
      exact hw_cont.preimage_isClosed_of_isClosed hcl_dom isClosed_Ici
    exact (hsub hz_clBp).2
  let W_deep : Set (EuclideanSpace ℝ (Fin d)) :=
    ball c₀ (3 * R₀ / 4) ∩ {z | ⟪z, e⟫_ℝ < lam - R₀ / 32}
  have hWdeep_open : IsOpen W_deep := isOpen_ball.inter
    (isOpen_lt (Continuous.inner continuous_id continuous_const)
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ lam - R₀ / 32))
  have hWdeep_conn : IsPreconnected W_deep := by
    refine ((convex_ball c₀ (3 * R₀ / 4)).inter ?_).isPreconnected
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change ⟪a • z₁ + b • z₂, e⟫_ℝ < lam - R₀ / 32
    change ⟪z₁, e⟫_ℝ < lam - R₀ / 32 at hz₁
    change ⟪z₂, e⟫_ℝ < lam - R₀ / 32 at hz₂
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      rw [zero_mul, one_mul, zero_add]
      exact hz₂
    · have hm1 := mul_lt_mul_of_pos_left hz₁ ha_pos
      have hm2 := mul_le_mul_of_nonneg_left hz₂.le hb
      have hid : a * (lam - R₀ / 32) + b * (lam - R₀ / 32) = (a + b) * (lam - R₀ / 32) := by ring
      rw [hab, one_mul] at hid
      linarith only [hm1, hm2, hid]
  have hWdeep_bdd : Bornology.IsBounded W_deep := isBounded_ball.subset inter_subset_left
  have hWdeep_diam : Metric.diam W_deep ≤ 2 * R₀ :=
    (Metric.diam_mono inter_subset_left isBounded_ball).trans
      ((Metric.diam_ball (x := c₀) (by positivity)).trans (by linarith only [hR₀]))
  have hWdeep_balls : ∀ z ∈ W_deep, ball z (17 * √(d : ℝ) * r_deep) ⊆ B_plus :=
    fun z hz q hq ↦ by
      rw [mem_ball, dist_eq_norm] at hq
      have hz_b : ‖z - c₀‖ < 3 * R₀ / 4 := by
        have h1 := hz.1
        rwa [mem_ball, dist_eq_norm] at h1
      have hz_in : ⟪z, e⟫_ℝ < lam - R₀ / 32 := hz.2
      have hr_le1 : r_deep ≤ R₀ / (544 * √(d : ℝ)) := min_le_left _ _
      have h17 : 17 * √(d : ℝ) * r_deep ≤ R₀ / 32 := by
        have hm := mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ 17 * √(d : ℝ))
        have hid : 17 * √(d : ℝ) * (R₀ / (544 * √(d : ℝ))) = R₀ / 32 := by
          field_simp [hsqrt_d.ne']
          ring
        linarith only [hm, hid]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hd : q - c₀ = (q - z) + (z - c₀) := by abel
        have htri := norm_add_le (q - z) (z - c₀)
        rw [← hd] at htri
        linarith only [htri, hq, hz_b, h17, hR₀]
      · change ⟪q, e⟫_ℝ < lam
        have hcs : ⟪q - z, e⟫_ℝ ≤ ‖q - z‖ := by
          have h1 := real_inner_le_norm (q - z) e
          rwa [he, mul_one] at h1
        rw [inner_sub_left] at hcs
        linarith only [hcs, hq, hz_in, h17]
  have hy_in_Wdeep : y_in ∈ W_deep := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hy_in_norm]
      linarith only [hR₀]
    · change ⟪y_in, e⟫_ℝ < lam - R₀ / 32
      linarith only [hy_in_inner, hc₀_le, hR₀]
  have hw_deep_ge : ∀ z ∈ W_deep, m_deep * w y_in ≤ w z := fun z hz ↦ by
    have hle := hpack hBp_open hWdeep_open hWdeep_conn hWdeep_bdd hWdeep_diam (by positivity)
      hLf hr_deep hscale_deep hWdeep_balls hw_cd hw_nn hw_pde z hz y_in hy_in_Wdeep
    dsimp only [m_deep]
    exact (inv_mul_le_iff₀ (pow_pos hCH_pos N_deep)).mpr hle
  have hwyin_nn : 0 ≤ w y_in := hw_nn y_in hy_in_Bp
  have hinner_sph : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - c₀‖ = R₀ / 2 → ⟪z, e⟫_ℝ < lam →
      m_sph * w y_in * (lam - ⟪z, e⟫_ℝ) ≤ w z := fun z hz_norm hz_lt ↦ by
    set s : ℝ := lam - ⟪z, e⟫_ℝ
    have hs_pos : 0 < s := sub_pos.mpr hz_lt
    by_cases hs_small : s < R₀ / 16
    · let y_b : EuclideanSpace ℝ (Fin d) := z - (R₀ / 8 - s) • e
      have hsh_pos : 0 < R₀ / 8 - s := by linarith only [hs_small, hR₀]
      have hyb_norm : ‖y_b - c₀‖ < 5 * R₀ / 8 := by
        have hd : y_b - c₀ = (z - c₀) - (R₀ / 8 - s) • e := by
          dsimp only [y_b]
          abel
        have htri := norm_sub_le (z - c₀) ((R₀ / 8 - s) • e)
        rw [← hd, hz_norm, norm_smul, Real.norm_of_nonneg hsh_pos.le, he, mul_one] at htri
        linarith only [htri, hs_pos]
      have hyb_inner : ⟪y_b, e⟫_ℝ = lam - R₀ / 8 := by
        dsimp only [y_b]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        dsimp only [s]
        ring
      have hyb_W : y_b ∈ W_deep := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          linarith only [hyb_norm, hR₀]
        · change ⟪y_b, e⟫_ℝ < lam - R₀ / 32
          linarith only [hyb_inner, hR₀]
      have hcb_yb : closedBall y_b (R₀ / 8) ⊆ closedBall c₀ R₀ ∩ {q | ⟪q, e⟫_ℝ ≤ lam} :=
        fun q hq ↦ by
          rw [mem_closedBall, dist_eq_norm] at hq
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm]
            have hd : q - c₀ = (q - y_b) + (y_b - c₀) := by abel
            have htri := norm_add_le (q - y_b) (y_b - c₀)
            rw [← hd] at htri
            linarith only [htri, hq, hyb_norm, hR₀]
          · change ⟪q, e⟫_ℝ ≤ lam
            have hcs : ⟪q - y_b, e⟫_ℝ ≤ ‖q - y_b‖ := by
              have h1 := real_inner_le_norm (q - y_b) e
              rwa [he, mul_one] at h1
            rw [inner_sub_left, hyb_inner] at hcs
            linarith only [hcs, hq]
      have hb_yb : ball y_b (R₀ / 8) ⊆ B_plus := fun q hq ↦ by
        rw [mem_ball, dist_eq_norm] at hq
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have hd : q - c₀ = (q - y_b) + (y_b - c₀) := by abel
          have htri := norm_add_le (q - y_b) (y_b - c₀)
          rw [← hd] at htri
          linarith only [htri, hq, hyb_norm, hR₀]
        · change ⟪q, e⟫_ℝ < lam
          have hcs : ⟪q - y_b, e⟫_ℝ ≤ ‖q - y_b‖ := by
            have h1 := real_inner_le_norm (q - y_b) e
            rwa [he, mul_one] at h1
          rw [inner_sub_left, hyb_inner] at hcs
          linarith only [hcs, hq]
      have hzyb_norm : ‖z - y_b‖ = R₀ / 8 - s := by
        have hd : z - y_b = (R₀ / 8 - s) • e := by
          dsimp only [y_b]
          abel
        rw [hd, norm_smul, Real.norm_of_nonneg hsh_pos.le, he, mul_one]
      have hz_cb_yb : z ∈ closedBall y_b (R₀ / 8) := by
        rw [mem_closedBall, dist_eq_norm, hzyb_norm]
        linarith only [hs_pos]
      have hz_ge_yb : (R₀ / 8) / 2 ≤ ‖z - y_b‖ := by
        rw [hzyb_norm]
        linarith only [hs_small]
      have hh1 := hhopf1 y_b w (hw_cont.mono hcb_yb) (hw_cd.mono hb_yb)
        (fun q hq ↦ hw_nn q (hb_yb hq)) (fun q hq ↦ hw_pde q (hb_yb hq)) z hz_cb_yb hz_ge_yb
      rw [hzyb_norm, sub_sub_cancel] at hh1
      have hwyb := hw_deep_ge y_b hyb_W
      have hm_le : m_sph ≤ c_h1 * m_deep := min_le_right _ _
      have h1 : m_sph * w y_in * s ≤ (c_h1 * m_deep) * w y_in * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le hwyin_nn) hs_pos.le
      have h2 : (c_h1 * m_deep) * w y_in * s ≤ c_h1 * w y_b * s := by
        have hid : (c_h1 * m_deep) * w y_in = c_h1 * (m_deep * w y_in) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwyb hc_h1_pos.le) hs_pos.le
      exact (h1.trans h2).trans hh1
    · push Not at hs_small
      have hz_W : z ∈ W_deep := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, hz_norm]
          linarith only [hR₀]
        · change ⟪z, e⟫_ℝ < lam - R₀ / 32
          dsimp only [s] at hs_small
          linarith only [hs_small, hR₀]
      have hwz := hw_deep_ge z hz_W
      have hs_hi : s ≤ 9 * R₀ / 4 := by
        have hcs : ⟪c₀ - z, e⟫_ℝ ≤ ‖c₀ - z‖ := by
          have h1 := real_inner_le_norm (c₀ - z) e
          rwa [he, mul_one] at h1
        rw [norm_sub_rev, hz_norm, inner_sub_left] at hcs
        dsimp only [s]
        linarith only [hcs, hlam_hi, hR₀]
      have hm_le : m_sph ≤ m_deep / (9 * R₀ / 4) := min_le_left _ _
      have h1 : m_sph * w y_in * s ≤ (m_deep / (9 * R₀ / 4)) * w y_in * (9 * R₀ / 4) := by
        have ha : m_sph * w y_in ≤ (m_deep / (9 * R₀ / 4)) * w y_in :=
          mul_le_mul_of_nonneg_right hm_le hwyin_nn
        exact mul_le_mul ha hs_hi hs_pos.le (by positivity)
      have hid : (m_deep / (9 * R₀ / 4)) * w y_in * (9 * R₀ / 4) = m_deep * w y_in := by
        field_simp [hR₀.ne']
      rw [hid] at h1
      exact h1.trans hwz
  obtain ⟨hg_cd, hg_lap, hg_fd, hg_lo⟩ := radial_exp_barrier_props (d := d) (R₀ := R₀) hα_2_pos c₀
  let g_rad : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ Real.exp ((-α_2) * ‖z - c₀‖ ^ 2) - Real.exp ((-α_2) * R₀ ^ 2)
  let L_e : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ e
  let f_lin : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ lam - L_e z
  have hf_lin_eq : ∀ z, f_lin z = lam - ⟪z, e⟫_ℝ := fun z ↦ by
    dsimp only [f_lin, L_e]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hf_cd : ContDiff ℝ 2 f_lin := contDiff_const.sub L_e.contDiff
  have hf_fd : ∀ z, HasFDerivAt f_lin (-L_e) z := fun z ↦ by
    have h1 : HasFDerivAt (fun q ↦ lam - L_e q) (0 - L_e) z :=
      HasFDerivAt.sub (hasFDerivAt_const lam z) L_e.hasFDerivAt
    rwa [zero_sub] at h1
  have hf_grad : ∀ z, gradient f_lin z = -e := fun z ↦ by
    have h1 : -L_e = InnerProductSpace.toDual ℝ _ (-e) := by rw [map_neg]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (h1 ▸ hf_fd z)).gradient
  have hf_lap : ∀ z, Δ f_lin z = 0 := fun z ↦ by
    have hfd_eq : fderiv ℝ f_lin = fun _ ↦ -L_e := funext fun q ↦ (hf_fd q).fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd_eq, fderiv_const_apply, map_zero]
  let p_prod : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f_lin z * g_rad z
  have hp_cd : ContDiff ℝ 2 p_prod := hf_cd.mul hg_cd
  let v_2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (m_sph * w y_in / b_2) * p_prod z
  have hv2_cd : ContDiff ℝ 2 v_2 := contDiff_const.mul hp_cd
  have hcoef2_nn : 0 ≤ m_sph * w y_in / b_2 :=
    div_nonneg (mul_nonneg hm_sph_pos.le hwyin_nn) hb_2_pos.le
  let K_half : Set (EuclideanSpace ℝ (Fin d)) :=
    closedBall c₀ R₀ ∩ ({z | ⟪z, e⟫_ℝ ≤ lam} ∩ {z | R₀ / 2 ≤ ‖z - c₀‖})
  have hKh_closed : IsClosed K_half := isClosed_closedBall.inter
    ((isClosed_le (Continuous.inner continuous_id continuous_const)
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ lam)).inter
      (isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀ / 2)
        ((continuous_id.sub continuous_const).norm)))
  have hKh_cpt : IsCompact K_half :=
    (isCompact_closedBall c₀ R₀).of_isClosed_subset hKh_closed inter_subset_left
  have hint_Kh : interior K_half ⊆ B_plus := fun y hy ↦ by
    have hyK : y ∈ K_half := interior_subset hy
    have hy_ball : y ∈ ball c₀ R₀ := by
      have h1 : interior K_half ⊆ interior (closedBall c₀ R₀) := interior_mono inter_subset_left
      rw [interior_closedBall c₀ hR₀.ne'] at h1
      exact h1 hy
    refine ⟨hy_ball, ?_⟩
    change ⟪y, e⟫_ℝ < lam
    have hle : ⟪y, e⟫_ℝ ≤ lam := hyK.2.1
    rcases eq_or_lt_of_le hle with hy_eq | hy_lt
    · exfalso
      obtain ⟨δ_y, hδ_y, hby⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hmem : y + (δ_y / 2) • e ∈ K_half := interior_subset (hby (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hδ_y).le, he, mul_one]
        linarith only [hδ_y]))
      have hle2 : ⟪y + (δ_y / 2) • e, e⟫_ℝ ≤ lam := hmem.2.1
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        hy_eq] at hle2
      linarith only [hle2, hδ_y]
    · exact hy_lt
  have hv2_lap : ∀ y ∈ interior K_half, L_f * v_2 y ≤ Δ v_2 y := fun y hy ↦ by
    have hyK : y ∈ K_half := interior_subset hy
    have hy_le_lam : ⟪y, e⟫_ℝ ≤ lam := hyK.2.1
    have hy_ge : R₀ / 2 ≤ ‖y - c₀‖ := hyK.2.2
    have hfl_nn : 0 ≤ f_lin y := by
      rw [hf_lin_eq]
      linarith only [hy_le_lam]
    have hp_lap : Δ p_prod y = f_lin y * Δ g_rad y + 2 * fderiv ℝ g_rad y (-e) := by
      have h := hf_cd.contDiffAt.laplacian_fun_smul (x := y) hg_cd.contDiffAt
      simp only [smul_eq_mul, hf_grad, hf_lap, zero_mul, add_zero] at h
      exact h
    have hcross_ge : -4 * α_2 * f_lin y * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2) ≤
        2 * fderiv ℝ g_rad y (-e) := by
      rw [hg_fd y (-e), inner_neg_right]
      have hid1 : 2 * ((-2 * α_2 * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) * (-⟪y - c₀, e⟫_ℝ)) =
          4 * α_2 * ((lam - ⟪c₀, e⟫_ℝ) - f_lin y) * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2) := by
        rw [hf_lin_eq, inner_sub_left]
        ring
      rw [hid1]
      have h1 : -f_lin y ≤ (lam - ⟪c₀, e⟫_ℝ) - f_lin y := by linarith only [hc₀_le]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * α_2))
        (Real.exp_pos ((-α_2) * ‖y - c₀‖ ^ 2)).le
      have hid2 : 4 * α_2 * (-f_lin y) * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2) =
          -4 * α_2 * f_lin y * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2) := by ring
      linarith only [hm, hid2]
    have hsq_ge : R₀ ^ 2 / 4 ≤ ‖y - c₀‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hy_ge 2
      have h2 : (R₀ / 2) ^ 2 = R₀ ^ 2 / 4 := by ring
      linarith only [h1, h2]
    have hαR : 1 ≤ α_2 * R₀ ^ 2 - 2 * (d : ℝ) - 4 := by
      have hid : α_2 * R₀ ^ 2 - 2 * (d : ℝ) - 4 = 1 + (L_f + 1) * R₀ ^ 2 := by
        dsimp only [α_2]
        field_simp [hR₀.ne']
        ring
      have hpos : 0 ≤ (L_f + 1) * R₀ ^ 2 := by positivity
      linarith only [hid, hpos]
    have hα_ge_L : L_f ≤ α_2 := by
      dsimp only [α_2]
      have hpos : 0 ≤ (2 * (d : ℝ) + 5) / R₀ ^ 2 := by positivity
      linarith only [hpos]
    have hcoef_ge : L_f ≤ 4 * α_2 ^ 2 * ‖y - c₀‖ ^ 2 - 2 * (d : ℝ) * α_2 - 4 * α_2 := by
      have hm1 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 4 * α_2 ^ 2)
      have hid1 : 4 * α_2 ^ 2 * (R₀ ^ 2 / 4) - 2 * (d : ℝ) * α_2 - 4 * α_2 =
          α_2 * (α_2 * R₀ ^ 2 - 2 * (d : ℝ) - 4) := by ring
      have hm2 := mul_le_mul_of_nonneg_left hαR hα_2_pos.le
      linarith only [hm1, hid1, hm2, hα_ge_L]
    have hg_le_exp : g_rad y ≤ Real.exp ((-α_2) * ‖y - c₀‖ ^ 2) := by
      dsimp only [g_rad]
      have hexp_pos : 0 < Real.exp ((-α_2) * R₀ ^ 2) := Real.exp_pos _
      linarith only [hexp_pos]
    have hp_lap_ge : L_f * p_prod y ≤ Δ p_prod y := by
      rw [hp_lap, hg_lap y]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoef_ge (Real.exp_pos ((-α_2) * ‖y - c₀‖ ^ 2)).le) hfl_nn
      have hid1 : f_lin y * ((4 * α_2 ^ 2 * ‖y - c₀‖ ^ 2 - 2 * (d : ℝ) * α_2 - 4 * α_2) *
          Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) =
          f_lin y * ((4 * α_2 ^ 2 * ‖y - c₀‖ ^ 2 - 2 * (d : ℝ) * α_2) *
            Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) +
          (-4 * α_2 * f_lin y * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) := by ring
      have h2 : L_f * (f_lin y * g_rad y) ≤
          f_lin y * (L_f * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) := by
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_le_exp hfl_nn) hLf
        have hid2 : L_f * (f_lin y * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) =
            f_lin y * (L_f * Real.exp ((-α_2) * ‖y - c₀‖ ^ 2)) := by ring
        linarith only [hm, hid2]
      dsimp only [p_prod]
      linarith only [h1, hid1, hcross_ge, h2]
    have hsmul : Δ v_2 y = (m_sph * w y_in / b_2) * Δ p_prod y := by
      have hv2_eq : v_2 = (m_sph * w y_in / b_2) • p_prod := rfl
      rw [hv2_eq, laplacian_smul _ hp_cd.contDiffAt, smul_eq_mul]
    rw [hsmul]
    have hm := mul_le_mul_of_nonneg_left hp_lap_ge hcoef2_nn
    have hid_v : (m_sph * w y_in / b_2) * (L_f * p_prod y) =
        L_f * ((m_sph * w y_in / b_2) * p_prod y) := by ring
    dsimp only [v_2]
    linarith only [hm, hid_v]
  have hv2_fr : ∀ z ∈ frontier K_half, v_2 z ≤ w z := fun z hz ↦ by
    have hzK : z ∈ K_half := hKh_closed.frontier_subset hz
    have hz_leR : ‖z - c₀‖ ≤ R₀ := mem_closedBall_iff_norm.mp hzK.1
    have hz_le_lam : ⟪z, e⟫_ℝ ≤ lam := hzK.2.1
    have hz_ge : R₀ / 2 ≤ ‖z - c₀‖ := hzK.2.2
    have hwz_nn : 0 ≤ w z := hw_nn_cl z ⟨hzK.1, hz_le_lam⟩
    rcases eq_or_lt_of_le hz_leR with hz_eqR | hz_ltR
    · have hg0 : g_rad z = 0 := by
        dsimp only [g_rad]
        rw [hz_eqR, sub_self]
      dsimp only [v_2, p_prod]
      rw [hg0, mul_zero, mul_zero]
      exact hwz_nn
    · rcases eq_or_lt_of_le hz_le_lam with hz_eq_lam | hz_lt_lam
      · have hf0 : f_lin z = 0 := by
          rw [hf_lin_eq, hz_eq_lam, sub_self]
        dsimp only [v_2, p_prod]
        rw [hf0, zero_mul, mul_zero]
        exact hwz_nn
      · rcases eq_or_lt_of_le hz_ge with hz_eqHalf | hz_gtHalf
        · have hg_b : g_rad z = b_2 := by
            dsimp only [g_rad, b_2]
            rw [← hz_eqHalf]
          have hv_eq : v_2 z = m_sph * w y_in * (lam - ⟪z, e⟫_ℝ) := by
            dsimp only [v_2, p_prod]
            rw [hf_lin_eq, hg_b]
            field_simp [hb_2_pos.ne']
          rw [hv_eq]
          exact hinner_sph z hz_eqHalf.symm hz_lt_lam
        · exfalso
          have hopen_mid : IsOpen {q : EuclideanSpace ℝ (Fin d) |
              ‖q - c₀‖ < R₀ ∧ ⟪q, e⟫_ℝ < lam ∧ R₀ / 2 < ‖q - c₀‖} :=
            (isOpen_lt ((continuous_id.sub continuous_const).norm)
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀)).inter
              ((isOpen_lt (Continuous.inner continuous_id continuous_const)
                (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ lam)).inter
                (isOpen_lt
                  (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ R₀ / 2)
                  ((continuous_id.sub continuous_const).norm)))
          have hsub_int : {q : EuclideanSpace ℝ (Fin d) |
              ‖q - c₀‖ < R₀ ∧ ⟪q, e⟫_ℝ < lam ∧ R₀ / 2 < ‖q - c₀‖} ⊆ interior K_half :=
            interior_maximal
              (fun q hq ↦ ⟨mem_closedBall_iff_norm.mpr hq.1.le, hq.2.1.le, hq.2.2.le⟩) hopen_mid
          exact hz.2 (hsub_int ⟨hz_ltR, hz_lt_lam, hz_gtHalf⟩)
  have hw_cont_Kh : ContinuousOn w K_half :=
    hw_cont.mono fun q hq ↦ ⟨hq.1, hq.2.1⟩
  have hv2_le_w : v_2 x ≤ w x :=
    TauCeti.le_of_mul_le_laplacian_le_of_le_frontier (c := fun _ ↦ L_f) hKh_cpt
      hv2_cd.continuous.continuousOn hw_cont_Kh
      (fun _ _ ↦ hv2_cd.contDiffAt)
      (fun y hy ↦ hw_cd.contDiffAt (hBp_open.mem_nhds (hint_Kh hy)))
      (fun _ _ ↦ hLf)
      hv2_lap
      (fun y hy ↦ (abs_le.mp (hw_pde y (hint_Kh hy))).2)
      hv2_fr ⟨hx_cb, hx_le_lam, hx_ge⟩
  have hlo_x := hg_lo x (mem_closedBall_iff_norm.mp hx_cb)
  have hfl_nn_x : 0 ≤ lam - ⟪x, e⟫_ℝ := sub_nonneg.mpr hx_le_lam
  have hmul_lo := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlo_x hfl_nn_x) hcoef2_nn
  have hid_lo : (m_sph * w y_in / b_2) *
      ((lam - ⟪x, e⟫_ℝ) * (α_2 * R₀ * Real.exp ((-α_2) * R₀ ^ 2) * (R₀ - ‖x - c₀‖))) =
      c_hopf2 * w y_in * (lam - ⟪x, e⟫_ℝ) * (R₀ - ‖x - c₀‖) := by
    dsimp only [c_hopf2]
    ring
  have hv2_eq_x : v_2 x = (m_sph * w y_in / b_2) * ((lam - ⟪x, e⟫_ℝ) * g_rad x) := by
    dsimp only [v_2, p_prod]
    rw [hf_lin_eq]
  rw [hid_lo] at hmul_lo
  rw [← hv2_eq_x] at hmul_lo
  exact hmul_lo.trans hv2_le_w

private lemma abs_max_abs_sub_le {s₁ s₂ r_pad : ℝ} :
    |max |s₁| r_pad - max |s₂| r_pad| ≤ |s₁ - s₂| := by
  have h1 : max |s₁| r_pad ≤ max |s₂| r_pad + |s₁ - s₂| := by
    refine max_le ?_ ?_
    · have ha := abs_sub_abs_le_abs_sub s₁ s₂
      have hb : |s₂| ≤ max |s₂| r_pad := le_max_left _ _
      have hc := le_abs_self (|s₁| - |s₂|)
      linarith only [ha, hb, hc]
    · have hb : r_pad ≤ max |s₂| r_pad := le_max_right _ _
      have hc : 0 ≤ |s₁ - s₂| := abs_nonneg _
      linarith only [hb, hc]
  have h2 : max |s₂| r_pad ≤ max |s₁| r_pad + |s₁ - s₂| := by
    refine max_le ?_ ?_
    · have ha := abs_sub_abs_le_abs_sub s₂ s₁
      rw [abs_sub_comm s₂ s₁] at ha
      have hb : |s₁| ≤ max |s₁| r_pad := le_max_left _ _
      have hc := le_abs_self (|s₂| - |s₁|)
      linarith only [ha, hb, hc]
    · have hb : r_pad ≤ max |s₁| r_pad := le_max_right _ _
      have hc : 0 ≤ |s₁ - s₂| := abs_nonneg _
      linarith only [hb, hc]
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

/-- **Fold-and-shift collar-core Harnack propagation.** -/
theorem exists_folded_collar_core_propagation (d : ℕ) [NeZero d] :
    ∃ C_H : ℝ, 1 < C_H ∧
      ∀ {Ω C_core : Set (EuclideanSpace ℝ (Fin d))}
        {D_max δ c_0 L_bdry L_f r_step ε_0 : ℝ}
        {u : EuclideanSpace ℝ (Fin d) → ℝ}
        {e : EuclideanSpace ℝ (Fin d)} {lam : ℝ},
        IsOpen Ω →
        IsOpen C_core →
        IsPreconnected C_core →
        Bornology.IsBounded C_core →
        C_core ⊆ Ω →
        Metric.diam C_core ≤ D_max →
        0 < D_max →
        0 < δ →
        0 < c_0 →
        0 < L_bdry →
        0 ≤ L_f →
        0 < r_step →
        0 ≤ ε_0 →
        ‖e‖ = 1 →
        (∀ z ∈ C_core, δ ≤ infDist z (frontier Ω)) →
        (∀ z ∈ C_core, c_0 ≤ u z) →
        (∀ x ∈ Ω, u x ≤ L_bdry * infDist x (frontier Ω)) →
        ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e lam x) - u x) (cap Ω e lam) →
        (∀ x ∈ cap Ω e lam, 0 ≤ u (reflectPlane e lam x) - u x) →
        (∀ x ∈ cap Ω e lam,
          |Δ (fun y ↦ u (reflectPlane e lam y) - u y) x| ≤
            L_f * (u (reflectPlane e lam x) - u x)) →
        L_f * (16 * √(d : ℝ) * r_step) ^ 2 ≤ (d : ℝ) →
        36 * √(d : ℝ) * r_step ≤ min (δ / 2) (c_0 / (2 * L_bdry)) →
        C_H ^ (2 * ⌈(2 * D_max + r_step) / r_step⌉₊ ^ d) * ε_0 ≤ c_0 / 2 →
        ∀ {y_0 z : EuclideanSpace ℝ (Fin d)},
          y_0 ∈ C_core →
          z ∈ C_core →
          ⟪y_0, e⟫_ℝ ≤ lam - 18 * √(d : ℝ) * r_step →
          u (reflectPlane e lam y_0) - u y_0 ≤ ε_0 →
          (⟪z, e⟫_ℝ ≤ lam - 18 * √(d : ℝ) * r_step →
            u (reflectPlane e lam z) - u z ≤
              C_H ^ (2 * ⌈(2 * D_max + r_step) / r_step⌉₊ ^ d) * ε_0) ∧
          (lam + 18 * √(d : ℝ) * r_step ≤ ⟪z, e⟫_ℝ →
            reflectPlane e lam z ∈ Ω ∧
            u z - u (reflectPlane e lam z) ≤
              C_H ^ (2 * ⌈(2 * D_max + r_step) / r_step⌉₊ ^ d) * ε_0) := by
  obtain ⟨C_H, hCH_gt1, hball⟩ := exists_ball_harnack_of_abs_laplacian_le d
  have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_d : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos d))
  refine ⟨C_H, hCH_gt1, ?_⟩
  intro Ω C_core D_max δ c_0 L_bdry L_f r_step ε_0 u e lam
    hΩ_open hC_open hC_conn hC_bdd hC_sub hC_diam hD hδ hc_0 hL_bdry hLf hr_step hε_0 he
    hC_dist hC_ulo hu_lip hw_cd hw_nn hw_pde hscale hstep_small hCH_eps
    y_0 z hy_0 hz hy_0_in hwy_0
  let w_e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u (reflectPlane e lam x) - u x
  have hcap_open : IsOpen (cap Ω e lam) := isOpen_cap_of_isOpen hΩ_open e lam
  set r_pad : ℝ := 18 * √(d : ℝ) * r_step
  have hr_pad_pos : 0 < r_pad := by positivity
  set δ_small : ℝ := min (δ / 2) (c_0 / (2 * L_bdry))
  have hδ_small_pos : 0 < δ_small := lt_min (half_pos hδ) (by positivity)
  have h2pad_le : 2 * r_pad ≤ δ_small := by
    have hid : 2 * r_pad = 36 * √(d : ℝ) * r_step := by
      dsimp only [r_pad]
      ring
    rwa [hid]
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ x - (⟪x, e⟫_ℝ - lam + max |⟪x, e⟫_ℝ - lam| r_pad) • e
  have hΨ_inner : ∀ x, ⟪Ψ x, e⟫_ℝ ≤ lam - r_pad := fun x ↦ by
    dsimp only [Ψ]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hm : r_pad ≤ max |⟪x, e⟫_ℝ - lam| r_pad := le_max_right _ _
    linarith only [hm]
  have hΨ_fix : ∀ x, ⟪x, e⟫_ℝ ≤ lam - r_pad → Ψ x = x := fun x hx ↦ by
    have habs : |⟪x, e⟫_ℝ - lam| = lam - ⟪x, e⟫_ℝ := by
      rw [abs_of_nonpos (by linarith only [hx, hr_pad_pos])]
      ring
    have hmax : max |⟪x, e⟫_ℝ - lam| r_pad = lam - ⟪x, e⟫_ℝ := by
      rw [habs]
      exact max_eq_left (by linarith only [hx])
    dsimp only [Ψ]
    rw [hmax]
    have hc : ⟪x, e⟫_ℝ - lam + (lam - ⟪x, e⟫_ℝ) = 0 := by ring
    rw [hc, zero_smul, sub_zero]
  have hΨ_refl : ∀ x, lam + r_pad ≤ ⟪x, e⟫_ℝ → Ψ x = reflectPlane e lam x := fun x hx ↦ by
    have habs : |⟪x, e⟫_ℝ - lam| = ⟪x, e⟫_ℝ - lam :=
      abs_of_nonneg (by linarith only [hx, hr_pad_pos])
    have hmax : max |⟪x, e⟫_ℝ - lam| r_pad = ⟪x, e⟫_ℝ - lam := by
      rw [habs]
      exact max_eq_left (by linarith only [hx])
    dsimp only [Ψ]
    rw [hmax, reflectPlane_apply]
    have hc : -(⟪x, e⟫_ℝ - lam + (⟪x, e⟫_ℝ - lam)) = 2 * (lam - ⟪x, e⟫_ℝ) := by ring
    rw [sub_eq_add_neg, ← neg_smul, hc]
  have hΨ_lip : ∀ x₁ x₂, ‖Ψ x₁ - Ψ x₂‖ ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    set d_in : ℝ := ⟪x₁, e⟫_ℝ - ⟪x₂, e⟫_ℝ
    set d_m : ℝ := max |⟪x₁, e⟫_ℝ - lam| r_pad - max |⟪x₂, e⟫_ℝ - lam| r_pad
    let v_orth : EuclideanSpace ℝ (Fin d) := (x₁ - x₂) - d_in • e
    have hv_orth_e : ⟪v_orth, e⟫_ℝ = 0 := by
      dsimp only [v_orth, d_in]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, sub_self]
    have hdiff_orig : x₁ - x₂ = v_orth + d_in • e := by
      dsimp only [v_orth]
      abel
    have hdiff_Ψ : Ψ x₁ - Ψ x₂ = v_orth - d_m • e := by
      have hid : (⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) -
          (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad) = d_in + d_m := by
        dsimp only [d_in, d_m]
        ring
      dsimp only [Ψ, v_orth]
      have hsub : (x₁ - (⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) • e) -
          (x₂ - (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad) • e) =
          (x₁ - x₂) - ((⟪x₁, e⟫_ℝ - lam + max |⟪x₁, e⟫_ℝ - lam| r_pad) -
            (⟪x₂, e⟫_ℝ - lam + max |⟪x₂, e⟫_ℝ - lam| r_pad)) • e := by
        rw [sub_smul]
        abel
      rw [hsub, hid, add_smul]
      abel
    have hsq1 : ‖x₁ - x₂‖ ^ 2 = ‖v_orth‖ ^ 2 + d_in ^ 2 := by
      rw [hdiff_orig, norm_add_sq_real, real_inner_smul_right, hv_orth_e, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    have hsq2 : ‖Ψ x₁ - Ψ x₂‖ ^ 2 = ‖v_orth‖ ^ 2 + d_m ^ 2 := by
      rw [hdiff_Ψ, norm_sub_sq_real, real_inner_smul_right, hv_orth_e, mul_zero, mul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    have hdm_le : |d_m| ≤ |d_in| := by
      have hid : (⟪x₁, e⟫_ℝ - lam) - (⟪x₂, e⟫_ℝ - lam) = d_in := by
        dsimp only [d_in]
        ring
      have h := abs_max_abs_sub_le
        (s₁ := ⟪x₁, e⟫_ℝ - lam) (s₂ := ⟪x₂, e⟫_ℝ - lam) (r_pad := r_pad)
      rwa [hid] at h
    have hdm_sq : d_m ^ 2 ≤ d_in ^ 2 := sq_le_sq.mpr hdm_le
    have hle_sq : ‖Ψ x₁ - Ψ x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by linarith only [hsq1, hsq2, hdm_sq]
    nlinarith only [hle_sq, norm_nonneg (Ψ x₁ - Ψ x₂), norm_nonneg (x₁ - x₂)]
  have hball_cap : ∀ q ∈ Ω, δ_small ≤ infDist q (frontier Ω) →
      ⟪q, e⟫_ℝ ≤ lam - r_pad → ball q (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
    fun q hqΩ hqd hqin y hy ↦ by
      have h17_lt : 17 * √(d : ℝ) * r_step < r_pad := by
        dsimp only [r_pad]
        have hp : 0 < √(d : ℝ) * r_step := by positivity
        linarith only [hp]
      have h17_le_δ : 17 * √(d : ℝ) * r_step ≤ infDist q (frontier Ω) := by
        linarith only [h17_lt, h2pad_le, hqd, hr_pad_pos]
      have hyΩ : y ∈ Ω :=
        ball_subset_of_le_infDist_frontier hΩ_open hqΩ h17_le_δ hy
      rw [mem_ball, dist_eq_norm] at hy
      have hcs : ⟪y - q, e⟫_ℝ ≤ ‖y - q‖ := by
        have h1 := real_inner_le_norm (y - q) e
        rwa [he, mul_one] at h1
      rw [inner_sub_left] at hcs
      exact mem_cap_iff.mpr ⟨hyΩ, by linarith only [hcs, hy, hqin, h17_lt]⟩
  obtain ⟨k, p, hk_bound, hpC, hp0, hz_last, hp_step⟩ :=
    exists_short_ball_chain hC_open hC_conn hC_bdd hC_diam hD hr_step hy_0 hz
  set N_max : ℕ := 2 * ⌈(2 * D_max + r_step) / r_step⌉₊ ^ d
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl : IsClosed Ω := by
      rw [← frontier_subset_iff_isClosed, hempty]
      exact empty_subset Ω
    have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ_open⟩ ⟨y_0, hC_sub hy_0⟩
    have h0 := hu_lip y_0 (huniv ▸ mem_univ _)
    rw [hempty, Metric.infDist_empty, mul_zero] at h0
    have hc0_pos := (hc_0.trans_le (hC_ulo y_0 hy_0)).not_ge
    exact hc0_pos h0
  have hind : ∀ (m : ℕ) (hm : m ≤ k),
      let x_m : EuclideanSpace ℝ (Fin d) := Ψ (p ⟨m, Nat.lt_succ_of_le hm⟩)
      x_m ∈ Ω ∧ δ_small ≤ infDist x_m (frontier Ω) ∧ w_e x_m ≤ C_H ^ m * ε_0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hp0_eq : p ⟨0, Nat.lt_succ_of_le hm⟩ = y_0 := hp0
      have hx0_eq : Ψ (p ⟨0, Nat.lt_succ_of_le hm⟩) = y_0 := by
        rw [hp0_eq]
        exact hΨ_fix y_0 hy_0_in
      dsimp only
      rw [hx0_eq, pow_zero, one_mul]
      have hδ_le : δ_small ≤ δ := (min_le_left _ _).trans (by linarith only [hδ])
      exact ⟨hC_sub hy_0, hδ_le.trans (hC_dist y_0 hy_0), hwy_0⟩
    | succ m ih =>
      intro hm_succ
      have hm_le : m ≤ k := Nat.le_of_succ_le hm_succ
      obtain ⟨hxm_Ω, hxm_dist, hxm_w⟩ := ih hm_le
      set q_cur : EuclideanSpace ℝ (Fin d) := p ⟨m, Nat.lt_succ_of_le hm_le⟩
      set q_nxt : EuclideanSpace ℝ (Fin d) := p ⟨m + 1, Nat.lt_succ_of_le hm_succ⟩
      set x_cur : EuclideanSpace ℝ (Fin d) := Ψ q_cur
      set x_nxt : EuclideanSpace ℝ (Fin d) := Ψ q_nxt
      have hball_cur : ball x_cur (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
        hball_cap x_cur hxm_Ω hxm_dist (hΨ_inner q_cur)
      have hstep_m : dist q_cur q_nxt < r_step := hp_step ⟨m, Nat.lt_of_succ_le hm_succ⟩
      have hdist_nxt : x_nxt ∈ ball x_cur r_step := by
        rw [mem_ball]
        have h1 := hΨ_lip q_nxt q_cur
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q_nxt q_cur] at h1
        exact h1.trans_lt hstep_m
      have hr_le_17 : r_step ≤ 17 * √(d : ℝ) * r_step := by
        have hm1 : 1 * r_step ≤ (17 * √(d : ℝ)) * r_step :=
          mul_le_mul_of_nonneg_right (by linarith only [hsqrt_ge1]) hr_step.le
        linarith only [hm1]
      have hxnxt_cap : x_nxt ∈ cap Ω e lam :=
        hball_cur (ball_subset_ball hr_le_17 hdist_nxt)
      have hxnxt_Ω : x_nxt ∈ Ω := (mem_cap_iff.mp hxnxt_cap).1
      have hw_step : w_e x_nxt ≤ C_H * w_e x_cur :=
        hball hcap_open hLf hr_step hscale hball_cur hw_cd hw_nn hw_pde
          x_cur (mem_ball_self hr_step) x_nxt hdist_nxt
      have hxnxt_w : w_e x_nxt ≤ C_H ^ (m + 1) * ε_0 := by
        have hm1 := mul_le_mul_of_nonneg_left hxm_w hCH_pos.le
        have hid : C_H * (C_H ^ m * ε_0) = C_H ^ (m + 1) * ε_0 := by
          rw [pow_succ']
          ring
        linarith only [hw_step, hm1, hid]
      have hxnxt_dist : δ_small ≤ infDist x_nxt (frontier Ω) := by
        have hq_C : q_nxt ∈ C_core := hpC _
        by_cases hlo_q : ⟪q_nxt, e⟫_ℝ ≤ lam - r_pad
        · have heq_x : x_nxt = q_nxt := hΨ_fix q_nxt hlo_q
          rw [heq_x]
          have hδ_le : δ_small ≤ δ := (min_le_left _ _).trans (by linarith only [hδ])
          exact hδ_le.trans (hC_dist q_nxt hq_C)
        · push Not at hlo_q
          by_cases hhi_q : ⟪q_nxt, e⟫_ℝ < lam + r_pad
          · have hmax_eq : max |⟪q_nxt, e⟫_ℝ - lam| r_pad = r_pad :=
              max_eq_right (abs_le.mpr ⟨by linarith only [hlo_q], by linarith only [hhi_q]⟩)
            have hshift_le : ‖x_nxt - q_nxt‖ ≤ 2 * r_pad := by
              have hd : x_nxt - q_nxt = (-(⟪q_nxt, e⟫_ℝ - lam + r_pad)) • e := by
                dsimp only [x_nxt, Ψ]
                rw [hmax_eq, neg_smul]
                abel
              rw [hd, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (by linarith only [hlo_q]), he, mul_one]
              linarith only [hhi_q]
            have h2pad_δ : 2 * r_pad ≤ δ / 2 := h2pad_le.trans (min_le_left _ _)
            have hb_q : ball q_nxt δ ⊆ Ω :=
              ball_subset_of_le_infDist_frontier hΩ_open (hC_sub hq_C) (hC_dist q_nxt hq_C)
            have hb_x : ball x_nxt (δ / 2) ⊆ Ω := fun w_pt hw_pt ↦ by
              apply hb_q
              rw [mem_ball, dist_eq_norm] at hw_pt ⊢
              have hd : w_pt - q_nxt = (w_pt - x_nxt) + (x_nxt - q_nxt) := by abel
              have htri := norm_add_le (w_pt - x_nxt) (x_nxt - q_nxt)
              rw [← hd] at htri
              linarith only [htri, hw_pt, hshift_le, h2pad_δ]
            have hinf_ge : δ / 2 ≤ infDist x_nxt (frontier Ω) := by
              refine (Metric.le_infDist hfr_ne).mpr fun b hb ↦ ?_
              by_contra hlt_b
              push Not at hlt_b
              rw [dist_comm] at hlt_b
              exact hb.2 (by
                rw [hΩ_open.interior_eq]
                exact hb_x hlt_b)
            exact (min_le_left _ _).trans hinf_ge
          · push Not at hhi_q
            have heq_refl : x_nxt = reflectPlane e lam q_nxt := hΨ_refl q_nxt hhi_q
            have hinv : reflectPlane e lam x_nxt = q_nxt := by
              rw [heq_refl]
              exact reflectPlane_involutive_unit he lam q_nxt
            have hw_eq : w_e x_nxt = u q_nxt - u x_nxt := by
              dsimp only [w_e]
              rw [hinv]
            have hm_le_N : m + 1 ≤ N_max := (Nat.succ_le_succ hm_le).trans hk_bound
            have hw_le_half : w_e x_nxt ≤ c_0 / 2 := by
              have hp_le := mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hCH_gt1.le hm_le_N) hε_0
              linarith only [hxnxt_w, hp_le, hCH_eps]
            have huq_lo : c_0 ≤ u q_nxt := hC_ulo q_nxt hq_C
            have hux_lo : c_0 / 2 ≤ u x_nxt := by linarith only [hw_eq, hw_le_half, huq_lo]
            have hux_hi : u x_nxt ≤ L_bdry * infDist x_nxt (frontier Ω) := hu_lip x_nxt hxnxt_Ω
            have hinf_ge : c_0 / (2 * L_bdry) ≤ infDist x_nxt (frontier Ω) := by
              rw [div_le_iff₀ (by positivity)]
              have hid : (2 * L_bdry) * infDist x_nxt (frontier Ω) =
                  2 * (L_bdry * infDist x_nxt (frontier Ω)) := by ring
              linarith only [hux_lo, hux_hi, hid]
            exact (min_le_right _ _).trans hinf_ge
      exact ⟨hxnxt_Ω, hxnxt_dist, hxnxt_w⟩
  obtain ⟨hxk_Ω, hxk_dist, hxk_w⟩ := hind k le_rfl
  have hfin_eq : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hfin_eq] at hxk_Ω hxk_dist hxk_w
  set x_last : EuclideanSpace ℝ (Fin d) := Ψ (p (Fin.last k))
  have hball_last : ball x_last (17 * √(d : ℝ) * r_step) ⊆ cap Ω e lam :=
    hball_cap x_last hxk_Ω hxk_dist (hΨ_inner (p (Fin.last k)))
  set z_Ψ : EuclideanSpace ℝ (Fin d) := Ψ z
  have hz_dist_last : z_Ψ ∈ ball x_last r_step := by
    rw [mem_ball]
    have h1 := hΨ_lip z (p (Fin.last k))
    rw [← dist_eq_norm, ← dist_eq_norm] at h1
    rw [mem_ball] at hz_last
    exact h1.trans_lt hz_last
  have hr_le_17 : r_step ≤ 17 * √(d : ℝ) * r_step := by
    have hm1 : 1 * r_step ≤ (17 * √(d : ℝ)) * r_step :=
      mul_le_mul_of_nonneg_right (by linarith only [hsqrt_ge1]) hr_step.le
    linarith only [hm1]
  have hzΨ_cap : z_Ψ ∈ cap Ω e lam :=
    hball_last (ball_subset_ball hr_le_17 hz_dist_last)
  have hzΨ_Ω : z_Ψ ∈ Ω := (mem_cap_iff.mp hzΨ_cap).1
  have hw_zΨ : w_e z_Ψ ≤ C_H * w_e x_last :=
    hball hcap_open hLf hr_step hscale hball_last hw_cd hw_nn hw_pde
      x_last (mem_ball_self hr_step) z_Ψ hz_dist_last
  have hw_zΨ_k : w_e z_Ψ ≤ C_H ^ (k + 1) * ε_0 := by
    have hm1 := mul_le_mul_of_nonneg_left hxk_w hCH_pos.le
    have hid : C_H * (C_H ^ k * ε_0) = C_H ^ (k + 1) * ε_0 := by
      rw [pow_succ']
      ring
    linarith only [hw_zΨ, hm1, hid]
  have hp_le := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCH_gt1.le hk_bound) hε_0
  have hw_zΨ_N : w_e z_Ψ ≤ C_H ^ N_max * ε_0 := by linarith only [hw_zΨ_k, hp_le]
  refine ⟨fun hz_in ↦ ?_, fun hz_out ↦ ?_⟩
  · have heq : z_Ψ = z := hΨ_fix z hz_in
    rw [heq] at hw_zΨ_N
    exact hw_zΨ_N
  · have heq : z_Ψ = reflectPlane e lam z := hΨ_refl z hz_out
    have hinv : reflectPlane e lam (reflectPlane e lam z) = z :=
      reflectPlane_involutive_unit he lam z
    rw [heq] at hzΨ_Ω hw_zΨ_N
    dsimp only [w_e] at hw_zΨ_N
    rw [hinv] at hw_zΨ_N
    exact ⟨hzΨ_Ω, hw_zΨ_N⟩

end TauCeti.PDE

end
