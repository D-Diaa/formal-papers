module

public import PaperLib.Analysis.CompressibleNavierStokes.EnergyBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Flux-Dissipation Closure and Uniform Basic Energy Bound

This module proves the unified flux-dissipation Grönwall closure (`slab_energy_gronwall_of_flux`)
and deduces a time-horizon-uniform basic relative energy and viscous dissipation bound
(`slab_basic_energy_bound`) for smooth admissible solutions `(v, u)` of the 1D Lagrangian
compressible Navier–Stokes equations on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`), with constants independent
of `T₁`, `v`, and `u`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section EntropyClosure

/-- Unified energy/entropy-flux Grönwall closure on a smooth admissible slab `[0, T₁] × ℝ`:
integrates a pointwise flux-dissipation inequality for `(1/2)(w - U)^2 + Q_γ(v | V)` across
space and time using `integral_sub_eq_integral_time_deriv` and
`integral_gronwall_with_dissipation`. -/
theorem slab_energy_gronwall_of_flux
    {γ α v_minus u_minus v_plus u_plus T₁ T c_s C_s B_s D_c D_p A B M_R : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hv_m : 0 < v_minus) (hv_p : 0 < v_plus)
    (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ T) (hc_s : 0 < c_s)
    (hDc : 0 ≤ D_c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hMR : 0 ≤ M_R)
    {v u w wt F f R : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hw_cd : ContDiffOn ℝ ∞ w (Icc 0 T₁ ×ˢ univ))
    (hwt_cd : ContDiffOn ℝ ∞ wt (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u)
    (hdt_w : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ w (s, x)) (wt (t, x)) (Icc 0 T₁) t)
    (hwU_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K)
    (hwt_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ wt (t, x)) 2 volume ∧ (∫ x : ℝ, wt (t, x) ^ 2) ≤ K)
    (hF_diff : ∀ t ∈ Icc 0 T₁, ∀ x, DifferentiableAt ℝ (fun y ↦ F (t, y)) x)
    (hF_int : ∀ t ∈ Icc 0 T₁,
      Integrable (fun x ↦ F (t, x)) volume ∧
      Integrable (fun x ↦ deriv (fun y ↦ F (t, y)) x) volume)
    (hD_cont : ContinuousOn (fun t ↦ ∫ x : ℝ, D_c * v (t, x) ^ D_p * f (t, x) ^ 2) (Icc 0 T₁))
    (hD_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ D_c * v (t, x) ^ D_p * f (t, x) ^ 2) volume)
    (hR_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ R (t, x)) volume ∧ (∫ x : ℝ, R (t, x)) ≤ M_R)
    (hpt : ∀ t ∈ Icc 0 T₁, ∀ x,
      ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
          (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
            u (t, x)) +
        (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
          deriv (fun z ↦ u (t, z)) x -
        γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))) -
      deriv (fun y ↦ F (t, y)) x ≤
      -(D_c * v (t, x) ^ D_p * f (t, x) ^ 2) +
      A * ((1 / 2) * (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
      B * ((deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) ^ 2 +
        deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) ^ 2 +
        |deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x))| +
        |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))|) * v (t, x)) +
      R (t, x)) :
    let g_ref : ℝ → ℝ := fun y ↦
      deriv (transitionProfile u_minus u_plus) y ^ 2 +
      deriv (transitionProfile v_minus v_plus) y ^ 2 +
      |deriv (transitionProfile u_minus u_plus) y| +
      |deriv (transitionProfile v_minus v_plus) y|
    let e : ℝ × ℝ → ℝ := fun q ↦
      (1 / 2) * (w q - eulerianRefVel u_minus u_plus v u q) ^ 2 +
      relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q)
    ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, e (t, x)) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2 ≤
        ((∫ x : ℝ, e (0, x)) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R) * T) *
          Real.exp (A * T) := by
  intro g_ref e
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_ne : γ - 1 ≠ 0 := sub_ne_zero.2 hγ.ne'
  have hT_pos : 0 < T := lt_of_lt_of_le hT₁ hT₁_le
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  let v_star : ℝ := min v_minus v_plus
  have hvs_pos : 0 < v_star := lt_min hv_m hv_p
  have hV_ge : ∀ q, v_star ≤ eulerianRefVol v_minus v_plus v u q := fun q ↦
    (transitionProfile_mem_Icc v_minus v_plus (eulerianCoord v u q)).1
  have hV_pos : ∀ q, 0 < eulerianRefVol v_minus v_plus v u q := fun q ↦
    lt_of_lt_of_le hvs_pos (hV_ge q)
  let a_min : ℝ := min c_s v_star
  have hamin_pos : 0 < a_min := lt_min hc_s hvs_pos
  have hB_nn : 0 ≤ B_s := (abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  have hy_cont : ContinuousOn (eulerianCoord v u) (Icc 0 T₁ ×ˢ univ) :=
    continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd
  have hU_cont : ContinuousOn (eulerianRefVel u_minus u_plus v u) (Icc 0 T₁ ×ˢ univ) :=
    (contDiff_transitionProfile u_minus u_plus).continuous.comp_continuousOn hy_cont
  have hV_cont : ContinuousOn (eulerianRefVol v_minus v_plus v u) (Icc 0 T₁ ×ˢ univ) :=
    (contDiff_transitionProfile v_minus v_plus).continuous.comp_continuousOn hy_cont
  have hUp_c : Continuous (deriv (transitionProfile u_minus u_plus)) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_transitionProfile u_minus u_plus)).2).continuous
  have hVp_c : Continuous (deriv (transitionProfile v_minus v_plus)) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_transitionProfile v_minus v_plus)).2).continuous
  have hUp_cont : ContinuousOn (fun q ↦ deriv (transitionProfile u_minus u_plus)
      (eulerianCoord v u q)) (Icc 0 T₁ ×ˢ univ) := hUp_c.comp_continuousOn hy_cont
  have hVp_cont : ContinuousOn (fun q ↦ deriv (transitionProfile v_minus v_plus)
      (eulerianCoord v u q)) (Icc 0 T₁ ×ˢ univ) := hVp_c.comp_continuousOn hy_cont
  have hux_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
      (Icc 0 T₁ ×ˢ univ) := by
    have hcd := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
    simpa only [iteratedDeriv_one] using hcd.continuousOn
  let et : ℝ × ℝ → ℝ := fun q ↦
    (w q - eulerianRefVel u_minus u_plus v u q) *
        (wt q - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u q) * u q) +
      (eulerianRefVol v_minus v_plus v u q ^ (-γ) - v q ^ (-γ)) *
        deriv (fun z ↦ u (q.1, z)) q.2 -
      γ * eulerianRefVol v_minus v_plus v u q ^ (-γ - 1) *
        (v q - eulerianRefVol v_minus v_plus v u q) *
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u q) * u q)
  have he_cont : ContinuousOn e (Icc 0 T₁ ×ˢ univ) := by
    have h1 : ContinuousOn (fun q ↦ (1 / 2 : ℝ) * (w q - eulerianRefVel u_minus u_plus v u q) ^ 2)
        (Icc 0 T₁ ×ˢ univ) :=
      continuousOn_const.mul ((hw_cd.continuousOn.sub hU_cont).pow 2)
    have h2 : ContinuousOn (fun q ↦ relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q))
        (Icc 0 T₁ ×ˢ univ) := by
      have heq : (fun q ↦ relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q)) =
          fun q ↦ v q ^ (1 - γ) / (γ - 1) -
            eulerianRefVol v_minus v_plus v u q ^ (1 - γ) / (γ - 1) +
            eulerianRefVol v_minus v_plus v u q ^ (-γ) *
              (v q - eulerianRefVol v_minus v_plus v u q) := by
        ext q; exact relativePotential_apply γ _ _
      rw [heq]
      refine ((ContinuousOn.div_const (hv_cd.continuousOn.rpow_const fun q hq ↦
        Or.inl (hv_pos q.1 hq.1 q.2).ne') _).sub
        (ContinuousOn.div_const (hV_cont.rpow_const fun q _ ↦
          Or.inl (hV_pos q).ne') _)).add
        ((hV_cont.rpow_const fun q _ ↦ Or.inl (hV_pos q).ne').mul
          (hv_cd.continuousOn.sub hV_cont))
    exact h1.add h2
  have het_cont : ContinuousOn et (Icc 0 T₁ ×ˢ univ) := by
    have h1 : ContinuousOn (fun q ↦ (w q - eulerianRefVel u_minus u_plus v u q) *
        (wt q - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u q) * u q))
        (Icc 0 T₁ ×ˢ univ) :=
      (hw_cd.continuousOn.sub hU_cont).mul
        (hwt_cd.continuousOn.sub (hUp_cont.mul hu_cd.continuousOn))
    have h2 : ContinuousOn (fun q ↦ (eulerianRefVol v_minus v_plus v u q ^ (-γ) - v q ^ (-γ)) *
        deriv (fun z ↦ u (q.1, z)) q.2) (Icc 0 T₁ ×ˢ univ) :=
      ((hV_cont.rpow_const fun q _ ↦ Or.inl (hV_pos q).ne').sub
        (hv_cd.continuousOn.rpow_const fun q hq ↦ Or.inl (hv_pos q.1 hq.1 q.2).ne')).mul hux_cont
    have h3 : ContinuousOn (fun q ↦ γ * eulerianRefVol v_minus v_plus v u q ^ (-γ - 1) *
        (v q - eulerianRefVol v_minus v_plus v u q) *
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u q) * u q))
        (Icc 0 T₁ ×ˢ univ) :=
      ((continuousOn_const.mul (hV_cont.rpow_const fun q _ ↦ Or.inl (hV_pos q).ne')).mul
        (hv_cd.continuousOn.sub hV_cont)).mul (hVp_cont.mul hu_cd.continuousOn)
    exact (h1.add h2).sub h3
  have hdt : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc 0 T₁) t := by
    intro t ht x
    have hy_t : HasDerivWithinAt (fun s ↦ eulerianCoord v u (s, x)) (u (t, x)) (Icc 0 T₁) t :=
      hasDerivWithinAt_eulerianCoord_time hT₁ hv_cd hu_cd hmass ht x
    have hU_t : HasDerivWithinAt (fun s ↦ eulerianRefVel u_minus u_plus v u (s, x))
        (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * u (t, x))
        (Icc 0 T₁) t := by
      have hd := ((contDiff_transitionProfile u_minus u_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVel_apply] using
        hd.comp_hasDerivWithinAt t hy_t
    have hV_t : HasDerivWithinAt (fun s ↦ eulerianRefVol v_minus v_plus v u (s, x))
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))
        (Icc 0 T₁) t := by
      have hd := ((contDiff_transitionProfile v_minus v_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVol_apply] using
        hd.comp_hasDerivWithinAt t hy_t
    have hv_t : HasDerivWithinAt (fun s ↦ v (s, x)) (deriv (fun z ↦ u (t, z)) x) (Icc 0 T₁) t := by
      rw [← hmass t ht x]
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 t ht x
    have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) *
        (w (s, x) - eulerianRefVel u_minus u_plus v u (s, x)) ^ 2)
        ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
          (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
            u (t, x))) (Icc 0 T₁) t := by
      have hd := (hdt_w t ht x).fun_sub hU_t
      have hsq : HasDerivWithinAt (fun s ↦
          (w (s, x) - eulerianRefVel u_minus u_plus v u (s, x)) ^ 2)
          (2 * (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
              u (t, x))) (Icc 0 T₁) t := by
        simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
      exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hpot : HasDerivWithinAt (fun s ↦ relativePotential γ (v (s, x))
        (eulerianRefVol v_minus v_plus v u (s, x)))
        ((eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
          deriv (fun z ↦ u (t, z)) x -
        γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x)))
        (Icc 0 T₁) t := by
      have hvp1 : HasDerivWithinAt (fun s ↦ v (s, x) ^ (1 - γ))
          ((1 - γ) * v (t, x) ^ (1 - γ - 1) * deriv (fun z ↦ u (t, z)) x) (Icc 0 T₁) t := by
        have hr := Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := 1 - γ)
        simpa only [Function.comp_def] using hr.comp_hasDerivWithinAt t hv_t
      have hVp1 : HasDerivWithinAt (fun s ↦ eulerianRefVol v_minus v_plus v u (s, x) ^ (1 - γ))
          ((1 - γ) * eulerianRefVol v_minus v_plus v u (t, x) ^ (1 - γ - 1) *
            (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x)))
          (Icc 0 T₁) t := by
        have hr := Real.hasDerivAt_rpow_const (Or.inl (hV_pos (t, x)).ne') (p := 1 - γ)
        simpa only [Function.comp_def] using hr.comp_hasDerivWithinAt t hV_t
      have hVmg : HasDerivWithinAt (fun s ↦ eulerianRefVol v_minus v_plus v u (s, x) ^ (-γ))
          ((-γ) * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
            (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x)))
          (Icc 0 T₁) t := by
        have hr := Real.hasDerivAt_rpow_const (Or.inl (hV_pos (t, x)).ne') (p := -γ)
        simpa only [Function.comp_def] using hr.comp_hasDerivWithinAt t hV_t
      have hcomb := ((hvp1.div_const (γ - 1)).fun_sub (hVp1.div_const (γ - 1))).fun_add
        (hVmg.fun_mul (hv_t.fun_sub hV_t))
      have heq_f : (fun s ↦ relativePotential γ (v (s, x))
          (eulerianRefVol v_minus v_plus v u (s, x))) =
          fun s ↦ v (s, x) ^ (1 - γ) / (γ - 1) -
            eulerianRefVol v_minus v_plus v u (s, x) ^ (1 - γ) / (γ - 1) +
            eulerianRefVol v_minus v_plus v u (s, x) ^ (-γ) *
              (v (s, x) - eulerianRefVol v_minus v_plus v u (s, x)) := by
        ext s; exact relativePotential_apply γ _ _
      rw [heq_f]
      refine hcomb.congr_deriv ?_
      have hexp : 1 - γ - 1 = -γ := by ring
      rw [hexp]
      field_simp [hγ1_ne]
      ring
    exact (hkin.fun_add hpot).congr_deriv (by dsimp only [et]; ring)
  obtain ⟨K_ref, hKref_nn, hKref_bd⟩ :=
    slab_eulerian_ref_memLp hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hu_bd hadm
  obtain ⟨K_wU, hKwU_nn, hKwU_bd⟩ := hwU_l2
  obtain ⟨K_wt, hKwt_nn, hKwt_bd⟩ := hwt_l2
  obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 1 le_rfl
  obtain ⟨M_U', hMU'_nn, hMU'_bd⟩ := exists_abs_deriv_transitionProfile_le u_minus u_plus
  obtain ⟨M_V', hMV'_nn, hMV'_bd⟩ := exists_abs_deriv_transitionProfile_le v_minus v_plus
  have he_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ e (t, x)) volume := fun t ht ↦ by
    have hcont : Continuous (fun x ↦ e (t, x)) :=
      he_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hdom : Integrable (fun x ↦
        (1 / 2 : ℝ) * (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2 : ℝ) * γ * a_min ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2) volume :=
      ((hKwU_bd t ht).1.integrable_sq.const_mul (1 / 2 : ℝ)).add
        ((hKref_bd t ht).1.integrable_sq.const_mul ((1 / 2 : ℝ) * γ * a_min ^ (-γ - 1)))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have he_nn : 0 ≤ e (t, x) := add_nonneg (by positivity)
      (relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x)))
    rw [Real.norm_eq_abs, abs_of_nonneg he_nn]
    have hQ_le : relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x)) ≤
        (1 / 2 : ℝ) * γ * a_min ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 :=
      relativePotential_le_quadratic_of_ge hγ hamin_pos ((min_le_left _ _).trans (hv_bd t ht x).1)
        ((min_le_right _ _).trans (hV_ge (t, x)))
    dsimp only [e]; linarith
  let R_s : ℝ := (T₁ * B_s + 2) / c_s
  have hRs_pos : 0 < R_s := by positivity
  let χ : ℝ → ℝ := (Icc (-R_s) R_s).indicator (fun _ ↦ (1 : ℝ))
  have hχ_int : Integrable χ volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hχ_val : (∫ x : ℝ, χ x) = 2 * R_s := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  let C_p : ℝ := γ * a_min ^ (-γ - 1)
  let C_v : ℝ := γ * v_star ^ (-γ - 1)
  have het_dom : ∀ t ∈ Icc 0 T₁,
      Integrable (fun x ↦ et (t, x)) volume ∧
      (∫ x : ℝ, |et (t, x)|) ≤ K_wU + (1 / 2) * K_wt +
        (1 / 2) * (C_p + C_v) * K_ref + (1 / 2) * C_p * K₁ +
        ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * (2 * R_s) := by
    intro t ht
    have hcont : Continuous (fun x ↦ et (t, x)) :=
      het_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hy_bd := eulerianCoord_ge_two_and_le_neg_two hT₁ hc_s hv_cd hu_cd
      (fun s hs y ↦ (hv_bd s hs y).1) hu_bd ht
    obtain ⟨hv1, hu1, hK1_t⟩ := hK₁_bd t ht
    have hux_sq : Integrable (fun x ↦ deriv (fun z ↦ u (t, z)) x ^ 2) volume := by
      simpa only [iteratedDeriv_one] using hu1.integrable_sq
    have hux_int : (∫ x : ℝ, deriv (fun z ↦ u (t, z)) x ^ 2) ≤ K₁ := by
      have h1 : (∫ x : ℝ, iteratedDeriv 1 (fun z ↦ u (t, z)) x ^ 2) ≤ K₁ :=
        (integral_mono hu1.integrable_sq (hv1.integrable_sq.add hu1.integrable_sq)
          fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans hK1_t
      simpa only [iteratedDeriv_one] using h1
    have hpt_et : ∀ x, |et (t, x)| ≤
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2) * wt (t, x) ^ 2 +
        (1 / 2) * (C_p + C_v) * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
        (1 / 2) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2 +
        ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * χ x := by
      intro x
      have hχ_up : |deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
          u (t, x)| ^ 2 ≤ (M_U' * B_s) ^ 2 * χ x := by
        by_cases hx : x ∈ Icc (-R_s) R_s
        · rw [show χ x = 1 from Set.indicator_of_mem hx _, mul_one, abs_mul]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hMU'_bd _) (hu_bd t ht x) (abs_nonneg _) hMU'_nn) 2
        · have hy2 : 1 < |eulerianCoord v u (t, x)| := by
            rcases not_and_or.1 hx with h1 | h2
            · push Not at h1
              exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
                (le_abs.2 (Or.inr (by linarith [hy_bd.2 x h1.le])))
            · push Not at h2
              exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
                (le_abs.2 (Or.inl (hy_bd.1 x h2.le)))
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ hy2, zero_mul, abs_zero,
            zero_pow two_ne_zero]
          have hχ_nn : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
          positivity
      have hχ_vp : |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) *
          u (t, x)| ^ 2 ≤ (M_V' * B_s) ^ 2 * χ x := by
        by_cases hx : x ∈ Icc (-R_s) R_s
        · rw [show χ x = 1 from Set.indicator_of_mem hx _, mul_one, abs_mul]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hMV'_bd _) (hu_bd t ht x) (abs_nonneg _) hMV'_nn) 2
        · have hy2 : 1 < |eulerianCoord v u (t, x)| := by
            rcases not_and_or.1 hx with h1 | h2
            · push Not at h1
              exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
                (le_abs.2 (Or.inr (by linarith [hy_bd.2 x h1.le])))
            · push Not at h2
              exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
                (le_abs.2 (Or.inl (hy_bd.1 x h2.le)))
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ hy2, zero_mul, abs_zero,
            zero_pow two_ne_zero]
          have hχ_nn : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
          positivity
      have hab_sq : ∀ a b : ℝ, |a * b| ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2 := fun a b ↦ by
        rw [abs_mul]
        have hr : (1 / 2) * |a| ^ 2 + (1 / 2) * |b| ^ 2 - |a| * |b| =
            (1 / 2) * (|a| - |b|) ^ 2 := by ring
        rw [sq_abs, sq_abs] at hr
        linarith [sq_nonneg (|a| - |b|)]
      have ht1 : |(w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
          (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
            u (t, x))| ≤
          (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
          (1 / 2) * wt (t, x) ^ 2 + (1 / 2) * (M_U' * B_s) ^ 2 * χ x := by
        rw [mul_sub]
        have h1 := abs_sub
          ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) * wt (t, x))
          ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * u (t, x)))
        have h2 := hab_sq (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) (wt (t, x))
        have h3 := hab_sq (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x))
          (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * u (t, x))
        rw [← sq_abs (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
          u (t, x))] at h3
        linarith
      have ht2 : |(eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
          deriv (fun z ↦ u (t, z)) x| ≤
          (1 / 2) * C_p * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
          (1 / 2) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2 := by
        have hlip : |eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)| ≤
            C_p * |v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)| := by
          rw [abs_sub_comm]
          simpa only [polytropicPressure_apply] using
            abs_polytropicPressure_sub_le_of_ge hγ_pos hamin_pos
              ((min_le_left _ _).trans (hv_bd t ht x).1)
              ((min_le_right _ _).trans (hV_ge (t, x)))
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_right hlip (abs_nonneg (deriv (fun z ↦ u (t, z)) x))
        have h2 := hab_sq (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x))
          (deriv (fun z ↦ u (t, z)) x)
        rw [abs_mul] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_p by positivity)
        linarith
      have ht3 : |γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))| ≤
          (1 / 2) * C_v * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
          (1 / 2) * C_v * (M_V' * B_s) ^ 2 * χ x := by
        have hVp : eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) ≤ v_star ^ (-γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hvs_pos (hV_ge (t, x)) (by linarith)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos,
          abs_of_pos (Real.rpow_pos_of_pos (hV_pos (t, x)) _)]
        have h1 : γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) ≤ C_v :=
          mul_le_mul_of_nonneg_left hVp hγ_pos.le
        have h2 := hab_sq (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x))
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))
        rw [abs_mul, ← sq_abs (deriv (transitionProfile v_minus v_plus)
          (eulerianCoord v u (t, x)) * u (t, x))] at h2
        have h3 : γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
            |v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)| *
            |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x)| ≤
            C_v * (|v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)| *
              |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) *
                u (t, x)|) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_v by positivity)
        have h5 := mul_le_mul_of_nonneg_left hχ_vp (show 0 ≤ (1 / 2) * C_v by positivity)
        linarith
      have htri1 := abs_sub
        ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
              u (t, x)) +
          (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
            deriv (fun z ↦ u (t, z)) x)
        (γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x)))
      have htri2 := abs_add_le
        ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
              u (t, x)))
        ((eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
            deriv (fun z ↦ u (t, z)) x)
      dsimp only [et]; linarith
    have hi1 : Integrable (fun x ↦
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) volume :=
      (hKwU_bd t ht).1.integrable_sq
    have hi2 : Integrable (fun x ↦ (1 / 2 : ℝ) * wt (t, x) ^ 2) volume :=
      (hKwt_bd t ht).1.integrable_sq.const_mul _
    have hi3 : Integrable (fun x ↦ (1 / 2 : ℝ) * (C_p + C_v) *
        (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2) volume :=
      (hKref_bd t ht).1.integrable_sq.const_mul _
    have hi4 : Integrable (fun x ↦ (1 / 2 : ℝ) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2) volume :=
      hux_sq.const_mul _
    have hi5 : Integrable (fun x ↦
        ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * χ x) volume :=
      hχ_int.const_mul _
    have hi12 : Integrable (fun x ↦
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2) * wt (t, x) ^ 2) volume := hi1.add hi2
    have hi123 : Integrable (fun x ↦
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2) * wt (t, x) ^ 2 +
        (1 / 2) * (C_p + C_v) * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2)
        volume := hi12.add hi3
    have hi1234 : Integrable (fun x ↦
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2) * wt (t, x) ^ 2 +
        (1 / 2) * (C_p + C_v) * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
        (1 / 2) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2) volume := hi123.add hi4
    have hdom_int : Integrable (fun x ↦
        (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        (1 / 2) * wt (t, x) ^ 2 +
        (1 / 2) * (C_p + C_v) * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
        (1 / 2) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2 +
        ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * χ x) volume :=
      hi1234.add hi5
    have het_int_t : Integrable (fun x ↦ et (t, x)) volume :=
      hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hpt_et x)
    refine ⟨het_int_t, ?_⟩
    calc (∫ x : ℝ, |et (t, x)|)
      _ ≤ ∫ x : ℝ, ((w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
            (1 / 2) * wt (t, x) ^ 2 +
            (1 / 2) * (C_p + C_v) * (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 +
            (1 / 2) * C_p * deriv (fun z ↦ u (t, z)) x ^ 2 +
            ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * χ x) :=
          integral_mono het_int_t.abs hdom_int hpt_et
      _ = (∫ x : ℝ, (w (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) +
          (1 / 2) * (∫ x : ℝ, wt (t, x) ^ 2) +
          (1 / 2) * (C_p + C_v) *
            (∫ x : ℝ, (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2) +
          (1 / 2) * C_p * (∫ x : ℝ, deriv (fun z ↦ u (t, z)) x ^ 2) +
          ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * (∫ x : ℝ, χ x) := by
          rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
            integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul]
      _ ≤ K_wU + (1 / 2) * K_wt + (1 / 2) * (C_p + C_v) * K_ref + (1 / 2) * C_p * K₁ +
          ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * (2 * R_s) := by
          rw [hχ_val]
          have h1 := (hKwU_bd t ht).2
          have h2 := mul_le_mul_of_nonneg_left (hKwt_bd t ht).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h3 := mul_le_mul_of_nonneg_left (hKref_bd t ht).2.1
            (show 0 ≤ (1 / 2) * (C_p + C_v) by positivity)
          have h4 := mul_le_mul_of_nonneg_left hux_int (show 0 ≤ (1 / 2) * C_p by positivity)
          linarith
  have hM_et_nn : 0 ≤ K_wU + (1 / 2) * K_wt + (1 / 2) * (C_p + C_v) * K_ref +
      (1 / 2) * C_p * K₁ +
      ((1 / 2) * (M_U' * B_s) ^ 2 + (1 / 2) * C_v * (M_V' * B_s) ^ 2) * (2 * R_s) := by
    positivity
  obtain ⟨hE_cont, hEt_int, hE_sub⟩ := integral_sub_eq_integral_time_deriv hT₁ he_cont het_cont
    hdt he_int (fun t ht ↦ (het_dom t ht).1) ⟨_, hM_et_nn, fun t ht ↦ (het_dom t ht).2⟩
  have hg_cont : Continuous g_ref :=
    (((hUp_c.pow 2).add (hVp_c.pow 2)).add hUp_c.abs).add hVp_c.abs
  have hg_supp : ∀ y, 1 ≤ |y| → g_ref y = 0 := fun y hy ↦ by
    dsimp only [g_ref]
    rw [deriv_transitionProfile_eq_zero_of_one_le_abs _ _ hy,
      deriv_transitionProfile_eq_zero_of_one_le_abs _ _ hy]
    norm_num
  have hIref_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, g_ref y :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ by dsimp only [g_ref]; positivity
  have hdiff_le : ∀ s ∈ Icc 0 T₁,
      (∫ x : ℝ, et (s, x)) ≤
        -(∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2) +
        A * (∫ x : ℝ, e (s, x)) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R) := by
    intro s hs
    have hF_zero : (∫ x : ℝ, deriv (fun y ↦ F (s, y)) x) = 0 :=
      MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
        (fun x ↦ (hF_diff s hs x).hasDerivAt) (hF_int s hs).2 (hF_int s hs).1
    have hg_int_eq := integral_comp_eulerianCoord_mul_volume hT₁ hc_s hv_cd hu_cd
      (fun r hr y ↦ (hv_bd r hr y).1) hu_bd hg_cont hg_supp hs
    have hL_int : Integrable (fun x ↦ et (s, x) - deriv (fun y ↦ F (s, y)) x) volume :=
      (het_dom s hs).1.sub (hF_int s hs).2
    have hR1_int : Integrable (fun x ↦ -(D_c * v (s, x) ^ D_p * f (s, x) ^ 2)) volume :=
      (hD_int s hs).neg
    have hR2_int : Integrable (fun x ↦ A * e (s, x)) volume := (he_int s hs).const_mul A
    have hR3_int : Integrable (fun x ↦ B * (g_ref (eulerianCoord v u (s, x)) * v (s, x))) volume :=
      hg_int_eq.1.const_mul B
    have hR12 : Integrable (fun x ↦ -(D_c * v (s, x) ^ D_p * f (s, x) ^ 2) + A * e (s, x))
        volume := hR1_int.add hR2_int
    have hR123 : Integrable (fun x ↦ -(D_c * v (s, x) ^ D_p * f (s, x) ^ 2) + A * e (s, x) +
        B * (g_ref (eulerianCoord v u (s, x)) * v (s, x))) volume := hR12.add hR3_int
    have hR_all : Integrable (fun x ↦ -(D_c * v (s, x) ^ D_p * f (s, x) ^ 2) + A * e (s, x) +
        B * (g_ref (eulerianCoord v u (s, x)) * v (s, x)) + R (s, x)) volume :=
      hR123.add (hR_int s hs).1
    have hmono := integral_mono hL_int hR_all (hpt s hs)
    rw [integral_sub (het_dom s hs).1 (hF_int s hs).2, hF_zero, sub_zero,
      integral_add hR123 (hR_int s hs).1, integral_add hR12 hR3_int, integral_add hR1_int hR2_int,
      integral_neg, integral_const_mul, integral_const_mul, hg_int_eq.2] at hmono
    linarith [(hR_int s hs).2]
  have hgron_hyp : ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, e (t, x)) + (∫ s in (0 : ℝ)..t, ∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2) ≤
        (∫ x : ℝ, e (0, x)) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R) * (t - 0) +
        A * ∫ s in (0 : ℝ)..t, ∫ x : ℝ, e (s, x) := by
    intro t ht
    have h1 := hE_sub t ht
    have hEt_i : IntervalIntegrable (fun s ↦ ∫ x : ℝ, et (s, x)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        ((hEt_int.mono_set (Icc_subset_Icc_right ht.2)).mono_set Ioc_subset_Icc_self)
    have hD_i : IntervalIntegrable (fun s ↦ ∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2)
        volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 (hD_cont.mono (Icc_subset_Icc_right ht.2))
    have hE_i : IntervalIntegrable (fun s ↦ ∫ x : ℝ, e (s, x)) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 (hE_cont.mono (Icc_subset_Icc_right ht.2))
    have hC_i : IntervalIntegrable (fun _ : ℝ ↦ B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R)
        volume 0 t := intervalIntegrable_const (μ := volume)
    have hD_neg : IntervalIntegrable (fun s ↦ -(∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2))
        volume 0 t := hD_i.neg
    have hE_mul : IntervalIntegrable (fun s ↦ A * (∫ x : ℝ, e (s, x))) volume 0 t :=
      hE_i.const_mul A
    have hDE : IntervalIntegrable (fun s ↦ -(∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2) +
        A * (∫ x : ℝ, e (s, x))) volume 0 t := hD_neg.add hE_mul
    have hDEC : IntervalIntegrable (fun s ↦ (-(∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2) +
        A * (∫ x : ℝ, e (s, x))) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R)) volume 0 t :=
      hDE.add hC_i
    have hmono := intervalIntegral.integral_mono_on ht.1 hEt_i hDEC
      (fun s hs ↦ hdiff_le s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_add hDE hC_i, intervalIntegral.integral_add hD_neg hE_mul,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - 0)] at hmono
    linarith
  have hD_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ ∫ x : ℝ, D_c * v (s, x) ^ D_p * f (s, x) ^ 2 := fun s hs ↦
    integral_nonneg fun x ↦ by
      have hv_p := Real.rpow_pos_of_pos (hv_pos s hs x) D_p
      positivity
  have hgron := integral_gronwall_with_dissipation hT₁.le hA (by positivity) hE_cont hD_cont
    hD_nn hgron_hyp
  intro t ht
  refine (hgron t ht).trans ?_
  have hE0_nn : 0 ≤ ∫ x : ℝ, e (0, x) := integral_nonneg fun x ↦
    add_nonneg (by positivity)
      (relativePotential_nonneg hγ (hv_pos 0 (left_mem_Icc.2 hT₁.le) x) (hV_pos (0, x)))
  have hfac1 : (∫ x : ℝ, e (0, x)) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R) * (T₁ - 0) ≤
      (∫ x : ℝ, e (0, x)) + (B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R) * T := by
    rw [sub_zero]
    have hm := mul_le_mul_of_nonneg_left hT₁_le (show 0 ≤ B * (∫ y in (-1 : ℝ)..1, g_ref y) + M_R by
      positivity)
    linarith
  have hfac2 : Real.exp (A * (t - 0)) ≤ Real.exp (A * T) := by
    rw [sub_zero]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT₁_le) hA)
  exact mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (by positivity)

/-- A continuous function supported in `[-R_s, R_s]` and bounded in absolute value by `C`
belongs to `L²(ℝ)`. -/
theorem memLp_two_of_support_Icc {R_s C : ℝ} {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hbd : ∀ x ∈ Icc (-R_s) R_s, |φ x| ≤ C)
    (hzero : ∀ x, x ∉ Icc (-R_s) R_s → φ x = 0) :
    MemLp φ 2 volume := by
  refine (memLp_indicator_const (μ := volume) 2
    (measurableSet_Icc (a := -R_s) (b := R_s)).nullMeasurableSet C
    (Or.inr measure_Icc_lt_top.ne)).mono'
    hφ.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (-R_s) R_s
  · rw [Set.indicator_of_mem hx]; exact hbd x hx
  · rw [Set.indicator_of_notMem hx, hzero x hx, abs_zero]

/-- Basic relative energy and viscous dissipation bound on a smooth admissible slab `[0, T₁] × ℝ`,
with constants depending only on `(γ, α, v_minus, u_minus, v_plus, u_plus, T)` and the initial
relative energy at `t = 0`. -/
theorem slab_basic_energy_bound
    {γ α v_minus u_minus v_plus u_plus T₁ T c_s C_s B_s M_U' M_V' : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ)
    (hv_m : 0 < v_minus) (hv_p : 0 < v_plus)
    (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ T) (hc_s : 0 < c_s)
    (hMU'_nn : 0 ≤ M_U') (hMU'_bd : ∀ y, |deriv (transitionProfile u_minus u_plus) y| ≤ M_U')
    (hMV'_nn : 0 ≤ M_V') (hMV'_bd : ∀ y, |deriv (transitionProfile v_minus v_plus) y| ≤ M_V')
    {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    (hM : ∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x,
      |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M ∧ |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M)
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    (hmom : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t +
        deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
      deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) x)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u) :
    let v_star : ℝ := min v_minus v_plus
    let v_max : ℝ := max v_minus v_plus
    let M_U : ℝ := max |u_minus| |u_plus|
    let K_θ : ℝ := ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ)
    let C_0 : ℝ := K_θ + 1
    let A₁ : ℝ := 2 * M_U' + 2 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
    let B₁ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + (1 / 2) * γ * C_0 + v_star ^ (-γ) + K_θ +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0)
    let g_ref : ℝ → ℝ := fun y ↦
      deriv (transitionProfile u_minus u_plus) y ^ 2 +
      deriv (transitionProfile v_minus v_plus) y ^ 2 +
      |deriv (transitionProfile u_minus u_plus) y| +
      |deriv (transitionProfile v_minus v_plus) y|
    let e₁ : ℝ × ℝ → ℝ := fun q ↦
      (1 / 2) * (u q - eulerianRefVel u_minus u_plus v u q) ^ 2 +
      relativePotential γ (v q) (eulerianRefVol v_minus v_plus v u q)
    ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, e₁ (t, x)) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2 ≤
        ((∫ x : ℝ, e₁ (0, x)) + B₁ * (∫ y in (-1 : ℝ)..1, g_ref y) * T) *
          Real.exp (A₁ * T) := by
  intro v_star v_max M_U K_θ C_0 A₁ B₁ g_ref e₁
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hvs_pos : 0 < v_star := lt_min hv_m hv_p
  have hvmax_pos : 0 < v_max := lt_of_lt_of_le hvs_pos (min_le_max)
  have hMU_nn : 0 ≤ M_U := le_trans (abs_nonneg _) (le_max_left _ _)
  have hKθ_nn : 0 ≤ K_θ := by positivity
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; linarith
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  have hV_mem : ∀ q, eulerianRefVol v_minus v_plus v u q ∈ Icc v_star v_max := fun q ↦
    transitionProfile_mem_Icc v_minus v_plus (eulerianCoord v u q)
  have hV_pos : ∀ q, 0 < eulerianRefVol v_minus v_plus v u q := fun q ↦
    lt_of_lt_of_le hvs_pos (hV_mem q).1
  have hU_bd : ∀ q, |eulerianRefVel u_minus u_plus v u q| ≤ M_U := fun q ↦
    abs_transitionProfile_le u_minus u_plus (eulerianCoord v u q)
  have hB_nn : 0 ≤ B_s := (abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  have hCs_pos : 0 < C_s := lt_of_lt_of_le hc_s ((hv_bd 0 (left_mem_Icc.2 hT₁.le) 0).1.trans
    (hv_bd 0 (left_mem_Icc.2 hT₁.le) 0).2)
  let a_min : ℝ := min c_s v_star
  have hamin_pos : 0 < a_min := lt_min hc_s hvs_pos
  let wt : ℝ × ℝ → ℝ := fun q ↦
    γ * v q ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (q.1, y)) q.2 -
    γ * (α + 1) * v q ^ (-α - 2) * iteratedDeriv 1 (fun y ↦ v (q.1, y)) q.2 *
      iteratedDeriv 1 (fun y ↦ u (q.1, y)) q.2 +
    γ * v q ^ (-γ - 1) * iteratedDeriv 1 (fun y ↦ v (q.1, y)) q.2
  have hwt_cd : ContDiffOn ℝ ∞ wt (Icc 0 T₁ ×ˢ univ) := by
    have hv1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
    have hu1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
    have hu2 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 2
    have hr1 := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-α - 1)
    have hr2 := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-α - 2)
    have hr3 := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-γ - 1)
    exact (((contDiffOn_const.mul hr1).mul hu2).sub
      (((contDiffOn_const.mul hr2).mul hv1).mul hu1)).add ((contDiffOn_const.mul hr3).mul hv1)
  have hflux_hd : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y -
        v (t, y) ^ (-γ)) (wt (t, x)) x := by
    intro t ht x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
      (hv_sl.differentiable (by simp) x).hasDerivAt
    have hdu : HasDerivAt (fun y ↦ deriv (fun z ↦ u (t, z)) y)
        (iteratedDeriv 2 (fun y ↦ u (t, y)) x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.1 hu_sl).2.differentiable (by simp) x).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1))
        (γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -α - 1)
      simpa only [Function.comp_def] using (hr.comp x hdv).const_mul γ
    have hd2 : HasDerivAt (fun y ↦ v (t, y) ^ (-γ))
        ((-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -γ)
      simpa only [Function.comp_def] using hr.comp x hdv
    refine ((hd1.fun_mul hdu).fun_sub hd2).congr_deriv ?_
    dsimp only [wt]
    rw [iteratedDeriv_one, iteratedDeriv_one, show (-α - 1 - 1 : ℝ) = -α - 2 by ring]
    ring
  have hwt_eq : ∀ t ∈ Icc 0 T₁, ∀ x, wt (t, x) = derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t := by
    intro t ht x
    have hm := hmom t ht x
    have hvisc : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) =
        fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
      ext y; rw [polytropicViscosity_div_self γ α (hv_pos t ht y)]
    have hpress : (fun y ↦ polytropicPressure γ (v (t, y))) = fun y ↦ v (t, y) ^ (-γ) := by
      ext y; exact polytropicPressure_apply γ (v (t, y))
    rw [hvisc, hpress] at hm
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hd1 : DifferentiableAt ℝ
        (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x :=
      ((contDiff_const.mul (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')).mul
        (contDiff_infty_iff_deriv.1 hu_sl).2).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y ↦ v (t, y) ^ (-γ)) x :=
      (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne').differentiable (by simp) x
    have hsub := deriv_fun_sub hd1 hd2
    rw [(hflux_hd t ht x).deriv] at hsub
    linarith
  have hdt_u : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ u (s, x)) (wt (t, x)) (Icc 0 T₁) t :=
    fun t ht x ↦ by
      rw [hwt_eq t ht x]
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 0 t ht x
  obtain ⟨K_ref, hKref_nn, hKref_bd⟩ :=
    slab_eulerian_ref_memLp hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hu_bd hadm
  obtain ⟨⟨K_ut, hKut_nn, hKut_bd⟩, ⟨K_utx, hKutx_nn, hKutx_bd⟩⟩ :=
    slab_ut_and_utx_l2 hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hM hmom hadm
  have hwt_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ wt (t, x)) 2 volume ∧ (∫ x : ℝ, wt (t, x) ^ 2) ≤ K := by
    refine ⟨K_ut, hKut_nn, fun t ht ↦ ?_⟩
    have heq : ∀ x, wt (t, x) = derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t := hwt_eq t ht
    simp_rw [heq]
    exact hKut_bd t ht
  have huU_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K :=
    ⟨K_ref, hKref_nn, fun t ht ↦ ⟨(hKref_bd t ht).2.2.1, (hKref_bd t ht).2.2.2.1⟩⟩
  let G : ℝ × ℝ → ℝ := fun q ↦
    γ * v q ^ (-α - 1) * deriv (fun z ↦ u (q.1, z)) q.2 +
      (eulerianRefVol v_minus v_plus v u q ^ (-γ) - v q ^ (-γ))
  let F : ℝ × ℝ → ℝ := fun q ↦ (u q - eulerianRefVel u_minus u_plus v u q) * G q
  have hF_hd : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivAt (fun y ↦ F (t, y))
        ((deriv (fun z ↦ u (t, z)) x -
            deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * v (t, x)) *
          G (t, x) +
          (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
              (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))))
        x := by
    intro t ht x
    have hy_x : HasDerivAt (fun y ↦ eulerianCoord v u (t, y)) (v (t, x)) x :=
      hasDerivAt_eulerianCoord_space hv_cd ht x
    have hU_x : HasDerivAt (fun y ↦ eulerianRefVel u_minus u_plus v u (t, y))
        (deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * v (t, x)) x := by
      have hd := ((contDiff_transitionProfile u_minus u_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVel_apply] using hd.comp x hy_x
    have hV_x : HasDerivAt (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y))
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x)) x := by
      have hd := ((contDiff_transitionProfile v_minus v_plus).differentiable (by simp)
        (eulerianCoord v u (t, x))).hasDerivAt
      simpa only [Function.comp_def, eulerianRefVol_apply] using hd.comp x hy_x
    have hu_x : HasDerivAt (fun y ↦ u (t, y)) (deriv (fun z ↦ u (t, z)) x) x :=
      ((contDiff_snd_slice_slab hu_cd ht).differentiable (by simp) x).hasDerivAt
    have hVpow_x : HasDerivAt (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y) ^ (-γ))
        ((-γ) * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hV_pos (t, x)).ne') (p := -γ)
      simpa only [Function.comp_def] using hr.comp x hV_x
    have hG_x : HasDerivAt (fun y ↦ G (t, y))
        (wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x))) x := by
      have hcomb := (hflux_hd t ht x).fun_add hVpow_x
      have heq : (fun y ↦ G (t, y)) =
          fun y ↦ (γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y - v (t, y) ^ (-γ)) +
            eulerianRefVol v_minus v_plus v u (t, y) ^ (-γ) := by
        ext y; dsimp only [G]; ring
      rw [heq]
      exact hcomb.congr_deriv (by ring)
    exact (hu_x.fun_sub hU_x).fun_mul hG_x
  obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 1 le_rfl
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM 1
  let R_s : ℝ := (T₁ * B_s + 2) / c_s
  have hF_int : ∀ t ∈ Icc 0 T₁,
      Integrable (fun x ↦ F (t, x)) volume ∧
      Integrable (fun x ↦ deriv (fun y ↦ F (t, y)) x) volume := by
    intro t ht
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hy_sl : Continuous (fun x ↦ eulerianCoord v u (t, x)) :=
      (continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hy_bd := eulerianCoord_ge_two_and_le_neg_two hT₁ hc_s hv_cd hu_cd
      (fun s hs y ↦ (hv_bd s hs y).1) hu_bd ht
    have hhy2 : ∀ x, x ∉ Icc (-R_s) R_s → 1 < |eulerianCoord v u (t, x)| := fun x hx ↦ by
      rcases not_and_or.1 hx with h1 | h2
      · push Not at h1
        exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
          (le_abs.2 (Or.inr (by linarith [hy_bd.2 x h1.le])))
      · push Not at h2
        exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
          (le_abs.2 (Or.inl (hy_bd.1 x h2.le)))
    have hG_l2 : MemLp (fun x ↦ G (t, x)) 2 volume := by
      have h1 : MemLp (fun x ↦ γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) x) 2 volume := by
        have hcont : Continuous (fun x ↦ γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) x) :=
          (continuous_const.mul (hv_sl.continuous.rpow_const fun x ↦
            Or.inl (hv_pos t ht x).ne')).mul ((contDiff_infty_iff_deriv.1 hu_sl).2).continuous
        refine (((hK₁_bd t ht).2.1).norm.const_mul (γ * c_s ^ (-α - 1))).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ_pos,
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _), Real.norm_eq_abs, iteratedDeriv_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)) hγ_pos.le)
          (abs_nonneg _)
      have h2 : MemLp (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) -
          v (t, x) ^ (-γ)) 2 volume := by
        have hV_c : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x)) :=
          (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
        have hcont : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) -
            v (t, x) ^ (-γ)) :=
          (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').sub
            (hv_sl.continuous.rpow_const fun x ↦ Or.inl (hv_pos t ht x).ne')
        refine (((hKref_bd t ht).1).norm.const_mul (γ * a_min ^ (-γ - 1))).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
        simpa only [polytropicPressure_apply] using
          abs_polytropicPressure_sub_le_of_ge hγ_pos hamin_pos
            ((min_le_left _ _).trans (hv_bd t ht x).1)
            ((min_le_right _ _).trans (hV_mem (t, x)).1)
      exact h1.add h2
    have hUp_v_l2 : MemLp (fun x ↦ deriv (transitionProfile u_minus u_plus)
        (eulerianCoord v u (t, x)) * v (t, x)) 2 volume :=
      memLp_two_of_support_Icc (R_s := R_s) (C := M_U' * C_s)
        ((((contDiff_infty_iff_deriv.1
          (contDiff_transitionProfile u_minus u_plus)).2).continuous.comp
            hy_sl).mul hv_sl.continuous)
        (fun x _ ↦ by
          rw [abs_mul, abs_of_pos (hv_pos t ht x)]
          exact mul_le_mul (hMU'_bd _) (hv_bd t ht x).2 (hv_pos t ht x).le hMU'_nn)
        (fun x hx ↦ by
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ (hhy2 x hx), zero_mul])
    have hVp_v_l2 : MemLp (fun x ↦ γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
        (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * v (t, x)))
        2 volume := by
      have hV_c : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x)) :=
        (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
      refine memLp_two_of_support_Icc (R_s := R_s) (C := γ * v_star ^ (-γ - 1) * (M_V' * C_s))
        ((continuous_const.mul (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne')).mul
          ((((contDiff_infty_iff_deriv.1
            (contDiff_transitionProfile v_minus v_plus)).2).continuous.comp
              hy_sl).mul hv_sl.continuous))
        (fun x _ ↦ by
          have hvx_p : 0 < v (t, x) := hv_pos t ht x
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos,
            abs_of_pos (Real.rpow_pos_of_pos (hV_pos (t, x)) _), abs_of_pos hvx_p]
          have h1 : γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) ≤
              γ * v_star ^ (-γ - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hvs_pos (hV_mem (t, x)).1 (by linarith)) hγ_pos.le
          have h2 : |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))| *
              v (t, x) ≤ M_V' * C_s :=
            mul_le_mul (hMV'_bd _) (hv_bd t ht x).2 hvx_p.le hMV'_nn
          exact mul_le_mul h1 h2 (by positivity) (by positivity))
        (fun x hx ↦ by
          rw [deriv_transitionProfile_eq_zero_of_one_lt_abs _ _ (hhy2 x hx), zero_mul, mul_zero])
    have huU_t : MemLp (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume :=
      (hKref_bd t ht).2.2.1
    have hux_t : MemLp (fun x ↦ deriv (fun z ↦ u (t, z)) x) 2 volume := by
      simpa only [iteratedDeriv_one] using (hK₁_bd t ht).2.1
    have hwt_t : MemLp (fun x ↦ wt (t, x)) 2 volume := by
      have heq : (fun x ↦ wt (t, x)) = fun x ↦ derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t := by
        ext x; exact hwt_eq t ht x
      rw [heq]; exact (hKut_bd t ht).1
    refine ⟨huU_t.integrable_mul hG_l2, ?_⟩
    have hderiv_eq : (fun x ↦ deriv (fun y ↦ F (t, y)) x) =
        fun x ↦ (deriv (fun z ↦ u (t, z)) x -
            deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) * v (t, x)) *
          G (t, x) +
          (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
            (wt (t, x) - γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
              (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) *
                v (t, x))) := by
      ext x; exact (hF_hd t ht x).deriv
    rw [hderiv_eq]
    exact ((hux_t.sub hUp_v_l2).integrable_mul hG_l2).add
      (huU_t.integrable_mul (hwt_t.sub hVp_v_l2))
  have hD_cont : ContinuousOn (fun t ↦ ∫ x : ℝ,
      (1 / 2) * γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) x ^ 2) (Icc 0 T₁) := by
    have hf_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u (q.1, z)) q.2)
        (Icc 0 T₁ ×ˢ univ) := by
      have h := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
      simpa only [iteratedDeriv_one] using h
    exact continuousOn_integral_rpow_mul_sq hT₁ hc_s hv_cd hf_cd hv_bd
      (fun t ht x ↦ by
        rw [hmass t ht x, ← iteratedDeriv_one]; exact (hM₁_bd t ht x).2)
      (fun t ht x ↦ by
        rw [← iteratedDeriv_one]; exact (hM₁_bd t ht x).2)
      (fun t ht ↦ by
        have h1 : MemLp (fun x ↦ deriv (fun z ↦ u (t, z)) x) 2 volume := by
          simpa only [iteratedDeriv_one] using (hK₁_bd t ht).2.1
        refine ⟨h1, ?_⟩
        have h2 := (integral_mono (hK₁_bd t ht).2.1.integrable_sq
          ((hK₁_bd t ht).1.integrable_sq.add (hK₁_bd t ht).2.1.integrable_sq)
          fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans (hK₁_bd t ht).2.2
        simpa only [iteratedDeriv_one] using h2)
      hKutx_bd
  have hD_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦
      (1 / 2) * γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) x ^ 2) volume := fun t ht ↦ by
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hcont : Continuous (fun x ↦ (1 / 2) * γ * v (t, x) ^ (-α - 1) *
        deriv (fun z ↦ u (t, z)) x ^ 2) :=
      (continuous_const.mul (hv_sl.continuous.rpow_const fun x ↦
        Or.inl (hv_pos t ht x).ne')).mul (((contDiff_infty_iff_deriv.1 hu_sl).2).continuous.pow 2)
    have hux_sq : Integrable (fun x ↦ deriv (fun z ↦ u (t, z)) x ^ 2) volume := by
      simpa only [iteratedDeriv_one] using (hK₁_bd t ht).2.1.integrable_sq
    refine (hux_sq.const_mul ((1 / 2) * γ * c_s ^ (-α - 1))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hvx_p := Real.rpow_pos_of_pos (hv_pos t ht x) (-α - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)) (by positivity))
      (sq_nonneg _)
  have hpt : ∀ t ∈ Icc 0 T₁, ∀ x,
      ((u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) *
          (wt (t, x) - deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) *
            u (t, x)) +
        (eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) - v (t, x) ^ (-γ)) *
          deriv (fun z ↦ u (t, z)) x -
        γ * eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ - 1) *
          (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) *
          (deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) * u (t, x))) -
      deriv (fun y ↦ F (t, y)) x ≤
      -((1 / 2) * γ * v (t, x) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) x ^ 2) +
      A₁ * ((1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
      B₁ * ((deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x)) ^ 2 +
        deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x)) ^ 2 +
        |deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x))| +
        |deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))|) * v (t, x)) +
      0 := by
    intro t ht x
    rw [(hF_hd t ht x).deriv, add_zero]
    have hpowQ := rpow_one_sub_le_relativePotential_add_mul hγ hvs_pos (hv_pos t ht x)
      (hV_mem (t, x)).1
    have hbp := basic_energy_pointwise hγ hα hαγ hvs_pos (hv_pos t ht x) (hV_mem (t, x)).1
      (hV_mem (t, x)).2 (hU_bd (t, x)) (hMU'_bd (eulerianCoord v u (t, x)))
      (hMV'_bd (eulerianCoord v u (t, x)))
      (relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x))) hpowQ
      (u := u (t, x)) (ux := deriv (fun z ↦ u (t, z)) x)
    set vx := v (t, x)
    set ux := u (t, x)
    set u_x := deriv (fun z ↦ u (t, z)) x
    set Vx := eulerianRefVol v_minus v_plus v u (t, x)
    set Ux := eulerianRefVel u_minus u_plus v u (t, x)
    set Up := deriv (transitionProfile u_minus u_plus) (eulerianCoord v u (t, x))
    set Vp := deriv (transitionProfile v_minus v_plus) (eulerianCoord v u (t, x))
    set wtx := wt (t, x)
    set r1 := vx ^ (-α - 1)
    set r2 := vx ^ (-γ)
    set r3 := Vx ^ (-γ)
    set r4 := Vx ^ (-γ - 1)
    have hlhs_eq :
        ((ux - Ux) * (wtx - Up * ux) + (r3 - r2) * u_x - γ * r4 * (vx - Vx) * (Vp * ux)) -
        ((u_x - Up * vx) * (γ * r1 * u_x + (r3 - r2)) +
          (ux - Ux) * (wtx - γ * r4 * (Vp * vx))) =
        -(ux - Ux) * (Up * ux) - γ * r4 * (vx - Vx) * (Vp * ux) - γ * r1 * u_x ^ 2 +
          γ * r1 * (Up * vx) * u_x + (Up * vx) * (r3 - r2) + γ * r4 * (ux - Ux) * (Vp * vx) := by
      ring
    change ((ux - Ux) * (wtx - Up * ux) + (r3 - r2) * u_x - γ * r4 * (vx - Vx) * (Vp * ux)) -
        ((u_x - Up * vx) * (γ * r1 * u_x + (r3 - r2)) +
          (ux - Ux) * (wtx - γ * r4 * (Vp * vx))) ≤ _
    rw [hlhs_eq]
    dsimp only [A₁, B₁, C_0, K_θ]
    simpa only [neg_mul] using hbp
  have hmain := slab_energy_gronwall_of_flux (D_c := (1 / 2) * γ) (D_p := -α - 1)
    (A := A₁) (B := B₁) (M_R := 0) (w := u) (wt := wt) (F := F)
    (f := fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) (R := fun _ ↦ (0 : ℝ))
    hγ hα hv_m hv_p hT₁ hT₁_le hc_s
    (show 0 ≤ (1 / 2) * γ by positivity) hA₁_nn hB₁_nn le_rfl
    hv_cd hu_cd hu_cd hwt_cd hv_bd hu_bd hmass hadm hdt_u huU_l2 hwt_l2
    (fun t ht x ↦ (hF_hd t ht x).differentiableAt) hF_int hD_cont hD_int
    (fun _ _ ↦ ⟨integrable_zero _ _ _, by simp⟩) hpt
  simpa only [add_zero] using hmain

end EntropyClosure

end CompressibleNavierStokes
