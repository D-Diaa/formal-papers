module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Grunsky Coefficients, Bivariate Expansion, and Symmetry

This module defines the Grunsky coefficients $\omega_{p, q}(f)$ ($p, q \in \mathbb{N}$) of a
holomorphic function $f$ via the bivariate Taylor expansion of
$\log((f(t) - f(z)) / (t - z)) = \sum_{p,q=0}^\infty \omega_{p,q} t^p z^q$ around $(0, 0)$,
establishes unconditional convergence on a polydisc around $(0, 0)$, proves Grunsky symmetry
$\omega_{p, q}(f) = \omega_{q, p}(f)$, and derives vanishing for odd univalent functions when
$p + q$ is odd.

## Main declarations

* `Complex.schlichtGrunskyCoeff`: Grunsky coefficients $\omega_{p, q}(f)$ defined via iterated
  derivatives of $\log(\mathrm{dslope}\,f\,t\,z)$ at $(0, 0)$.
* `Complex.schlichtGrunskyCoeff_def`: definitional formula for `Complex.schlichtGrunskyCoeff`.
* `Complex.schlichtGrunskyCoeff_zero_zero`, `Complex.schlichtGrunskyCoeff_id`: base-case
  evaluations $\omega_{0, 0}(f) = 0$ and $\omega_{p, q}(\mathrm{id}) = 0$.
* `Complex.hasSum_log_dslope_schlichtGrunskyCoeff`: convergent bivariate Taylor series of
  $\log(\mathrm{dslope}\,f\,t\,z)$ on a polydisc around $(0, 0)$.
* `Complex.schlichtGrunskyCoeff_symm`: Grunsky symmetry $\omega_{p, q}(f) = \omega_{q, p}(f)$.
* `Complex.schlichtGrunskyCoeff_eq_zero_of_odd_add`: odd-function vanishing for odd $p + q$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Grunsky coefficients, bivariate analyticity, and symmetry -/

/-- The `(p, q)`-th Grunsky coefficient $\omega_{p, q}(f)$ of $f : \mathbb{C} \to \mathbb{C}$,
extracted from the bivariate Taylor expansion of $\log((f(t) - f(z)) / (t - z))$ at $(0, 0)$. -/
noncomputable def schlichtGrunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  iteratedDeriv p (fun t : ℂ ↦
    iteratedDeriv q (fun z : ℂ ↦ Complex.log (dslope f t z)) 0) 0 /
      ((p.factorial : ℂ) * (q.factorial : ℂ))

/-- Definitional formula for `Complex.schlichtGrunskyCoeff`. -/
theorem schlichtGrunskyCoeff_def (f : ℂ → ℂ) (p q : ℕ) :
    schlichtGrunskyCoeff f p q =
      iteratedDeriv p (fun t : ℂ ↦
        iteratedDeriv q (fun z : ℂ ↦ Complex.log (dslope f t z)) 0) 0 /
          ((p.factorial : ℂ) * (q.factorial : ℂ)) := by
  rw [schlichtGrunskyCoeff]

/-- For every normalized univalent map $f \in \mathcal{S}$, $\omega_{0, 0}(f) = 0$. -/
theorem schlichtGrunskyCoeff_zero_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    schlichtGrunskyCoeff f 0 0 = 0 := by
  simp [schlichtGrunskyCoeff_def, dslope_same, hf.deriv_zero]

/-- All Grunsky coefficients of the identity map `id : ℂ → ℂ` vanish. -/
theorem schlichtGrunskyCoeff_id (p q : ℕ) : schlichtGrunskyCoeff id p q = 0 := by
  have hid : ∀ t z : ℂ, dslope (id : ℂ → ℂ) t z = 1 := fun t z ↦ by
    rcases eq_or_ne z t with rfl | hne
    · simp [dslope_same]
    · simp [dslope_of_ne _ hne, slope_def_field, sub_ne_zero.mpr hne]
  simp [schlichtGrunskyCoeff_def, hid]

private lemma dslope_comm (f : ℂ → ℂ) (t z : ℂ) : dslope f t z = dslope f z t := by
  rcases eq_or_ne z t with rfl | hne
  · rfl
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_def_field, slope_def_field]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]

private lemma dslope_eq_circleIntegral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) r) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    dslope f t z = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, r), ((ζ - t) * (ζ - z))⁻¹ * f ζ := by
  have hd_cl : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
    hf.mono (Metric.closedBall_subset_ball hr1)
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball 0 r) :=
    (hd_cl.mono closure_ball_subset_closedBall).diffContOnCl
  have hf_ci : CircleIntegrable f 0 r :=
    ((hd_cl.continuousOn).mono sphere_subset_closedBall).circleIntegrable hr0.le
  rcases eq_or_ne z t with hzt | hne
  · subst hzt
    rw [dslope_same]
    have hz_not : z ∉ sphere (0 : ℂ) |r| := by
      rw [abs_of_pos hr0, mem_sphere_iff_norm, sub_zero]
      exact (mem_ball_zero_iff.mp hz).ne
    have hd := hasDerivAt_circleIntegral_sub_inv_smul hf_ci hz_not
    have hconst : (fun w : ℂ ↦ ∮ ζ in C(0, r), (ζ - w)⁻¹ • f ζ) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (2 * Real.pi * Complex.I : ℂ) • f w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hdiff_cl.circleIntegral_sub_inv_smul hw
    have hd_f : HasDerivAt (fun w : ℂ ↦ (2 * Real.pi * Complex.I : ℂ) • f w)
        ((2 * Real.pi * Complex.I : ℂ) * deriv f z) z := by
      have hf_at := hf.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball hr1.le hz))
      simpa [smul_eq_mul] using hf_at.hasDerivAt.const_mul (2 * Real.pi * Complex.I : ℂ)
    have hderiv_eq := (hd.congr_of_eventuallyEq hconst.symm).unique hd_f
    have hinv_sq : (∮ ζ in C(0, r), (ζ - z) ^ (-2 : ℤ) • f ζ) =
        ∮ ζ in C(0, r), ((ζ - z) * (ζ - z))⁻¹ * f ζ := by
      refine circleIntegral.integral_congr hr0.le fun ζ _ ↦ ?_
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, sq, smul_eq_mul]
    rw [← hinv_sq, hderiv_eq, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hc_z := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
    have hc_t := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ht
    have hsub : (∮ ζ in C(0, r), (ζ - z)⁻¹ • f ζ) - (∮ ζ in C(0, r), (ζ - t)⁻¹ • f ζ) =
        (z - t) * ∮ ζ in C(0, r), ((ζ - t) * (ζ - z))⁻¹ * f ζ := by
      have hinv_cont : ∀ w ∈ Metric.ball (0 : ℂ) r,
          ContinuousOn (fun ζ : ℂ ↦ (ζ - w)⁻¹) (sphere (0 : ℂ) r) := fun w hw ↦ by
        refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hζ
        exact sub_ne_zero.mpr (fun heq ↦ (mem_ball_zero_iff.mp hw).ne (heq ▸ hζ))
      have hi_z : CircleIntegrable (fun ζ ↦ (ζ - z)⁻¹ • f ζ) 0 r :=
        ((hinv_cont z hz).smul
          ((hd_cl.continuousOn).mono sphere_subset_closedBall)).circleIntegrable hr0.le
      have hi_t : CircleIntegrable (fun ζ ↦ (ζ - t)⁻¹ • f ζ) 0 r :=
        ((hinv_cont t ht).smul
          ((hd_cl.continuousOn).mono sphere_subset_closedBall)).circleIntegrable hr0.le
      rw [← circleIntegral.integral_sub hi_z hi_t, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hr0.le fun ζ hζ ↦ ?_
      rw [mem_sphere_zero_iff_norm] at hζ
      have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun heq ↦ (mem_ball_zero_iff.mp hz).ne (heq ▸ hζ)
      have hζt : ζ - t ≠ 0 := sub_ne_zero.mpr fun heq ↦ (mem_ball_zero_iff.mp ht).ne (heq ▸ hζ)
      simp only [smul_eq_mul]
      field_simp [hζz, hζt]
      ring
    have hdiff_val : f z - f t = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((z - t) * ∮ ζ in C(0, r), ((ζ - t) * (ζ - z))⁻¹ * f ζ) := by
      simp only [smul_eq_mul] at hc_z hc_t hsub
      rw [← hsub, ← hc_z, ← hc_t]
      ring
    rw [hdiff_val]
    field_simp [hne]

private lemma dslope_continuousOn_ball_prod {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ dslope f p.1 p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  intro p₀ ⟨ht₀, hz₀⟩
  let t₀ := p₀.1
  let z₀ := p₀.2
  let r : ℝ := (max ‖t₀‖ ‖z₀‖ + 1) / 2
  have hmax : max ‖t₀‖ ‖z₀‖ < 1 := max_lt (mem_ball_zero_iff.mp ht₀) (mem_ball_zero_iff.mp hz₀)
  have hr0 : 0 < r := by
    have hnn : 0 ≤ max ‖t₀‖ ‖z₀‖ := le_max_of_le_left (norm_nonneg t₀)
    change 0 < (max ‖t₀‖ ‖z₀‖ + 1) / 2
    linarith
  have hr1 : r < 1 := by
    change (max ‖t₀‖ ‖z₀‖ + 1) / 2 < 1
    linarith
  have htr : t₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    have hm : ‖t₀‖ ≤ max ‖t₀‖ ‖z₀‖ := le_max_left _ _
    change ‖t₀‖ < (max ‖t₀‖ ‖z₀‖ + 1) / 2
    linarith
  have hzr : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    have hm : ‖z₀‖ ≤ max ‖t₀‖ ‖z₀‖ := le_max_right _ _
    change ‖z₀‖ < (max ‖t₀‖ ‖z₀‖ + 1) / 2
    linarith
  let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r
  let F : U → ℝ → ℂ := fun p θ ↦
    (circleMap 0 r θ * Complex.I) *
      (((circleMap 0 r θ - p.1.1) * (circleMap 0 r θ - p.1.2))⁻¹ * f (circleMap 0 r θ))
  have hcont_F : Continuous (fun q : U × ℝ ↦ F q.1 q.2) := by
    refine Continuous.mul ?_ (Continuous.mul (Continuous.inv₀ ?_ ?_) ?_)
    · exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    · have hc1 : Continuous (fun q : U × ℝ ↦ circleMap 0 r q.2 - q.1.1.1) :=
        ((continuous_circleMap 0 r).comp continuous_snd).sub
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
      have hc2 : Continuous (fun q : U × ℝ ↦ circleMap 0 r q.2 - q.1.1.2) :=
        ((continuous_circleMap 0 r).comp continuous_snd).sub
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      exact hc1.mul hc2
    · rintro ⟨⟨⟨t, z⟩, ht, hz⟩, θ⟩
      have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
      have hnt : circleMap 0 r θ - t ≠ 0 := sub_ne_zero.mpr fun h ↦
        (mem_ball_zero_iff.mp ht).ne (h ▸ hnorm)
      have hnz : circleMap 0 r θ - z ≠ 0 := sub_ne_zero.mpr fun h ↦
        (mem_ball_zero_iff.mp hz).ne (h ▸ hnorm)
      exact mul_ne_zero hnt hnz
    · refine ((hf.continuousOn.mono (Metric.closedBall_subset_ball hr1)).comp_continuous
        ((continuous_circleMap 0 r).comp continuous_snd)) fun q ↦ ?_
      simp [norm_circleMap_zero, abs_of_pos hr0]
  have hcont_int : Continuous (fun p : U ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F p θ) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_F 0 (2 * Real.pi))
  have hca_U : ContinuousAt (fun p : U ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F p θ)
      ⟨p₀, htr, hzr⟩ :=
    hcont_int.continuousAt
  have hca_prod : ContinuousAt (fun p : ℂ × ℂ ↦ dslope f p.1 p.2) p₀ := by
    have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
    have hmap := hca_U.tendsto
    have hmemU : U ∈ 𝓝 p₀ := hU_open.mem_nhds ⟨htr, hzr⟩
    rw [Metric.continuousAt_iff] at hca_U ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := hca_U ε hε
    obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.mp hmemU
    refine ⟨min δ δ', lt_min hδ hδ', fun {p} hp ↦ ?_⟩
    have hpU : p ∈ U := hδ'_sub (lt_of_lt_of_le hp (min_le_right _ _))
    have hpδ : dist (⟨p, hpU⟩ : U) ⟨p₀, htr, hzr⟩ < δ :=
      lt_of_lt_of_le hp (min_le_left _ _)
    have hval := hδ_prop hpδ
    have heq_p : dslope f p.1 p.2 = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F ⟨p, hpU⟩ θ := by
      rw [dslope_eq_circleIntegral hf hr0 hr1 hpU.1 hpU.2]
      congr 1
      simp only [circleIntegral, F, deriv_circleMap, smul_eq_mul]
    have heq_p₀ : dslope f p₀.1 p₀.2 = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F ⟨p₀, htr, hzr⟩ θ := by
      rw [dslope_eq_circleIntegral hf hr0 hr1 htr hzr]
      congr 1
      simp only [circleIntegral, F, deriv_circleMap, smul_eq_mul, t₀, z₀]
    rwa [heq_p, heq_p₀]
  exact hca_prod.continuousWithinAt

private lemma mem_slitPlane_of_mem_ball_one_fourth {w : ℂ}
    (hw : w ∈ Metric.ball (1 : ℂ) (1 / 4)) : w ∈ Complex.slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have h1 : ‖1 - w‖ < 1 / 4 := by
    rw [norm_sub_rev]
    exact mem_ball_iff_norm.mp hw
  have hre := (re_le_norm (1 - w)).trans_lt h1
  simp only [sub_re, one_re] at hre
  linarith

private lemma continuousOn_log_dslope_closedBall {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      (∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        dslope f t z ∈ Metric.ball (1 : ℂ) (1 / 4)) ∧
      ContinuousOn (fun u : Fin 2 → ℂ ↦ Complex.log (dslope f (u 0) (u 1)))
        (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) R) := by
  have hcont := dslope_continuousOn_ball_prod hf.differentiableOn
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 :=
    ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
  have hca : ContinuousAt (fun p : ℂ × ℂ ↦ dslope f p.1 p.2) (0, 0) :=
    hcont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds h00)
  have hmem : (fun p : ℂ × ℂ ↦ dslope f p.1 p.2) ⁻¹' Metric.ball (1 : ℂ) (1 / 4) ∈
      𝓝 ((0 : ℂ), (0 : ℂ)) :=
    hca.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [dslope_same, hf.deriv_zero]))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨u, hu, v, hv, huv⟩ := hmem
  obtain ⟨r₁, hr₁, hr₁u⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r₂, hr₂, hr₂v⟩ := Metric.mem_nhds_iff.mp hv
  let R : ℝ := min (1 / 2) (min (r₁ / 2) (r₂ / 2))
  have hR0 : 0 < R := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
  have hR1 : R < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hball : ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      dslope f t z ∈ Metric.ball (1 : ℂ) (1 / 4) := fun t ht z hz ↦ by
    have ht1 : t ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.mp ht).trans_lt
        ((min_le_right _ _).trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)))
    have hz2 : z ∈ Metric.ball (0 : ℂ) r₂ := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt
        ((min_le_right _ _).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)))
    exact huv (Set.mk_mem_prod (hr₁u ht1) (hr₂v hz2))
  refine ⟨R, hR0, hR1, hball, ?_⟩
  have hcomp : ContinuousOn (fun u : Fin 2 → ℂ ↦ dslope f (u 0) (u 1))
      (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) R) := by
    have hmap : Continuous (fun u : Fin 2 → ℂ ↦ (u 0, u 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    refine hcont.comp hmap.continuousOn fun u hu ↦ ?_
    exact ⟨Metric.closedBall_subset_ball hR1 (hu 0 trivial),
      Metric.closedBall_subset_ball hR1 (hu 1 trivial)⟩
  refine ContinuousOn.comp (fun w hw ↦ (analyticAt_clog hw).continuousAt.continuousWithinAt)
    hcomp fun u hu ↦
    mem_slitPlane_of_mem_ball_one_fourth (hball (u 0) (hu 0 trivial) (u 1) (hu 1 trivial))

private lemma differentiableAt_log_dslope_update {f : ℂ → ℂ} (hf : IsSchlicht f)
    {R : ℝ} (hR1 : R < 1)
    (hball : ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      dslope f t z ∈ Metric.ball (1 : ℂ) (1 / 4))
    {u : Fin 2 → ℂ} (hu : u ∈ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) R)
    (i : Fin 2) (hui : u i ∈ Metric.ball (0 : ℂ) R) :
    DifferentiableAt ℂ (fun x ↦ Complex.log (dslope f (Function.update u i x 0)
      (Function.update u i x 1))) (u i) := by
  have hd_ds : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ dslope f t z) (Metric.ball 0 1) := fun t ht ↦
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ht)).mpr hf.differentiableOn
  fin_cases i
  · have hu1 : u 1 ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 (hu 1 trivial)
    have hds_at : DifferentiableAt ℂ (fun x ↦ dslope f x (u 1)) (u 0) := by
      have hcomm : (fun x ↦ dslope f x (u 1)) = (fun x ↦ dslope f (u 1) x) := by
        ext x; exact dslope_comm f x (u 1)
      rw [hcomm]
      exact (hd_ds (u 1) hu1).differentiableAt
        (isOpen_ball.mem_nhds (Metric.ball_subset_ball hR1.le hui))
    have hslit := mem_slitPlane_of_mem_ball_one_fourth
      (hball (u 0) (hu 0 trivial) (u 1) (hu 1 trivial))
    have hlog : DifferentiableAt ℂ (fun x ↦ Complex.log (dslope f x (u 1))) (u 0) := by
      convert (analyticAt_clog hslit).differentiableAt.comp (u 0) hds_at
      rfl
    simpa [Function.update] using hlog
  · have hu0 : u 0 ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 (hu 0 trivial)
    have hds_at : DifferentiableAt ℂ (fun x ↦ dslope f (u 0) x) (u 1) :=
      (hd_ds (u 0) hu0).differentiableAt
        (isOpen_ball.mem_nhds (Metric.ball_subset_ball hR1.le hui))
    have hslit := mem_slitPlane_of_mem_ball_one_fourth
      (hball (u 0) (hu 0 trivial) (u 1) (hu 1 trivial))
    have hlog : DifferentiableAt ℂ (fun x ↦ Complex.log (dslope f (u 0) x)) (u 1) := by
      convert (analyticAt_clog hslit).differentiableAt.comp (u 1) hds_at
      rfl
    simpa [Function.update] using hlog

private lemma iteratedDeriv_comp_ofReal_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ g ((R : ℂ) * w)) 0 = (R : ℂ) ^ n * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd isOpen_ball
    have hd_ev : deriv (fun w : ℂ ↦ g ((R : ℂ) * w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ (R : ℂ) * deriv g ((R : ℂ) * w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      have hRw : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
      have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds hRw)).hasDerivAt
      have hmul : HasDerivAt (fun x : ℂ ↦ (R : ℂ) * x) (R : ℂ) w := by
        simpa using (hasDerivAt_id' w).const_mul (R : ℂ)
      exact ((hdg.comp w hmul).deriv).trans (mul_comm _ _)
    have hderiv_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 R) :=
      fun z hz ↦ (hg_an z hz).deriv.differentiableAt.differentiableWithinAt
    rw [iteratedDeriv_succ', hd_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hderiv_diff, ← iteratedDeriv_succ']
    ring

private lemma summable_bivar_of_bound {a : ℕ → ℕ → ℂ} {M R : ℝ} (hR : 0 < R)
    (ha : ∀ p q : ℕ, ‖a p q‖ ≤ M * R⁻¹ ^ (p + q))
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) R) (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable (fun α : ℕ × ℕ ↦ ‖a α.1 α.2 * t ^ α.1 * z ^ α.2‖) := by
  have h1 : Summable (fun p : ℕ ↦ (‖t‖ / R) ^ p) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr (mem_ball_zero_iff.mp ht))
  have h2 : Summable (fun q : ℕ ↦ (‖z‖ / R) ^ q) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr (mem_ball_zero_iff.mp hz))
  have hprod : Summable (fun α : ℕ × ℕ ↦ max M 0 * ((‖t‖ / R) ^ α.1 * (‖z‖ / R) ^ α.2)) :=
    (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (max M 0)
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨p, q⟩ ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    ‖a p q‖ * ‖t‖ ^ p * ‖z‖ ^ q
        ≤ (M * R⁻¹ ^ (p + q)) * ‖t‖ ^ p * ‖z‖ ^ q := by
          gcongr; exact ha p q
    _ ≤ (max M 0 * R⁻¹ ^ (p + q)) * ‖t‖ ^ p * ‖z‖ ^ q := by
          gcongr; exact le_max_left _ _
    _ = max M 0 * ((‖t‖ / R) ^ p * (‖z‖ / R) ^ q) := by
          rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
          ring

private lemma hasSum_ofScalars_ball_radius {a : ℕ → ℂ} {M R : ℝ} (hR : 0 < R)
    (ha : ∀ p : ℕ, ‖a p‖ ≤ M * R⁻¹ ^ p) :
    (R.toNNReal : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hρR : (ρ : ℝ) < R := by
    have : (ρ : ℝ≥0∞) < (R.toNNReal : ℝ≥0∞) := hρ
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal R hR.le] at this
    exact this
  refine FormalMultilinearSeries.le_radius_of_bound _ (max M 0) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hpow : (R⁻¹ * (ρ : ℝ)) ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hρR.le)
  calc
    ‖a n‖ * (ρ : ℝ) ^ n ≤ (M * R⁻¹ ^ n) * (ρ : ℝ) ^ n := by gcongr; exact ha n
    _ ≤ (max M 0 * R⁻¹ ^ n) * (ρ : ℝ) ^ n := by gcongr; exact le_max_left _ _
    _ = max M 0 * (R⁻¹ * (ρ : ℝ)) ^ n := by rw [mul_pow]; ring
    _ ≤ max M 0 * 1 := by gcongr
    _ = max M 0 := mul_one _

private lemma bivar_hasSum_coeff_eq {H : ℂ → ℂ → ℂ} {a : ℕ → ℕ → ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hdiff_t : ∀ t ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun z ↦ H t z) (Metric.ball 0 R))
    (ha : ∀ p q : ℕ, ‖a p q‖ ≤ M * R⁻¹ ^ (p + q))
    (hsum : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun α : ℕ × ℕ ↦ a α.1 α.2 * t ^ α.1 * z ^ α.2) (H t z)) (p q : ℕ) :
    iteratedDeriv p (fun t : ℂ ↦ iteratedDeriv q (fun z : ℂ ↦ H t z) 0) 0 /
        ((p.factorial : ℂ) * (q.factorial : ℂ)) = a p q := by
  have hq_fun : ∀ t ∈ Metric.ball (0 : ℂ) R,
      iteratedDeriv q (fun z ↦ H t z) 0 / (q.factorial : ℂ) = ∑' p' : ℕ, a p' q * t ^ p' := by
    intro t ht
    let g : ℂ → ℂ := fun w ↦ H t ((R : ℂ) * w)
    have hball : ∀ w ∈ Metric.ball (0 : ℂ) 1, (R : ℂ) * w ∈ Metric.ball (0 : ℂ) R := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
    have hg_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun q' : ℕ ↦ ((∑' p' : ℕ, a p' q' * t ^ p') * (R : ℂ) ^ q') * w ^ q') (g w) := by
      intro w hw
      have hRw := hball w hw
      have hs := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hsum t ht ((R : ℂ) * w) hRw)
      have hs_abs : Summable (fun α : ℕ × ℕ ↦ a α.2 α.1 * t ^ α.2 * ((R : ℂ) * w) ^ α.1) :=
        (summable_bivar_of_bound hR ha ht hRw).prod_symm.of_norm
      have hs_fib := hs.prod_fiberwise fun q' ↦ (hs_abs.prod_factor q').hasSum
      refine hs_fib.congr_fun fun q' ↦ ?_
      dsimp only
      symm
      calc (∑' p' : ℕ, a p' q' * t ^ p' * ((R : ℂ) * w) ^ q')
          = (∑' p' : ℕ, a p' q' * t ^ p') * ((R : ℂ) * w) ^ q' := tsum_mul_right
        _ = ((∑' p' : ℕ, a p' q' * t ^ p') * (R : ℂ) ^ q') * w ^ q' := by rw [mul_pow]; ring
    have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hg_sum q
    have hg_diff : DifferentiableOn ℂ (fun z ↦ H t z) (Metric.ball 0 R) := hdiff_t t ht
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_comp_ofReal_zero hR hg_diff q] at hcoeff
    have hR0 : (R : ℂ) ^ q ≠ 0 := pow_ne_zero q (ofReal_ne_zero.mpr hR.ne')
    have h1 : (R : ℂ) ^ q * (iteratedDeriv q (fun z ↦ H t z) 0 / (q.factorial : ℂ)) =
        (R : ℂ) ^ q * ∑' p' : ℕ, a p' q * t ^ p' := by
      rw [mul_div_assoc', hcoeff]; ring
    exact mul_left_cancel₀ hR0 h1
  let F : ℂ → ℂ := fun t ↦ ∑' p' : ℕ, a p' q * t ^ p'
  let ser := FormalMultilinearSeries.ofScalars ℂ (fun p' ↦ a p' q)
  have hrad : (R.toNNReal : ℝ≥0∞) ≤ ser.radius := by
    refine hasSum_ofScalars_ball_radius (M := M * R⁻¹ ^ q) hR fun p' ↦ ?_
    rw [mul_assoc, ← pow_add, add_comm q p']
    exact ha p' q
  have hR_pos_enn : (0 : ℝ≥0∞) < R.toNNReal :=
    ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hR)
  have hfp : HasFPowerSeriesOnBall F ser 0 R.toNNReal := by
    refine ((ser.hasFPowerSeriesOnBall (hR_pos_enn.trans_le hrad)).mono hR_pos_enn hrad).congr
      fun t _ ↦ ?_
    change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun p' ↦ a p' q) t =
      ∑' p' : ℕ, a p' q * t ^ p'
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 R) := by
    have ha_on := hfp.analyticOnNhd
    rw [Metric.eball_coe, Real.coe_toNNReal R hR.le] at ha_on
    exact ha_on.differentiableOn
  have hev : (fun t : ℂ ↦ iteratedDeriv q (fun z ↦ H t z) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ (q.factorial : ℂ) * F t := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with t ht
    have hq_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    exact (div_eq_iff hq_ne).mp (hq_fun t ht) |>.trans (mul_comm _ _)
  rw [hev.iteratedDeriv_eq p, iteratedDeriv_const_mul_field]
  have hF_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun p' : ℕ ↦ (a p' q * (R : ℂ) ^ p') * w ^ p') (F ((R : ℂ) * w)) := by
    intro w hw
    have hRw : (R : ℂ) * w ∈ Metric.eball (0 : ℂ) R.toNNReal := by
      rw [Metric.eball_coe, Real.coe_toNNReal R hR.le, mem_ball_zero_iff, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
    have hs := hfp.hasSum hRw
    rw [zero_add] at hs
    refine hs.congr_fun fun p' ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
    ring
  have hp_coeff := taylorCoeffZero_eq_of_hasSum_on_ball hF_sum p
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_comp_ofReal_zero hR hF_diff p] at hp_coeff
  have hR0 : (R : ℂ) ^ p ≠ 0 := pow_ne_zero p (ofReal_ne_zero.mpr hR.ne')
  have hF_deriv : iteratedDeriv p F 0 / (p.factorial : ℂ) = a p q := by
    have h1 : (R : ℂ) ^ p * (iteratedDeriv p F 0 / (p.factorial : ℂ)) =
        (R : ℂ) ^ p * a p q := by
      rw [mul_div_assoc', hp_coeff]; ring
    exact mul_left_cancel₀ hR0 h1
  have hq_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [mul_div_assoc, div_mul_eq_div_div, mul_comm (q.factorial : ℂ) _,
    div_mul_cancel₀ _ hq_ne, hF_deriv]

/-- **Bivariate Grunsky expansion:** for every $f \in \mathcal{S}$, there exists $R \in (0, 1]$
such that $\log(\mathrm{dslope}\,f\,t\,z) = \sum_{(p, q) \in \mathbb{N}^2} \omega_{p, q}(f)
t^p z^q$ converges unconditionally on $B(0, R) \times B(0, R)$. -/
theorem hasSum_log_dslope_schlichtGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
        dslope f t z ∈ Metric.ball (1 : ℂ) (1 / 4)) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun α : ℕ × ℕ ↦ schlichtGrunskyCoeff f α.1 α.2 * t ^ α.1 * z ^ α.2)
          (Complex.log (dslope f t z)) := by
  obtain ⟨R, hR0, hR1, hball, hcont⟩ := continuousOn_log_dslope_closedBall hf
  let F : (Fin 2 → ℂ) → ℂ := fun u ↦ Complex.log (dslope f (u 0) (u 1))
  let Rvec : Fin 2 → ℝ := fun _ ↦ R
  let cCoeff : ℕ → ℕ → ℂ := fun p q ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 •
      ∯ ζ in T((0 : Fin 2 → ℂ), Rvec),
        (∏ i : Fin 2, (ζ i - 0) ^ ((if i = 0 then p else q) + 1))⁻¹ • F ζ
  have hcompact : IsCompact (Set.univ.pi fun i : Fin 2 ↦ sphere (0 : ℂ) (Rvec i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere 0 R
  have hF_torus : ContinuousOn F (Set.univ.pi fun i : Fin 2 ↦ sphere (0 : ℂ) (Rvec i)) :=
    hcont.mono (Set.pi_mono fun _ _ ↦ sphere_subset_closedBall)
  have hnonempty : (Set.univ.pi fun i : Fin 2 ↦ sphere (0 : ℂ) (Rvec i)).Nonempty :=
    ⟨fun _ ↦ (R : ℂ), fun i _ ↦ by simp [Rvec, abs_of_pos hR0]⟩
  obtain ⟨ζ₀, -, hM⟩ := hcompact.exists_isMaxOn hnonempty hF_torus.norm
  let M : ℝ := ‖F ζ₀‖
  have hbd_c : ∀ p q : ℕ, ‖cCoeff p q‖ ≤ M * R⁻¹ ^ (p + q) := fun p q ↦ by
    have hnorm := TauCeti.norm_torusIntegral_cauchyCoeff_le (f := F) (c := 0) (R := Rvec) (M := M)
      (fun _ ↦ hR0) (fun ζ hζ ↦ hM hζ) (fun i ↦ if i = 0 then p else q)
    simpa [cCoeff, Rvec, Fin.prod_univ_two, pow_add] using hnorm
  have hsum_c : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun α : ℕ × ℕ ↦ cCoeff α.1 α.2 * t ^ α.1 * z ^ α.2) (Complex.log (dslope f t z)) := by
    intro t ht z hz
    let w : Fin 2 → ℂ := ![t, z]
    have hw : ∀ i : Fin 2, ‖w i‖ < Rvec i := fun i ↦ by
      fin_cases i
      · exact mem_ball_zero_iff.mp ht
      · exact mem_ball_zero_iff.mp hz
    have htorus := hcont.hasSum_torusIntegral_cauchyCoeff
      (fun u hu i hui ↦ differentiableAt_log_dslope_update hf hR1 hball hu i hui) hw
    have hw0 : ((0 : Fin 2 → ℂ) + w) 0 = t := by simp [w]
    have hw1 : ((0 : Fin 2 → ℂ) + w) 1 = z := by simp [w]
    change HasSum _ (Complex.log (dslope f ((0 + w) 0) ((0 + w) 1))) at htorus
    rw [hw0, hw1] at htorus
    let heqv : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
      ⟨fun α ↦ (α 0, α 1), fun pq i ↦ if i = 0 then pq.1 else pq.2,
        fun α ↦ by ext i; fin_cases i <;> rfl, fun ⟨p, q⟩ ↦ rfl⟩
    have htorus' := heqv.symm.hasSum_iff.mpr htorus
    refine htorus'.congr_fun fun ⟨p, q⟩ ↦ ?_
    have hp0 : heqv.symm (p, q) 0 = p := rfl
    have hp1 : heqv.symm (p, q) 1 = q := rfl
    simp only [Function.comp_apply, Fin.prod_univ_two, hp0, hp1, ↓reduceIte, Fin.isValue,
      one_ne_zero, sub_zero, smul_eq_mul, cCoeff, F, w, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0fun : (0 : Fin 2 → ℂ) = fun _ ↦ 0 := rfl
    have hRfun : Rvec = fun _ ↦ R := rfl
    rw [h0fun, hRfun]
    ring
  have hdiff_t : ∀ t ∈ Metric.ball (0 : ℂ) R,
      DifferentiableOn ℂ (fun z ↦ Complex.log (dslope f t z)) (Metric.ball 0 R) := by
    intro t ht z hz
    let u : Fin 2 → ℂ := ![t, z]
    have hu : u ∈ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) R := fun i _ ↦ by
      fin_cases i
      · exact ball_subset_closedBall ht
      · exact ball_subset_closedBall hz
    have hd := differentiableAt_log_dslope_update hf hR1 hball hu 1 (by simpa [u] using hz)
    have hfun : (fun x ↦ Complex.log (dslope f (Function.update u 1 x 0)
        (Function.update u 1 x 1))) = fun x ↦ Complex.log (dslope f t x) := by
      ext x; simp [u]
    rw [hfun] at hd
    exact hd.differentiableWithinAt
  have heq_coeff : ∀ p q : ℕ, cCoeff p q = schlichtGrunskyCoeff f p q := fun p q ↦ by
    rw [schlichtGrunskyCoeff_def]
    exact (bivar_hasSum_coeff_eq hR0 hdiff_t hbd_c hsum_c p q).symm
  refine ⟨R, hR0, hR1.le, fun t ht z hz ↦ hball t (ball_subset_closedBall ht) z
    (ball_subset_closedBall hz), fun t ht z hz ↦ ?_⟩
  exact (hsum_c t ht z hz).congr_fun fun ⟨p, q⟩ ↦ by rw [heq_coeff p q]

/-- **Grunsky symmetry:** for every $f \in \mathcal{S}$ and $p, q \in \mathbb{N}$,
$\omega_{p, q}(f) = \omega_{q, p}(f)$. -/
theorem schlichtGrunskyCoeff_symm {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ) :
    schlichtGrunskyCoeff f p q = schlichtGrunskyCoeff f q p := by
  obtain ⟨R, hR0, hR1, hball, hsum⟩ := hasSum_log_dslope_schlichtGrunskyCoeff hf
  have hR_half : 0 < R / 2 := half_pos hR0
  have hsum_half : ∀ t ∈ Metric.ball (0 : ℂ) (R / 2), ∀ z ∈ Metric.ball (0 : ℂ) (R / 2),
      HasSum (fun α : ℕ × ℕ ↦ schlichtGrunskyCoeff f α.1 α.2 * t ^ α.1 * z ^ α.2)
        (Complex.log (dslope f t z)) := fun t ht z hz ↦
    hsum t (Metric.ball_subset_ball (half_le_self hR0.le) ht)
      z (Metric.ball_subset_ball (half_le_self hR0.le) hz)
  have hsum_swap : ∀ t ∈ Metric.ball (0 : ℂ) (R / 2), ∀ z ∈ Metric.ball (0 : ℂ) (R / 2),
      HasSum (fun α : ℕ × ℕ ↦ schlichtGrunskyCoeff f α.2 α.1 * t ^ α.1 * z ^ α.2)
        (Complex.log (dslope f t z)) := fun t ht z hz ↦ by
    have hs := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hsum_half z hz t ht)
    rw [dslope_comm f z t] at hs
    refine hs.congr_fun fun ⟨a, b⟩ ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_prodComm, Prod.fst_swap, Prod.snd_swap]
    ring
  have hbd : ∃ C : ℝ, ∀ a b : ℕ, ‖schlichtGrunskyCoeff f a b‖ ≤ C * (R / 2)⁻¹ ^ (a + b) := by
    have hR2_mem : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_half.le]
      exact half_lt_self hR0
    have hs := (hsum ((R / 2 : ℝ) : ℂ) hR2_mem ((R / 2 : ℝ) : ℂ) hR2_mem).summable
    have hlim : Tendsto (fun α : ℕ × ℕ ↦
        ‖schlichtGrunskyCoeff f α.1 α.2 * ((R / 2 : ℝ) : ℂ) ^ α.1 *
          ((R / 2 : ℝ) : ℂ) ^ α.2‖) cofinite (𝓝 0) := by
      simpa [norm_zero] using hs.tendsto_cofinite_zero.norm
    have hfin : {α : ℕ × ℕ | 1 ≤ ‖schlichtGrunskyCoeff f α.1 α.2 * ((R / 2 : ℝ) : ℂ) ^ α.1 *
        ((R / 2 : ℝ) : ℂ) ^ α.2‖}.Finite := by
      have hev := Filter.eventually_cofinite.mp ((Metric.tendsto_nhds.mp hlim) 1 one_pos)
      refine hev.subset fun α hα ↦ ?_
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), not_lt] using hα
    let C : ℝ := 1 + ∑ α ∈ hfin.toFinset,
      ‖schlichtGrunskyCoeff f α.1 α.2 * ((R / 2 : ℝ) : ℂ) ^ α.1 * ((R / 2 : ℝ) : ℂ) ^ α.2‖
    refine ⟨C, fun a b ↦ ?_⟩
    have hmem : ‖schlichtGrunskyCoeff f a b * ((R / 2 : ℝ) : ℂ) ^ a * ((R / 2 : ℝ) : ℂ) ^ b‖ ≤
        C := by
      by_cases hab : (a, b) ∈ hfin.toFinset
      · have hsingle := Finset.single_le_sum (s := hfin.toFinset)
          (f := fun α : ℕ × ℕ ↦ ‖schlichtGrunskyCoeff f α.1 α.2 * ((R / 2 : ℝ) : ℂ) ^ α.1 *
            ((R / 2 : ℝ) : ℂ) ^ α.2‖) (fun _ _ ↦ norm_nonneg _) hab
        dsimp [C]; linarith
      · have hlt1 : ‖schlichtGrunskyCoeff f a b * ((R / 2 : ℝ) : ℂ) ^ a *
            ((R / 2 : ℝ) : ℂ) ^ b‖ < 1 := by
          by_contra hge
          push Not at hge
          exact hab (hfin.mem_toFinset.mpr hge)
        have hsum_nn : 0 ≤ ∑ α ∈ hfin.toFinset,
            ‖schlichtGrunskyCoeff f α.1 α.2 * ((R / 2 : ℝ) : ℂ) ^ α.1 *
              ((R / 2 : ℝ) : ℂ) ^ α.2‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp [C]; linarith
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR_half.le] at hmem
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR_half _), pow_add, ← mul_assoc]
    exact hmem
  obtain ⟨C, hbd⟩ := hbd
  have hbd_swap : ∀ a b : ℕ, ‖schlichtGrunskyCoeff f b a‖ ≤ C * (R / 2)⁻¹ ^ (a + b) :=
    fun a b ↦ by rw [add_comm a b]; exact hbd b a
  have hdiff_t : ∀ t ∈ Metric.ball (0 : ℂ) (R / 2),
      DifferentiableOn ℂ (fun z ↦ Complex.log (dslope f t z)) (Metric.ball 0 (R / 2)) := by
    intro t ht z hz
    have ht1 : t ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball ((half_le_self hR0.le).trans hR1) ht
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball ((half_le_self hR0.le).trans hR1) hz
    have hds := ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ht1)).mpr
      hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds hz1)
    have hslit := mem_slitPlane_of_mem_ball_one_fourth
      (hball t (Metric.ball_subset_ball (half_le_self hR0.le) ht)
        z (Metric.ball_subset_ball (half_le_self hR0.le) hz))
    have hlog : DifferentiableAt ℂ (fun x ↦ Complex.log (dslope f t x)) z := by
      convert (analyticAt_clog hslit).differentiableAt.comp z hds
      rfl
    exact hlog.differentiableWithinAt
  have h1 := bivar_hasSum_coeff_eq hR_half hdiff_t hbd_swap hsum_swap p q
  rw [← schlichtGrunskyCoeff_def] at h1
  exact h1

/-- **Odd-function vanishing:** if $h \in \mathcal{S}$ is odd on `Metric.ball (0 : ℂ) 1` and
$p + q$ is odd, then $\omega_{p, q}(h) = 0$. -/
theorem schlichtGrunskyCoeff_eq_zero_of_odd_add {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z) {p q : ℕ} (hpq : Odd (p + q)) :
    schlichtGrunskyCoeff h p q = 0 := by
  have hd_odd : ∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope h (-t) (-z) = dslope h t z := by
    intro t ht z hz
    rcases eq_or_ne z t with rfl | hne
    · rw [dslope_same, dslope_same]
      have hd_ev : (fun w : ℂ ↦ -h (-w)) =ᶠ[𝓝 z] h := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [hodd w hw, neg_neg]
      have hd1 : HasDerivAt (fun w : ℂ ↦ -h (-w)) (deriv h (-z)) z := by
        have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
        have hdz := (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hnz)).hasDerivAt
        have hcomp := (hdz.comp z (hasDerivAt_neg z)).neg
        convert hcomp using 1
        · rfl
        · ring
      exact (hd1.congr_of_eventuallyEq hd_ev.symm).deriv.symm.trans
        (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.deriv
    · have hne' : -z ≠ -t := fun h0 ↦ hne (neg_inj.mp h0)
      rw [dslope_of_ne _ hne', dslope_of_ne _ hne, slope_def_field, slope_def_field,
        hodd z hz, hodd t ht]
      have hne'' : -z + t ≠ 0 := by
        intro h0; exact hne (by linear_combination -h0)
      have hsub : z - t ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hne'', hsub]
      ring
  obtain ⟨R, hR0, hR1, _, _⟩ := hasSum_log_dslope_schlichtGrunskyCoeff hh
  have hev_t : (fun t : ℂ ↦ iteratedDeriv q (fun z ↦ Complex.log (dslope h (-t) z)) 0) =ᶠ[𝓝 0]
      fun t : ℂ ↦ (-1 : ℂ) ^ q *
        iteratedDeriv q (fun z ↦ Complex.log (dslope h t z)) 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR0)] with t ht
    have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 ht
    have hev_z : (fun z : ℂ ↦ Complex.log (dslope h (-t) z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ Complex.log (dslope h t (-z)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR0)] with z hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 hz
      have hnz1 : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz1
      have hd_eq := hd_odd t ht1 (-z) hnz1
      rw [neg_neg] at hd_eq
      rw [hd_eq]
    rw [hev_z.iteratedDeriv_eq q, iteratedDeriv_comp_neg q (fun z ↦ Complex.log (dslope h t z)) 0,
      neg_zero, smul_eq_mul]
  have hneg : schlichtGrunskyCoeff h p q = (-1 : ℂ) ^ (p + q) * schlichtGrunskyCoeff h p q := by
    calc
      schlichtGrunskyCoeff h p q
          = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * schlichtGrunskyCoeff h p q) := by
              rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : ℂ) ^ p * (iteratedDeriv p (fun t ↦
            iteratedDeriv q (fun z ↦ Complex.log (dslope h (-t) z)) 0) 0 /
            ((p.factorial : ℂ) * (q.factorial : ℂ))) := by
              congr 1
              rw [schlichtGrunskyCoeff_def, iteratedDeriv_comp_neg p
                (fun t ↦ iteratedDeriv q (fun z ↦ Complex.log (dslope h t z)) 0) 0,
                neg_zero, smul_eq_mul, mul_div_assoc]
      _ = (-1 : ℂ) ^ p * (iteratedDeriv p (fun t ↦ (-1 : ℂ) ^ q *
            iteratedDeriv q (fun z ↦ Complex.log (dslope h t z)) 0) 0 /
            ((p.factorial : ℂ) * (q.factorial : ℂ))) := by
              rw [hev_t.iteratedDeriv_eq p]
      _ = (-1 : ℂ) ^ (p + q) * schlichtGrunskyCoeff h p q := by
              rw [iteratedDeriv_const_mul_field, mul_div_assoc, schlichtGrunskyCoeff_def,
                pow_add]
              ring
  rw [hpq.neg_one_pow, neg_one_mul] at hneg
  have h2 : (2 : ℂ) * schlichtGrunskyCoeff h p q = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end Complex
