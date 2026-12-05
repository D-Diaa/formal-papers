module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalLocalization.EvenOrder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# General-Order $W^{K,1}$ Spherical Zonal Kernel Localization

Constructs a fixed smooth compactly supported mollifier `stdBump` from
`TauCeti.exists_contDiff_plateau`, proves the $W^{K+1,1}$ and $W^{K-1,1}$ approximation
estimates for the mollified cutoff `η_ε` (`ε = 1 / (N * θ)`), and establishes the uniform
$W^{K,1}$ spherical zonal kernel bound `Polynomial.abs_tsum_sphereZonalPoly_le` for EVERY sphere
dimension `1 ≤ d` and EVERY regularity order `1 ≤ K` (even and odd).

## Main declarations

* `Polynomial.abs_tsum_sphereZonalPoly_le`: uniform $W^{K,1}$ localized zonal kernel bound for all
  `1 ≤ d` and `1 ≤ K`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff Nat Topology

namespace Polynomial

section GeneralOrderLocalization

private lemma contDiff_succ_of_contDiff_iteratedDeriv :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ n f → ContDiff ℝ 1 (iteratedDeriv n f) →
      ContDiff ℝ ((n + 1 : ℕ)) f
  | 0, f, _, hf1 => by simpa using hf1
  | n + 1, f, hf, hf1 => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf ⊢
    exact ⟨hf.1, fun h ↦ by simp at h, contDiff_succ_of_contDiff_iteratedDeriv n (deriv f) hf.2.2
      (by simpa [iteratedDeriv_succ'] using hf1)⟩

private noncomputable def stdBumpData :
    {ρ : ℝ → ℝ // ContDiff ℝ ∞ ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      (∀ y ∉ Set.Ioo (-1 : ℝ) 1, ρ y = 0) ∧ (∫ y in (-1 : ℝ)..1, ρ y = 1)} := by
  classical
  have hex := TauCeti.exists_contDiff_plateau (a := -1) (b := 1) (δ := 1 / 2) (by norm_num)
  have hψ := hex.choose_spec
  let I : ℝ := ∫ y in (-1 : ℝ)..1, hex.choose y
  have hI : 1 ≤ I := by simpa [I] using hψ.2.2.2.2.2
  have hIpos : 0 < I := lt_of_lt_of_le zero_lt_one hI
  refine ⟨fun y ↦ hex.choose y / I, hψ.1.div_const I, fun y ↦ div_nonneg (hψ.2.1 y) hIpos.le,
    fun y hy ↦ by dsimp only; rw [hψ.2.2.2.1 y hy, zero_div], ?_⟩
  rw [intervalIntegral.integral_div, div_self hIpos.ne']

private def stdBump : ℝ → ℝ := stdBumpData.1

private lemma stdBump_contDiff : ContDiff ℝ ∞ stdBump := stdBumpData.2.1

private lemma stdBump_nonneg : ∀ y, 0 ≤ stdBump y := stdBumpData.2.2.1

private lemma stdBump_eq_zero_of_notMem : ∀ y ∉ Set.Ioo (-1 : ℝ) 1, stdBump y = 0 :=
  stdBumpData.2.2.2.1

private lemma stdBump_integral : ∫ y in (-1 : ℝ)..1, stdBump y = 1 := stdBumpData.2.2.2.2

private lemma deriv_stdBump_eq_zero_of_notMem {y : ℝ} (hy : y ∉ Set.Ioo (-1 : ℝ) 1) :
    deriv stdBump y = 0 := by
  have hmin : IsLocalMin stdBump y := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [stdBump_eq_zero_of_notMem y hy]
    exact stdBump_nonneg w
  exact hmin.deriv_eq_zero

private def bumpMollify (ε : ℝ) (η : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, η (u - ε * y) * stdBump y

private lemma bumpMollify_eq_zero_of_le {δ ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ / 2)
    {η : ℝ → ℝ} (hη₀ : ∀ t ≤ δ, η t = 0) {u : ℝ} (hu : u ≤ δ / 2) :
    bumpMollify ε η u = 0 := by
  dsimp only [bumpMollify]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
  have harg : u - ε * y ≤ δ := by
    have : -(ε * y) ≤ ε := by nlinarith [hy.1, hε]
    linarith
  rw [hη₀ _ harg, zero_mul]

private lemma bumpMollify_eq_zero_of_ge {δ B ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ / 2)
    {η : ℝ → ℝ} (hηB : ∀ t ≥ B, η t = 0) {u : ℝ} (hu : u ≥ B + δ / 2) :
    bumpMollify ε η u = 0 := by
  dsimp only [bumpMollify]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
  have harg : B ≤ u - ε * y := by
    have : ε * y ≤ ε := by nlinarith [hy.2, hε]
    linarith
  rw [hηB _ harg, zero_mul]

private lemma iteratedDeriv_bumpMollify {K : ℕ} {ε : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ K η) :
    ContDiff ℝ K (bumpMollify ε η) ∧ ∀ β ≤ K, ∀ u : ℝ,
      iteratedDeriv β (bumpMollify ε η) u =
        ∫ y in (-1 : ℝ)..1, iteratedDeriv β η (u - ε * y) * stdBump y := by
  have hρK : ContDiff ℝ K stdBump := stdBump_contDiff.of_le (by simp)
  have hcd : ContDiff ℝ K (bumpMollify ε η) :=
    ((hη.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))).mul
      (hρK.comp contDiff_snd)).parametric_intervalIntegral
  refine ⟨hcd, ?_⟩
  intro β hβ
  induction β with
  | zero => intro u; rfl
  | succ β ih =>
    intro u
    have ih' := fun v ↦ ih (by omega) v
    have hdiff_β : Differentiable ℝ (iteratedDeriv β η) :=
      hη.differentiable_iteratedDeriv β (by exact_mod_cast (by omega : β < K))
    have hcont_β : Continuous (iteratedDeriv β η) :=
      hη.continuous_iteratedDeriv β (by exact_mod_cast (by omega : β ≤ K))
    have hcont_β1 : Continuous (iteratedDeriv (β + 1) η) :=
      hη.continuous_iteratedDeriv (β + 1) (by exact_mod_cast hβ)
    let F : ℝ → ℝ → ℝ := fun v y ↦ iteratedDeriv β η (v - ε * y) * stdBump y
    let F' : ℝ → ℝ → ℝ := fun v y ↦ iteratedDeriv (β + 1) η (v - ε * y) * stdBump y
    have hρ_cont : Continuous stdBump := stdBump_contDiff.continuous
    have hF_cont : ∀ v, Continuous (F v) := fun v ↦
      (hcont_β.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul hρ_cont
    have hF'_cont : Continuous (Function.uncurry F') :=
      (hcont_β1.comp (continuous_fst.sub (continuous_const.mul continuous_snd))).mul
        (hρ_cont.comp continuous_snd)
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall u 1).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hF'_cont.continuousOn
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := u) (s := Metric.ball u 1) (bound := fun _ ↦ M)
      (a := -1) (b := 1) (μ := volume) (Metric.ball_mem_nhds u one_pos)
      (Filter.Eventually.of_forall fun v ↦ (hF_cont v).aestronglyMeasurable)
      ((hF_cont u).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y hy v hv ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        exact hM (v, y) ⟨Metric.ball_subset_closedBall hv, ⟨hy.1.le, hy.2⟩⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun y _ v _ ↦ by
        have h1 : HasDerivAt (fun w ↦ iteratedDeriv β η (w - ε * y))
            (iteratedDeriv (β + 1) η (v - ε * y)) v := by
          have hc := (hdiff_β (v - ε * y)).hasDerivAt.comp v ((hasDerivAt_id v).sub_const (ε * y))
          simpa only [Function.comp_def, id_eq, mul_one, ← iteratedDeriv_succ] using hc
        exact h1.mul_const (stdBump y))
    rw [iteratedDeriv_succ, show iteratedDeriv β (bumpMollify ε η) = fun v ↦ ∫ y in (-1 : ℝ)..1,
      F v y from _root_.funext ih', hderiv.2.deriv]

private lemma contDiff_succ_bumpMollify {K : ℕ} {δ B ε : ℝ} (hδB : δ < B) (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : ContDiff ℝ K η) (hη₀ : ∀ t ≤ δ, η t = 0) (hηB : ∀ t ≥ B, η t = 0) :
    ContDiff ℝ ((K + 1 : ℕ)) (bumpMollify ε η) ∧ ∀ u : ℝ,
      iteratedDeriv (K + 1) (bumpMollify ε η) u =
        ∫ y in (-1 : ℝ)..1, iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y) := by
  obtain ⟨hcdK, hK_eq⟩ := iteratedDeriv_bumpMollify (ε := ε) hη
  have hK_cont : Continuous (iteratedDeriv K η) := hη.continuous_iteratedDeriv K le_rfl
  let a₀ : ℝ := δ - 1
  let b₀ : ℝ := B + 1
  have hab₀ : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; linarith
  have hK_supp : Function.support (iteratedDeriv K η) ⊆ Set.Ioc a₀ b₀ := by
    intro z hz
    by_contra hnz
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnz
    have hev : η =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      rcases hnz with hza | hzb
      · exact Filter.eventually_of_mem (Iio_mem_nhds (by dsimp only [a₀] at hza; linarith : z < δ))
          fun w hw ↦ hη₀ w (le_of_lt hw)
      · exact Filter.eventually_of_mem (Ioi_mem_nhds (by dsimp only [b₀] at hzb; linarith : B < z))
          fun w hw ↦ hηB w (le_of_lt hw)
    exact hz (by simp [hev.iteratedDeriv_eq])
  have hconv_eq : ∀ u : ℝ, iteratedDeriv K (bumpMollify ε η) u =
      ε⁻¹ * ∫ z in a₀..b₀, iteratedDeriv K η z * stdBump ((u - z) / ε) := fun u ↦ by
    rw [hK_eq K le_rfl u]
    have hsupp_y : Function.support (fun y ↦ iteratedDeriv K η (u - ε * y) * stdBump y) ⊆
        Set.Ioc (-1 : ℝ) 1 := by
      intro y hy
      by_contra hny
      have hny' : y ∉ Set.Ioo (-1 : ℝ) 1 := fun hyo ↦ hny ⟨hyo.1, hyo.2.le⟩
      exact hy (by simp [stdBump_eq_zero_of_notMem y hny'])
    have hsupp_z : Function.support (fun z ↦ iteratedDeriv K η z * stdBump ((u - z) / ε)) ⊆
        Set.Ioc a₀ b₀ := fun z hz ↦ hK_supp fun h0 ↦ hz (by simp [h0])
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp_y,
      intervalIntegral.integral_eq_integral_of_support_subset hsupp_z]
    let H : ℝ → ℝ := fun w ↦ iteratedDeriv K η (u - w) * stdBump (w / ε)
    have hH_eq : (fun y ↦ iteratedDeriv K η (u - ε * y) * stdBump y) = fun y ↦ H (ε * y) :=
      _root_.funext fun y ↦ by dsimp only [H]; rw [mul_div_cancel_left₀ _ hε.ne']
    rw [hH_eq, Measure.integral_comp_mul_left H ε, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]
    congr 1
    rw [show H = fun w ↦
        (fun z ↦ iteratedDeriv K η z * stdBump ((u - z) / ε)) (u - w) from
      _root_.funext fun w ↦ by dsimp only [H]; rw [sub_sub_cancel]]
    exact integral_sub_left_eq_self (fun z ↦ iteratedDeriv K η z * stdBump ((u - z) / ε)) volume u
  let F : ℝ → ℝ → ℝ := fun v z ↦ iteratedDeriv K η z * stdBump ((v - z) / ε)
  let F' : ℝ → ℝ → ℝ := fun v z ↦ iteratedDeriv K η z * (deriv stdBump ((v - z) / ε) * ε⁻¹)
  have hρ_cont : Continuous stdBump := stdBump_contDiff.continuous
  have hρ_diff : Differentiable ℝ stdBump := stdBump_contDiff.differentiable (by simp)
  have hρ'_cont : Continuous (deriv stdBump) := stdBump_contDiff.continuous_deriv (by simp)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hK_cont.comp continuous_snd).mul
      ((hρ'_cont.comp ((continuous_fst.sub continuous_snd).div_const ε)).mul continuous_const)
  have hderiv_K : ∀ u : ℝ, HasDerivAt (iteratedDeriv K (bumpMollify ε η))
      (ε⁻¹ * ∫ z in a₀..b₀, F' u z) u := fun u ↦ by
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall u 1).prod
        (isCompact_Icc (a := a₀) (b := b₀))).exists_bound_of_continuousOn
        hF'_cont.continuousOn
    have hI := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := u) (s := Metric.ball u 1) (bound := fun _ ↦ M)
      (a := a₀) (b := b₀) (μ := volume) (Metric.ball_mem_nhds u one_pos)
      (Filter.Eventually.of_forall fun v ↦ (hK_cont.mul (hρ_cont.comp
        ((continuous_const.sub continuous_id).div_const ε))).aestronglyMeasurable)
      ((hK_cont.mul (hρ_cont.comp
        ((continuous_const.sub continuous_id).div_const ε))).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z hz v hv ↦ by
        rw [Set.uIoc_of_le hab₀] at hz
        exact hM (v, z) ⟨Metric.ball_subset_closedBall hv, ⟨hz.1.le, hz.2⟩⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun z _ v _ ↦ by
        have h1 : HasDerivAt (fun w ↦ stdBump ((w - z) / ε))
            (deriv stdBump ((v - z) / ε) * ε⁻¹) v := by
          have hc := (hρ_diff ((v - z) / ε)).hasDerivAt.comp v
            (((hasDerivAt_id v).sub_const z).div_const ε)
          simpa only [Function.comp_def, id_eq, one_div] using hc
        exact h1.const_mul (iteratedDeriv K η z))
    rw [show iteratedDeriv K (bumpMollify ε η) =
      fun v ↦ ε⁻¹ * ∫ z in a₀..b₀, F v z from _root_.funext hconv_eq]
    exact hI.2.const_mul ε⁻¹
  have hK1_eq : ∀ u : ℝ, iteratedDeriv (K + 1) (bumpMollify ε η) u =
      ∫ y in (-1 : ℝ)..1, iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y) := fun u ↦ by
    rw [iteratedDeriv_succ, (hderiv_K u).deriv]
    have hsupp_y : Function.support
        (fun y ↦ iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y)) ⊆
        Set.Ioc (-1 : ℝ) 1 := by
      intro y hy
      by_contra hny
      have hny' : y ∉ Set.Ioo (-1 : ℝ) 1 := fun hyo ↦ hny ⟨hyo.1, hyo.2.le⟩
      exact hy (by simp [deriv_stdBump_eq_zero_of_notMem hny'])
    have hsupp_z : Function.support (fun z ↦ F' u z) ⊆ Set.Ioc a₀ b₀ := fun z hz ↦
      hK_supp fun h0 ↦ hz (by dsimp only [F']; simp [h0])
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp_y,
      intervalIntegral.integral_eq_integral_of_support_subset hsupp_z]
    let H : ℝ → ℝ := fun w ↦ iteratedDeriv K η (u - w) * (ε⁻¹ * deriv stdBump (w / ε))
    have hH_eq : (fun y ↦ iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y)) =
        fun y ↦ H (ε * y) :=
      _root_.funext fun y ↦ by dsimp only [H]; rw [mul_div_cancel_left₀ _ hε.ne']
    rw [hH_eq, Measure.integral_comp_mul_left H ε, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]
    congr 1
    rw [show H = fun w ↦ F' u (u - w) from
      _root_.funext fun w ↦ by dsimp only [H, F']; rw [sub_sub_cancel]; ring]
    exact (integral_sub_left_eq_self (F' u) volume u).symm
  have hdiff_K : Differentiable ℝ (iteratedDeriv K (bumpMollify ε η)) := fun u ↦
    (hderiv_K u).differentiableAt
  have hcont_K1 : Continuous (deriv (iteratedDeriv K (bumpMollify ε η))) := by
    have heq : deriv (iteratedDeriv K (bumpMollify ε η)) =
        fun u ↦ ∫ y in (-1 : ℝ)..1,
          iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y) :=
      _root_.funext fun u ↦ by simpa [iteratedDeriv_succ] using hK1_eq u
    rw [heq]
    have h0 : ContDiff ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦
        iteratedDeriv K η (p.1 - ε * p.2) * (ε⁻¹ * deriv stdBump p.2)) :=
      contDiff_zero.mpr ((hK_cont.comp (continuous_fst.sub (continuous_const.mul
        continuous_snd))).mul (continuous_const.mul (hρ'_cont.comp continuous_snd)))
    exact contDiff_zero.mp (h0.parametric_intervalIntegral)
  exact ⟨contDiff_succ_of_contDiff_iteratedDeriv K (bumpMollify ε η) hcdK
    (contDiff_one_iff_deriv.mpr ⟨hdiff_K, hcont_K1⟩), hK1_eq⟩

private lemma integral_abs_intervalIntegral_conv_le {f g : ℝ → ℝ} {ε a b : ℝ} (hab : a ≤ b)
    (hf_cont : Continuous f) (hf_int : Integrable f) (hg_cont : Continuous g) :
    ∫ u : ℝ, |∫ y in a..b, f (u - ε * y) * g y| ≤
      (∫ y in a..b, |g y|) * ∫ z : ℝ, |f z| := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ |f (p.2 - ε * p.1)| * |g p.1|
  have hF_meas : AEStronglyMeasurable F (μ.prod volume) :=
    ((hf_cont.abs.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).mul
      (hg_cont.abs.comp continuous_fst)).aestronglyMeasurable
  have hF_row : ∀ y : ℝ, Integrable (fun u ↦ F (y, u)) volume := fun y ↦
    (hf_int.norm.comp_sub_right (ε * y)).mul_const |g y|
  have hF_norm : Integrable (fun y ↦ ∫ u : ℝ, ‖F (y, u)‖) μ := by
    have heq : (fun y : ℝ ↦ ∫ u : ℝ, ‖F (y, u)‖) =
        fun y : ℝ ↦ (∫ z : ℝ, |f z|) * |g y| :=
      _root_.funext fun y ↦ by
        simp only [F, Real.norm_eq_abs, abs_mul, abs_abs]
        rw [integral_mul_const, integral_sub_right_eq_self (fun z ↦ |f z|) (ε * y), mul_comm]
    rw [heq]
    exact (continuous_const.mul hg_cont.abs).continuousOn.integrableOn_Icc.mono_set
      (Set.Ioc_subset_Icc_self (a := a) (b := b))
  have hF_prod : Integrable F (μ.prod volume) :=
    (integrable_prod_iff hF_meas).mpr ⟨Filter.Eventually.of_forall hF_row, hF_norm⟩
  have hI_int : Integrable (fun u : ℝ ↦ ∫ y in Set.Ioc a b, |f (u - ε * y)| * |g y|) volume :=
    hF_prod.integral_prod_right
  have hlhs_cont : Continuous (fun u : ℝ ↦ ∫ y in a..b, f (u - ε * y) * g y) :=
    contDiff_zero.mp ((contDiff_zero.mpr ((hf_cont.comp (continuous_fst.sub
      (continuous_const.mul continuous_snd))).mul
      (hg_cont.comp continuous_snd))).parametric_intervalIntegral
      (n := (0 : ℕ∞)) (a := a) (b := b))
  have hpt : ∀ u : ℝ, |∫ y in a..b, f (u - ε * y) * g y| ≤
      ∫ y in Set.Ioc a b, |f (u - ε * y)| * |g y| := fun u ↦ by
    rw [← intervalIntegral.integral_of_le hab]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans_eq ?_
    exact intervalIntegral.integral_congr fun y _ ↦ abs_mul _ _
  have hlhs_int : Integrable (fun u : ℝ ↦ |∫ y in a..b, f (u - ε * y) * g y|) volume :=
    hI_int.mono' hlhs_cont.abs.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
      simpa [Real.norm_eq_abs, abs_abs] using hpt u)
  calc ∫ u : ℝ, |∫ y in a..b, f (u - ε * y) * g y|
      ≤ ∫ u : ℝ, ∫ y in Set.Ioc a b, |f (u - ε * y)| * |g y| :=
        integral_mono hlhs_int hI_int hpt
    _ = ∫ y in Set.Ioc a b, ∫ u : ℝ, |f (u - ε * y)| * |g y| :=
        (integral_integral_swap hF_prod).symm
    _ = ∫ y in Set.Ioc a b, |g y| * ∫ z : ℝ, |f z| := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
        rw [integral_mul_const, integral_sub_right_eq_self (fun z ↦ |f z|) (ε * y), mul_comm]
    _ = (∫ y in a..b, |g y|) * ∫ z : ℝ, |f z| := by
        rw [integral_mul_const, intervalIntegral.integral_of_le hab]

private lemma integral_abs_iteratedDeriv_sub_bumpMollify_le {K β : ℕ} {δ B ε : ℝ}
    (hβ : β + 1 ≤ K) (hε : 0 < ε) {η : ℝ → ℝ} (hη : ContDiff ℝ K η)
    (hη₀ : ∀ t ≤ δ, η t = 0) (hηB : ∀ t ≥ B, η t = 0) :
    ∫ u : ℝ, |iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u| ≤
      ε * ∫ z : ℝ, |iteratedDeriv (β + 1) η z| := by
  obtain ⟨hcdK, hK_eq⟩ := iteratedDeriv_bumpMollify (ε := ε) hη
  let g : ℝ → ℝ := iteratedDeriv β η
  let g' : ℝ → ℝ := iteratedDeriv (β + 1) η
  have hg_diff : Differentiable ℝ g :=
    hη.differentiable_iteratedDeriv β (by exact_mod_cast (by omega : β < K))
  have hg_cont : Continuous g :=
    hη.continuous_iteratedDeriv β (by exact_mod_cast (by omega : β ≤ K))
  have hg'_cont : Continuous g' := hη.continuous_iteratedDeriv (β + 1) (by exact_mod_cast hβ)
  have hg'_int : Integrable g' volume := integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB hβ
  have hsub_eq : ∀ u : ℝ, iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u =
      ∫ y in (-1 : ℝ)..1, (g u - g (u - ε * y)) * stdBump y := fun u ↦ by
    have h1 : iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u =
        g u - iteratedDeriv β (bumpMollify ε η) u :=
      iteratedDeriv_fun_sub ((hη.of_le (by norm_cast; omega)).contDiffAt)
        ((hcdK.of_le (by norm_cast; omega)).contDiffAt)
    have h2 : g u = ∫ y in (-1 : ℝ)..1, g u * stdBump y := by
      rw [intervalIntegral.integral_const_mul, stdBump_integral, mul_one]
    have hcont_g : Continuous (fun y ↦ g (u - ε * y) * stdBump y) :=
      (hg_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        stdBump_contDiff.continuous
    have hcont_c : IntervalIntegrable (fun y ↦ g u * stdBump y) volume (-1) 1 :=
      (continuous_const.mul stdBump_contDiff.continuous).intervalIntegrable _ _
    rw [h1, hK_eq β (by omega) u]
    conv_lhs => lhs; rw [h2]
    rw [← intervalIntegral.integral_sub hcont_c (hcont_g.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hpt_ftc : ∀ u : ℝ, |iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u| ≤
      ε * ∫ y in (-1 : ℝ)..1, stdBump y * ∫ s in (0 : ℝ)..1, |g' (u - s * (ε * y))| := fun u ↦ by
    rw [hsub_eq u]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (((continuous_const.sub (hg_cont.comp (continuous_const.sub (continuous_const.mul
        continuous_id)))).mul stdBump_contDiff.continuous).abs.intervalIntegrable _ _)
      ?_ fun y hy ↦ ?_
    · have hcont_s : Continuous (fun p : ℝ × ℝ ↦ |g' (u - p.2 * (ε * p.1))|) :=
        hg'_cont.abs.comp (continuous_const.sub (continuous_snd.mul
          (continuous_const.mul continuous_fst)))
      have hcont_int : Continuous (fun y : ℝ ↦ ∫ s in (0 : ℝ)..1, |g' (u - s * (ε * y))|) :=
        contDiff_zero.mp ((contDiff_zero.mpr hcont_s).parametric_intervalIntegral
          (n := (0 : ℕ∞)) (a := (0 : ℝ)) (b := 1))
      exact (continuous_const.mul
        (stdBump_contDiff.continuous.mul hcont_int)).intervalIntegrable _ _
    · have hftc : g u - g (u - ε * y) = (ε * y) * ∫ s in (0 : ℝ)..1, g' (u - s * (ε * y)) := by
        have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ g (u - s * (ε * y)))
          (f' := fun s ↦ -(ε * y) * g' (u - s * (ε * y))) (a := 0) (b := 1)
          (fun s _ ↦ by
            have hlin : HasDerivAt (fun t ↦ u - t * (ε * y)) (-(ε * y)) s := by
              simpa using ((hasDerivAt_id s).mul_const (ε * y)).const_sub u
            have hc := (hg_diff (u - s * (ε * y))).hasDerivAt.comp s hlin
            simpa only [Function.comp_def, id_eq, g, ← iteratedDeriv_succ, mul_comm] using hc)
          ((continuous_const.mul (hg'_cont.comp
            (continuous_const.sub (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
        have hder_c : ∫ s in (0 : ℝ)..1, -(ε * y) * g' (u - s * (ε * y)) =
            -(ε * y) * ∫ s in (0 : ℝ)..1, g' (u - s * (ε * y)) :=
          intervalIntegral.integral_const_mul _ _
        simp only [zero_mul, sub_zero, one_mul] at hder
        linarith
      rw [abs_mul, abs_of_nonneg (stdBump_nonneg y), hftc, abs_mul, abs_mul, abs_of_pos hε]
      have hy_le : |y| ≤ 1 := abs_le.mpr hy
      have h1 : ε * |y| * |∫ s in (0 : ℝ)..1, g' (u - s * (ε * y))| ≤
          ε * ∫ s in (0 : ℝ)..1, |g' (u - s * (ε * y))| := by
        have h2 := intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := 1)
          (μ := volume) (f := fun s ↦ g' (u - s * (ε * y))) zero_le_one
        have h3 : |y| * |∫ s in (0 : ℝ)..1, g' (u - s * (ε * y))| ≤
            1 * ∫ s in (0 : ℝ)..1, |g' (u - s * (ε * y))| :=
          mul_le_mul hy_le h2 (abs_nonneg _) zero_le_one
        nlinarith
      nlinarith [stdBump_nonneg y]
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let ν : Measure (ℝ × ℝ) := μ₁.prod μ₂
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ stdBump q.1.1 * |g' (q.2 - q.1.2 * (ε * q.1.1))|
  have hH_meas : AEStronglyMeasurable H (ν.prod volume) :=
    ((stdBump_contDiff.continuous.comp (continuous_fst.comp continuous_fst)).mul
      (hg'_cont.abs.comp (continuous_snd.sub ((continuous_snd.comp continuous_fst).mul
        (continuous_const.mul (continuous_fst.comp continuous_fst)))))).aestronglyMeasurable
  have hH_row : ∀ p : ℝ × ℝ, Integrable (fun u ↦ H (p, u)) volume := fun p ↦
    (hg'_int.norm.comp_sub_right (p.2 * (ε * p.1))).const_mul (stdBump p.1)
  have hH_norm : Integrable (fun p : ℝ × ℝ ↦ ∫ u : ℝ, ‖H (p, u)‖) ν := by
    have heq : (fun p : ℝ × ℝ ↦ ∫ u : ℝ, ‖H (p, u)‖) =
        fun p : ℝ × ℝ ↦ stdBump p.1 * ∫ z : ℝ, |g' z| :=
      _root_.funext fun p ↦ by
        dsimp only [H]
        have hnn : (fun u : ℝ ↦ ‖stdBump p.1 * |g' (u - p.2 * (ε * p.1))|‖) =
            fun u : ℝ ↦ stdBump p.1 * |g' (u - p.2 * (ε * p.1))| :=
          _root_.funext fun u ↦ Real.norm_of_nonneg (mul_nonneg (stdBump_nonneg _) (abs_nonneg _))
        rw [hnn, integral_const_mul,
          integral_sub_right_eq_self (fun z ↦ |g' z|) (p.2 * (ε * p.1))]
    rw [heq]
    have hcont_p : Continuous (fun p : ℝ × ℝ ↦ stdBump p.1 * ∫ z : ℝ, |g' z|) :=
      (stdBump_contDiff.continuous.comp continuous_fst).mul continuous_const
    dsimp only [ν, μ₁, μ₂]; rw [Measure.prod_restrict]
    exact (hcont_p.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Set.Ioc_subset_Icc_self (a := -1) (b := 1))
        (Set.Ioc_subset_Icc_self (a := 0) (b := 1)))
  have hH_prod : Integrable H (ν.prod volume) :=
    (integrable_prod_iff hH_meas).mpr ⟨Filter.Eventually.of_forall hH_row, hH_norm⟩
  have hI_int : Integrable (fun u : ℝ ↦ ∫ p : ℝ × ℝ, H (p, u) ∂ν) volume :=
    hH_prod.integral_prod_right
  have hI_eq : ∀ u : ℝ, ∫ p : ℝ × ℝ, H (p, u) ∂ν =
      ∫ y in (-1 : ℝ)..1, stdBump y * ∫ s in (0 : ℝ)..1, |g' (u - s * (ε * y))| := fun u ↦ by
    have hFu : Integrable (fun p : ℝ × ℝ ↦ H (p, u)) ν := by
      have hcont_p : Continuous (fun p : ℝ × ℝ ↦ H (p, u)) :=
        (stdBump_contDiff.continuous.comp continuous_fst).mul
          (hg'_cont.abs.comp (continuous_const.sub (continuous_snd.mul
            (continuous_const.mul continuous_fst))))
      dsimp only [ν, μ₁, μ₂]; rw [Measure.prod_restrict]
      exact (hcont_p.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.Ioc_subset_Icc_self (a := -1) (b := 1))
          (Set.Ioc_subset_Icc_self (a := 0) (b := 1)))
    rw [integral_prod _ hFu]
    simp only [H, μ₁, μ₂, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hsub_int : Integrable (fun u : ℝ ↦ iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u)
      volume :=
    (hI_int.const_mul ε).mono'
      (((hη.of_le (by norm_cast; omega)).sub
        (hcdK.of_le (by norm_cast; omega))).continuous_iteratedDeriv β le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs, hI_eq u] using hpt_ftc u)
  calc ∫ u : ℝ, |iteratedDeriv β (fun v ↦ η v - bumpMollify ε η v) u|
      ≤ ∫ u : ℝ, ε * ∫ p : ℝ × ℝ, H (p, u) ∂ν :=
        integral_mono hsub_int.norm (hI_int.const_mul ε) fun u ↦ by
          simpa only [hI_eq u] using hpt_ftc u
    _ = ε * ∫ u : ℝ, ∫ p : ℝ × ℝ, H (p, u) ∂ν := integral_const_mul _ _
    _ = ε * ∫ p : ℝ × ℝ, (∫ u : ℝ, H (p, u)) ∂ν := by
        rw [integral_integral_swap (f := fun p u ↦ H (p, u)) hH_prod]
    _ = ε * ∫ p : ℝ × ℝ, (stdBump p.1 * ∫ z : ℝ, |g' z|) ∂ν := by
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only [H]
        rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ |g' z|) (p.2 * (ε * p.1))]
    _ = ε * ∫ z : ℝ, |g' z| := by
        congr 1
        have hp_int : Integrable (fun p : ℝ × ℝ ↦ stdBump p.1 * ∫ z : ℝ, |g' z|) ν := by
          have hcont_p : Continuous (fun p : ℝ × ℝ ↦ stdBump p.1 * ∫ z : ℝ, |g' z|) :=
            (stdBump_contDiff.continuous.comp continuous_fst).mul continuous_const
          dsimp only [ν, μ₁, μ₂]; rw [Measure.prod_restrict]
          exact (hcont_p.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono (Set.Ioc_subset_Icc_self (a := -1) (b := 1))
              (Set.Ioc_subset_Icc_self (a := 0) (b := 1)))
        rw [integral_prod _ hp_int]
        have hvol2 : ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le zero_le_one,
            sub_zero]
        have hvol2' : ∫ y in Set.Ioc (-1 : ℝ) 1, ∫ _ in Set.Ioc (0 : ℝ) 1,
            (stdBump y * ∫ z : ℝ, |g' z|) =
            (∫ y in (-1 : ℝ)..1, stdBump y) * ∫ z : ℝ, |g' z| := by
          simp_rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
            sub_zero, one_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            intervalIntegral.integral_mul_const]
        simpa only [μ₁, μ₂] using hvol2'.trans (by rw [stdBump_integral, one_mul])

private lemma norm_bumpMollify_W_le {K : ℕ} {δ B ε N θ W : ℝ} (hδ : 0 < δ)
    (hδB : δ < B) (hε : 0 < ε) (hε_eq : ε = 1 / (N * θ)) (hsmall : 2 / δ < N * θ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ K η) (hη₀ : ∀ t ≤ δ, η t = 0) (hηB : ∀ t ≥ B, η t = 0)
    (hW_nn : 0 ≤ W) (hW_bd : ∀ β ≤ K, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W) :
    ((range (K + 2)).sup' nonempty_range_add_one
      fun β ↦ ∫ u : ℝ, |iteratedDeriv β (bumpMollify ε η) u|) ≤
      max (δ / 2) (∫ y in (-1 : ℝ)..1, |deriv stdBump y|) * (N * θ) * W := by
  let C_rho' : ℝ := ∫ y in (-1 : ℝ)..1, |deriv stdBump y|
  have hCrho'_nn : 0 ≤ C_rho' :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
  have hNθ_pos : 0 < N * θ := lt_trans (by positivity) hsmall
  have hη₁_le := (iteratedDeriv_bumpMollify (ε := ε) hη).2
  have hη₁_K1 := (contDiff_succ_bumpMollify hδB hε hη hη₀ hηB).2
  refine sup'_le nonempty_range_add_one _ fun β hβ ↦ ?_
  have hβ' : β ≤ K + 1 := by rw [mem_range] at hβ; omega
  rcases lt_or_eq_of_le hβ' with hlt | rfl
  · have hβK : β ≤ K := by omega
    have hconv_le : ∫ u : ℝ, |iteratedDeriv β (bumpMollify ε η) u| ≤
        ∫ z : ℝ, |iteratedDeriv β η z| := by
      have heq : (fun u ↦ |iteratedDeriv β (bumpMollify ε η) u|) =
          fun u ↦ |∫ y in (-1 : ℝ)..1, iteratedDeriv β η (u - ε * y) * stdBump y| :=
        _root_.funext fun u ↦ by rw [hη₁_le β hβK u]
      rw [heq]
      have hconv := integral_abs_intervalIntegral_conv_le (ε := ε) (by norm_num : (-1 : ℝ) ≤ 1)
        (hη.continuous_iteratedDeriv β (by exact_mod_cast hβK))
        (integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB hβK) stdBump_contDiff.continuous
      have hstd_int : ∫ y in (-1 : ℝ)..1, |stdBump y| = 1 :=
        (intervalIntegral.integral_congr fun y _ ↦ abs_of_nonneg (stdBump_nonneg y)).trans
          stdBump_integral
      rwa [hstd_int, one_mul] at hconv
    have h1_le : 1 ≤ (δ / 2) * (N * θ) := by
      have := (div_lt_iff₀' hδ).mp hsmall; linarith
    calc ∫ u : ℝ, |iteratedDeriv β (bumpMollify ε η) u|
        ≤ ∫ z : ℝ, |iteratedDeriv β η z| := hconv_le
      _ ≤ W := hW_bd β hβK
      _ ≤ ((δ / 2) * (N * θ)) * W := le_mul_of_one_le_left hW_nn h1_le
      _ ≤ max (δ / 2) C_rho' * (N * θ) * W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hNθ_pos.le) hW_nn
  · have hconv_le : ∫ u : ℝ, |iteratedDeriv (K + 1) (bumpMollify ε η) u| ≤
        ε⁻¹ * C_rho' * ∫ z : ℝ, |iteratedDeriv K η z| := by
      have heq : (fun u ↦ |iteratedDeriv (K + 1) (bumpMollify ε η) u|) =
          fun u ↦ |∫ y in (-1 : ℝ)..1,
            iteratedDeriv K η (u - ε * y) * (ε⁻¹ * deriv stdBump y)| :=
        _root_.funext fun u ↦ by rw [hη₁_K1 u]
      rw [heq]
      have hconv := integral_abs_intervalIntegral_conv_le (g := fun y ↦ ε⁻¹ * deriv stdBump y)
        (ε := ε) (by norm_num : (-1 : ℝ) ≤ 1) (hη.continuous_iteratedDeriv K le_rfl)
        (integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB le_rfl)
        (continuous_const.mul (stdBump_contDiff.continuous_deriv (by simp)))
      have hcr : ∫ y in (-1 : ℝ)..1, |ε⁻¹ * deriv stdBump y| = ε⁻¹ * C_rho' := by
        dsimp only [C_rho']
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      rwa [hcr] at hconv
    have hε_inv : ε⁻¹ = N * θ := by rw [hε_eq, one_div, inv_inv]
    calc ∫ u : ℝ, |iteratedDeriv (K + 1) (bumpMollify ε η) u|
        ≤ ε⁻¹ * C_rho' * ∫ z : ℝ, |iteratedDeriv K η z| := hconv_le
      _ ≤ (N * θ) * C_rho' * W := by
          rw [hε_inv]
          exact mul_le_mul_of_nonneg_left (hW_bd K le_rfl) (mul_nonneg hNθ_pos.le hCrho'_nn)
      _ = C_rho' * (N * θ) * W := by ring
      _ ≤ max (δ / 2) C_rho' * (N * θ) * W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hNθ_pos.le) hW_nn

private lemma abs_tsum_sub_bumpMollify_K1_le {d : ℕ} (hd : 2 ≤ d) {δ B : ℝ} (hδ : 0 < δ)
    {C_triv' : ℝ} (hCtriv'_pos : 0 < C_triv')
    (hCtriv' : ∀ N : ℕ, 1 ≤ N → ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → Integrable f →
      Integrable (deriv f) → (∀ t ≥ B + δ / 2, f t = 0) → ∀ θ : ℝ,
      |∑' k : ℕ, f ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| ≤
        C_triv' * ((N : ℝ) * (∫ u : ℝ, |f u|) + ∫ u : ℝ, |deriv f u|) * (N : ℝ) ^ (d - 1))
    {N : ℕ} (hN : 1 ≤ N) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη₀ : ∀ t ≤ δ, η t = 0)
    (hηB : ∀ t ≥ B, η t = 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hsmall : 2 / δ < (N : ℝ) * θ) :
    let ε : ℝ := 1 / ((N : ℝ) * θ)
    let η₂ : ℝ → ℝ := fun u ↦ η u - bumpMollify ε η u
    |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| * (1 + (N : ℝ) * θ) ≤
      (C_triv' * (1 + 2 * Real.pi) * (1 + δ / 2)) *
        ((range 2).sup' nonempty_range_add_one fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
        (N : ℝ) ^ d := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := (mul_pos_iff_of_pos_left hNpos).mp (lt_trans (by positivity) hsmall)
  let ε : ℝ := 1 / ((N : ℝ) * θ)
  have hε_pos : 0 < ε := one_div_pos.mpr (by positivity)
  have hεδ : ε < δ / 2 := by
    dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
    have : 2 < δ * ((N : ℝ) * θ) := (div_lt_iff₀' hδ).mp hsmall
    linarith
  let η₁ : ℝ → ℝ := bumpMollify ε η
  let η₂ : ℝ → ℝ := fun u ↦ η u - η₁ u
  let W : ℝ := (range 2).sup' nonempty_range_add_one fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|
  have hW_nn : 0 ≤ W := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr Nat.zero_lt_two))
  have hW_bd : ∀ β ≤ 1, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W := fun β hβ ↦
    le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (by omega))
  have hη₁_0 : ∀ t ≤ δ / 2, η₁ t = 0 := fun t ht ↦ bumpMollify_eq_zero_of_le hε_pos hεδ hη₀ ht
  have hη₁_B : ∀ t ≥ B + δ / 2, η₁ t = 0 := fun t ht ↦ bumpMollify_eq_zero_of_ge hε_pos hεδ hηB ht
  have hη₂_0 : ∀ t ≤ δ / 2, η₂ t = 0 := fun t ht ↦ by
    dsimp only [η₂]; rw [hη₀ t (by linarith), hη₁_0 t ht, sub_zero]
  have hη₂_B : ∀ t ≥ B + δ / 2, η₂ t = 0 := fun t ht ↦ by
    dsimp only [η₂]; rw [hηB t (by linarith), hη₁_B t ht, sub_self]
  have hη₁_cd : ContDiff ℝ 1 η₁ := (iteratedDeriv_bumpMollify (ε := ε) hη).1
  have hη₁_le := (iteratedDeriv_bumpMollify (ε := ε) hη).2
  have hη₂_cd : ContDiff ℝ 1 η₂ := hη.sub hη₁_cd
  have hη₂_int : Integrable η₂ := by
    simpa using integrable_iteratedDeriv_of_eq_zero_outside hη₂_cd hη₂_0 hη₂_B (Nat.zero_le 1)
  have hη₂'_int : Integrable (deriv η₂) := by
    simpa [iteratedDeriv_one] using
      integrable_iteratedDeriv_of_eq_zero_outside hη₂_cd hη₂_0 hη₂_B le_rfl
  have htr2 := hCtriv' N hN η₂ hη₂_cd hη₂_int hη₂'_int hη₂_B θ
  have hL0 : ∫ u : ℝ, |η₂ u| ≤ ε * W := by
    have heq : (fun u ↦ |η₂ u|) = fun u ↦ |iteratedDeriv 0 η₂ u| :=
      _root_.funext fun u ↦ by simp [iteratedDeriv_zero]
    rw [heq]
    exact (integral_abs_iteratedDeriv_sub_bumpMollify_le (K := 1) (β := 0) le_rfl
      hε_pos hη hη₀ hηB).trans (mul_le_mul_of_nonneg_left (hW_bd 1 le_rfl) hε_pos.le)
  have hL1 : ∫ u : ℝ, |deriv η₂ u| ≤ 2 * W := by
    have hconv1 : ∫ u : ℝ, |deriv η₁ u| ≤ ∫ z : ℝ, |deriv η z| := by
      have heq : (fun u ↦ |deriv η₁ u|) =
          fun u ↦ |∫ y in (-1 : ℝ)..1, deriv η (u - ε * y) * stdBump y| :=
        _root_.funext fun u ↦ by
          rw [← iteratedDeriv_one (f := η₁), hη₁_le 1 le_rfl u, iteratedDeriv_one]
      rw [heq]
      have hconv := integral_abs_intervalIntegral_conv_le (ε := ε) (by norm_num : (-1 : ℝ) ≤ 1)
        (hη.continuous_deriv le_rfl) (by simpa [iteratedDeriv_one] using
          integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB le_rfl) stdBump_contDiff.continuous
      have hstd_int : ∫ y in (-1 : ℝ)..1, |stdBump y| = 1 :=
        (intervalIntegral.integral_congr fun y _ ↦ abs_of_nonneg (stdBump_nonneg y)).trans
          stdBump_integral
      rwa [hstd_int, one_mul] at hconv
    have hη_d1_int : Integrable (deriv η) := by
      simpa [iteratedDeriv_one] using integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB le_rfl
    have hη₁_d1_int : Integrable (deriv η₁) := by
      simpa [iteratedDeriv_one] using
        integrable_iteratedDeriv_of_eq_zero_outside hη₁_cd hη₁_0 hη₁_B le_rfl
    have hsub_d : ∀ u, |deriv η₂ u| ≤ |deriv η u| + |deriv η₁ u| := fun u ↦ by
      have hd_sub : deriv η₂ u = deriv η u - deriv η₁ u :=
        deriv_sub (hη.differentiable (by simp) u) (hη₁_cd.differentiable (by simp) u)
      rw [hd_sub]; exact abs_sub _ _
    have h_sum_int := integral_mono hη₂'_int.norm (hη_d1_int.norm.add hη₁_d1_int.norm) hsub_d
    have hadd := integral_add hη_d1_int.norm hη₁_d1_int.norm
    have hW1 : ∫ u : ℝ, |deriv η u| ≤ W := by simpa [iteratedDeriv_one] using hW_bd 1 le_rfl
    change ∫ u : ℝ, |deriv η₂ u| ≤ ∫ u : ℝ, |deriv η u| + |deriv η₁ u| at h_sum_int
    change ∫ u : ℝ, |deriv η u| + |deriv η₁ u| =
      (∫ u : ℝ, |deriv η u|) + ∫ u : ℝ, |deriv η₁ u| at hadd
    linarith
  have hNε : (N : ℝ) * ε = 1 / θ := by dsimp only [ε]; field_simp [hNpos.ne', hθ_pos.ne']
  have hcomb : (N : ℝ) * (∫ u : ℝ, |η₂ u|) + ∫ u : ℝ, |deriv η₂ u| ≤
      ((1 + 2 * Real.pi) / θ) * W := by
    have h2pi : 2 * W ≤ (2 * Real.pi / θ) * W := by
      have hle : 2 ≤ 2 * Real.pi / θ := by rw [le_div_iff₀ hθ_pos]; nlinarith [hθ.2]
      exact mul_le_mul_of_nonneg_right hle hW_nn
    calc (N : ℝ) * (∫ u : ℝ, |η₂ u|) + ∫ u : ℝ, |deriv η₂ u|
        ≤ (N : ℝ) * (ε * W) + 2 * W := by gcongr
      _ = (1 / θ) * W + 2 * W := by rw [← mul_assoc, hNε]
      _ ≤ (1 / θ) * W + (2 * Real.pi / θ) * W := by linarith
      _ = ((1 + 2 * Real.pi) / θ) * W := by ring
  have hS2 : |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
      ((N : ℝ) * θ) ≤ C_triv' * (1 + 2 * Real.pi) * W * (N : ℝ) ^ d := by
    calc |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| * ((N : ℝ) * θ)
        ≤ (C_triv' * ((N : ℝ) * (∫ u : ℝ, |η₂ u|) + ∫ u : ℝ, |deriv η₂ u|) *
            (N : ℝ) ^ (d - 1)) * ((N : ℝ) * θ) :=
          mul_le_mul_of_nonneg_right htr2 (by positivity)
      _ ≤ (C_triv' * (((1 + 2 * Real.pi) / θ) * W) * (N : ℝ) ^ (d - 1)) * ((N : ℝ) * θ) := by
          gcongr
      _ = C_triv' * (1 + 2 * Real.pi) * W * ((N : ℝ) * (N : ℝ) ^ (d - 1)) * (θ / θ) := by ring
      _ = C_triv' * (1 + 2 * Real.pi) * W * (N : ℝ) ^ d := by
          rw [div_self hθ_pos.ne', mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have h1Nθ_le : 1 + (N : ℝ) * θ ≤ (1 + δ / 2) * ((N : ℝ) * θ) := by
    have : 1 ≤ (δ / 2) * ((N : ℝ) * θ) := by have := (div_lt_iff₀' hδ).mp hsmall; linarith
    linarith
  calc |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| * (1 + (N : ℝ) * θ)
      ≤ |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
          ((1 + δ / 2) * ((N : ℝ) * θ)) := mul_le_mul_of_nonneg_left h1Nθ_le (abs_nonneg _)
    _ = (1 + δ / 2) * (|∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
          ((N : ℝ) * θ)) := by ring
    _ ≤ (1 + δ / 2) * (C_triv' * (1 + 2 * Real.pi) * W * (N : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = (C_triv' * (1 + 2 * Real.pi) * (1 + δ / 2)) * W * (N : ℝ) ^ d := by ring

private lemma abs_tsum_sphereZonalPoly_odd_le {d m : ℕ} (hd : 2 ≤ d) {δ B : ℝ}
    (hδ : 0 < δ) (hδB : δ < B) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ ((2 * m + 1 : ℕ)) η →
      (∀ t ≤ δ, η t = 0) → (∀ t ≥ B, η t = 0) → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' k : ℕ, η ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| ≤
        C * ((range (2 * m + 2)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * θ) ^ (2 * m + 1) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C_triv, hCtriv_pos, hCtriv⟩ := abs_tsum_sphereZonalPoly_trivial_le hd1 (hδ.trans hδB)
  obtain ⟨C_triv', hCtriv'_pos, hCtriv'⟩ := abs_tsum_sphereZonalPoly_trivial_le hd1
    (by linarith : 0 < B + δ / 2)
  obtain ⟨C_up, hCup_pos, hCup⟩ := abs_tsum_sphereZonalPoly_even_le hd
    (half_pos hδ) (by linarith : δ / 2 < B + δ / 2) (r := m + 1) (by omega)
  obtain ⟨C_dn, hCdn_pos, hCdn⟩ := abs_tsum_sphereZonalPoly_even_le hd
    (half_pos hδ) (by linarith : δ / 2 < B + δ / 2) (r := max m 1) (by omega)
  let C_rho' : ℝ := ∫ y in (-1 : ℝ)..1, |deriv stdBump y|
  let C_sm : ℝ := (1 + 2 / δ) ^ (2 * m + 1) * (2 * C_triv)
  let C_moll : ℝ := C_up * max (δ / 2) C_rho'
  let C_rem : ℝ := if m = 0 then C_triv' * (1 + 2 * Real.pi) * (1 + δ / 2)
    else C_dn * (1 + δ / 2)
  have hCmoll_nn : 0 ≤ C_moll :=
    mul_nonneg hCup_pos.le (le_trans (half_pos hδ).le (le_max_left _ _))
  have hCsm_pos : 0 < C_sm := mul_pos (pow_pos (by positivity) _) (mul_pos two_pos hCtriv_pos)
  refine ⟨max C_sm (C_moll + C_rem), lt_of_lt_of_le hCsm_pos (le_max_left _ _), ?_⟩
  intro N hN η hη hη₀ hηB θ hθ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let W : ℝ := (range (2 * m + 2)).sup' nonempty_range_add_one
    fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|
  have hW_nn : 0 ≤ W := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|)
      (mem_range.mpr (Nat.zero_lt_succ (2 * m + 1))))
  have hW_bd : ∀ β ≤ 2 * m + 1, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W := fun β hβ ↦
    le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (by omega))
  rw [le_div_iff₀ (pow_pos (by linarith [mul_nonneg hNpos.le hθ.1]) (2 * m + 1))]
  by_cases hsmall : (N : ℝ) * θ ≤ 2 / δ
  · have hη_int : Integrable η := by
      simpa using integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB (Nat.zero_le _)
    have hη'_int : Integrable (deriv η) := by
      simpa [iteratedDeriv_one] using
        integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB (by omega : 1 ≤ 2 * m + 1)
    have htr := hCtriv N hN η (hη.of_le (by norm_cast; omega)) hη_int hη'_int hηB θ
    have hi0 : ∫ t : ℝ, |η t| ≤ W := by simpa [iteratedDeriv_zero] using hW_bd 0 (Nat.zero_le _)
    have hi1 : ∫ t : ℝ, |deriv η t| ≤ W := by simpa [iteratedDeriv_one] using hW_bd 1 (by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hS : |∑' k : ℕ, η ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| ≤
        2 * C_triv * W * (N : ℝ) ^ d := by
      have hlin : (N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u| ≤ 2 * W * (N : ℝ) := by
        nlinarith
      calc |∑' k : ℕ, η ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)|
          ≤ C_triv * ((N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u|) * (N : ℝ) ^ (d - 1) := htr
        _ ≤ C_triv * (2 * W * (N : ℝ)) * (N : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlin hCtriv_pos.le) (by positivity)
        _ = 2 * C_triv * W * ((N : ℝ) * (N : ℝ) ^ (d - 1)) := by ring
        _ = 2 * C_triv * W * (N : ℝ) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd1]
    exact (mul_le_mul hS (pow_le_pow_left₀ (by linarith [mul_nonneg hNpos.le hθ.1])
      (add_le_add le_rfl hsmall) (2 * m + 1))
      (pow_nonneg (by linarith [mul_nonneg hNpos.le hθ.1]) (2 * m + 1))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCtriv_pos.le) hW_nn)
        (pow_nonneg hNpos.le _))).trans <|
      (show 2 * C_triv * W * (N : ℝ) ^ d * (1 + 2 / δ) ^ (2 * m + 1) =
          C_sm * W * (N : ℝ) ^ d by dsimp only [C_sm]; ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn)
          (pow_nonneg hNpos.le _))
  · push Not at hsmall
    have hθ_pos : 0 < θ := (mul_pos_iff_of_pos_left hNpos).mp (lt_trans (by positivity) hsmall)
    let ε : ℝ := 1 / ((N : ℝ) * θ)
    have hε_pos : 0 < ε := one_div_pos.mpr (by positivity)
    have hεδ : ε < δ / 2 := by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      have : 2 < δ * ((N : ℝ) * θ) := (div_lt_iff₀' hδ).mp hsmall
      linarith
    let η₁ : ℝ → ℝ := bumpMollify ε η
    let η₂ : ℝ → ℝ := fun u ↦ η u - η₁ u
    have hη₁_0 : ∀ t ≤ δ / 2, η₁ t = 0 := fun t ht ↦ bumpMollify_eq_zero_of_le hε_pos hεδ hη₀ ht
    have hη₁_B : ∀ t ≥ B + δ / 2, η₁ t = 0 := fun t ht ↦
      bumpMollify_eq_zero_of_ge hε_pos hεδ hηB ht
    have hη₂_0 : ∀ t ≤ δ / 2, η₂ t = 0 := fun t ht ↦ by
      dsimp only [η₂]; rw [hη₀ t (by linarith), hη₁_0 t ht, sub_zero]
    have hη₂_B : ∀ t ≥ B + δ / 2, η₂ t = 0 := fun t ht ↦ by
      dsimp only [η₂]; rw [hηB t (by linarith), hη₁_B t ht, sub_self]
    obtain ⟨hη₁_cd, -⟩ := contDiff_succ_bumpMollify hδB hε_pos hη hη₀ hηB
    have hsplit_sum :
        ∑' k : ℕ, η ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ) =
          (∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)) +
            (∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)) := by
      let M : ℕ := Nat.ceil ((B + δ / 2) * (N : ℝ)) + 1
      have htr : ∀ (f : ℝ → ℝ), (∀ t ≥ B + δ / 2, f t = 0) →
          ∑' k : ℕ, f ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ) =
            ∑ k ∈ range M, f ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ) :=
        fun f hfB ↦ tsum_eq_sum fun k hk ↦ by
          have hk_le : B + δ / 2 ≤ (k : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr <|
            (Nat.le_ceil _).trans (by exact_mod_cast (by rw [mem_range, not_lt] at hk; omega :
              Nat.ceil ((B + δ / 2) * (N : ℝ)) ≤ k))
          rw [hfB _ hk_le, zero_mul]
      rw [htr η (fun t ht ↦ hηB t (by linarith)), htr η₁ hη₁_B, htr η₂ hη₂_B, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_; dsimp only [η₂]; ring
    have hW₁_bd := norm_bumpMollify_W_le hδ hδB hε_pos rfl hsmall hη hη₀ hηB hW_nn hW_bd
    have hbd₁ : |∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
        (1 + (N : ℝ) * θ) ^ (2 * m + 1) ≤ C_moll * W * (N : ℝ) ^ d := by
      have hη₁_cd' : ContDiff ℝ ((2 * (m + 1) : ℕ)) η₁ := by
        rwa [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      have hup := hCup N hN η₁ hη₁_cd' hη₁_0 hη₁_B θ hθ
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + (N : ℝ) * θ) ^ (2 * (m + 1)))] at hup
      have hW₁_bd' :
          ((range (2 * (m + 1) + 1)).sup' nonempty_range_add_one
            fun β ↦ ∫ u : ℝ, |iteratedDeriv β η₁ u|) ≤ max (δ / 2) C_rho' * ((N : ℝ) * θ) * W := by
        simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hW₁_bd
      have hup' := hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₁_bd'
        hCup_pos.le) (by positivity))
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ] at hup'
      have hdiv : |∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
          (1 + (N : ℝ) * θ) ^ (2 * m + 1) * (1 + (N : ℝ) * θ) ≤
          (C_moll * W * (N : ℝ) ^ d) * (1 + (N : ℝ) * θ) := by
        calc _ = |∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
              ((1 + (N : ℝ) * θ) ^ (2 * m + 1) * (1 + (N : ℝ) * θ)) := by ring
          _ ≤ C_up * (max (δ / 2) C_rho' * ((N : ℝ) * θ) * W) * (N : ℝ) ^ d := hup'
          _ = (C_moll * W * (N : ℝ) ^ d) * ((N : ℝ) * θ) := by dsimp only [C_moll]; ring
          _ ≤ (C_moll * W * (N : ℝ) ^ d) * (1 + (N : ℝ) * θ) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
                (mul_nonneg (mul_nonneg hCmoll_nn hW_nn) (pow_nonneg hNpos.le _))
      exact le_of_mul_le_mul_right hdiv (by positivity)
    have hbd₂ : |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
        (1 + (N : ℝ) * θ) ^ (2 * m + 1) ≤ C_rem * W * (N : ℝ) ^ d := by
      rcases eq_or_ne m 0 with rfl | hm0
      · have hCrem : C_rem = C_triv' * (1 + 2 * Real.pi) * (1 + δ / 2) := by
          dsimp only [C_rem]; simp
        have hK1 := abs_tsum_sub_bumpMollify_K1_le hd hδ hCtriv'_pos hCtriv' hN
          (by simpa using hη) hη₀ hηB hθ hsmall
        simpa only [hCrem, mul_zero, zero_add, pow_one, show (2 : ℕ) = 2 from rfl] using hK1
      · have hCrem : C_rem = C_dn * (1 + δ / 2) := by dsimp only [C_rem]; simp [hm0]
        have hmax : max m 1 = m := by omega
        have hdn := hCdn N hN η₂ (by
          simpa only [hmax] using
            (hη.sub (hη₁_cd.of_le (by norm_cast; omega))).of_le (by norm_cast; omega))
          hη₂_0 hη₂_B θ hθ
        rw [hmax] at hdn
        have hW₂_bd :
            ((range (2 * m + 1)).sup' nonempty_range_add_one
              fun β ↦ ∫ u : ℝ, |iteratedDeriv β η₂ u|) ≤ ε * W := by
          refine sup'_le nonempty_range_add_one _ fun β hβ ↦ ?_
          have hβ' : β + 1 ≤ 2 * m + 1 := by rw [mem_range] at hβ; omega
          exact (integral_abs_iteratedDeriv_sub_bumpMollify_le hβ' hε_pos hη hη₀ hηB).trans
            (mul_le_mul_of_nonneg_left (hW_bd (β + 1) hβ') hε_pos.le)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + (N : ℝ) * θ) ^ (2 * m))] at hdn
        have hdn' := hdn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₂_bd
          hCdn_pos.le) (by positivity))
        have h1Nθ_le : 1 + (N : ℝ) * θ ≤ (1 + δ / 2) * ((N : ℝ) * θ) := by
          have : 1 ≤ (δ / 2) * ((N : ℝ) * θ) := by have := (div_lt_iff₀' hδ).mp hsmall; linarith
          linarith
        rw [hCrem, show 2 * m + 1 = (2 * m) + 1 by omega, pow_succ]
        calc |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
              ((1 + (N : ℝ) * θ) ^ (2 * m) * (1 + (N : ℝ) * θ))
            ≤ (C_dn * (ε * W) * (N : ℝ) ^ d) * (1 + (N : ℝ) * θ) := by
              calc _ = (|∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
                    (1 + (N : ℝ) * θ) ^ (2 * m)) * (1 + (N : ℝ) * θ) := by ring
                _ ≤ (C_dn * (ε * W) * (N : ℝ) ^ d) * (1 + (N : ℝ) * θ) :=
                    mul_le_mul_of_nonneg_right hdn' (by positivity)
          _ ≤ (C_dn * (ε * W) * (N : ℝ) ^ d) * ((1 + δ / 2) * ((N : ℝ) * θ)) :=
              mul_le_mul_of_nonneg_left h1Nθ_le (by positivity)
          _ = C_dn * (1 + δ / 2) * W * (N : ℝ) ^ d * (ε * ((N : ℝ) * θ)) := by ring
          _ = C_dn * (1 + δ / 2) * W * (N : ℝ) ^ d := by
              have hεNθ : ε * ((N : ℝ) * θ) = 1 := by
                dsimp only [ε]; field_simp [hNpos.ne', hθ_pos.ne']
              rw [hεNθ, mul_one]
    calc |∑' k : ℕ, η ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
          (1 + (N : ℝ) * θ) ^ (2 * m + 1)
        = |((∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)) +
            (∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)))| *
            (1 + (N : ℝ) * θ) ^ (2 * m + 1) := by rw [hsplit_sum]
      _ ≤ (|∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| +
            |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)|) *
            (1 + (N : ℝ) * θ) ^ (2 * m + 1) :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ = |∑' k : ℕ, η₁ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
            (1 + (N : ℝ) * θ) ^ (2 * m + 1) +
          |∑' k : ℕ, η₂ ((k : ℝ) / (N : ℝ)) * sphereZonalPoly d k (Real.cos θ)| *
            (1 + (N : ℝ) * θ) ^ (2 * m + 1) := add_mul _ _ _
      _ ≤ C_moll * W * (N : ℝ) ^ d + C_rem * W * (N : ℝ) ^ d := add_le_add hbd₁ hbd₂
      _ = (C_moll + C_rem) * W * (N : ℝ) ^ d := by ring
      _ ≤ max C_sm (C_moll + C_rem) * W * (N : ℝ) ^ d := by
          gcongr; exact le_max_right _ _

/-- **General-order $W^{K,1}$ spherical zonal kernel localization**: for EVERY sphere dimension
`1 ≤ d` ($\mathbb{S}^d \subset \mathbb{R}^{d+1}$), EVERY regularity order `1 ≤ K` (even or odd),
and `0 < δ < B`, there exists `C > 0` depending only on `d, K, δ, B` such that for all `N ≥ 1`,
all `η ∈ C^K(ℝ)` vanishing outside `(δ, B)`, and all `θ ∈ [0, π]`,
`|∑' m, η(m / N) sphereZonalPoly d m (cos θ)| ≤ C * (sup_{β ≤ K} ‖η^{(β)}‖_{L^1}) * N^d /
(1 + N θ)^K`. -/
theorem abs_tsum_sphereZonalPoly_le {d : ℕ} (hd : 1 ≤ d) {δ B : ℝ} (hδ : 0 < δ)
    (hδB : δ < B) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ K η →
      (∀ t ≤ δ, η t = 0) → (∀ t ≥ B, η t = 0) → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| ≤
        C * ((range (K + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * θ) ^ K := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simpa only [pow_one] using abs_tsum_sphereZonalPoly_one_le hδ hδB hK
  have hd2 : 2 ≤ d := by omega
  rcases Nat.even_or_odd K with ⟨r, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact abs_tsum_sphereZonalPoly_even_le hd2 hδ hδB (by omega : 1 ≤ r)
  · exact abs_tsum_sphereZonalPoly_odd_le hd2 hδ hδB

end GeneralOrderLocalization

end Polynomial
