module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedType
public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedTypeIntegrability
public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics

import PaperLib.Analysis.Complex.PoissonKernelUHP
import PaperLib.Analysis.Nevanlinna.HalfPlane.BlaschkeProduct
import PaperLib.Analysis.Nevanlinna.HalfPlane.HarmonicMajorization
import PaperLib.Analysis.Nevanlinna.HalfPlane.Identities
import PaperLib.Analysis.Nevanlinna.HalfPlane.NevanlinnaFactorization
import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Equivalence of Bounded Type and Bounded Nevanlinna Characteristic on `ℍ`

This module establishes the converse implication of Nevanlinna's bounded-type characterization on
the upper half-plane (Nevanlinna 1925, Satz 1; Gol'dberg–Ostrovskii, Ch. I, Sec. 5, Property 4):
every function `f` meromorphic on an open neighborhood `G ⊇ {z : ℂ | 0 ≤ z.im}` with uniformly
bounded characteristic `uhpCharacteristic f G r ≤ C` (`1 ≤ r`) has bounded type on
`UpperHalfPlane.upperHalfPlaneSet`, yielding the full equivalence between `IsBoundedTypeOn` (and
`IsBoundedTypeOnOnePoint`) on `ℍ` and uniform boundedness of `uhpCharacteristic f G r` on
`[1, ∞)`.

## Main declarations

* `ValueDistribution.isBoundedTypeOn_of_uhpCharacteristic_bddAbove`: bounded `uhpCharacteristic`
  implies `IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet`.
* `ValueDistribution.isBoundedTypeOnOnePoint_of_uhpCharacteristic_bddAbove`: `OnePoint ℂ` version
  of `ValueDistribution.isBoundedTypeOn_of_uhpCharacteristic_bddAbove`.
* `ValueDistribution.isBoundedTypeOn_iff_uhpCharacteristic_isBounded`: `IsBoundedTypeOn f ℍ ↔
  ∃ C ≥ 0, ∀ r ≥ 1, uhpCharacteristic f G r ≤ C`.
* `ValueDistribution.isBoundedTypeOnOnePoint_iff_uhpCharacteristic_isBounded`: `OnePoint ℂ`
  equivalence `IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ)) ℍ ↔
  ∃ C ≥ 0, ∀ r ≥ 1, uhpCharacteristic f G r ≤ C`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory MeromorphicOn Metric PaperLib.Analysis.Complex Real Set Topology
open PaperLib.ValueDistribution

namespace ValueDistribution

private lemma uhpClosure_subset_cc_bt {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

private lemma isConnected_uhp_bt : IsConnected UpperHalfPlane.upperHalfPlaneSet := by
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet :=
    convex_halfSpace_gt ⟨Complex.add_im, fun r z ↦ by simp⟩ 0
  exact hconv.isConnected ⟨Complex.I, by simp⟩

private lemma log_norm_eq_posLog_sub_posLog_inv (x : ℂ) :
    Real.log ‖x‖ = Real.posLog ‖x‖ - Real.posLog ‖x⁻¹‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinv_pos : 0 < ‖x⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hx)
    rcases le_or_gt 1 ‖x‖ with hx1 | hx1
    · have hinv_le : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx1
      rw [Real.posLog_eq_log (by rw [abs_of_pos hpos]; exact hx1),
        (Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_pos hinv_pos]; exact hinv_le), sub_zero]
    · have hinv_ge : 1 ≤ ‖x⁻¹‖ := by rw [norm_inv]; exact (one_le_inv₀ hpos).mpr hx1.le
      rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_pos hpos]; exact hx1.le), zero_sub,
        Real.posLog_eq_log (by rw [abs_of_pos hinv_pos]; exact hinv_ge), norm_inv,
        Real.log_inv, neg_neg]

private lemma integrable_poissonKernelUHP_mul_of_div {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ poissonKernelUHP z t * u t) volume := by
  have hP_bd : ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ t : ℝ, poissonKernelUHP z t ≤ C_P / (1 + t ^ 2) := by
    let C_P : ℝ := (2 / Real.pi) * max ((1 + 4 * z.re ^ 2) / z.im) z.im
    refine ⟨C_P, by positivity, fun t ↦ ?_⟩
    have hnum : 1 + t ^ 2 ≤ 2 * (z.re - t) ^ 2 + (1 + 4 * z.re ^ 2) := by
      nlinarith [sq_nonneg (t - 2 * z.re), sq_nonneg t, sq_nonneg z.re]
    have h1 : 1 + 4 * z.re ^ 2 ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im := by
      calc 1 + 4 * z.re ^ 2 = z.im * ((1 + 4 * z.re ^ 2) / z.im) :=
            (mul_div_cancel₀ _ hz.ne').symm
        _ ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hz.le
    have h2 : z.im ≤ max ((1 + 4 * z.re ^ 2) / z.im) z.im := le_max_right _ _
    have h3 : z.im * (2 * (z.re - t) ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * (z.re - t) ^ 2 := by
      nlinarith [sq_nonneg (z.re - t)]
    have h4 : z.im * (1 + 4 * z.re ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * z.im ^ 2 := by
      nlinarith [sq_nonneg z.im, h1]
    have hratio : z.im * (1 + t ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * ((z.re - t) ^ 2 + z.im ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hnum hz.le]
    have hratio' : (1 / Real.pi) * (z.im * (1 + t ^ 2)) ≤
        (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
          ((z.re - t) ^ 2 + z.im ^ 2)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    rw [poissonKernelUHP_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 / Real.pi * z.im * (1 + t ^ 2)
        = (1 / Real.pi) * (z.im * (1 + t ^ 2)) := by ring
      _ ≤ (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
            ((z.re - t) ^ 2 + z.im ^ 2)) := hratio'
      _ = C_P * ((z.re - t) ^ 2 + z.im ^ 2) := by dsimp only [C_P]; ring
  obtain ⟨C_P, hCP_nn, hCP⟩ := hP_bd
  have hu_meas : AEStronglyMeasurable u volume := by
    have h2 : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
    refine (hu.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr (.of_forall fun t ↦ ?_)
    exact div_mul_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  refine (hu.norm.const_mul C_P).mono'
    ((integrable_poissonKernelUHP hz).aestronglyMeasurable.mul hu_meas)
    (.of_forall fun t ↦ ?_)
  have hP_nn := poissonKernelUHP_nonneg hz t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
  calc poissonKernelUHP z t * |u t|
      ≤ (C_P / (1 + t ^ 2)) * |u t| := by gcongr; exact hCP t
    _ = C_P * ‖u t / (1 + t ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]; ring

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and its upper
half-plane Nevanlinna characteristic satisfies `uhpCharacteristic f G r ≤ C` for all `r ≥ 1`,
then `f` has bounded type on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isBoundedTypeOn_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet := by
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_cc_bt hG
  have hf₀ : MeromorphicOn f G₀ := hf.mono_set (connectedComponentIn_subset G Complex.I)
  have hUhp_sub : UpperHalfPlane.upperHalfPlaneSet ⊆ G₀ := fun z (hz : 0 < z.im) ↦ hG₀ hz.le
  by_cases htop : ∃ w ∈ G₀, meromorphicOrderAt f w = ⊤
  · obtain ⟨w₀, hw₀, hw₀_top⟩ := htop
    have hall_top : ∀ z ∈ G₀, meromorphicOrderAt f z = ⊤ := fun z hz ↦
      hf₀.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_connectedComponentIn hw₀ hz
        hw₀_top
    rw [isBoundedTypeOn_def]
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, differentiableOn_const 0, differentiableOn_const 1,
      ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩, fun _ hz ↦ ?_, ?_⟩
    · have : Filter.NeBot (𝓝[UpperHalfPlane.upperHalfPlaneSet] _) :=
        neBot_of_le (pure_le_nhdsWithin hz)
      exact Filter.Frequently.of_forall fun _ ↦ one_ne_zero
    · have hcod_an : {z : ℂ | AnalyticAt ℂ f z} ∈
          codiscreteWithin UpperHalfPlane.upperHalfPlaneSet :=
        Filter.codiscreteWithin_mono hUhp_sub hf₀.analyticAt_mem_codiscreteWithin
      filter_upwards [Filter.self_mem_codiscreteWithin UpperHalfPlane.upperHalfPlaneSet,
        hcod_an] with z hz hfz
      have hord_top : analyticOrderAt f z = ⊤ := by
        have h := hfz.meromorphicOrderAt_eq
        rw [hall_top z (hUhp_sub hz)] at h
        by_contra hnt
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
        rw [← hn] at h
        simp at h
      have hev0 : ∀ᶠ w in 𝓝 z, f w = 0 := analyticOrderAt_eq_top.mp hord_top
      rw [hev0.self_of_nhds, zero_div]
  · push Not at htop
    obtain ⟨ι₀, ι_inf, p₀, p_inf, O_f, θ, a, hp₀_im, hsum_0, hp_inf_im, hsum_inf, _,
      hOf_an, hOf_prop, hθ_norm, _, hcod_f⟩ :=
      exists_nevanlinna_factorization_of_uhpCharacteristic_bddAbove hGo hG hf htop hC
    obtain ⟨C₁, _, hC₁⟩ :=
      PaperLib.ValueDistribution.uhpCharacteristic_inv_abs_sub_le hGo hG hf
    let u_pos : ℝ → ℝ := fun t ↦ Real.posLog ‖f (t : ℂ)‖
    let u_neg : ℝ → ℝ := fun t ↦ Real.posLog ‖(f (t : ℂ))⁻¹‖
    have hu_pos : Integrable (fun t : ℝ ↦ u_pos t / (1 + t ^ 2)) volume :=
      integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hG hf hC
    have hu_neg : Integrable (fun t : ℝ ↦ u_neg t / (1 + t ^ 2)) volume :=
      integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hG hf.inv
        (C := C + C₁) fun r hr ↦ by linarith [hC r hr, (abs_le.mp (hC₁ r hr)).2]
    obtain ⟨H_pos, hHp_an, hHp_re⟩ := exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable
      hu_pos
    obtain ⟨H_neg, hHn_an, hHn_re⟩ := exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable
      hu_neg
    let O_pos : ℂ → ℂ := fun z ↦ Complex.exp (-H_neg z)
    let O_neg : ℂ → ℂ := fun z ↦ Complex.exp (-H_pos z)
    have hOp_an : AnalyticOnNhd ℂ O_pos UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
      (hHn_an z hz).neg.cexp
    have hOn_an : AnalyticOnNhd ℂ O_neg UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
      (hHp_an z hz).neg.cexp
    have hOp_le : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖O_pos z‖ ≤ 1 :=
      fun z (hz : 0 < z.im) ↦ by
        have hre_nn : 0 ≤ (H_neg z).re := by
          rw [hHn_re z hz]
          exact integral_nonneg fun t ↦ mul_nonneg (poissonKernelUHP_nonneg hz t) Real.posLog_nonneg
        dsimp only [O_pos]
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre_nn)
    have hOn_le : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖O_neg z‖ ≤ 1 :=
      fun z (hz : 0 < z.im) ↦ by
        have hre_nn : 0 ≤ (H_pos z).re := by
          rw [hHp_re z hz]
          exact integral_nonneg fun t ↦ mul_nonneg (poissonKernelUHP_nonneg hz t) Real.posLog_nonneg
        dsimp only [O_neg]
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre_nn)
    let Q₀ : ℂ → ℂ := fun z ↦ (O_f z * O_neg z) / O_pos z
    have hQ₀_diff : DifferentiableOn ℂ Q₀ UpperHalfPlane.upperHalfPlaneSet :=
      (hOf_an.differentiableOn.mul hOn_an.differentiableOn).div hOp_an.differentiableOn
        fun _ _ ↦ Complex.exp_ne_zero _
    have hQ₀_norm : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖Q₀ z‖ = 1 := fun z hz ↦ by
      have hz_pos : 0 < z.im := hz
      have hlog_Q : Real.log ‖Q₀ z‖ = 0 := by
        have hOf_ne : O_f z ≠ 0 := (hOf_prop z hz).1
        have hOn_ne : O_neg z ≠ 0 := Complex.exp_ne_zero _
        have hOp_ne : O_pos z ≠ 0 := Complex.exp_ne_zero _
        dsimp only [Q₀]
        rw [norm_div, norm_mul,
          Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hOf_ne) (norm_ne_zero_iff.mpr hOn_ne))
            (norm_ne_zero_iff.mpr hOp_ne),
          Real.log_mul (norm_ne_zero_iff.mpr hOf_ne) (norm_ne_zero_iff.mpr hOn_ne),
          (hOf_prop z hz).2]
        have hOn_log : Real.log ‖O_neg z‖ = -(H_pos z).re := by
          dsimp only [O_neg]; rw [Complex.norm_exp, Real.log_exp, Complex.neg_re]
        have hOp_log : Real.log ‖O_pos z‖ = -(H_neg z).re := by
          dsimp only [O_pos]; rw [Complex.norm_exp, Real.log_exp, Complex.neg_re]
        rw [hOn_log, hOp_log, hHp_re z hz_pos, hHn_re z hz_pos]
        have hip := integrable_poissonKernelUHP_mul_of_div hu_pos hz_pos
        have hin := integrable_poissonKernelUHP_mul_of_div hu_neg hz_pos
        have heq_int : ∫ t : ℝ, poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖ =
            (∫ t : ℝ, poissonKernelUHP z t * u_pos t) -
              ∫ t : ℝ, poissonKernelUHP z t * u_neg t := by
          rw [← integral_sub hip hin]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [u_pos, u_neg]
          rw [log_norm_eq_posLog_sub_posLog_inv]
          ring
        linarith
      have hpos : 0 < ‖Q₀ z‖ := norm_pos_iff.mpr (div_ne_zero
        (mul_ne_zero (hOf_prop z hz).1 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
      rw [← Real.exp_log hpos, hlog_Q, Real.exp_zero]
    have hQ₀_max : IsMaxOn (norm ∘ Q₀) UpperHalfPlane.upperHalfPlaneSet Complex.I := fun z hz ↦ by
      change ‖Q₀ z‖ ≤ ‖Q₀ Complex.I‖
      rw [hQ₀_norm z hz, hQ₀_norm Complex.I (by simp)]
    have hQ₀_const : Set.EqOn Q₀ (Function.const ℂ (Q₀ Complex.I))
        UpperHalfPlane.upperHalfPlaneSet :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isConnected_uhp_bt.isPreconnected
        UpperHalfPlane.isOpen_upperHalfPlaneSet hQ₀_diff (by simp) hQ₀_max
    let c₀ : ℂ := Q₀ Complex.I
    have hc₀_norm : ‖c₀‖ = 1 := hQ₀_norm Complex.I (by simp)
    have hOf_eq : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, O_f z = c₀ * (O_pos z / O_neg z) :=
      fun z hz ↦ by
        have hq : (O_f z * O_neg z) / O_pos z = c₀ := hQ₀_const hz
        have hOp_ne : O_pos z ≠ 0 := Complex.exp_ne_zero _
        have hOn_ne : O_neg z ≠ 0 := Complex.exp_ne_zero _
        have hmul : O_f z * O_neg z = c₀ * O_pos z := (div_eq_iff hOp_ne).mp hq
        rw [mul_div_assoc', ← hmul, mul_div_cancel_right₀ _ hOn_ne]
    let E₁ : ℂ → ℂ := fun z ↦ if 0 ≤ a then Complex.exp (Complex.I * (a : ℂ) * z) else 1
    let E₂ : ℂ → ℂ := fun z ↦ if 0 ≤ a then 1 else Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * z)
    have hE₁_diff : DifferentiableOn ℂ E₁ UpperHalfPlane.upperHalfPlaneSet := by
      dsimp only [E₁]; split_ifs
      · exact ((differentiable_const _ |>.mul differentiable_id).cexp).differentiableOn
      · exact differentiableOn_const 1
    have hE₂_diff : DifferentiableOn ℂ E₂ UpperHalfPlane.upperHalfPlaneSet := by
      dsimp only [E₂]; split_ifs
      · exact differentiableOn_const 1
      · exact ((differentiable_const _ |>.mul differentiable_id).cexp).differentiableOn
    have hE₁_le : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖E₁ z‖ ≤ 1 := fun z (hz : 0 < z.im) ↦ by
      dsimp only [E₁]; split_ifs with ha
      · rw [Complex.norm_exp, show (Complex.I * (a : ℂ) * z).re = -a * z.im by
          simp [Complex.mul_re, Complex.mul_im]]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      · simp
    have hE₂_le : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖E₂ z‖ ≤ 1 := fun z (hz : 0 < z.im) ↦ by
      dsimp only [E₂]; split_ifs with ha
      · simp
      · have hna : 0 < -a := neg_pos.mpr (not_le.mp ha)
        rw [Complex.norm_exp, show (Complex.I * ((-a : ℝ) : ℂ) * z).re = -(-a) * z.im by
          simp [Complex.mul_re, Complex.mul_im]]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hE_eq : ∀ z : ℂ, E₁ z / E₂ z = Complex.exp (Complex.I * (a : ℂ) * z) := fun z ↦ by
      dsimp only [E₁, E₂]; split_ifs
      · exact div_one _
      · rw [one_div, ← Complex.exp_neg]
        congr 1; push_cast; ring
    have hE₂_ne : ∀ z : ℂ, E₂ z ≠ 0 := fun z ↦ by
      dsimp only [E₂]; split_ifs <;> simp [Complex.exp_ne_zero]
    let B₀ : ℂ → ℂ := uhpBlaschkeProd p₀
    let B_inf : ℂ → ℂ := uhpBlaschkeProd p_inf
    have hB₀_an : AnalyticOnNhd ℂ B₀ UpperHalfPlane.upperHalfPlaneSet :=
      analyticOnNhd_uhpBlaschkeProd hp₀_im hsum_0
    have hBi_an : AnalyticOnNhd ℂ B_inf UpperHalfPlane.upperHalfPlaneSet :=
      analyticOnNhd_uhpBlaschkeProd hp_inf_im hsum_inf
    let f₁ : ℂ → ℂ := fun z ↦ (θ * c₀) * B₀ z * O_pos z * E₁ z
    let f₂ : ℂ → ℂ := fun z ↦ B_inf z * O_neg z * E₂ z
    have hf₁_diff : DifferentiableOn ℂ f₁ UpperHalfPlane.upperHalfPlaneSet :=
      ((((differentiableOn_const _).mul hB₀_an.differentiableOn).mul hOp_an.differentiableOn).mul
        hE₁_diff)
    have hf₂_diff : DifferentiableOn ℂ f₂ UpperHalfPlane.upperHalfPlaneSet :=
      ((hBi_an.differentiableOn.mul hOn_an.differentiableOn).mul hE₂_diff)
    have hf₁_bdd : BddAbove ((fun z ↦ ‖f₁ z‖) '' UpperHalfPlane.upperHalfPlaneSet) :=
      ⟨1, by
        rintro _ ⟨z, hz, rfl⟩
        have hz_pos : 0 < z.im := hz
        have h1 : ‖θ * c₀‖ = 1 := by rw [norm_mul, hθ_norm, hc₀_norm, mul_one]
        have h2 := norm_uhpBlaschkeProd_le_one hp₀_im hsum_0 hz_pos
        have h3 := hOp_le z hz
        have h4 := hE₁_le z hz
        dsimp only [f₁]
        rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
        calc ‖B₀ z‖ * ‖O_pos z‖ * ‖E₁ z‖ ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num⟩
    have hf₂_bdd : BddAbove ((fun z ↦ ‖f₂ z‖) '' UpperHalfPlane.upperHalfPlaneSet) :=
      ⟨1, by
        rintro _ ⟨z, hz, rfl⟩
        have hz_pos : 0 < z.im := hz
        have h1 := norm_uhpBlaschkeProd_le_one hp_inf_im hsum_inf hz_pos
        have h2 := hOn_le z hz
        have h3 := hE₂_le z hz
        dsimp only [f₂]
        rw [norm_mul, norm_mul]
        calc ‖B_inf z‖ * ‖O_neg z‖ * ‖E₂ z‖ ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num⟩
    have hc_inf : Countable ι_inf := by
      have hsupp : Function.support (fun k : ι_inf ↦ (p_inf k).im / (1 + ‖p_inf k‖ ^ 2)) =
          Set.univ := by
        ext k; simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (div_pos (hp_inf_im k) (by positivity)).ne'
      have hc := hsum_inf.countable_support; rw [hsupp] at hc
      exact Set.countable_univ_iff.mp hc
    have hrange_cnt : (Set.range p_inf).Countable := Set.countable_range p_inf
    obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, (t : ℂ) + Complex.I ∉ Set.range p_inf := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set ℝ) ⊆ (fun t : ℝ ↦ (t : ℂ) + Complex.I) ⁻¹' Set.range p_inf :=
        fun t _ ↦ h t
      have hinj : Function.Injective (fun t : ℝ ↦ (t : ℂ) + Complex.I) := fun t₁ t₂ heq ↦ by
        simpa using congrArg Complex.re heq
      have hc_univ : (Set.univ : Set ℝ).Countable := (hrange_cnt.preimage hinj).mono huniv
      exact absurd (Set.countable_univ_iff.mp hc_univ) not_countable
    let z₀ : ℂ := (t₀ : ℂ) + Complex.I
    have hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < z₀.im; simp [z₀]
    have hBi_z₀ : B_inf z₀ ≠ 0 := by
      rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp_inf_im hsum_inf hz₀]
      rintro ⟨k, hk⟩
      exact ht₀ ⟨k, hk.symm⟩
    have hf₂_z₀ : f₂ z₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hBi_z₀ (Complex.exp_ne_zero _)) (hE₂_ne z₀)
    have hf₂_an := hf₂_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
    rw [isBoundedTypeOn_def]
    refine ⟨f₁, f₂, hf₁_diff, hf₂_diff, hf₁_bdd, hf₂_bdd, fun z hz ↦ ?_, ?_⟩
    · by_contra hnot
      rw [Filter.not_frequently, UpperHalfPlane.isOpen_upperHalfPlaneSet.nhdsWithin_eq hz] at hnot
      exact hf₂_z₀ (hf₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isConnected_uhp_bt.isPreconnected hz (hnot.mono fun _ hw ↦ not_not.mp hw) hz₀)
    · filter_upwards [Filter.self_mem_codiscreteWithin UpperHalfPlane.upperHalfPlaneSet, hcod_f,
        hBi_an.preimage_zero_mem_codiscreteWithin hBi_z₀ hz₀ isConnected_uhp_bt] with
        z hz hfz hBiz
      have hBi_nz : uhpBlaschkeProd p_inf z ≠ 0 := hBiz
      rw [hfz]
      dsimp only [f₁, f₂, B₀, B_inf]
      rw [hOf_eq z hz]
      have hOn_ne : O_neg z ≠ 0 := Complex.exp_ne_zero _
      have hE_z : Complex.exp (Complex.I * (a : ℂ) * z) = E₁ z / E₂ z := (hE_eq z).symm
      rw [hE_z]
      field_simp [hBi_nz, hOn_ne, hE₂_ne z]

/-- Projective `OnePoint ℂ` bounded type from a uniform bound on `uhpCharacteristic`. -/
theorem isBoundedTypeOnOnePoint_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ)) UpperHalfPlane.upperHalfPlaneSet :=
  isBoundedTypeOnOnePoint_coe_iff.mpr
    (isBoundedTypeOn_of_uhpCharacteristic_bddAbove hGo hG hf hC)

/-- **Nevanlinna's bounded-type characterization on `ℍ` (Nevanlinna 1925, Satz 1)**: for a function
`f` meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}`, `f` has bounded type on
`UpperHalfPlane.upperHalfPlaneSet` if and only if `uhpCharacteristic f G r` is uniformly bounded
above for `r ≥ 1`. -/
theorem isBoundedTypeOn_iff_uhpCharacteristic_isBounded
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) :
    IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C :=
  ⟨uhpCharacteristic_isBounded_of_isBoundedTypeOn hGo hG hf,
    fun ⟨_, _, hC⟩ ↦ isBoundedTypeOn_of_uhpCharacteristic_bddAbove hGo hG hf hC⟩

/-- Projective `OnePoint ℂ` equivalence between bounded type on `ℍ` and uniform boundedness of
`uhpCharacteristic f G r` for `r ≥ 1`. -/
theorem isBoundedTypeOnOnePoint_iff_uhpCharacteristic_isBounded
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) :
    IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ)) UpperHalfPlane.upperHalfPlaneSet ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C :=
  isBoundedTypeOnOnePoint_coe_iff.trans
    (isBoundedTypeOn_iff_uhpCharacteristic_isBounded hGo hG hf)

end ValueDistribution
