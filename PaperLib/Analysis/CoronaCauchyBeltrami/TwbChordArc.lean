module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbDifferentiability

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arc-Length Chord-Arc Parameterization and Proof of the TWB Bi-Lipschitz Chord-Arc Theorem

This module completes the pure-proof under standard Lean axioms of the
Teichmüller–Wittich–Belinskii bi-Lipschitz
chord-arc theorem (`Complex.teichmullerWittichBelinskii_biLipschitz_chordArc`):

1. Combining `Complex.exists_uniform_radial_biLipschitz` with
   `Complex.twb_differentiableAt_and_deriv_ne_zero`, the real-axis restriction `f t := ρ (t : ℂ)` is
   everywhere differentiable with `c₁ ≤ ‖deriv f t‖ ≤ c₂` and measurable speed `g t := ‖deriv f t‖`.
2. The arc-length function `S t := ∫ u in (0 : ℝ)..t, ‖deriv f u‖` is a bi-Lipschitz homeomorphism
   `ℝ ≃ ℝ` with `c₁ |s - t| ≤ |S s - S t| ≤ c₂ |s - t|`.
3. By the Lebesgue differentiation theorem (`LocallyIntegrable.ae_hasDerivAt_integral`) and
   Lipschitz preservation of Lebesgue null sets (`LipschitzWith.hausdorffMeasure_image_le` +
   `MeasureTheory.hausdorffMeasure_real`), the arc-length reparameterization `γ u := f (S⁻¹ u)`
   satisfies `‖deriv γ u‖ = 1` almost everywhere, `IsChordArcCurveParam L γ`, and
   `Set.range γ = ρ '' (Complex.ofReal '' Set.univ)`.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open MeasureTheory Filter Topology Set
open scoped Real ENNReal NNReal MeasureTheory

section ArcLengthChordArc

/-- Pure-proof under standard Lean axioms of the Teichmüller–Wittich–Belinskii bi-Lipschitz
chord-arc theorem. -/
theorem teichmullerWittichBelinskii_biLipschitz_chordArc_proof
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) :
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧
        ‖ρ s - ρ t‖ ≤ L * |s - t|) ∧
      (∀ t : ℝ, DifferentiableAt ℂ ρ (t : ℂ) ∧ deriv ρ (t : ℂ) ≠ 0) ∧
      ∃ γ : ℝ → ℂ, IsChordArcCurveParam L γ ∧
        Set.range γ = ρ '' (Complex.ofReal '' Set.univ) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ) ∧ deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0 :=
    fun t ↦ twb_differentiableAt_and_deriv_ne_zero hρ hTWB t
  have hreal_bi : ∀ s t : ℝ, c₁ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ c₂ * |s - t| := by
    intro s t
    have h := hrad t (s : ℂ)
    have hnorm : ‖(s : ℂ) - (t : ℂ)‖ = |s - t| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at h
  let f : ℝ → ℂ := fun t ↦ ρ (t : ℂ)
  have hf_hasDeriv : ∀ t : ℝ, HasDerivAt f (deriv (ρ : ℂ → ℂ) (t : ℂ)) t :=
    fun t ↦ (hdiff t).1.hasDerivAt.comp_ofReal
  let g : ℝ → ℝ := fun t ↦ ‖deriv f t‖
  have hg_bounds : ∀ t : ℝ, c₁ ≤ g t ∧ g t ≤ c₂ := by
    intro t
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hf_hasDeriv t)
    have hnorm_tend : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (f (t + h) - f t)‖) (𝓝[≠] (0 : ℝ))
        (𝓝 ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp hslope
    have h_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
        c₁ ≤ ‖h⁻¹ • (f (t + h) - f t)‖ ∧ ‖h⁻¹ • (f (t + h) - f t)‖ ≤ c₂ := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
      have habs : 0 < |h| := abs_pos.mpr hh
      have hbi := hreal_bi (t + h) t
      rw [add_sub_cancel_left] at hbi
      have hval : ‖h⁻¹ • (f (t + h) - f t)‖ = |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
      rw [hval]
      constructor
      · calc c₁ = |h|⁻¹ * (c₁ * |h|) := by field_simp [habs.ne']
          _ ≤ |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖ :=
              mul_le_mul_of_nonneg_left hbi.1 (inv_nonneg.mpr habs.le)
      · calc |h|⁻¹ * ‖ρ ((t + h : ℝ) : ℂ) - ρ (t : ℂ)‖
            ≤ |h|⁻¹ * (c₂ * |h|) := mul_le_mul_of_nonneg_left hbi.2 (inv_nonneg.mpr habs.le)
          _ = c₂ := by field_simp [habs.ne']
    have hge : c₁ ≤ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ :=
      ge_of_tendsto hnorm_tend (h_ev.mono fun _ h ↦ h.1)
    have hle : ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ≤ c₂ :=
      le_of_tendsto hnorm_tend (h_ev.mono fun _ h ↦ h.2)
    simpa only [g, (hf_hasDeriv t).deriv] using ⟨hge, hle⟩
  have hg_meas : Measurable g := (measurable_deriv f).norm
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (integrableOn_const (C := c₂) hK.measure_lt_top.ne).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hg_bounds u).2)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (hg_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  let S : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hS_zero : S 0 = 0 := intervalIntegral.integral_same
  have hS_sub_le : ∀ {s t : ℝ}, s ≤ t →
      c₁ * (t - s) ≤ S t - S s ∧ S t - S s ≤ c₂ * (t - s) := by
    intro s t hst
    have hsub : S t - S s = ∫ u in s..t, g u := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 s) (hg_int s t)
      linarith
    rw [hsub]
    constructor
    · have h1 := intervalIntegral.integral_mono_on hst intervalIntegrable_const (hg_int s t)
        (fun u _ ↦ (hg_bounds u).1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    · have h2 := intervalIntegral.integral_mono_on hst (hg_int s t) intervalIntegrable_const
        (fun u _ ↦ (hg_bounds u).2)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2
  have hS_bi : ∀ s t : ℝ, c₁ * |s - t| ≤ |S s - S t| ∧ |S s - S t| ≤ c₂ * |s - t| := by
    intro s t
    rcases le_total s t with hst | hts
    · have h := hS_sub_le hst
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
      have hS_nn : 0 ≤ S t - S s := le_trans (mul_nonneg hc₁.le hts_nn) h.1
      rw [abs_sub_comm s t, abs_sub_comm (S s) (S t), abs_of_nonneg hts_nn, abs_of_nonneg hS_nn]
      exact h
    · have h := hS_sub_le hts
      have hst_nn : 0 ≤ s - t := sub_nonneg.mpr hts
      have hS_nn : 0 ≤ S s - S t := le_trans (mul_nonneg hc₁.le hst_nn) h.1
      rw [abs_of_nonneg hst_nn, abs_of_nonneg hS_nn]
      exact h
  have hS_mono : StrictMono S := by
    intro s t hst
    have h := (hS_sub_le hst.le).1
    nlinarith
  have hS_lip : LipschitzWith (Real.toNNReal c₂) S :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Real.coe_toNNReal c₂ hc₂.le, Real.dist_eq, Real.dist_eq]
      exact (hS_bi s t).2
  have hS_cont : Continuous S := hS_lip.continuous
  have hS_surj : Function.Surjective S := by
    intro y
    set a : ℝ := |y| / c₁ + 1
    have ha_pos : 0 < a := by positivity
    have hlow : S (-a) ≤ y := by
      have h := (hS_sub_le (show -a ≤ 0 by linarith)).1
      rw [hS_zero, sub_neg_eq_add, zero_add, zero_sub] at h
      have hca : c₁ * a = |y| + c₁ := by
        simp only [a]
        field_simp [hc₁.ne']
      linarith [neg_abs_le y]
    have hhigh : y ≤ S a := by
      have h := (hS_sub_le ha_pos.le).1
      rw [hS_zero, sub_zero, sub_zero] at h
      have hca : c₁ * a = |y| + c₁ := by
        simp only [a]
        field_simp [hc₁.ne']
      linarith [le_abs_self y]
    have hmem : y ∈ Set.Icc (S (-a)) (S a) := ⟨hlow, hhigh⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show -a ≤ a by linarith) hS_cont.continuousOn hmem
    exact ⟨t, ht⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective S ⟨hS_mono.injective, hS_surj⟩
  let τ : ℝ → ℝ := e.symm
  have hSτ : ∀ u : ℝ, S (τ u) = u := e.apply_symm_apply
  have hτS : ∀ t : ℝ, τ (S t) = t := e.symm_apply_apply
  have hτ_bi : ∀ u v : ℝ, c₂⁻¹ * |u - v| ≤ |τ u - τ v| ∧ |τ u - τ v| ≤ c₁⁻¹ * |u - v| := by
    intro u v
    have h := hS_bi (τ u) (τ v)
    rw [hSτ u, hSτ v] at h
    constructor
    · rw [inv_mul_le_iff₀ hc₂]
      exact h.2
    · rw [le_inv_mul_iff₀ hc₁]
      exact h.1
  have hτ_cont : Continuous τ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₁⁻¹) fun u v ↦ by
      rw [Real.coe_toNNReal c₁⁻¹ (inv_nonneg.mpr hc₁.le), Real.dist_eq, Real.dist_eq]
      exact (hτ_bi u v).2).continuous
  let γ : ℝ → ℂ := fun u ↦ f (τ u)
  set L₀ : ℝ := max 1 (max c₁⁻¹ c₂)
  set L : ℝ := L₀ ^ 2
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  have hL_ge1 : 1 ≤ L := by nlinarith
  have hL₀_le_L : L₀ ≤ L := by nlinarith
  have hc₁_inv_le : c₁⁻¹ ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂_le : c₂ ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hL_inv_le_c₁ : L⁻¹ ≤ c₁ := by
    calc L⁻¹ ≤ L₀⁻¹ := inv_anti₀ hL₀_pos hL₀_le_L
      _ ≤ (c₁⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hc₁) hc₁_inv_le
      _ = c₁ := inv_inv c₁
  have hc₂_le_L : c₂ ≤ L := hc₂_le.trans hL₀_le_L
  have hL_inv_le_ratio : L⁻¹ ≤ c₁ * c₂⁻¹ := by
    have h1 : L₀⁻¹ ≤ c₁ := by
      calc L₀⁻¹ ≤ (c₁⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hc₁) hc₁_inv_le
        _ = c₁ := inv_inv c₁
    have h2 : L₀⁻¹ ≤ c₂⁻¹ := inv_anti₀ hc₂ hc₂_le
    calc L⁻¹ = L₀⁻¹ * L₀⁻¹ := by simp only [L, sq, mul_inv]
      _ ≤ c₁ * c₂⁻¹ := mul_le_mul h1 h2 (inv_nonneg.mpr hL₀_pos.le) hc₁.le
  have hratio_le_L : c₂ * c₁⁻¹ ≤ L := by
    calc c₂ * c₁⁻¹ ≤ L₀ * L₀ := mul_le_mul hc₂_le hc₁_inv_le (inv_nonneg.mpr hc₁.le) hL₀_pos.le
      _ = L := by ring
  refine ⟨L, hL_ge1, ?_, hdiff, γ, ⟨hL_ge1, ?_, ?_⟩, ?_⟩
  · intro s t
    have h := hreal_bi s t
    exact ⟨(mul_le_mul_of_nonneg_right hL_inv_le_c₁ (abs_nonneg _)).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hc₂_le_L (abs_nonneg _))⟩
  · intro u v
    have h1 := hreal_bi (τ u) (τ v)
    have h2 := hτ_bi u v
    constructor
    · calc L⁻¹ * |u - v|
          ≤ (c₁ * c₂⁻¹) * |u - v| := mul_le_mul_of_nonneg_right hL_inv_le_ratio (abs_nonneg _)
        _ = c₁ * (c₂⁻¹ * |u - v|) := by ring
        _ ≤ c₁ * |τ u - τ v| := mul_le_mul_of_nonneg_left h2.1 hc₁.le
        _ ≤ ‖γ u - γ v‖ := h1.1
    · calc ‖γ u - γ v‖
          ≤ c₂ * |τ u - τ v| := h1.2
        _ ≤ c₂ * (c₁⁻¹ * |u - v|) := mul_le_mul_of_nonneg_left h2.2 hc₂.le
        _ = (c₂ * c₁⁻¹) * |u - v| := by ring
        _ ≤ L * |u - v| := mul_le_mul_of_nonneg_right hratio_le_L (abs_nonneg _)
  · have hS_ae : ∀ᵐ t : ℝ ∂volume, HasDerivAt S (g t) t :=
      (LocallyIntegrable.ae_hasDerivAt_integral hg_loc).mono fun t ht ↦ ht 0
    let N : Set ℝ := {t : ℝ | ¬ HasDerivAt S (g t) t}
    have hN_zero : volume N = 0 := ae_iff.mp hS_ae
    have hSN_zero : volume (S '' N) = 0 := by
      have hmeas := hS_lip.hausdorffMeasure_image_le zero_le_one N
      rw [MeasureTheory.hausdorffMeasure_real, hN_zero, mul_zero, nonpos_iff_eq_zero] at hmeas
      exact hmeas
    have h_ae_notMem : ∀ᵐ u : ℝ ∂volume, u ∉ S '' N := by
      rw [ae_iff]
      simp only [not_not]
      exact hSN_zero
    filter_upwards [h_ae_notMem] with u hu
    have ht_notMem : τ u ∉ N := fun h ↦ hu ⟨τ u, h, hSτ u⟩
    have hS_deriv : HasDerivAt S (g (τ u)) (τ u) := not_not.mp ht_notMem
    have hg_pos : 0 < g (τ u) := lt_of_lt_of_le hc₁ (hg_bounds (τ u)).1
    have hτ_deriv : HasDerivAt τ (g (τ u))⁻¹ u :=
      hS_deriv.of_local_left_inverse hτ_cont.continuousAt hg_pos.ne' (Eventually.of_forall hSτ)
    have hf_d : HasDerivAt f (deriv f (τ u)) (τ u) := by
      rw [(hf_hasDeriv (τ u)).deriv]
      exact hf_hasDeriv (τ u)
    have hγ_deriv : HasDerivAt γ ((g (τ u))⁻¹ • deriv f (τ u)) u := hf_d.scomp u hτ_deriv
    rw [hγ_deriv.deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le)]
    exact inv_mul_cancel₀ hg_pos.ne'
  · ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(τ u : ℂ), ⟨τ u, trivial, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, -, rfl⟩, rfl⟩
      exact ⟨S t, by simp [γ, f, hτS]⟩

end ArcLengthChordArc

end Complex
