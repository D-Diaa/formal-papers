module

public import PaperLib.Probability.ParabolicSPDE.BesselDuality

/-!
# Vector-Field Distributional Bessel Duality

This module establishes the vector-field distributional Bessel duality identities for
`besselGradPotentialOp s` (`1 < s < 2` and the endpoint `s = 2`) using a perturbed orthonormal
basis domination estimate (`exists_good_points_grad_bound`) combined with the radial-gradient
subordination majorant from `BesselGradMajorant`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real ENNReal Convolution RealInnerProductSpace Laplacian Gradient ContDiff

namespace ProbabilityTheory

section VectorFieldDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Shared perturbed-orthonormal-basis domination helper for vector-field Bessel duality:
given a full-measure set `S ⊆ E`, radius `A ≥ 1`, and `s > 0`, when `finrank ℝ E ≠ 0` there
exist `d + 1` points `w₀, w j ∈ S` and constants `R₀, C_b > 0` such that for all `‖z‖ ≤ A`,
`‖y‖ ≥ 5 * R₀`, and `v : E`:
`(|⟪z - y, v⟫| + ‖v‖) * H_s(z - y) ≤`
`C_b * (|fderiv G_s (w₀ - y) v| + ∑ j, |fderiv G_s (w j - y) v|)`. -/
private theorem exists_good_points_grad_bound {s A : ℝ} (hs0 : 0 < s) (hA : 1 ≤ A)
    (hd : Module.finrank ℝ E ≠ 0) {S : Set E} (hS : ∀ᵐ x : E ∂volume, x ∈ S) :
    ∃ (w₀ : E) (w : Fin (Module.finrank ℝ E) → E) (R₀ C_b : ℝ),
      w₀ ∈ S ∧ (∀ j, w j ∈ S) ∧ 0 < R₀ ∧ A < 5 * R₀ ∧ 0 < C_b ∧
      ∀ (y z v : E), ‖z‖ ≤ A → 5 * R₀ ≤ ‖y‖ →
        (|⟪z - y, v⟫| + ‖v‖) * besselRadGrad 1 s (z - y) ≤
          C_b * (|fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) v| +
            ∑ j, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) v|) := by
  let e := stdOrthonormalBasis ℝ E
  set d : ℕ := Module.finrank ℝ E
  set r : ℝ := 1 / (4 * (d : ℝ) + 4)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hpick : ∀ c : E, ∃ x ∈ S, x ∈ Metric.ball c r := fun c => by
    have hpos : 0 < (volume : Measure E) (Metric.ball c r) := Metric.measure_ball_pos volume c hr
    have hnot : ¬(volume : Measure E) (S ∩ Metric.ball c r) = 0 := by
      have hsc : (volume : Measure E) Sᶜ = 0 := by rwa [ae_iff] at hS
      have hsub : Metric.ball c r ⊆ (S ∩ Metric.ball c r) ∪ Sᶜ := fun x hx => by
        by_cases hxs : x ∈ S
        · exact Or.inl ⟨hxs, hx⟩
        · exact Or.inr hxs
      intro h0
      have hle : volume (Metric.ball c r) ≤ volume (S ∩ Metric.ball c r) + volume Sᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [h0, hsc, zero_add] at hle
      exact hpos.not_ge hle
    have hne : (S ∩ Metric.ball c r).Nonempty := nonempty_of_measure_ne_zero hnot
    obtain ⟨x, hxS, hxb⟩ := hne
    exact ⟨x, hxS, hxb⟩
  obtain ⟨w₀, hw₀S, hw₀b⟩ := hpick 0
  have hpick_j : ∀ j : Fin d, ∃ x ∈ S, x ∈ Metric.ball (e j) r := fun j => hpick (e j)
  choose w hwS hwb using hpick_j
  have hr_le : r ≤ 1 / 4 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hw₀_norm : ‖w₀‖ < 1 := by
    have h : ‖w₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₀b
    linarith
  have hwj_norm : ∀ j : Fin d, ‖w j‖ < 2 := fun j => by
    have h : ‖w j - e j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwb j
    have hej : ‖e j‖ = 1 := e.orthonormal.1 j
    calc ‖w j‖ = ‖(w j - e j) + e j‖ := by abel_nf
      _ ≤ ‖w j - e j‖ + ‖e j‖ := norm_add_le _ _
      _ < r + 1 := by linarith
      _ < 2 := by linarith
  have hnorm_v_le : ∀ (y v : E), ‖v‖ ≤
      2 * ((d : ℝ) * |⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|) := fun y v => by
    have hv_sum : ‖v‖ ≤ ∑ j : Fin d, |⟪e j, v⟫| := by
      have hrepr : v = ∑ j : Fin d, ⟪e j, v⟫ • e j := (e.sum_repr' v).symm
      calc ‖v‖ = ‖∑ j : Fin d, ⟪e j, v⟫ • e j‖ := by rw [← hrepr]
        _ ≤ ∑ j : Fin d, ‖⟪e j, v⟫ • e j‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |⟪e j, v⟫| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one]
    have hdiff : ∀ j : Fin d, ‖e j - (w j - w₀)‖ ≤ 2 * r := fun j => by
      have h1 : ‖w j - e j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwb j
      have h2 : ‖w₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₀b
      have heq : e j - (w j - w₀) = -(w j - e j) + w₀ := by abel
      rw [heq]
      calc ‖-(w j - e j) + w₀‖ ≤ ‖-(w j - e j)‖ + ‖w₀‖ := norm_add_le _ _
        _ = ‖w j - e j‖ + ‖w₀‖ := by rw [norm_neg]
        _ ≤ 2 * r := by linarith
    have hcoord : ∀ j : Fin d, |⟪e j, v⟫| ≤ |⟪w j - w₀, v⟫| + 2 * r * ‖v‖ := fun j => by
      have hlin : ⟪e j, v⟫ = ⟪w j - w₀, v⟫ + ⟪e j - (w j - w₀), v⟫ := by
        rw [← inner_add_left]; congr 1; abel
      rw [hlin]
      calc |⟪w j - w₀, v⟫ + ⟪e j - (w j - w₀), v⟫|
          ≤ |⟪w j - w₀, v⟫| + |⟪e j - (w j - w₀), v⟫| := abs_add_le _ _
        _ ≤ |⟪w j - w₀, v⟫| + ‖e j - (w j - w₀)‖ * ‖v‖ := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ |⟪w j - w₀, v⟫| + 2 * r * ‖v‖ := by gcongr; exact hdiff j
    have hhalf : (d : ℝ) * (2 * r) ≤ 1 / 2 := by
      dsimp only [r]
      rw [show (d : ℝ) * (2 * (1 / (4 * (d : ℝ) + 4))) = (2 * (d : ℝ)) / (4 * (d : ℝ) + 4) by ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hstep1 : ‖v‖ ≤ (∑ j : Fin d, |⟪w j - w₀, v⟫|) + (1 / 2) * ‖v‖ := by
      calc ‖v‖ ≤ ∑ j : Fin d, |⟪e j, v⟫| := hv_sum
        _ ≤ ∑ j : Fin d, (|⟪w j - w₀, v⟫| + 2 * r * ‖v‖) :=
            Finset.sum_le_sum fun j _ => hcoord j
        _ = (∑ j : Fin d, |⟪w j - w₀, v⟫|) + (d : ℝ) * (2 * r) * ‖v‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
        _ ≤ (∑ j : Fin d, |⟪w j - w₀, v⟫|) + (1 / 2) * ‖v‖ := by
            gcongr
    have hstep2 : ‖v‖ ≤ 2 * ∑ j : Fin d, |⟪w j - w₀, v⟫| := by linarith
    have hsplit : ∑ j : Fin d, |⟪w j - w₀, v⟫| ≤
        (d : ℝ) * |⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫| := by
      calc ∑ j : Fin d, |⟪w j - w₀, v⟫|
          ≤ ∑ j : Fin d, (|⟪w₀ - y, v⟫| + |⟪w j - y, v⟫|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have heq : ⟪w j - w₀, v⟫ = ⟪w j - y, v⟫ - ⟪w₀ - y, v⟫ := by
              rw [← inner_sub_left]; congr 1; abel
            rw [heq]
            calc |⟪w j - y, v⟫ - ⟪w₀ - y, v⟫| ≤ |⟪w j - y, v⟫| + |⟪w₀ - y, v⟫| := abs_sub _ _
              _ = |⟪w₀ - y, v⟫| + |⟪w j - y, v⟫| := add_comm _ _
        _ = (d : ℝ) * |⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    linarith
  set R₀ : ℝ := 2 * (A + 2)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith
  obtain ⟨C_H, hC_H, hH⟩ :=
    PaperLib.ProbabilityTheory.exists_besselRadGrad_shift_le E zero_lt_one hs0 hR₀_pos.le
      (by linarith : R₀ < 4 * R₀)
  set C₁ : ℝ := 1 + 2 * (A + 2) * ((d : ℝ) + 1)
  set C_b : ℝ := C₁ * C_H
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC_b_pos : 0 < C_b := mul_pos hC₁_pos hC_H
  have hA_lt : A < 5 * R₀ := by dsimp only [R₀]; linarith
  refine ⟨w₀, w, R₀, C_b, hw₀S, hwS, hR₀_pos, hA_lt, hC_b_pos, fun y z v hz hy => ?_⟩
  have hzw0 : ‖z - w₀‖ ≤ A + 1 := by
    calc ‖z - w₀‖ ≤ ‖z‖ + ‖w₀‖ := norm_sub_le _ _
      _ ≤ A + 1 := by linarith
  have hinner_z : |⟪z - y, v⟫| + ‖v‖ ≤
      C₁ * (|⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|) := by
    have h1 : |⟪z - y, v⟫| ≤ |⟪w₀ - y, v⟫| + (A + 1) * ‖v‖ := by
      have heq : ⟪z - y, v⟫ = ⟪w₀ - y, v⟫ + ⟪z - w₀, v⟫ := by
        rw [← inner_add_left]; congr 1; abel
      rw [heq]
      calc |⟪w₀ - y, v⟫ + ⟪z - w₀, v⟫| ≤ |⟪w₀ - y, v⟫| + |⟪z - w₀, v⟫| := abs_add_le _ _
        _ ≤ |⟪w₀ - y, v⟫| + ‖z - w₀‖ * ‖v‖ := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ |⟪w₀ - y, v⟫| + (A + 1) * ‖v‖ := by gcongr
    have h2 := hnorm_v_le y v
    have hsum_nn : 0 ≤ ∑ j : Fin d, |⟪w j - y, v⟫| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw0_nn : 0 ≤ |⟪w₀ - y, v⟫| := abs_nonneg _
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hA2_nn : 0 ≤ A + 2 := by linarith
    have hstep : |⟪z - y, v⟫| + ‖v‖ ≤ |⟪w₀ - y, v⟫| + (A + 2) * ‖v‖ := by linarith
    have hmul : (A + 2) * ‖v‖ ≤
        (A + 2) * (2 * ((d : ℝ) * |⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|)) :=
      mul_le_mul_of_nonneg_left h2 hA2_nn
    have hcomb : |⟪w₀ - y, v⟫| +
          (A + 2) * (2 * ((d : ℝ) * |⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|)) ≤
        C₁ * (|⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|) := by
      dsimp only [C₁]
      have h1' : 0 ≤ 2 * (A + 2) * |⟪w₀ - y, v⟫| := by positivity
      have h2' : 0 ≤ (1 + 2 * (A + 2) * (d : ℝ)) * ∑ j : Fin d, |⟪w j - y, v⟫| := by positivity
      linarith
    exact hstep.trans ((add_le_add_right hmul _).trans hcomb)
  have hshift_pt : ∀ u : E, ‖u‖ ≤ 2 →
      besselRadGrad 1 s (z - y) ≤ C_H * besselRadGrad 1 s (u - y) := fun u hu => by
    have huy : 4 * R₀ ≤ ‖u - y‖ := by
      have htri : ‖y‖ - ‖u‖ ≤ ‖u - y‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le y u
      dsimp only [R₀] at hy ⊢; linarith
    have huz : ‖u - z‖ ≤ R₀ := by
      calc ‖u - z‖ ≤ ‖u‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 + A := by linarith
        _ ≤ R₀ := by dsimp only [R₀]; linarith
    have heq : z - y = (u - y) - (u - z) := by abel
    rw [heq]
    exact hH (u - y) (u - z) huz huy
  have hne_pt : ∀ u : E, ‖u‖ ≤ 2 → u - y ≠ 0 := fun u hu h0 => by
    have heq : u = y := sub_eq_zero.1 h0
    subst heq
    dsimp only [R₀] at hy; linarith
  have hw₀_le2 : ‖w₀‖ ≤ 2 := by linarith
  have hH_w0 := hshift_pt w₀ hw₀_le2
  have hH_wj : ∀ j : Fin d, besselRadGrad 1 s (z - y) ≤ C_H * besselRadGrad 1 s (w j - y) :=
    fun j => hshift_pt (w j) (hwj_norm j).le
  have hfd_w0 : |fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) v| =
      |⟪w₀ - y, v⟫| * besselRadGrad 1 s (w₀ - y) := by
    rw [fderiv_besselKernel₁ s (Or.inl (hne_pt w₀ hw₀_le2)) v, abs_mul, abs_neg,
      abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
  have hfd_wj : ∀ j : Fin d, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) v| =
      |⟪w j - y, v⟫| * besselRadGrad 1 s (w j - y) := fun j => by
    rw [fderiv_besselKernel₁ s (Or.inl (hne_pt (w j) (hwj_norm j).le)) v, abs_mul, abs_neg,
      abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
  calc (|⟪z - y, v⟫| + ‖v‖) * besselRadGrad 1 s (z - y)
      ≤ C₁ * (|⟪w₀ - y, v⟫| + ∑ j : Fin d, |⟪w j - y, v⟫|) * besselRadGrad 1 s (z - y) :=
        mul_le_mul_of_nonneg_right hinner_z (besselRadGrad_nonneg 1 hs0 _)
    _ = C₁ * (|⟪w₀ - y, v⟫| * besselRadGrad 1 s (z - y) +
          ∑ j : Fin d, |⟪w j - y, v⟫| * besselRadGrad 1 s (z - y)) := by
        rw [mul_assoc]; congr 1; rw [add_mul, Finset.sum_mul]
    _ ≤ C₁ * (|⟪w₀ - y, v⟫| * (C_H * besselRadGrad 1 s (w₀ - y)) +
          ∑ j : Fin d, |⟪w j - y, v⟫| * (C_H * besselRadGrad 1 s (w j - y))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hH_w0 (abs_nonneg _))
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hH_wj j) (abs_nonneg _)))
          hC₁_pos.le
    _ = C_b * (|fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) v| +
          ∑ j : Fin d, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) v|) := by
        rw [hfd_w0]; simp_rw [hfd_wj, ← mul_assoc, mul_comm _ C_H, mul_assoc, ← Finset.mul_sum]
        dsimp only [C_b]; ring

/-- **Vector-field distributional Bessel duality for `1 < s < 2`**: for any `f : E → E` pairing
integrably with `fderiv φ` for all `φ ∈ C_c^∞(E)` whose order-`s` Bessel gradient convolution
integrand is integrable a.e., and every `φ ∈ C_c^∞(E)`, setting `η := R_s ⋆ (2 φ - Δ φ)` gives
`∫ x, besselGradPotentialOp s f x * η x = - ∫ y, fderiv ℝ φ y (f y)`. -/
theorem integral_besselGradPotentialOp_mul_besselDualityKernel_conv
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) {f : E → E}
    (hf_loc : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => fderiv ℝ φ x (f x)) volume)
    (hf_ae : ∀ᵐ x : E ∂volume,
      Integrable (fun y : E => fderiv ℝ (besselKernel s : E → ℝ) (x - y) (f y)) volume)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E => besselGradPotentialOp s f x *
      (besselDualityKernel s ⋆ fun y => 2 * φ y - Δ φ y) x) volume ∧
    ∫ x : E, besselGradPotentialOp s f x *
        (besselDualityKernel s ⋆ fun y => 2 * φ y - Δ φ y) x =
      -∫ y : E, fderiv ℝ φ y (f y) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hf0 : f = 0 := by ext y; exact hsub.elim _ _
    subst hf0
    simp only [besselGradPotentialOp_zero, zero_mul, Pi.zero_apply, map_zero, integral_zero,
      neg_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨hf_ball, hf_meas⟩ :=
    locallyIntegrable_and_aestronglyMeasurable_of_integrable_fderiv_compactSmooth hf_loc
  set ψ₂ : E → ℝ := fun y => 2 * φ y - Δ φ y
  set η : E → ℝ := besselDualityKernel s ⋆ ψ₂
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hψ₂_cd : ContDiff ℝ 1 ψ₂ :=
    (contDiff_const.mul (hφ.of_le (by simp))).sub ((hφ.of_le (by simp)).laplacian le_rfl)
  have hψ₂_cont : Continuous ψ₂ := hψ₂_cd.continuous
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  obtain ⟨M, hM⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  have hM' : ∀ z : E, |ψ₂ z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  have hM_nn : 0 ≤ M := (abs_nonneg (ψ₂ 0)).trans (hM' 0)
  obtain ⟨M₁, hM₁⟩ :=
    (hψ₂_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψ₂_cs.fderiv ℝ)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hψ₂_cs.isBounded
  set A : ℝ := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right A₀ 1
  have hsupp_A : ∀ z : E, z ∉ Metric.closedBall (0 : E) A → ψ₂ z = 0 := fun z hz => by
    by_contra hne
    exact hz (Metric.closedBall_subset_closedBall (le_max_left A₀ 1) (hA₀ (subset_tsupport _ hne)))
  have hR_int := integrable_besselDualityKernel (E := E) hs0 hs2
  have hη_cont : Continuous η :=
    continuous_convolution_of_integrable_of_bdd_continuous hR_int hψ₂_cont M hM'
  set M_η : ℝ := M * ∫ z : E, |besselDualityKernel s z|
  have hη_bd : ∀ x : E, |η x| ≤ M_η := fun x => abs_convolution_le_of_bdd hR_int hψ₂_cont hM' x
  have hM_η_nn : 0 ≤ M_η := (abs_nonneg (η 0)).trans (hη_bd 0)
  obtain ⟨hη_fd, hη'_cont, hη'_bd⟩ := hasFDerivAt_convolution_of_integrable_of_bdd hR_int
    (fun z => (hψ₂_cd.differentiable (by simp) z).hasFDerivAt) hψ₂_cont
    (hψ₂_cd.continuous_fderiv (by simp)) hM' hM₁
  obtain ⟨C_conv, hC_conv, hconv⟩ :=
    exists_inner_besselRadGrad_conv_abs_besselDualityKernel_le E hs1 hs2
  obtain ⟨w₀, w, R₀, C_b, hw₀, hw, hR₀_pos, hA_lt, hC_b_pos, hgood⟩ :=
    exists_good_points_grad_bound (S := {x : E |
      Integrable (fun y : E => fderiv ℝ (besselKernel s : E → ℝ) (x - y) (f y)) volume})
      hs0 hA1 hd0 hf_ae
  have hgrad_int := integrable_norm_mul_besselRadGrad (E := E) zero_lt_one hs1
  set I_grad : ℝ := ∫ u : E, ‖u‖ * besselRadGrad 1 s u
  have hI_grad_nn : 0 ≤ I_grad := integral_nonneg fun u =>
    mul_nonneg (norm_nonneg u) (besselRadGrad_nonneg 1 hs0 u)
  set F : E × E → ℝ := fun p => fderiv ℝ (besselKernel s : E → ℝ) (p.1 - p.2) (f p.2) * η p.1
  set F_alt : E × E → ℝ := fun p =>
    (-⟪p.1 - p.2, f p.2⟫ * besselRadGrad 1 s (p.1 - p.2)) * η p.1
  have hF_ae_eq : F =ᵐ[(volume : Measure E).prod volume] F_alt := by
    filter_upwards [ae_fst_ne_snd_prod hd0] with p hp
    dsimp only [F, F_alt]
    rw [fderiv_besselKernel₁ s (Or.inl (sub_ne_zero.2 hp)) (f p.2)]
  have hF_alt_meas : AEStronglyMeasurable F_alt ((volume : Measure E).prod volume) := by
    have hin : AEStronglyMeasurable (fun p : E × E => -⟪p.1 - p.2, f p.2⟫)
        ((volume : Measure E).prod volume) :=
      (continuous_inner.comp_aestronglyMeasurable
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hf_meas.comp_snd)).neg
    exact (hin.mul ((measurable_besselRadGrad s).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        (hη_cont.comp continuous_fst).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod volume) :=
    hF_alt_meas.congr hF_ae_eq.symm
  have hnt : Nontrivial E := Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hd0)
  have hF_sec : ∀ y : E, Integrable (fun x : E => F (x, y)) volume := fun y => by
    have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
    have hcongr : (fun x : E => F (x, y)) =ᵐ[volume] fun x => F_alt (x, y) :=
      hne.mono fun x hx => by
        dsimp only [F, F_alt]; rw [fderiv_besselKernel₁ s (Or.inl (sub_ne_zero.2 hx)) (f y)]
    refine Integrable.congr ?_ hcongr.symm
    refine ((hgrad_int.comp_sub_right y).const_mul (‖f y‖ * M_η)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · dsimp only [F_alt]
      exact ((((continuous_inner (𝕜 := ℝ)).comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)).neg.aestronglyMeasurable.mul
        ((measurable_besselRadGrad s).comp
          (measurable_id.sub measurable_const)).aestronglyMeasurable).mul
        hη_cont.aestronglyMeasurable)
    · dsimp only [F_alt]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
      have hcs : |⟪x - y, f y⟫| ≤ ‖x - y‖ * ‖f y‖ := abs_real_inner_le_norm _ _
      have hrad_nn : 0 ≤ besselRadGrad 1 s (x - y) := besselRadGrad_nonneg 1 hs0 _
      calc |⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x|
          ≤ (‖x - y‖ * ‖f y‖) * besselRadGrad 1 s (x - y) * M_η :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcs hrad_nn) (hη_bd x) (abs_nonneg _)
              (by positivity)
        _ = ‖f y‖ * M_η * (‖x - y‖ * besselRadGrad 1 s (x - y)) := by ring
  have hF_prod : Integrable F ((volume : Measure E).prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall hF_sec, ?_⟩
    set B : Set E := Metric.closedBall (0 : E) (5 * R₀)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have h_on_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) B volume := by
      refine ((hf_ball (5 * R₀)).norm.const_mul (M_η * I_grad)).mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas] with y _
      have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (M_η * ‖f y‖) * (‖x - y‖ * besselRadGrad 1 s (x - y)) := by
            refine integral_mono_ae (hF_sec y).norm
              ((hgrad_int.comp_sub_right y).const_mul (M_η * ‖f y‖)) (hne.mono fun x hx => ?_)
            dsimp only [F]
            rw [fderiv_besselKernel₁ s (Or.inl (sub_ne_zero.2 hx)) (f y),
              Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
            have hcs : |⟪x - y, f y⟫| ≤ ‖x - y‖ * ‖f y‖ := abs_real_inner_le_norm _ _
            have hrad_nn : 0 ≤ besselRadGrad 1 s (x - y) := besselRadGrad_nonneg 1 hs0 _
            calc |⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x|
                ≤ (‖x - y‖ * ‖f y‖) * besselRadGrad 1 s (x - y) * M_η :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hcs hrad_nn) (hη_bd x) (abs_nonneg _)
                    (by positivity)
              _ = M_η * ‖f y‖ * (‖x - y‖ * besselRadGrad 1 s (x - y)) := by ring
        _ = (M_η * ‖f y‖) * ∫ x : E, ‖x - y‖ * besselRadGrad 1 s (x - y) := integral_const_mul _ _
        _ = M_η * I_grad * ‖f y‖ := by
            rw [integral_sub_right_eq_self (fun u : E => ‖u‖ * besselRadGrad 1 s u) y]
            dsimp only [I_grad]; ring
    have h_off_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) Bᶜ volume := by
      set K_aux : ℝ := max 1 (2 * Real.Gamma (s / 2))
      have hK_aux_pos : 0 < K_aux := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set C_tail : ℝ := M * volume.real (Metric.closedBall (0 : E) A) * C_conv * K_aux * C_b
      have hC_tail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
      have hdom_int : Integrable (fun y : E =>
          C_tail * (|fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) (f y)| +
            ∑ j, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) (f y)|)) volume := by
        have h0 : Integrable (fun y : E => |fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) (f y)|)
            volume := by simpa only [Real.norm_eq_abs] using hw₀.norm
        have hs_sum : Integrable (fun y : E =>
            ∑ j, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) (f y)|) volume :=
          integrable_finsetSum Finset.univ fun j _ => by
            simpa only [Real.norm_eq_abs] using (hw j).norm
        exact (h0.add hs_sum).const_mul C_tail
      refine hdom_int.integrableOn.mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
      have hy_ge : 5 * R₀ ≤ ‖y‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hy
        exact le_of_not_ge hy
      set S_y : ℝ := |fderiv ℝ (besselKernel s : E → ℝ) (w₀ - y) (f y)| +
        ∑ j, |fderiv ℝ (besselKernel s : E → ℝ) (w j - y) (f y)|
      have hS_y_nn : 0 ≤ S_y :=
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hη_le : ∀ x : E, ENNReal.ofReal |η x| ≤
          ∫⁻ z : E, ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) := fun x => by
        have hconv_eq : η x = ∫ z : E, besselDualityKernel s (x - z) * ψ₂ z := by
          dsimp only [η]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
        have hint_z : Integrable (fun z : E => besselDualityKernel s (x - z) * ψ₂ z) volume := by
          refine ((hR_int.comp_sub_left x).norm.const_mul M).mono'
            (((hR_int.comp_sub_left x).aestronglyMeasurable).mul hψ₂_cont.aestronglyMeasurable)
            (Eventually.of_forall fun z => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM' z) (abs_nonneg _)
        rw [hconv_eq, ← ofReal_integral_eq_lintegral_ofReal
          (hint_z.norm.congr (Eventually.of_forall fun z => by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]))
          (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |∫ z : E, besselDualityKernel s (x - z) * ψ₂ z|
            = ‖∫ z : E, besselDualityKernel s (x - z) * ψ₂ z‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z : E, ‖besselDualityKernel s (x - z) * ψ₂ z‖ := norm_integral_le_integral_norm _
          _ = ∫ z : E, |besselDualityKernel s (x - z)| * |ψ₂ z| :=
              integral_congr_ae (Eventually.of_forall fun z => by
                dsimp only; rw [Real.norm_eq_abs, abs_mul])
      have hlint : ∫⁻ x : E, ENNReal.ofReal
            (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x|) ≤
          ENNReal.ofReal (C_tail * S_y) := by
        have h1 : ∫⁻ x : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x|) ≤
            ∫⁻ x : E, ∫⁻ z : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
              (|besselDualityKernel s (x - z)| * |ψ₂ z|)) := by
          refine lintegral_mono fun x => ?_
          have hnn : 0 ≤ |⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) :=
            mul_nonneg (abs_nonneg _) (besselRadGrad_nonneg 1 hs0 _)
          rw [ENNReal.ofReal_mul hnn]
          calc ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y)) * ENNReal.ofReal |η x|
              ≤ ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y)) *
                  ∫⁻ z : E, ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) := by
                gcongr; exact hη_le x
            _ = ∫⁻ z : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y)) *
                  ENNReal.ofReal (|besselDualityKernel s (x - z)| * |ψ₂ z|) :=
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            _ = ∫⁻ z : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                  (|besselDualityKernel s (x - z)| * |ψ₂ z|)) :=
                lintegral_congr fun z => (ENNReal.ofReal_mul hnn).symm
        have hm_xz : AEMeasurable (Function.uncurry fun x z : E =>
            ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
              (|besselDualityKernel s (x - z)| * |ψ₂ z|)))
            ((volume : Measure E).prod volume) := by
          have hR_sub : AEStronglyMeasurable (fun p : E × E => besselDualityKernel s (p.1 - p.2))
              ((volume : Measure E).prod volume) :=
            hR_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E) volume)
          have hin_x : Measurable (fun p : E × E => |⟪p.1 - y, f y⟫|) :=
            (continuous_inner.comp ((continuous_fst.sub continuous_const).prodMk continuous_const))
              |>.abs.measurable
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            ((hin_x.mul ((measurable_besselRadGrad s).comp
              (measurable_fst.sub measurable_const))).aemeasurable.mul
              ((continuous_abs.comp_aestronglyMeasurable hR_sub).aemeasurable.mul
                (hψ₂_cont.abs.measurable.comp measurable_snd).aemeasurable))
        refine h1.trans ((lintegral_lintegral_swap hm_xz).trans_le ?_)
        have hinner : ∀ z : E,
            ∫⁻ x : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                (|besselDualityKernel s (x - z)| * |ψ₂ z|)) ≤
              (Metric.closedBall (0 : E) A).indicator
                (fun _ => ENNReal.ofReal (M * C_conv * K_aux * C_b * S_y)) z := by
          intro z
          by_cases hz : z ∈ Metric.closedBall (0 : E) A
          · rw [Set.indicator_of_mem hz]
            have hz_norm : ‖z‖ ≤ A := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
            have hzy_ne : z - y ≠ 0 := by
              intro h0
              have hzy_eq : z = y := sub_eq_zero.1 h0
              subst hzy_eq
              linarith
            obtain ⟨hint_u, hbd_u⟩ := hconv (f y) (z - y) (Or.inl hzy_ne)
            have hpull : ∀ x : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                  (|besselDualityKernel s (x - z)| * |ψ₂ z|)) =
                ENNReal.ofReal |ψ₂ z| * ENNReal.ofReal
                  (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                    |besselDualityKernel s (x - z)|) := by
              intro x
              rw [← ENNReal.ofReal_mul (abs_nonneg _)]
              congr 1; ring
            simp_rw [hpull]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hchg_lint : ∫⁻ x : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                  |besselDualityKernel s (x - z)|) =
                ∫⁻ u : E, ENNReal.ofReal (|⟪u, f y⟫| * besselRadGrad 1 s u *
                  |besselDualityKernel s ((z - y) - u)|) := by
              have h1 := lintegral_sub_right_eq_self
                (fun u : E => ENNReal.ofReal (|⟪u, f y⟫| * besselRadGrad 1 s u *
                  |besselDualityKernel s (u + y - z)|)) (μ := (volume : Measure E)) y
              have hl : (fun x : E => ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                    |besselDualityKernel s (x - z)|)) =
                  fun x => ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                    |besselDualityKernel s (x - y + y - z)|) := by
                ext x; rw [sub_add_cancel]
              rw [hl, h1]
              refine lintegral_congr fun u => ?_
              have heq : (z - y) - u = -(u + y - z) := by abel
              rw [heq, besselDualityKernel_neg]
            rw [hchg_lint, ← ofReal_integral_eq_lintegral_ofReal hint_u
              (Eventually.of_forall fun u => mul_nonneg (mul_nonneg (abs_nonneg _)
                (besselRadGrad_nonneg 1 hs0 u)) (abs_nonneg _)),
              ← ENNReal.ofReal_mul (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hM_le := besselGradAuxMajorant_le_besselRadGrad hs0 hs2 hzy_ne
            have hgood_y := hgood y z (f y) hz_norm hy_ge
            have hcomb : |⟪z - y, f y⟫| * besselRadGrad 1 s (z - y) +
                  ‖f y‖ * besselGradAuxMajorant s (z - y) ≤
                K_aux * ((|⟪z - y, f y⟫| + ‖f y‖) * besselRadGrad 1 s (z - y)) := by
              have h1 : |⟪z - y, f y⟫| * besselRadGrad 1 s (z - y) ≤
                  K_aux * (|⟪z - y, f y⟫| * besselRadGrad 1 s (z - y)) := by
                simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 * Real.Gamma (s / 2)))
                  (mul_nonneg (abs_nonneg _) (besselRadGrad_nonneg 1 hs0 _))
              have h2 : ‖f y‖ * besselGradAuxMajorant s (z - y) ≤
                  K_aux * (‖f y‖ * besselRadGrad 1 s (z - y)) := by
                calc ‖f y‖ * besselGradAuxMajorant s (z - y)
                    ≤ ‖f y‖ * (2 * Real.Gamma (s / 2) * besselRadGrad 1 s (z - y)) :=
                      mul_le_mul_of_nonneg_left hM_le (norm_nonneg _)
                  _ = (2 * Real.Gamma (s / 2)) * (‖f y‖ * besselRadGrad 1 s (z - y)) := by ring
                  _ ≤ K_aux * (‖f y‖ * besselRadGrad 1 s (z - y)) :=
                      mul_le_mul_of_nonneg_right (le_max_right 1 _)
                        (mul_nonneg (norm_nonneg _) (besselRadGrad_nonneg 1 hs0 _))
              linarith
            calc |ψ₂ z| * ∫ u : E, |⟪u, f y⟫| * besselRadGrad 1 s u *
                    |besselDualityKernel s ((z - y) - u)|
                ≤ M * (C_conv * (|⟪z - y, f y⟫| * besselRadGrad 1 s (z - y) +
                    ‖f y‖ * besselGradAuxMajorant s (z - y))) :=
                  mul_le_mul (hM' z) hbd_u
                    (integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg _)
                      (besselRadGrad_nonneg 1 hs0 u)) (abs_nonneg _)) hM_nn
              _ ≤ M * (C_conv * (K_aux * ((|⟪z - y, f y⟫| + ‖f y‖) *
                    besselRadGrad 1 s (z - y)))) := by gcongr
              _ ≤ M * (C_conv * (K_aux * (C_b * S_y))) := by gcongr
              _ = M * C_conv * K_aux * C_b * S_y := by ring
          · rw [Set.indicator_of_notMem hz, hsupp_A z hz, abs_zero]
            simp_rw [mul_zero, ENNReal.ofReal_zero, lintegral_zero]
            exact le_rfl
        calc ∫⁻ z : E, ∫⁻ x : E, ENNReal.ofReal (|⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) *
                (|besselDualityKernel s (x - z)| * |ψ₂ z|))
            ≤ ∫⁻ z : E, (Metric.closedBall (0 : E) A).indicator
                (fun _ => ENNReal.ofReal (M * C_conv * K_aux * C_b * S_y)) z :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (M * C_conv * K_aux * C_b * S_y) *
                volume (Metric.closedBall (0 : E) A) :=
              lintegral_indicator_const measurableSet_closedBall _
          _ = ENNReal.ofReal (C_tail * S_y) := by
              rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp only [C_tail, Measure.real]; ring
      have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
      have hcongr_norm : ∫ x : E, ‖F (x, y)‖ =
          ∫ x : E, |⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x| := by
        refine integral_congr_ae (hne.mono fun x hx => ?_)
        dsimp only [F]
        rw [fderiv_besselKernel₁ s (Or.inl (sub_ne_zero.2 hx)) (f y), Real.norm_eq_abs,
          abs_mul, abs_mul, abs_neg, abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
      have hint_alt : Integrable (fun x : E =>
          |⟪x - y, f y⟫| * besselRadGrad 1 s (x - y) * |η x|) volume := by
        refine (hF_sec y).norm.congr (hne.mono fun x hx => ?_)
        dsimp only [F]
        rw [fderiv_besselKernel₁ s (Or.inl (sub_ne_zero.2 hx)) (f y), Real.norm_eq_abs,
          abs_mul, abs_mul, abs_neg, abs_of_nonneg (besselRadGrad_nonneg 1 hs0 _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hcongr_norm,
        ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_tail_nn hS_y_nn),
        ofReal_integral_eq_lintegral_ofReal hint_alt
          (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (abs_nonneg _)
            (besselRadGrad_nonneg 1 hs0 _)) (abs_nonneg _))]
      exact hlint
    have hunion := h_on_B.union h_off_B
    rw [union_compl_self, integrableOn_univ] at hunion
    exact hunion
  have hlhs_eq : (fun x : E => ∫ y : E, F (x, y)) =
      fun x : E => besselGradPotentialOp s f x * η x := by
    ext x; dsimp only [F]; rw [integral_mul_const, besselGradPotentialOp_def]
  have hint_lhs : Integrable (fun x : E => besselGradPotentialOp s f x * η x) volume := by
    rw [← hlhs_eq]; exact hF_prod.integral_prod_left
  refine ⟨hint_lhs, ?_⟩
  rw [← hlhs_eq, integral_integral_swap hF_prod, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hchg : ∫ x : E, F (x, y) =
      ∫ u : E, fderiv ℝ (besselKernel s : E → ℝ) (-u) (f y) * η (y - u) := by
    have h := integral_sub_left_eq_self
      (fun u : E => fderiv ℝ (besselKernel s : E → ℝ) (-u) (f y) * η (y - u)) volume y
    simpa only [F, neg_sub, sub_sub_cancel] using h
  have hne0 : ∀ᵐ u : E ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  have hodd : ∫ u : E, fderiv ℝ (besselKernel s : E → ℝ) (-u) (f y) * η (y - u) =
      -∫ u : E, fderiv ℝ (besselKernel s : E → ℝ) u (f y) * η (y - u) := by
    rw [← integral_neg]
    refine integral_congr_ae (hne0.mono fun u hu => ?_)
    dsimp only
    rw [fderiv_besselKernel_neg₁ s (Or.inl hu) (f y)]; ring
  rw [hchg, hodd,
    fderiv_besselKernel_conv_eq hs1 hη_fd hη_cont hη'_cont hη_bd hη'_bd y (f y)]
  have hinv : (besselKernel s ⋆ η) = φ := by
    ext x; exact besselKernel_conv_besselDualityKernel_conv_two_sub_laplacian hs0 hs2 hφ2 hc x
  rw [hinv]

/-- **Endpoint vector-field distributional Bessel duality at `s = 2`**: for any `f : E → E` pairing
integrably with `fderiv φ` for all `φ ∈ C_c^∞(E)` whose order-`2` Bessel gradient convolution
integrand is integrable a.e., and every `φ ∈ C_c^∞(E)`,
`∫ x, besselGradPotentialOp 2 f x * (φ x - Δ φ x) = - ∫ y, fderiv ℝ φ y (f y)`. -/
theorem integral_besselGradPotentialOp_two_mul_sub_laplacian {f : E → E}
    (hf_loc : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun x : E => fderiv ℝ φ x (f x)) volume)
    (hf_ae : ∀ᵐ x : E ∂volume,
      Integrable (fun y : E => fderiv ℝ (besselKernel 2 : E → ℝ) (x - y) (f y)) volume)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E => besselGradPotentialOp 2 f x * (φ x - Δ φ x)) volume ∧
    ∫ x : E, besselGradPotentialOp 2 f x * (φ x - Δ φ x) =
      -∫ y : E, fderiv ℝ φ y (f y) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hf0 : f = 0 := by ext y; exact hsub.elim _ _
    subst hf0
    simp only [besselGradPotentialOp_zero, zero_mul, Pi.zero_apply, map_zero, integral_zero,
      neg_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩
  obtain ⟨hf_ball, hf_meas⟩ :=
    locallyIntegrable_and_aestronglyMeasurable_of_integrable_fderiv_compactSmooth hf_loc
  set η : E → ℝ := fun y => φ y - Δ φ y
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hη_cd : ContDiff ℝ 1 η :=
    (hφ.of_le (by simp)).sub ((hφ.of_le (by simp)).laplacian le_rfl)
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_cs : HasCompactSupport η := hc.sub hc.laplacian
  obtain ⟨M, hM⟩ := hη_cont.bounded_above_of_compact_support hη_cs
  have hM' : ∀ z : E, |η z| ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  have hM_nn : 0 ≤ M := (abs_nonneg (η 0)).trans (hM' 0)
  obtain ⟨M₁, hM₁⟩ :=
    (hη_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support (hη_cs.fderiv ℝ)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hη_cs.isBounded
  set A : ℝ := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right A₀ 1
  have hsupp_A : ∀ z : E, z ∉ Metric.closedBall (0 : E) A → η z = 0 := fun z hz => by
    by_contra hne
    exact hz (Metric.closedBall_subset_closedBall (le_max_left A₀ 1) (hA₀ (subset_tsupport _ hne)))
  obtain ⟨w₀, w, R₀, C_b, hw₀, hw, hR₀_pos, hA_lt, hC_b_pos, hgood⟩ :=
    exists_good_points_grad_bound (S := {x : E |
      Integrable (fun y : E => fderiv ℝ (besselKernel 2 : E → ℝ) (x - y) (f y)) volume})
      zero_lt_two hA1 hd0 hf_ae
  have hgrad_int := integrable_norm_mul_besselRadGrad (E := E) zero_lt_one one_lt_two
  set I_grad : ℝ := ∫ u : E, ‖u‖ * besselRadGrad 1 2 u
  have hI_grad_nn : 0 ≤ I_grad := integral_nonneg fun u =>
    mul_nonneg (norm_nonneg u) (besselRadGrad_nonneg 1 zero_lt_two u)
  set F : E × E → ℝ := fun p => fderiv ℝ (besselKernel 2 : E → ℝ) (p.1 - p.2) (f p.2) * η p.1
  set F_alt : E × E → ℝ := fun p =>
    (-⟪p.1 - p.2, f p.2⟫ * besselRadGrad 1 2 (p.1 - p.2)) * η p.1
  have hF_ae_eq : F =ᵐ[(volume : Measure E).prod volume] F_alt := by
    filter_upwards [ae_fst_ne_snd_prod hd0] with p hp
    dsimp only [F, F_alt]
    rw [fderiv_besselKernel₁ 2 (Or.inl (sub_ne_zero.2 hp)) (f p.2)]
  have hF_alt_meas : AEStronglyMeasurable F_alt ((volume : Measure E).prod volume) := by
    have hin : AEStronglyMeasurable (fun p : E × E => -⟪p.1 - p.2, f p.2⟫)
        ((volume : Measure E).prod volume) :=
      (continuous_inner.comp_aestronglyMeasurable
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hf_meas.comp_snd)).neg
    exact (hin.mul ((measurable_besselRadGrad 2).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        (hη_cont.comp continuous_fst).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod volume) :=
    hF_alt_meas.congr hF_ae_eq.symm
  have hnt : Nontrivial E := Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero hd0)
  have hF_sec : ∀ y : E, Integrable (fun x : E => F (x, y)) volume := fun y => by
    have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
    have hcongr : (fun x : E => F (x, y)) =ᵐ[volume] fun x => F_alt (x, y) :=
      hne.mono fun x hx => by
        dsimp only [F, F_alt]; rw [fderiv_besselKernel₁ 2 (Or.inl (sub_ne_zero.2 hx)) (f y)]
    refine Integrable.congr ?_ hcongr.symm
    refine ((hgrad_int.comp_sub_right y).const_mul (‖f y‖ * M)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · dsimp only [F_alt]
      exact ((((continuous_inner (𝕜 := ℝ)).comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)).neg.aestronglyMeasurable.mul
        ((measurable_besselRadGrad 2).comp
          (measurable_id.sub measurable_const)).aestronglyMeasurable).mul
        hη_cont.aestronglyMeasurable)
    · dsimp only [F_alt]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (besselRadGrad_nonneg 1 zero_lt_two _)]
      have hcs : |⟪x - y, f y⟫| ≤ ‖x - y‖ * ‖f y‖ := abs_real_inner_le_norm _ _
      have hrad_nn : 0 ≤ besselRadGrad 1 2 (x - y) := besselRadGrad_nonneg 1 zero_lt_two _
      calc |⟪x - y, f y⟫| * besselRadGrad 1 2 (x - y) * |η x|
          ≤ (‖x - y‖ * ‖f y‖) * besselRadGrad 1 2 (x - y) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcs hrad_nn) (hM' x) (abs_nonneg _)
              (by positivity)
        _ = ‖f y‖ * M * (‖x - y‖ * besselRadGrad 1 2 (x - y)) := by ring
  have hF_prod : Integrable F ((volume : Measure E).prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall hF_sec, ?_⟩
    set B : Set E := Metric.closedBall (0 : E) (5 * R₀)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have h_on_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) B volume := by
      refine ((hf_ball (5 * R₀)).norm.const_mul (M * I_grad)).mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas] with y _
      have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (M * ‖f y‖) * (‖x - y‖ * besselRadGrad 1 2 (x - y)) := by
            refine integral_mono_ae (hF_sec y).norm
              ((hgrad_int.comp_sub_right y).const_mul (M * ‖f y‖)) (hne.mono fun x hx => ?_)
            dsimp only [F]
            rw [fderiv_besselKernel₁ 2 (Or.inl (sub_ne_zero.2 hx)) (f y),
              Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (besselRadGrad_nonneg 1 zero_lt_two _)]
            have hcs : |⟪x - y, f y⟫| ≤ ‖x - y‖ * ‖f y‖ := abs_real_inner_le_norm _ _
            have hrad_nn : 0 ≤ besselRadGrad 1 2 (x - y) := besselRadGrad_nonneg 1 zero_lt_two _
            calc |⟪x - y, f y⟫| * besselRadGrad 1 2 (x - y) * |η x|
                ≤ (‖x - y‖ * ‖f y‖) * besselRadGrad 1 2 (x - y) * M :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hcs hrad_nn) (hM' x) (abs_nonneg _)
                    (by positivity)
              _ = M * ‖f y‖ * (‖x - y‖ * besselRadGrad 1 2 (x - y)) := by ring
        _ = (M * ‖f y‖) * ∫ x : E, ‖x - y‖ * besselRadGrad 1 2 (x - y) := integral_const_mul _ _
        _ = M * I_grad * ‖f y‖ := by
            rw [integral_sub_right_eq_self (fun u : E => ‖u‖ * besselRadGrad 1 2 u) y]
            dsimp only [I_grad]; ring
    have h_off_B : IntegrableOn (fun y : E => ∫ x : E, ‖F (x, y)‖) Bᶜ volume := by
      set C_tail : ℝ := M * volume.real (Metric.closedBall (0 : E) A) * C_b
      have hdom_int : Integrable (fun y : E =>
          C_tail * (|fderiv ℝ (besselKernel 2 : E → ℝ) (w₀ - y) (f y)| +
            ∑ j, |fderiv ℝ (besselKernel 2 : E → ℝ) (w j - y) (f y)|)) volume := by
        have h0 : Integrable (fun y : E => |fderiv ℝ (besselKernel 2 : E → ℝ) (w₀ - y) (f y)|)
            volume := by simpa only [Real.norm_eq_abs] using hw₀.norm
        have hs_sum : Integrable (fun y : E =>
            ∑ j, |fderiv ℝ (besselKernel 2 : E → ℝ) (w j - y) (f y)|) volume :=
          integrable_finsetSum Finset.univ fun j _ => by
            simpa only [Real.norm_eq_abs] using (hw j).norm
        exact (h0.add hs_sum).const_mul C_tail
      refine hdom_int.integrableOn.mono'
        hF_meas.norm.prod_swap.integral_prod_right'.restrict ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with y hy
      have hy_ge : 5 * R₀ ≤ ‖y‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hy
        exact le_of_not_ge hy
      set S_y : ℝ := |fderiv ℝ (besselKernel 2 : E → ℝ) (w₀ - y) (f y)| +
        ∑ j, |fderiv ℝ (besselKernel 2 : E → ℝ) (w j - y) (f y)|
      have hne : ∀ᵐ x : E ∂volume, x ≠ y := by rw [ae_iff]; simp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ x : E, ‖F (x, y)‖
          ≤ ∫ x : E, (Metric.closedBall (0 : E) A).indicator
              (fun _ => M * C_b * S_y) x := by
            refine integral_mono_ae (hF_sec y).norm
              ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall)
              (hne.mono fun x hx => ?_)
            by_cases hxA : x ∈ Metric.closedBall (0 : E) A
            · rw [Set.indicator_of_mem hxA]
              have hx_norm : ‖x‖ ≤ A := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hxA
              have hgood_y := hgood y x (f y) hx_norm hy_ge
              dsimp only [F]
              rw [fderiv_besselKernel₁ 2 (Or.inl (sub_ne_zero.2 hx)) (f y),
                Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (besselRadGrad_nonneg 1 zero_lt_two _)]
              have hle1 : |⟪x - y, f y⟫| * besselRadGrad 1 2 (x - y) ≤
                  (|⟪x - y, f y⟫| + ‖f y‖) * besselRadGrad 1 2 (x - y) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
                  (besselRadGrad_nonneg 1 zero_lt_two _)
              calc |⟪x - y, f y⟫| * besselRadGrad 1 2 (x - y) * |η x|
                  ≤ (C_b * S_y) * M := mul_le_mul (hle1.trans hgood_y) (hM' x)
                    (abs_nonneg _) (by
                      have hS_nn : 0 ≤ S_y := add_nonneg (abs_nonneg _)
                        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                      positivity)
                _ = M * C_b * S_y := by ring
            · rw [Set.indicator_of_notMem hxA]
              dsimp only [F]; rw [hsupp_A x hxA, mul_zero, norm_zero]
        _ = volume.real (Metric.closedBall (0 : E) A) * (M * C_b * S_y) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
        _ = C_tail * S_y := by dsimp only [C_tail]; ring
    have hunion := h_on_B.union h_off_B
    rw [union_compl_self, integrableOn_univ] at hunion
    exact hunion
  have hlhs_eq : (fun x : E => ∫ y : E, F (x, y)) =
      fun x : E => besselGradPotentialOp 2 f x * η x := by
    ext x; dsimp only [F]; rw [integral_mul_const, besselGradPotentialOp_def]
  have hint_lhs : Integrable (fun x : E => besselGradPotentialOp 2 f x * η x) volume := by
    rw [← hlhs_eq]; exact hF_prod.integral_prod_left
  refine ⟨hint_lhs, ?_⟩
  rw [← hlhs_eq, integral_integral_swap hF_prod, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hchg : ∫ x : E, F (x, y) =
      ∫ u : E, fderiv ℝ (besselKernel 2 : E → ℝ) (-u) (f y) * η (y - u) := by
    have h := integral_sub_left_eq_self
      (fun u : E => fderiv ℝ (besselKernel 2 : E → ℝ) (-u) (f y) * η (y - u)) volume y
    simpa only [F, neg_sub, sub_sub_cancel] using h
  have hne0 : ∀ᵐ u : E ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  have hodd : ∫ u : E, fderiv ℝ (besselKernel 2 : E → ℝ) (-u) (f y) * η (y - u) =
      -∫ u : E, fderiv ℝ (besselKernel 2 : E → ℝ) u (f y) * η (y - u) := by
    rw [← integral_neg]
    refine integral_congr_ae (hne0.mono fun u hu => ?_)
    dsimp only
    rw [fderiv_besselKernel_neg₁ 2 (Or.inl hu) (f y)]; ring
  rw [hchg, hodd,
    fderiv_besselKernel_conv_eq one_lt_two
      (fun z => (hη_cd.differentiable (by simp) z).hasFDerivAt)
      hη_cont (hη_cd.continuous_fderiv (by simp)) hM' hM₁ y (f y)]
  have hinv : (besselKernel 2 ⋆ η) = φ := by
    ext x
    have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hφ2 hc x
    rw [convolution_lsmul_swap]
    simpa only [smul_eq_mul, shiftedBesselKernel_one, one_mul, η] using h
  rw [hinv]

end VectorFieldDuality

end ProbabilityTheory
