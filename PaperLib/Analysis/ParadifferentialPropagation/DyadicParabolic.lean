module

public import PaperLib.Analysis.ParadifferentialPropagation.DyadicSchauder
public import PaperLib.Analysis.ParadifferentialPropagation.TransportCommutator

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dyadic Parabolic Energy and Besov Transport–Reaction–Diffusion Estimates

This module bridges distributional linear transport–reaction–diffusion PDEs on `ℝⁿ` with the
abstract dyadic parabolic Schauder engine of `DyadicSchauder` and the Bahouri–Chemin–Danchin
transport commutator theorem of `TransportCommutator`:

1. **Regularized Hilbert-space Grönwall–Duhamel ODE inequality**
   (`TauCeti.BesovSpace.norm_le_exp_duhamel_of_re_inner_deriv_le`):
   differentiating the smooth regularization `√(‖w τ‖² + η²)` (`η > 0`) on `[t₁, t₂]` and sending
   `η → 0⁺` converts the inner-product differential inequality
   `Re ⟨w τ, w' τ⟩ ≤ (M - r) ‖w τ‖² + F τ ‖w τ‖` into the exact exponential Duhamel bound
   `‖w t‖ ≤ e^{M (t - t₁)} (e^{-r (t - t₁)} ‖w t₁‖ + ∫_{t₁}^t e^{-r (t - τ)} F τ dτ)` without
   dividing by `‖w τ‖` where `w τ = 0`.
2. **Continuous block evaluation, Euclidean Besov Laplacian, and annular Bernstein coercivity**
   (`TauCeti.BesovSpace.blockCLM`, `TauCeti.BesovSpace.euclideanBesovLaplacianCLM`,
   `TauCeti.BesovSpace.re_inner_block_euclideanBesovLaplacianCLM`,
   `TauCeti.BesovSpace.exists_annular_laplacian_block_coercivity`):
   Schwartz density in `B^{s + 2}_{2, 1}(ℝⁿ; ℂ)` lifts Green's `L²` identity to every dyadic block
   `Δ_j u`, and reverse Bernstein on dyadic annuli `j + 1 ≥ 1` yields strictly positive viscosity
   dissipation `dyadicHeatRate c₀ j * ‖u.block j‖²` across all `j : ℕ`.
3. **Euclidean Bony scalar action and real-drift divergence integration by parts**
   (`TauCeti.BesovSpace.euclideanSupercriticalToLinftyCLM`,
   `TauCeti.BesovSpace.euclideanBonyActionCLM`,
   `TauCeti.BesovSpace.exists_re_inner_real_drift_block_le`):
   for any real-valued supercritical drift `a : Fin n → B^{n/2 + 1}_{2, 1}(ℝⁿ; ℂ)`, distributional
   integration by parts on `‖Δ_j u‖²` bounds `Re ⟨Δ_j u, a · ∇ Δ_j u⟩_{L²}` by
   `C_div (∑_i ‖∂_i a_i‖_{B^{n/2}_{2, 1}}) ‖Δ_j u‖_{L²}²`, while `euclideanBonyActionCLM` splits
   `Δ_j (a · ∇ u)` into `a · ∇ Δ_j u + euclideanTransportCommutatorBlock`.
4. **Distributional parabolic Besov PDE Duhamel and short-window Schauder energy theorems**
   (`TauCeti.BesovSpace.IsParabolicBesovSolutionOn`,
   `TauCeti.BesovSpace.parabolic_besov_pde_block_duhamel`,
   `TauCeti.BesovSpace.parabolic_besov_pde_energy`,
   `TauCeti.BesovSpace.exists_nontrivial_isParabolicBesovSolutionOn_1D`):
   derives the blockwise exponential Duhamel estimate and closed short-window
   `L^∞_t B^s_{2, 1} ∩ L¹_t B^{s + 2}_{2, 1}` Schauder energy bound directly from the genuine
   distributional PDE on `[t₁, t₂]`, verified by an active 1D solution witness with simultaneously
   nonzero drift gradient, paraproduct potential, and high-frequency solution.

## Main declarations

* `TauCeti.BesovSpace.norm_le_exp_duhamel_of_re_inner_deriv_le`
* `TauCeti.BesovSpace.blockCLM`, `TauCeti.BesovSpace.euclideanBesovLaplacianCLM`,
  `TauCeti.BesovSpace.re_inner_block_euclideanBesovLaplacianCLM`,
  `TauCeti.BesovSpace.exists_annular_laplacian_block_coercivity`
* `TauCeti.BesovSpace.euclideanSupercriticalToLinftyCLM`,
  `TauCeti.BesovSpace.euclideanBonyActionCLM`,
  `TauCeti.BesovSpace.block_sum_euclideanBonyActionCLM_eq`,
  `TauCeti.BesovSpace.exists_re_inner_real_drift_block_le`
* `TauCeti.BesovSpace.IsParabolicBesovSolutionOn`,
  `TauCeti.BesovSpace.parabolic_besov_pde_block_duhamel`,
  `TauCeti.BesovSpace.parabolic_besov_pde_energy`,
  `TauCeti.BesovSpace.exists_nontrivial_isParabolicBesovSolutionOn_1D`
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff ENNReal Laplacian LineDeriv RealInnerProductSpace SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 1. Regularized Hilbert-Space Grönwall–Duhamel ODE Inequality -/

section RegularizedDuhamel

private lemma hasDerivAt_norm_sq_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {w : ℝ → H} {w' : H} {τ : ℝ} (hw : HasDerivAt w w' τ) :
    HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * (inner ℂ (w τ) w').re) τ := by
  have h1 := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt τ (hw.inner ℂ hw)
  have hfn : (RCLike.reCLM ∘ fun s ↦ inner ℂ (w s) (w s)) = fun s ↦ ‖w s‖ ^ 2 := by
    ext s; exact inner_self_eq_norm_sq (𝕜 := ℂ) (w s)
  have hval : RCLike.reCLM (inner ℂ (w τ) w' + inner ℂ w' (w τ)) =
      2 * (inner ℂ (w τ) w').re := by
    change (inner ℂ (w τ) w' + inner ℂ w' (w τ)).re = 2 * (inner ℂ (w τ) w').re
    have hc : inner ℂ w' (w τ) = starRingEnd ℂ (inner ℂ (w τ) w') :=
      (inner_conj_symm (𝕜 := ℂ) w' (w τ)).symm
    rw [Complex.add_re, hc, Complex.conj_re]; ring
  rwa [hfn, hval] at h1

/-- **Regularized Hilbert-space Grönwall–Duhamel ODE inequality.**
If `w : ℝ → H` on `[t₁, t₂]` (`t₁ ≤ t₂`, `0 ≤ r`, `0 ≤ M`) has derivative `w' τ` within
`[t₁, t₂]` with `‖w'‖` and `F ≥ 0` interval-integrable and
`Re ⟨w τ, w' τ⟩ ≤ (M - r) ‖w τ‖² + F τ ‖w τ‖`, then for every `t ∈ [t₁, t₂]`,
`‖w t‖ ≤ e^{M (t - t₁)} (e^{-r (t - t₁)} ‖w t₁‖ + ∫_{t₁}^t e^{-r (t - τ)} F τ dτ)`. -/
theorem norm_le_exp_duhamel_of_re_inner_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {t₁ t₂ r M : ℝ} {w w' : ℝ → H} {F : ℝ → ℝ}
    (ht : t₁ ≤ t₂) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Icc t₁ t₂))
    (hw'_int : IntervalIntegrable (fun τ ↦ ‖w' τ‖) volume t₁ t₂)
    (hF_int : IntervalIntegrable F volume t₁ t₂)
    (hF_nn : ∀ τ ∈ Icc t₁ t₂, 0 ≤ F τ)
    (hw_deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt w (w' τ) (Icc t₁ t₂) τ)
    (hinner : ∀ τ ∈ Icc t₁ t₂, (inner ℂ (w τ) (w' τ)).re ≤ (M - r) * ‖w τ‖ ^ 2 + F τ * ‖w τ‖) :
    ∀ t ∈ Icc t₁ t₂,
      ‖w t‖ ≤ Real.exp (M * (t - t₁)) *
        (Real.exp (-r * (t - t₁)) * ‖w t₁‖ +
          ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * F τ) := by
  intro t ht_mem
  have ht₁ : t₁ ≤ t := ht_mem.1
  have ht₂ : t ≤ t₂ := ht_mem.2
  have hsub : Icc t₁ t ⊆ Icc t₁ t₂ := Icc_subset_Icc_right ht₂
  set RHS : ℝ := Real.exp (M * (t - t₁)) *
    (Real.exp (-r * (t - t₁)) * ‖w t₁‖ + ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * F τ)
  set C_err : ℝ := Real.exp (M * (t₂ - t₁)) * (1 + |r - M| * (t₂ - t₁))
  have hdt₂ : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht
  have hC_err_pos : 0 < C_err := mul_pos (Real.exp_pos _) (by positivity)
  suffices hη_bound : ∀ η : ℝ, 0 < η → ‖w t‖ ≤ RHS + C_err * η by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hη_bound (ε / C_err) (div_pos hε hC_err_pos)
    rwa [mul_div_cancel₀ ε hC_err_pos.ne'] at h1
  intro η hη
  let N : ℝ → ℝ := fun τ ↦ Real.sqrt (‖w τ‖ ^ 2 + η ^ 2)
  let e : ℝ → ℝ := fun τ ↦ Real.exp ((r - M) * (τ - t₁))
  let g : ℝ → ℝ := fun τ ↦ e τ * N τ
  let g' : ℝ → ℝ := fun τ ↦ e τ * ((r - M) * N τ + (inner ℂ (w τ) (w' τ)).re / N τ)
  let φ : ℝ → ℝ := fun τ ↦ e τ * (F τ + |r - M| * η)
  have hsq_pos (τ : ℝ) : 0 < ‖w τ‖ ^ 2 + η ^ 2 := by positivity
  have hN_pos (τ : ℝ) : 0 < N τ := Real.sqrt_pos.2 (hsq_pos τ)
  have hη_le_N (τ : ℝ) : η ≤ N τ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖w τ‖])
  have hw_le_N (τ : ℝ) : ‖w τ‖ ≤ N τ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])
  have hN_sq (τ : ℝ) : N τ ^ 2 = ‖w τ‖ ^ 2 + η ^ 2 := Real.sq_sqrt (hsq_pos τ).le
  have hN_le_add (τ : ℝ) : N τ ≤ ‖w τ‖ + η :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (w τ)]⟩
  have he_cont : Continuous e := by fun_prop
  have hN_cont : ContinuousOn N (Icc t₁ t) :=
    Real.continuous_sqrt.comp_continuousOn (((continuous_norm.comp_continuousOn hw_cont).pow 2).add
      continuousOn_const) |>.mono hsub
  have hg_cont : ContinuousOn g (Icc t₁ t) := he_cont.continuousOn.mul hN_cont
  have hg_at (τ : ℝ) (hτ : τ ∈ Ioo t₁ t) : HasDerivAt g (g' τ) τ := by
    have hτ_Ioo : τ ∈ Ioo t₁ t₂ := ⟨hτ.1, hτ.2.trans_le ht₂⟩
    have hw_at : HasDerivAt w (w' τ) τ :=
      (hw_deriv τ ⟨hτ_Ioo.1.le, hτ_Ioo.2.le⟩).hasDerivAt (Icc_mem_nhds hτ_Ioo.1 hτ_Ioo.2)
    have hN_at : HasDerivAt N ((inner ℂ (w τ) (w' τ)).re / N τ) τ := by
      refine ((Real.hasDerivAt_sqrt (hsq_pos τ).ne').comp τ
        ((hasDerivAt_norm_sq_complex hw_at).add_const (η ^ 2))).congr_deriv ?_
      dsimp only [N]; have hNp := (hN_pos τ).ne'; field_simp [hNp]
    have he_at : HasDerivAt e ((r - M) * e τ) τ :=
      ((((hasDerivAt_id' τ).sub_const t₁).const_mul (r - M)).exp).congr_deriv
        (by dsimp only [e]; ring)
    exact (he_at.mul hN_at).congr_deriv (by dsimp only [g']; ring)
  have huIcc_sub : uIcc t₁ t ⊆ uIcc t₁ t₂ := by rw [uIcc_of_le ht₁, uIcc_of_le ht]; exact hsub
  have hw'_sub : IntervalIntegrable (fun τ ↦ ‖w' τ‖) volume t₁ t := hw'_int.mono_set huIcc_sub
  have hF_sub : IntervalIntegrable F volume t₁ t := hF_int.mono_set huIcc_sub
  have hg'_int : IntervalIntegrable g' volume t₁ t := by
    let B : ℝ → ℝ := fun τ ↦ e τ * (|r - M| * N τ + ‖w' τ‖)
    have hB_int : IntervalIntegrable B volume t₁ t := by
      have h1 : ContinuousOn (fun τ ↦ e τ * (|r - M| * N τ)) (uIcc t₁ t) := by
        rw [uIcc_of_le ht₁]; exact he_cont.continuousOn.mul (continuousOn_const.mul hN_cont)
      simpa only [B, mul_add] using
        h1.intervalIntegrable.add (hw'_sub.continuousOn_mul he_cont.continuousOn)
    have hg'_meas : AEStronglyMeasurable g' (volume.restrict (uIoc t₁ t)) := by
      rw [uIoc_of_le ht₁, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ((aestronglyMeasurable_deriv g volume).mono_measure Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ using (hg_at τ hτ).deriv
    refine hB_int.mono_fun hg'_meas (.of_forall fun τ ↦ ?_)
    dsimp only [g', B, e]
    rw [Real.norm_of_nonneg (by positivity :
        0 ≤ Real.exp ((r - M) * (τ - t₁)) * (|r - M| * N τ + ‖w' τ‖)),
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (Real.exp_nonneg _)
    · rw [abs_mul, abs_of_pos (hN_pos τ)]
    · rw [abs_div, abs_of_pos (hN_pos τ), div_le_iff₀ (hN_pos τ), mul_comm]
      exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (hw_le_N τ) (norm_nonneg _))
  have heF_int : IntervalIntegrable (fun τ ↦ e τ * F τ) volume t₁ t :=
    hF_sub.continuousOn_mul he_cont.continuousOn
  have heη_int : IntervalIntegrable (fun τ ↦ e τ * (|r - M| * η)) volume t₁ t :=
    (he_cont.mul continuous_const).intervalIntegrable t₁ t
  have hφ_int : IntervalIntegrable φ volume t₁ t := by
    simpa only [φ, mul_add] using heF_int.add heη_int
  have hg'_le_φ (τ : ℝ) (hτ : τ ∈ Icc t₁ t) : g' τ ≤ φ τ := by
    have hτ_mem : τ ∈ Icc t₁ t₂ := hsub hτ
    dsimp only [g', φ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine le_of_mul_le_mul_right ?_ (hN_pos τ)
    have hdiv : ((r - M) * N τ + (inner ℂ (w τ) (w' τ)).re / N τ) * N τ =
        (r - M) * (‖w τ‖ ^ 2 + η ^ 2) + (inner ℂ (w τ) (w' τ)).re := by
      rw [add_mul, div_mul_cancel₀ _ (hN_pos τ).ne', mul_assoc, ← sq, hN_sq τ]
    rw [hdiv]
    have h1 : (r - M) * η ^ 2 ≤ |r - M| * η * N τ := by
      calc (r - M) * η ^ 2 ≤ |r - M| * (η * η) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = (|r - M| * η) * η := by ring
        _ ≤ (|r - M| * η) * N τ := mul_le_mul_of_nonneg_left (hη_le_N τ) (by positivity)
    have h2 : F τ * ‖w τ‖ ≤ F τ * N τ := mul_le_mul_of_nonneg_left (hw_le_N τ) (hF_nn τ hτ_mem)
    linarith [hinner τ hτ_mem]
  have hftc : ∫ τ in t₁..t, g' τ = g t - g t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁ hg_cont
      (fun τ hτ ↦ (hg_at τ hτ).hasDerivWithinAt) hg'_int
  have hint_le : ∫ τ in t₁..t, g' τ ≤ ∫ τ in t₁..t, φ τ :=
    intervalIntegral.integral_mono_on ht₁ hg'_int hφ_int hg'_le_φ
  have hgt_le : g t ≤ g t₁ + ∫ τ in t₁..t, φ τ := by linarith
  set E_inv : ℝ := Real.exp ((M - r) * (t - t₁))
  have hE_lhs : E_inv * g t = N t := by
    dsimp only [E_inv, g, e]
    rw [← mul_assoc, ← Real.exp_add, show (M - r) * (t - t₁) + (r - M) * (t - t₁) = 0 by ring,
      Real.exp_zero, one_mul]
  have hE_gt₁ : E_inv * g t₁ ≤
      Real.exp (M * (t - t₁)) * (Real.exp (-r * (t - t₁)) * ‖w t₁‖) +
        Real.exp (M * (t₂ - t₁)) * η := by
    have hg1 : g t₁ = N t₁ := by simp [g, e]
    have hexp_split : E_inv = Real.exp (M * (t - t₁)) * Real.exp (-r * (t - t₁)) := by
      dsimp only [E_inv]; rw [← Real.exp_add]; congr 1; ring
    rw [hg1, hexp_split, mul_assoc]
    have hle1 : Real.exp (M * (t - t₁)) * (Real.exp (-r * (t - t₁)) * N t₁) ≤
        Real.exp (M * (t - t₁)) * (Real.exp (-r * (t - t₁)) * (‖w t₁‖ + η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN_le_add t₁) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    have hexp_r : Real.exp (-r * (t - t₁)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 ht₁])
    have hexp_M : Real.exp (M * (t - t₁)) ≤ Real.exp (M * (t₂ - t₁)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hM)
    have hη_term : Real.exp (M * (t - t₁)) * (Real.exp (-r * (t - t₁)) * η) ≤
        Real.exp (M * (t₂ - t₁)) * η := by
      calc Real.exp (M * (t - t₁)) * (Real.exp (-r * (t - t₁)) * η)
          ≤ Real.exp (M * (t - t₁)) * (1 * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_r hη.le) (Real.exp_nonneg _)
        _ = Real.exp (M * (t - t₁)) * η := by ring
        _ ≤ Real.exp (M * (t₂ - t₁)) * η := mul_le_mul_of_nonneg_right hexp_M hη.le
    linarith
  have hrF_int : IntervalIntegrable (fun τ ↦ Real.exp (-r * (t - τ)) * F τ) volume t₁ t :=
    hF_sub.continuousOn_mul (by fun_prop)
  have hφ_split : ∫ τ in t₁..t, φ τ =
      (∫ τ in t₁..t, e τ * F τ) + ∫ τ in t₁..t, e τ * (|r - M| * η) := by
    simp_rw [show ∀ τ, φ τ = e τ * F τ + e τ * (|r - M| * η) from fun τ ↦ by dsimp [φ]; ring]
    exact intervalIntegral.integral_add heF_int heη_int
  have hE_F : E_inv * (∫ τ in t₁..t, e τ * F τ) ≤
      Real.exp (M * (t - t₁)) * ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * F τ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht₁ (heF_int.const_mul E_inv)
      (hrF_int.const_mul (Real.exp (M * (t - t₁)))) fun τ hτ ↦ ?_
    dsimp only [E_inv, e]
    rw [← mul_assoc, ← Real.exp_add]
    have hexp_le : Real.exp ((M - r) * (t - t₁) + (r - M) * (τ - t₁)) ≤
        Real.exp (M * (t - t₁)) * Real.exp (-r * (t - τ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sub_nonneg.2 hτ.1])
    exact (mul_le_mul_of_nonneg_right hexp_le (hF_nn τ (hsub hτ))).trans_eq (mul_assoc _ _ _)
  have hE_η : E_inv * (∫ τ in t₁..t, e τ * (|r - M| * η)) ≤
      Real.exp (M * (t₂ - t₁)) * (|r - M| * (t₂ - t₁)) * η := by
    rw [← intervalIntegral.integral_const_mul]
    have hconst_le : ∫ τ in t₁..t, E_inv * (e τ * (|r - M| * η)) ≤
        ∫ _ in t₁..t, Real.exp (M * (t₂ - t₁)) * (|r - M| * η) := by
      refine intervalIntegral.integral_mono_on ht₁ (heη_int.const_mul E_inv)
        intervalIntegrable_const fun τ hτ ↦ ?_
      dsimp only [E_inv, e]
      rw [← mul_assoc, ← Real.exp_add]
      have hexp_le : Real.exp ((M - r) * (t - t₁) + (r - M) * (τ - t₁)) ≤
          Real.exp (M * (t₂ - t₁)) :=
        Real.exp_le_exp.2 (by
          have h1 : (M - r) * (t - τ) ≤ M * (t - τ) := by nlinarith [sub_nonneg.2 hτ.2]
          have h2 : M * (t - τ) ≤ M * (t₂ - t₁) :=
            mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hM
          linarith)
      exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
    refine hconst_le.trans ?_
    have hlen : t - t₁ ≤ t₂ - t₁ := by linarith
    calc (t - t₁) * (Real.exp (M * (t₂ - t₁)) * (|r - M| * η))
        ≤ (t₂ - t₁) * (Real.exp (M * (t₂ - t₁)) * (|r - M| * η)) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = Real.exp (M * (t₂ - t₁)) * (|r - M| * (t₂ - t₁)) * η := by ring
  have hmul_tot : N t ≤ E_inv * g t₁ + E_inv * (∫ τ in t₁..t, e τ * F τ) +
      E_inv * (∫ τ in t₁..t, e τ * (|r - M| * η)) := by
    have := mul_le_mul_of_nonneg_left hgt_le (Real.exp_nonneg ((M - r) * (t - t₁)))
    rw [hE_lhs, hφ_split, mul_add, mul_add] at this
    linarith
  calc ‖w t‖ ≤ N t := hw_le_N t
    _ ≤ RHS + C_err * η := by
        dsimp only [RHS, C_err]
        linarith [hmul_tot, hE_gt₁, hE_F, hE_η]

end RegularizedDuhamel

/-! ### 2. Continuous Block Evaluation, Euclidean Besov Laplacian, and Annular Coercivity -/

section BesovBlocksAndLaplacian

section BlockCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Continuous `ℂ`-linear map evaluating the `j`-th Littlewood–Paley block `u ↦ u.block j` from
`BesovSpace F φ s p q` into `Lp F p (volume : Measure E)`. -/
def blockCLM (j : ℕ) : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.block j
      map_add' := fun u v ↦ block_add u v j
      map_smul' := fun c u ↦ block_smul c u j }
    ((2 : ℝ) ^ (-(s * j)))
    fun u ↦ by
      have h1 := rpow_mul_norm_block_le u j
      calc ‖u.block j‖
          = (2 : ℝ) ^ (-(s * j)) * ((2 : ℝ) ^ (s * j) * ‖u.block j‖) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (-(s * j)) * ‖u‖ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Explicit underlying linear map formula for `TauCeti.BesovSpace.blockCLM`. -/
theorem blockCLM_def (j : ℕ) :
    (blockCLM F φ s p q j).toLinearMap =
      { toFun := fun u ↦ u.block j
        map_add' := fun u v ↦ block_add u v j
        map_smul' := fun c u ↦ block_smul c u j } := by
  rfl

variable {F φ s p q}

/-- Applying `blockCLM` returns `u.block j`. -/
@[simp, grind =]
theorem blockCLM_apply (j : ℕ) (u : BesovSpace F φ s p q) :
    blockCLM F φ s p q j u = u.block j := by
  rfl

end BlockCLM

section EuclideanLaplacian

variable {n : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))

/-- Euclidean Besov Laplacian `Δ = ∑_{k = 0}^{n - 1} ∂_k² : B^{s + 2}_{2, 1}(ℝⁿ; ℂ) →L[ℂ]
B^s_{2, 1}(ℝⁿ; ℂ)`. -/
def euclideanBesovLaplacianCLM (s : ℝ) :
    BesovSpace ℂ φ (s + 2) 2 1 →L[ℂ] BesovSpace ℂ φ s 2 1 :=
  (∑ k : Fin n,
    lineDerivOpAddOneCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k) ∘L
      lineDerivOpAddOneCLM ℂ φ (s + 1) 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k)) ∘L
    (copyEquiv ℂ φ 2 1 (by ring : s + 2 = s + 1 + 1)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Explicit definition of `TauCeti.BesovSpace.euclideanBesovLaplacianCLM`. -/
theorem euclideanBesovLaplacianCLM_def (s : ℝ) :
    euclideanBesovLaplacianCLM φ s =
      (∑ k : Fin n,
        lineDerivOpAddOneCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k) ∘L
          lineDerivOpAddOneCLM ℂ φ (s + 1) 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k)) ∘L
        (copyEquiv ℂ φ 2 1
          (by ring : s + 2 = s + 1 + 1)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- On underlying tempered distributions, `euclideanBesovLaplacianCLM` acts by the distributional
Laplacian `Δ`. -/
@[simp, grind =]
theorem toDistr_euclideanBesovLaplacianCLM {s : ℝ} (u : BesovSpace ℂ φ (s + 2) 2 1) :
    (euclideanBesovLaplacianCLM φ s u).toDistr = Δ u.toDistr := by
  have hsum : ∀ (f : Fin n → BesovSpace ℂ φ s 2 1) (A : Finset (Fin n)),
      (∑ k ∈ A, f k).toDistr = ∑ k ∈ A, (f k).toDistr :=
    map_sum (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : BesovSpace ℂ φ s 2 1 →+
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
  rw [euclideanBesovLaplacianCLM_def]
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hsum, toDistr_lineDerivOpAddOneCLM, toDistr_copyEquiv,
    TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]

private lemma complex_real_inner_eq_re_inner (z w : ℂ) :
    ⟪z, w⟫ = (inner ℂ z w).re := by
  simp [Complex.inner, RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma schwartz_lineDerivOpCLM_block_eq {s : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (j : ℕ) :
    (lineDerivOpCLM ℂ φ s 2 1 v (SchwartzMap.toBesovSpaceCLM ℂ φ s 2 1 f)).block j =
      (∂_{v} (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f)).toLp 2 := by
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply, coe_block_lineDerivOpCLM,
    SchwartzMap.block_toBesovSpaceCLM, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq, lineDerivOp_toTemperedDistributionCLM_eq]

/-- **Blockwise `L²` Green identity for the Euclidean Besov Laplacian.**
For every `u ∈ B^{s + 2}_{2, 1}(ℝⁿ; ℂ)` and `j : ℕ`,
`Re ⟨Δ_j u, Δ_j (Δ u)⟩_{L²} = - ∑_{k = 0}^{n - 1} ‖Δ_j (∂_k u)‖_{L²}²`. -/
theorem re_inner_block_euclideanBesovLaplacianCLM {s : ℝ} (u : BesovSpace ℂ φ (s + 2) 2 1)
    (j : ℕ) :
    (inner ℂ (u.block j) ((euclideanBesovLaplacianCLM φ s u).block j)).re =
      - ∑ k : Fin n,
        ‖(lineDerivOpCLM ℂ φ (s + 2) 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k) u).block j‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toBesovSpaceCLM (F := ℂ) φ (s + 2) (p := 2) (q := 1)
      ENNReal.ofNat_ne_top ENNReal.one_ne_top) u ?_ fun f ↦ ?_
  · exact isClosed_eq
      (by fun_prop : Continuous fun v : BesovSpace ℂ φ (s + 2) 2 1 ↦
        (inner ℂ (blockCLM ℂ φ (s + 2) 2 1 j v)
          (blockCLM ℂ φ s 2 1 j (euclideanBesovLaplacianCLM φ s v))).re)
      (by fun_prop : Continuous fun v : BesovSpace ℂ φ (s + 2) 2 1 ↦
        - ∑ k : Fin n,
          ‖blockCLM ℂ φ (s + 2 - 1) 2 1 j (lineDerivOpCLM ℂ φ (s + 2) 2 1 (b k) v)‖ ^ 2)
  · set u_f := SchwartzMap.toBesovSpaceCLM ℂ φ (s + 2) 2 1 f
    set ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f
    have hu_blk : u_f.block j = ψ.toLp 2 := SchwartzMap.block_toBesovSpaceCLM f j
    have hdu_blk (k : Fin n) :
        (lineDerivOpCLM ℂ φ (s + 2) 2 1 (EuclideanSpace.basisFun (Fin n) ℝ k) u_f).block j =
        (∂_{b k} ψ).toLp 2 := schwartz_lineDerivOpCLM_block_eq φ (b k) f j
    have hlap_blk : (euclideanBesovLaplacianCLM φ s u_f).block j = (Δ ψ).toLp 2 := by
      refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, coe_block, toDistr_euclideanBesovLaplacianCLM,
        TemperedDistribution.laplacian_eq_sum b, map_sum, Lp.toTemperedDistribution_toLp_eq,
        SchwartzMap.laplacian_eq_sum b, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let u1 := lineDerivOpCLM ℂ φ (s + 2) 2 1 (b k) u_f
      let u2 := lineDerivOpCLM ℂ φ (s + 2 - 1) 2 1 (b k) u1
      have hcomm1 : littlewoodPaleyBlock ℂ φ j (∂_{b k} (∂_{b k} u_f.toDistr)) =
          ∂_{b k} (∂_{b k} (u_f.block j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
        calc littlewoodPaleyBlock ℂ φ j (∂_{b k} (∂_{b k} u_f.toDistr))
            = littlewoodPaleyBlock ℂ φ j u2.toDistr := by simp only [u2, u1, toDistr_lineDerivOpCLM]
          _ = (u2.block j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := (coe_block u2 j).symm
          _ = ∂_{b k} (u1.block j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
                coe_block_lineDerivOpCLM (b k) u1 j
          _ = ∂_{b k} (∂_{b k} (u_f.block j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
                rw [coe_block_lineDerivOpCLM (b k) u_f j]
      rw [hcomm1, hu_blk, Lp.toTemperedDistribution_toLp_eq,
        lineDerivOp_toTemperedDistributionCLM_eq, lineDerivOp_toTemperedDistributionCLM_eq]
    rw [hu_blk, hlap_blk]; simp_rw [hdu_blk]
    have hinner_eq : (inner ℂ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        ((Δ ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).re = ∫ x, ⟪ψ x, Δ ψ x⟫ := by
      have hae : (fun x ↦ inner ℂ (ψ.toLp 2 volume x) ((Δ ψ).toLp 2 volume x)) =ᵐ[volume]
          fun x ↦ inner ℂ (ψ x) (Δ ψ x) := by
        filter_upwards [ψ.coeFn_toLp 2 volume, (Δ ψ).coeFn_toLp 2 volume] with x h1 h2; rw [h1, h2]
      have hint_c : Integrable (fun x ↦ inner ℂ (ψ x) (Δ ψ x)) volume :=
        (L2.integrable_inner (𝕜 := ℂ) (ψ.toLp 2 volume) ((Δ ψ).toLp 2 volume)).congr hae
      rw [L2.inner_def, integral_congr_ae hae]
      simpa only [Complex.reCLM_apply, ← complex_real_inner_eq_re_inner] using
        (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hinner_eq, SchwartzMap.integral_inner_laplacian_right_self_eq_neg_sum b ψ]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ((∂_{b k} ψ).memLp 2 volume).norm_toLp_sq.symm

private lemma block_succ_eq_zero_of_fin_zero (φ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 0)))
    {s : ℝ} (u : BesovSpace ℂ φ₀ s 2 1) (j : ℕ) : u.block (j + 1) = 0 := by
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero, coe_block,
    littlewoodPaleyBlock_apply]
  have h0_fn : (fun ξ : EuclideanSpace ℝ (Fin 0) ↦
      (φ₀.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) = fun _ ↦ (0 : ℂ) := by
    ext ξ; rw [Subsingleton.elim ξ 0, φ₀.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
      (by simp [φ₀.rIn_pos.le]), Complex.ofReal_zero]
  rw [h0_fn, TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.smulLeftCLM_const, zero_smul]; simp

/-- **Blockwise annular Bernstein coercivity for the Euclidean Besov Laplacian.**
There exists `c₀ > 0` depending only on `n` and `φ` such that for every `s : ℝ` and every
`u ∈ B^{s + 2}_{2, 1}(ℝⁿ; ℂ)`:
1. `c₀ * 2^{2 (j + 1)} ‖u.block (j + 1)‖² ≤ - Re ⟨u.block (j + 1), (Δ u).block (j + 1)⟩` for all
   `j : ℕ`;
2. `dyadicHeatRate c₀ j * ‖u.block j‖² ≤ - Re ⟨u.block j, (Δ u).block j⟩` for all `j : ℕ`. -/
theorem exists_annular_laplacian_block_coercivity :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {s : ℝ} (u : BesovSpace ℂ φ (s + 2) 2 1),
      (∀ j : ℕ, c₀ * (2 : ℝ) ^ (2 * (j + 1 : ℕ)) * ‖u.block (j + 1)‖ ^ 2 ≤
        - (inner ℂ (u.block (j + 1)) ((euclideanBesovLaplacianCLM φ s u).block (j + 1))).re) ∧
      (∀ j : ℕ, dyadicHeatRate c₀ j * ‖u.block j‖ ^ 2 ≤
        - (inner ℂ (u.block j) ((euclideanBesovLaplacianCLM φ s u).block j)).re) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  set B : ℝ := 2 * φ.rOut / φ.rIn
  obtain ⟨Crev, hCrev, hrev⟩ := b.exists_norm_le_div_mul_sum_norm_of_lineDerivOp_eq (F := ℂ) B
  set K₀ : ℝ := max Crev 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_right Crev 1)
  set A : ℝ := 2 * K₀ / φ.rIn
  have hA_pos : 0 < A := div_pos (mul_pos two_pos hK₀_pos) φ.rIn_pos
  set N_dim : ℝ := max (n : ℝ) 1
  have hN_pos : 0 < N_dim := lt_of_lt_of_le one_pos (le_max_right (n : ℝ) 1)
  set c₀ : ℝ := (A ^ 2 * N_dim)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.2 (mul_pos (sq_pos_of_pos hA_pos) hN_pos)
  refine ⟨c₀, hc₀_pos, fun {s} u ↦ ?_⟩
  have hann : ∀ j : ℕ, c₀ * (2 : ℝ) ^ (2 * (j + 1 : ℕ)) * ‖u.block (j + 1)‖ ^ 2 ≤
      - (inner ℂ (u.block (j + 1)) ((euclideanBesovLaplacianCLM φ s u).block (j + 1))).re := by
    intro j
    rw [re_inner_block_euclideanBesovLaplacianCLM φ u (j + 1), neg_neg]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [block_succ_eq_zero_of_fin_zero φ u j, norm_zero]
      simp
    · set R : ℝ := (2 : ℝ) ^ j * φ.rIn
      have hR_pos : 0 < R := mul_pos (pow_pos two_pos j) φ.rIn_pos
      have hBR : B * R = (2 : ℝ) ^ (j + 1) * φ.rOut := by
        simp only [B, R, pow_succ]; field_simp [φ.rIn_pos.ne']
      have hvan : IsVanishingOn (𝓕 (u.block (j + 1) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
        rw [coe_block, hBR]
        refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j u.toDistr).mono fun _ hξ ↦ ?_
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff] at hξ ⊢; tauto
      let g : Fin n → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        fun k ↦ (lineDerivOpCLM ℂ φ (s + 2) 2 1 (b k) u).block (j + 1)
      have hderiv (k : Fin n) :
          ∂_{b k} (u.block (j + 1) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = g k :=
        (coe_block_lineDerivOpCLM (b k) u (j + 1)).symm
      have hle := hrev hR_pos (u.block (j + 1)) g hvan hderiv
      have hle_K₀ : (2 : ℝ) ^ (j + 1) * ‖u.block (j + 1)‖ ≤ A * ∑ k : Fin n, ‖g k‖ := by
        have hsum_nn : 0 ≤ ∑ k : Fin n, ‖g k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h1 : Crev / R * ∑ k : Fin n, ‖g k‖ ≤ K₀ / R * ∑ k : Fin n, ‖g k‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left Crev 1) hR_pos.le) hsum_nn
        calc (2 : ℝ) ^ (j + 1) * ‖u.block (j + 1)‖
            ≤ (2 : ℝ) ^ (j + 1) * (K₀ / R * ∑ k : Fin n, ‖g k‖) :=
              mul_le_mul_of_nonneg_left (hle.trans h1) (by positivity)
          _ = A * ∑ k : Fin n, ‖g k‖ := by
              have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
              simp only [A, R, pow_succ]; field_simp [φ.rIn_pos.ne', h2j]
      have hcs : (∑ k : Fin n, ‖g k‖) ^ 2 ≤ N_dim * ∑ k : Fin n, ‖g k‖ ^ 2 := by
        have h1 : (∑ k : Fin n, (1 : ℝ) * ‖g k‖) ^ 2 ≤
            (∑ _k : Fin n, (1 : ℝ) ^ 2) * ∑ k : Fin n, ‖g k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖g k‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left (n : ℝ) 1)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hsq : ((2 : ℝ) ^ (j + 1)) ^ 2 * ‖u.block (j + 1)‖ ^ 2 ≤
          A ^ 2 * N_dim * ∑ k : Fin n, ‖g k‖ ^ 2 := by
        calc ((2 : ℝ) ^ (j + 1)) ^ 2 * ‖u.block (j + 1)‖ ^ 2
            = ((2 : ℝ) ^ (j + 1) * ‖u.block (j + 1)‖) ^ 2 := by ring
          _ ≤ (A * ∑ k : Fin n, ‖g k‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle_K₀ 2
          _ = A ^ 2 * (∑ k : Fin n, ‖g k‖) ^ 2 := by ring
          _ ≤ A ^ 2 * (N_dim * ∑ k : Fin n, ‖g k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg A)
          _ = A ^ 2 * N_dim * ∑ k : Fin n, ‖g k‖ ^ 2 := by ring
      rw [mul_comm 2 (j + 1), pow_mul]
      have hpos_AN : (A ^ 2 * N_dim) ≠ 0 := (mul_pos (sq_pos_of_pos hA_pos) hN_pos).ne'
      calc c₀ * ((2 : ℝ) ^ (j + 1)) ^ 2 * ‖u.block (j + 1)‖ ^ 2
          = c₀ * (((2 : ℝ) ^ (j + 1)) ^ 2 * ‖u.block (j + 1)‖ ^ 2) := by ring
        _ ≤ c₀ * (A ^ 2 * N_dim * ∑ k : Fin n, ‖g k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hc₀_pos.le
        _ = ∑ k : Fin n, ‖g k‖ ^ 2 := by dsimp only [c₀]; field_simp [hpos_AN]
  refine ⟨hann, fun j ↦ ?_⟩
  rcases j with _ | j
  · rw [dyadicHeatRate_zero, zero_mul, re_inner_block_euclideanBesovLaplacianCLM φ u 0, neg_neg]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [dyadicHeatRate_succ]
    exact hann j

end EuclideanLaplacian

end BesovBlocksAndLaplacian

/-! ### 3. Euclidean Bony Scalar Action and Real-Drift Divergence Integration by Parts -/

section RealDriftAndBonyAction

variable {n : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))

/-- Continuous supercritical `L^∞` embedding of `B^{n/2 + 1}_{2, 1}(ℝⁿ; ℂ)`. -/
def euclideanSupercriticalToLinftyCLM :
    BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1 →L[ℂ]
      Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  toLinftyOfSupercriticalCLM ℂ φ
    (Or.inl (by simp [div_eq_mul_inv] :
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ < (n : ℝ) / 2 + 1))

/-- Explicit definition of `TauCeti.BesovSpace.euclideanSupercriticalToLinftyCLM`. -/
theorem euclideanSupercriticalToLinftyCLM_def :
    euclideanSupercriticalToLinftyCLM φ =
      toLinftyOfSupercriticalCLM ℂ φ
        (Or.inl (by simp [div_eq_mul_inv] :
          (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ <
            (n : ℝ) / 2 + 1)) := by
  rfl

/-- Distributional compatibility of `euclideanSupercriticalToLinftyCLM`. -/
@[simp, grind =]
theorem coe_euclideanSupercriticalToLinftyCLM (a : BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) :
    ((euclideanSupercriticalToLinftyCLM φ a :
      Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = a.toDistr :=
  coe_toLinftyOfSupercriticalCLM _ a

/-- **Euclidean Bony scalar action** `B^{n/2 + 1}_{2, 1}(ℝⁿ; ℂ) × B^{s - 1}_{2, 1}(ℝⁿ; ℂ) →
B^{s - 1}_{2, 1}(ℝⁿ; ℂ)` for `0 < s < 1 + n / 2`. -/
def euclideanBonyActionCLM {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2) :
    BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1 →L[ℂ]
      BesovSpace ℂ φ (s - 1) 2 1 →L[ℂ] BesovSpace ℂ φ (s - 1) 2 1 :=
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  (bonyActionCLM ℂ φ hs_pos (p := 2) (by linarith)).comp
    (copyEquiv ℂ φ 2 1 (show (n : ℝ) / 2 + 1 =
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 by
      linarith)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Explicit definition of `TauCeti.BesovSpace.euclideanBonyActionCLM`. -/
theorem euclideanBonyActionCLM_def {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2) :
    have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
      simp [div_eq_mul_inv]
    euclideanBonyActionCLM φ hs_pos hs_lt =
      (bonyActionCLM ℂ φ hs_pos (p := 2) (by linarith)).comp
        (copyEquiv ℂ φ 2 1 (show (n : ℝ) / 2 + 1 =
          (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 by
          linarith)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- **Exact blockwise commutator splitting for `euclideanBonyActionCLM` on gradients.**
For `0 < s < 1 + n / 2`, `a : Fin n → B^{n/2 + 1}_{2, 1}(ℝⁿ; ℂ)`, `u ∈ B^s_{2, 1}(ℝⁿ; ℂ)`, and
`j : ℕ`,
`∑ i, (euclideanBonyActionCLM φ hs_pos hs_lt (a i) (∂_i u)).block j =
  ∑ i, a_i · Δ_j (∂_i u) + euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j`. -/
theorem block_sum_euclideanBonyActionCLM_eq {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2)
    (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) (u : BesovSpace ℂ φ s 2 1) (j : ℕ) :
    (∑ i : Fin n, (euclideanBonyActionCLM φ hs_pos hs_lt (a i)
      (lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) u)).block j) =
      (∑ i : Fin n, (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
        (euclideanSupercriticalToLinftyCLM φ (a i))
        ((lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) u).block j)) +
      euclideanTransportCommutatorBlock φ hs_pos hs_lt a u j := by
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  rw [euclideanTransportCommutatorBlock_def, transportCommutatorBlock_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [commutatorBlock_def, euclideanBonyActionCLM_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have ha_eq : toLinftyOfSupercriticalCLM ℂ φ
      (Or.inl (by linarith) :
        (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ <
          (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ + 1 ∨ _)
      (copyEquiv ℂ φ 2 1 (by linarith) (a i)) =
      euclideanSupercriticalToLinftyCLM φ (a i) := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, coe_toLinftyOfSupercriticalCLM, toDistr_copyEquiv,
      coe_euclideanSupercriticalToLinftyCLM]
  rw [ha_eq]
  abel

private lemma lineDerivOp_pairing_norm_sq_schwartz (v : EuclideanSpace ℝ (Fin n))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{v} ((SchwartzMap.pairing (innerSL ℝ) ψ ψ).postcompCLM Complex.ofRealCLM)) x =
      ((2 * (inner ℂ (ψ x) (∂_{v} ψ x)).re : ℝ) : ℂ) := by
  rw [TauCeti.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  congr 1
  have hfn : ⇑(SchwartzMap.pairing (innerSL ℝ) ψ ψ) = fun y ↦ ⟪ψ y, ψ y⟫ :=
    funext fun y ↦ SchwartzMap.pairing_apply_apply (innerSL ℝ) ψ ψ y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfn,
    (ψ.differentiableAt.hasFDerivAt.inner ℝ ψ.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, real_inner_comm (∂_{v} ψ x) (ψ x),
    complex_real_inner_eq_re_inner, ← inner_conj_symm (𝕜 := ℂ) (ψ x) (∂_{v} ψ x),
    Complex.conj_re]
  ring

/-- **Real-drift `L²` integration-by-parts bound on Littlewood–Paley blocks.**
There exists `C_div ≥ 0` depending only on `n` and `φ` such that for every real-valued
supercritical drift `a : Fin n → B^{n/2 + 1}_{2, 1}(ℝⁿ; ℂ)`, every `s : ℝ`, every
`u ∈ B^s_{2, 1}(ℝⁿ; ℂ)`, and every `j : ℕ`,
`Re ⟨Δ_j u, ∑_i a_i · Δ_j (∂_i u)⟩_{L²} ≤ C_div (∑_i ‖∂_i a_i‖_{B^{n/2}_{2, 1}}) ‖Δ_j u‖_{L²}²`. -/
theorem exists_re_inner_real_drift_block_le :
    ∃ C_div : ℝ, 0 ≤ C_div ∧
      ∀ (a : Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1),
        (∀ i : Fin n, ∀ᵐ x ∂volume, (euclideanSupercriticalToLinftyCLM φ (a i) x).im = 0) →
        ∀ {s : ℝ} (u : BesovSpace ℂ φ s 2 1) (j : ℕ),
          (inner ℂ (u.block j)
            (∑ i : Fin n, (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
              (euclideanSupercriticalToLinftyCLM φ (a i))
              ((lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) u).block j))).re ≤
            C_div * (∑ i : Fin n, ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
              (EuclideanSpace.basisFun (Fin n) ℝ i) (a i)‖) * ‖u.block j‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hcrit : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ <
      (n : ℝ) / 2 + 1 - 1 ∨
      (n : ℝ) / 2 + 1 - 1 = (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ ∧
        (1 : ℝ≥0∞) = 1 := Or.inr ⟨by simp [div_eq_mul_inv], rfl⟩
  let ι_crit := toLinftyOfSupercriticalCLM ℂ φ hcrit
  refine ⟨‖ι_crit‖ / 2, div_nonneg (norm_nonneg ι_crit) zero_le_two, fun a ha_real {s} u j ↦ ?_⟩
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toBesovSpaceCLM (F := ℂ) φ s (p := 2) (q := 1)
      ENNReal.ofNat_ne_top ENNReal.one_ne_top) u ?_ fun f ↦ ?_
  · exact isClosed_le
      (by fun_prop : Continuous fun v : BesovSpace ℂ φ s 2 1 ↦
        (inner ℂ (blockCLM ℂ φ s 2 1 j v)
          (∑ i : Fin n, (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
            (euclideanSupercriticalToLinftyCLM φ (a i))
            (blockCLM ℂ φ (s - 1) 2 1 j (lineDerivOpCLM ℂ φ s 2 1 (b i) v)))).re)
      (by fun_prop : Continuous fun v : BesovSpace ℂ φ s 2 1 ↦
        (‖ι_crit‖ / 2) * (∑ i : Fin n, ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1 (b i) (a i)‖) *
          ‖blockCLM ℂ φ s 2 1 j v‖ ^ 2)
  · set u_f := SchwartzMap.toBesovSpaceCLM ℂ φ s 2 1 f
    set ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f
    have hu_blk : u_f.block j = ψ.toLp 2 := SchwartzMap.block_toBesovSpaceCLM f j
    have hdu_blk (i : Fin n) :
        (lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) u_f).block j =
        (∂_{b i} ψ).toLp 2 := schwartz_lineDerivOpCLM_block_eq φ (b i) f j
    rw [hu_blk, inner_sum, Complex.re_sum]; simp_rw [hdu_blk]
    let Φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      (SchwartzMap.pairing (innerSL ℝ) ψ ψ).postcompCLM Complex.ofRealCLM
    have hΦ_apply (x : EuclideanSpace ℝ (Fin n)) : Φ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [SchwartzMap.postcompCLM_apply, SchwartzMap.pairing_apply_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, Complex.ofRealCLM_apply]
    have hcoord (i : Fin n) :
        (inner ℂ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
          ((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
            (euclideanSupercriticalToLinftyCLM φ (a i)) ((∂_{b i} ψ).toLp 2 volume))).re ≤
          (‖ι_crit‖ / 2) * ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1 (b i) (a i)‖ *
            ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
      let a_inf := euclideanSupercriticalToLinftyCLM φ (a i)
      let da := lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1 (b i) (a i)
      let da_inf := ι_crit da
      have h2_id : 2 * (inner ℂ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
          ((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 a_inf
            ((∂_{b i} ψ).toLp 2 volume))).re =
          ((a_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (∂_{b i} Φ)).re := by
        rw [L2.inner_def, Lp.toTemperedDistribution_apply]
        have hint_lhs : Integrable (fun x ↦ inner ℂ (ψ.toLp 2 volume x)
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 a_inf
              ((∂_{b i} ψ).toLp 2 volume) : Lp ℂ 2 volume) x)) volume :=
          L2.integrable_inner (𝕜 := ℂ) (ψ.toLp 2 volume) _
        have hint_rhs : Integrable (fun x ↦ (∂_{b i} Φ x) • a_inf x) volume :=
          ((∂_{b i} Φ).integrable.norm.mul_const ‖a_inf‖).mono'
            ((∂_{b i} Φ).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a_inf))
            ((Lp.ae_norm_le_norm_top a_inf).mono fun x hx ↦ by
              rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
        have hre_l := (Complex.reCLM.integral_comp_comm hint_lhs).symm
        have hre_r := (Complex.reCLM.integral_comp_comm hint_rhs).symm
        simp only [Complex.reCLM_apply] at hre_l hre_r
        rw [hre_l, hre_r, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ψ.coeFn_toLp 2 volume, (∂_{b i} ψ).coeFn_toLp 2 volume,
          (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) (μ := volume)
            a_inf ((∂_{b i} ψ).toLp 2 volume), ha_real i] with x hx_ψ hx_dψ hx_h hx_im
        rw [ContinuousLinearMap.holderL_apply_apply, hx_ψ, hx_h, hx_dψ,
          ContinuousLinearMap.lsmul_apply, lineDerivOp_pairing_norm_sq_schwartz (b i) ψ x]
        have ha_re : a_inf x = ((a_inf x).re : ℂ) := Complex.ext rfl hx_im
        nth_rw 1 [ha_re]; nth_rw 2 [ha_re]
        rw [inner_smul_right, smul_eq_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
          sub_zero]
        ring
      have hdistr_ibp : ((a_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (∂_{b i} Φ)).re =
          - ((da_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) Φ).re := by
        have hda_eq : (da_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
            ∂_{b i} (a_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
          dsimp only [da_inf, da, a_inf, ι_crit]
          rw [coe_toLinftyOfSupercriticalCLM, toDistr_lineDerivOpCLM,
            coe_euclideanSupercriticalToLinftyCLM]
        rw [hda_eq, TemperedDistribution.lineDerivOp_apply_apply, map_neg, Complex.neg_re, neg_neg]
      have hpair_le : - ((da_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) Φ).re ≤
          ‖da_inf‖ * ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
        have h1 : - ((da_inf : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) Φ).re ≤
            ‖∫ x, Φ x • da_inf x‖ := by
          rw [← Lp.toTemperedDistribution_apply, ← Complex.neg_re]
          exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_neg _).le)
        have h2 : ‖∫ x, Φ x • da_inf x‖ ≤ ∫ x, ‖da_inf‖ * ‖Φ x‖ :=
          norm_integral_le_of_norm_le (Φ.integrable.norm.const_mul ‖da_inf‖)
            ((Lp.ae_norm_le_norm_top da_inf).mono fun x hx ↦ by
              rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        have hΦ_norm : (∫ x, ‖Φ x‖) =
            ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (ψ.toLp 2 volume)]
          refine integral_congr_ae ?_
          filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
          rw [hΦ_apply x, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hx]
        rw [integral_const_mul, hΦ_norm] at h2
        exact h1.trans h2
      have hda_le : ‖da_inf‖ ≤ ‖ι_crit‖ * ‖da‖ := ι_crit.le_opNorm da
      have htot : 2 * (inner ℂ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
          ((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2 a_inf
            ((∂_{b i} ψ).toLp 2 volume))).re ≤
          ‖ι_crit‖ * ‖da‖ * ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
        rw [h2_id, hdistr_ibp]
        exact hpair_le.trans (mul_le_mul_of_nonneg_right hda_le (sq_nonneg _))
      linarith
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq
      (by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc])

end RealDriftAndBonyAction

/-! ### 4. Distributional Parabolic Besov PDE Duhamel and Schauder Energy Theorems -/

section ParabolicBesovPDE

private lemma besovTwoOne_summable_blocks {n : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {r : ℝ} (v : BesovSpace ℂ φ r 2 1) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (r * j) * ‖v.block j‖) := by
  have h1 : Summable (fun j : ℕ ↦ ‖v.weightedBlocks j‖ ^ (1 : ℝ≥0∞).toReal) :=
    (lp.memℓp v.weightedBlocks).summable (by norm_num)
  exact h1.congr fun j ↦ by rw [ENNReal.toReal_one, Real.rpow_one, v.norm_weightedBlocks_apply j]

private lemma besovTwoOne_norm_tsum {n : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {r : ℝ} (v : BesovSpace ℂ φ r 2 1) :
    ‖v‖ = ∑' j : ℕ, (2 : ℝ) ^ (r * j) * ‖v.block j‖ := by
  simpa using v.norm_eq_tsum_rpow ENNReal.one_ne_top

private lemma tsum_intervalIntegral_le_and_eq {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (f : ℕ → ℝ → ℝ) (hf_nn : ∀ j τ, 0 ≤ f j τ)
    (hf_int : ∀ j, IntervalIntegrable (f j) volume t₁ t₂)
    (g : ℝ → ℝ) (hg_nn : ∀ τ, 0 ≤ g τ) (hg_int : IntervalIntegrable g volume t₁ t₂)
    (hle : ∀ τ ∈ Ioc t₁ t₂, Summable (fun j ↦ w j * f j τ) ∧ (∑' j, w j * f j τ) ≤ g τ) :
    Summable (fun j ↦ w j * ∫ τ in t₁..t₂, f j τ) ∧
      ((∑' j, w j * ∫ τ in t₁..t₂, f j τ) ≤ ∫ τ in t₁..t₂, g τ) ∧
      ((∀ τ ∈ Ioc t₁ t₂, (∑' j, w j * f j τ) = g τ) →
        (∫ τ in t₁..t₂, g τ) = ∑' j, w j * ∫ τ in t₁..t₂, f j τ) := by
  set μ : Measure ℝ := volume.restrict (Ioc t₁ t₂)
  have hf_on (j : ℕ) : Integrable (f j) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (hf_int j)
  have hg_on : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hg_int
  have htsum_l : ∫⁻ τ, ∑' j, ENNReal.ofReal (w j * f j τ) ∂μ =
      ∑' j, ∫⁻ τ, ENNReal.ofReal (w j * f j τ) ∂μ :=
    lintegral_tsum fun j ↦ ((hf_on j).aestronglyMeasurable.const_mul _).aemeasurable.ennreal_ofReal
  have hlint : (∑' j, ∫⁻ τ, ENNReal.ofReal (w j * f j τ) ∂μ) ≤ ∫⁻ τ, ENNReal.ofReal (g τ) ∂μ := by
    rw [← htsum_l]; refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw j) (hf_nn j τ)) (hle τ hτ).1]
    exact ENNReal.ofReal_le_ofReal (hle τ hτ).2
  have hrhs_ne : ∫⁻ τ, ENNReal.ofReal (g τ) ∂μ ≠ ⊤ := by
    have := hg_on.2; rw [hasFiniteIntegral_iff_ofReal (.of_forall hg_nn)] at this; exact this.ne
  have hlhs_ne := ne_top_of_le_ne_top hrhs_ne hlint
  have hterm (j : ℕ) : (∫⁻ τ, ENNReal.ofReal (w j * f j τ) ∂μ).toReal =
      w j * ∫ τ in t₁..t₂, f j τ := by
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun τ ↦ mul_nonneg (hw j) (hf_nn j τ))
      ((hf_on j).aestronglyMeasurable.const_mul _),
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
  have hg_eq : (∫⁻ τ, ENNReal.ofReal (g τ) ∂μ).toReal = ∫ τ in t₁..t₂, g τ := by
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall hg_nn) hg_on.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le ht]
  have hts_eq : (∑' j, ∫⁻ τ, ENNReal.ofReal (w j * f j τ) ∂μ).toReal =
      ∑' j, w j * ∫ τ in t₁..t₂, f j τ := by
    rw [ENNReal.tsum_toReal_eq (fun j ↦ ne_top_of_le_ne_top hlhs_ne (le_tsum _ j))]
    exact tsum_congr hterm
  refine ⟨(ENNReal.summable_toReal hlhs_ne).congr hterm,
    by rw [← hts_eq, ← hg_eq]; exact ENNReal.toReal_mono hrhs_ne hlint, fun heq ↦ ?_⟩
  rw [← hg_eq, ← hts_eq]; congr 1; rw [← htsum_l]; refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw j) (hf_nn j τ)) (hle τ hτ).1,
    heq τ hτ]

private lemma intervalIntegral_besovTwoOne_tsum {n : ℕ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))} {r t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (v : ℝ → BesovSpace ℂ φ r 2 1)
    (hv_int : IntervalIntegrable (fun τ ↦ ‖v τ‖) volume t₁ t₂)
    (hblk_int : ∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(v τ).block j‖) volume t₁ t₂) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (r * j) * ∫ τ in t₁..t₂, ‖(v τ).block j‖) ∧
      (∫ τ in t₁..t₂, ‖v τ‖) = ∑' j : ℕ, (2 : ℝ) ^ (r * j) * ∫ τ in t₁..t₂, ‖(v τ).block j‖ := by
  have h := tsum_intervalIntegral_le_and_eq ht (fun j ↦ (2 : ℝ) ^ (r * j))
    (fun _ ↦ by positivity) (fun j τ ↦ ‖(v τ).block j‖) (fun _ _ ↦ norm_nonneg _) hblk_int
    (fun τ ↦ ‖v τ‖) (fun _ ↦ norm_nonneg _) hv_int fun τ _ ↦
      ⟨besovTwoOne_summable_blocks φ (v τ), (besovTwoOne_norm_tsum φ (v τ)).ge⟩
  exact ⟨h.1, h.2.2 fun τ _ ↦ (besovTwoOne_norm_tsum φ (v τ)).symm⟩

variable {n : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))

/-- **Genuine distributional linear transport–reaction–diffusion PDE solution predicate on
`[t₁, t₂]`.**
States that `(u, dt_u)` has blockwise time derivative `dt_u` within `[t₁, t₂]`, integrable Besov and
block norms, real-valued supercritical drift `a`, and satisfies the distributional parabolic PDE
`∂_t u - ν Δ u - a · ∇ u - T_{c_para} u = F_src` in `𝓢'(ℝⁿ, ℂ)` at every `τ ∈ [t₁, t₂]`. -/
def IsParabolicBesovSolutionOn {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2)
    (ν t₁ t₂ : ℝ) (u : ℝ → BesovSpace ℂ φ (s + 2) 2 1) (dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1)
    (a : ℝ → Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
    (c_para : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (F_src : ℝ → BesovSpace ℂ φ s 2 1) : Prop :=
  let u₀ (τ : ℝ) := inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)
  (∀ j : ℕ, ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt (fun t ↦ (u t).block j) ((dt_u τ).block j)
    (Icc t₁ t₂) τ) ∧
  IntervalIntegrable (fun τ ↦ ‖u τ‖) volume t₁ t₂ ∧
  IntervalIntegrable (fun τ ↦ ‖F_src τ‖) volume t₁ t₂ ∧
  (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(dt_u τ).block j‖) volume t₁ t₂) ∧
  (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(F_src τ).block j‖) volume t₁ t₂) ∧
  (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(paraproductLinftyCLM φ s 2 1
    (ContinuousLinearMap.mul ℂ ℂ) (c_para τ) (u₀ τ)).block j‖) volume t₁ t₂) ∧
  (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ)
    (u₀ τ) j‖) volume t₁ t₂) ∧
  (∀ τ ∈ Icc t₁ t₂, ∀ i : Fin n, ∀ᵐ x ∂volume,
    (euclideanSupercriticalToLinftyCLM φ (a τ i) x).im = 0) ∧
  (∀ τ ∈ Icc t₁ t₂,
    (dt_u τ).toDistr - (ν : ℂ) • (euclideanBesovLaplacianCLM φ s (u τ)).toDistr -
      (∑ i : Fin n, (euclideanBonyActionCLM φ hs_pos hs_lt (a τ i)
        (lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) (u₀ τ))).toDistr) -
      (paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) (c_para τ) (u₀ τ)).toDistr =
      (F_src τ).toDistr)

/-- Explicit definition of `TauCeti.BesovSpace.IsParabolicBesovSolutionOn`. -/
theorem isParabolicBesovSolutionOn_def {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2)
    (ν t₁ t₂ : ℝ) (u : ℝ → BesovSpace ℂ φ (s + 2) 2 1) (dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1)
    (a : ℝ → Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
    (c_para : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (F_src : ℝ → BesovSpace ℂ φ s 2 1) :
    IsParabolicBesovSolutionOn φ hs_pos hs_lt ν t₁ t₂ u dt_u a c_para F_src ↔
      let u₀ (τ : ℝ) := inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)
      (∀ j : ℕ, ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt (fun t ↦ (u t).block j) ((dt_u τ).block j)
        (Icc t₁ t₂) τ) ∧
      IntervalIntegrable (fun τ ↦ ‖u τ‖) volume t₁ t₂ ∧
      IntervalIntegrable (fun τ ↦ ‖F_src τ‖) volume t₁ t₂ ∧
      (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(dt_u τ).block j‖) volume t₁ t₂) ∧
      (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(F_src τ).block j‖) volume t₁ t₂) ∧
      (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖(paraproductLinftyCLM φ s 2 1
        (ContinuousLinearMap.mul ℂ ℂ) (c_para τ) (u₀ τ)).block j‖) volume t₁ t₂) ∧
      (∀ j : ℕ, IntervalIntegrable (fun τ ↦ ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt
        (a τ) (u₀ τ) j‖) volume t₁ t₂) ∧
      (∀ τ ∈ Icc t₁ t₂, ∀ i : Fin n, ∀ᵐ x ∂volume,
        (euclideanSupercriticalToLinftyCLM φ (a τ i) x).im = 0) ∧
      (∀ τ ∈ Icc t₁ t₂,
        (dt_u τ).toDistr - (ν : ℂ) • (euclideanBesovLaplacianCLM φ s (u τ)).toDistr -
          (∑ i : Fin n, (euclideanBonyActionCLM φ hs_pos hs_lt (a τ i)
            (lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i) (u₀ τ))).toDistr) -
          (paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) (c_para τ) (u₀ τ)).toDistr =
          (F_src τ).toDistr) := Iff.rfl

/-- **Blockwise exponential Duhamel inequality derived from the distributional parabolic PDE.**
For `0 < ν` and `0 ≤ M_a`, there exist `c_ν > 0` and `M ≥ 0` (depending only on `n, φ, ν, M_a`)
such that every solution satisfying `IsParabolicBesovSolutionOn` on `[t₁, t₂]` (`t₁ ≤ t₂`) with
drift gradient bounded by `M_a` obeys the exact dyadic heat-kernel Duhamel inequality at every
frequency block `j : ℕ` and every `t ∈ [t₁, t₂]`. -/
theorem parabolic_besov_pde_block_duhamel {s ν M_a : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2) (hν : 0 < ν) (hM_a : 0 ≤ M_a) :
    ∃ c_ν : ℝ, 0 < c_ν ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      ∀ (u : ℝ → BesovSpace ℂ φ (s + 2) 2 1) (dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1)
        (a : ℝ → Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
        (c_para : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (F_src : ℝ → BesovSpace ℂ φ s 2 1),
        IsParabolicBesovSolutionOn φ hs_pos hs_lt ν t₁ t₂ u dt_u a c_para F_src →
        (∀ τ ∈ Icc t₁ t₂, (∑ i : Fin n, ∑ k : Fin n,
          ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
            (EuclideanSpace.basisFun (Fin n) ℝ k) (a τ i)‖) ≤ M_a) →
        ∀ j : ℕ, ∀ t ∈ Icc t₁ t₂,
          ‖(u t).block j‖ ≤ Real.exp (M * (t - t₁)) *
            (Real.exp (-dyadicHeatRate c_ν j * (t - t₁)) * ‖(u t₁).block j‖ +
              ∫ τ in t₁..t, Real.exp (-dyadicHeatRate c_ν j * (t - τ)) *
                (‖(F_src τ).block j‖ +
                  ‖(paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) (c_para τ)
                    (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ))).block j‖ +
                  ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ)
                    (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)) j‖)) := by
  obtain ⟨c₀, hc₀, hcoer⟩ := exists_annular_laplacian_block_coercivity φ
  obtain ⟨C_div, hC_div, hdrift⟩ := exists_re_inner_real_drift_block_le φ
  refine ⟨ν * c₀, mul_pos hν hc₀, C_div * M_a, mul_nonneg hC_div hM_a,
    fun {t₁ t₂} ht u dt_u a c_para F_src hsol ha_bdd j ↦ ?_⟩
  obtain ⟨hderiv, _, _, hdt_blk, hF_blk, hc_blk, hcm_blk, ha_real, hpde⟩ := hsol
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u₀ (τ : ℝ) := inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)
  let T_c (τ : ℝ) := paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) (c_para τ) (u₀ τ)
  let cm (τ : ℝ) := euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ) (u₀ τ) j
  let F_j (τ : ℝ) := ‖(F_src τ).block j‖ + ‖(T_c τ).block j‖ + ‖cm τ‖
  have hw_cont : ContinuousOn (fun t ↦ (u t).block j) (Icc t₁ t₂) :=
    fun τ hτ ↦ (hderiv j τ hτ).continuousWithinAt
  have hr_nn : 0 ≤ dyadicHeatRate (ν * c₀) j := dyadicHeatRate_nonneg (mul_pos hν hc₀).le j
  refine norm_le_exp_duhamel_of_re_inner_deriv_le ht hr_nn (mul_nonneg hC_div hM_a) hw_cont
    (hdt_blk j) (((hF_blk j).add (hc_blk j)).add (hcm_blk j))
    (fun _ _ ↦ add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (hderiv j) (fun τ hτ ↦ ?_)
  have hblk_eq : (dt_u τ).block j =
      (ν : ℂ) • (euclideanBesovLaplacianCLM φ s (u τ)).block j +
        (∑ i : Fin n, (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
          (euclideanSupercriticalToLinftyCLM φ (a τ i))
          ((lineDerivOpCLM ℂ φ s 2 1 (b i) (u₀ τ)).block j)) +
        ((F_src τ).block j + (T_c τ).block j + cm τ) := by
    have h1 := congrArg (littlewoodPaleyBlock ℂ φ j) (hpde τ hτ)
    simp only [map_sub, map_smul, map_sum, ← coe_block] at h1
    have h2 : (dt_u τ).block j - (ν : ℂ) • (euclideanBesovLaplacianCLM φ s (u τ)).block j -
        (∑ i : Fin n, (euclideanBonyActionCLM φ hs_pos hs_lt (a τ i)
          (lineDerivOpCLM ℂ φ s 2 1 (b i) (u₀ τ))).block j) -
        (T_c τ).block j = (F_src τ).block j := by
      refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul,
        Lp.toTemperedDistribution_sum] using h1
    rw [block_sum_euclideanBonyActionCLM_eq φ hs_pos hs_lt (a τ) (u₀ τ) j] at h2
    exact sub_eq_zero.1 (by rw [← h2]; abel)
  have hu₀_blk : (u₀ τ).block j = (u τ).block j := block_inclusion _ _ (u τ) j
  have hdiff_le : (inner ℂ ((u τ).block j)
      ((ν : ℂ) • (euclideanBesovLaplacianCLM φ s (u τ)).block j)).re ≤
      - dyadicHeatRate (ν * c₀) j * ‖(u τ).block j‖ ^ 2 := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := (hcoer (u τ)).2 j
    have h2 : ν * (inner ℂ ((u τ).block j) ((euclideanBesovLaplacianCLM φ s (u τ)).block j)).re ≤
        - ((ν * dyadicHeatRate c₀ j) * ‖(u τ).block j‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left (by linarith :
        (inner ℂ ((u τ).block j) ((euclideanBesovLaplacianCLM φ s (u τ)).block j)).re ≤
          - (dyadicHeatRate c₀ j * ‖(u τ).block j‖ ^ 2)) hν.le
      linarith
    have hrate : ν * dyadicHeatRate c₀ j = dyadicHeatRate (ν * c₀) j := by
      rcases j with _ | k
      · simp [dyadicHeatRate_zero]
      · simp only [dyadicHeatRate_succ]; ring
    rw [hrate] at h2
    linarith
  have hdr_le : (inner ℂ ((u τ).block j)
      (∑ i : Fin n, (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
        (euclideanSupercriticalToLinftyCLM φ (a τ i))
        ((lineDerivOpCLM ℂ φ s 2 1 (b i) (u₀ τ)).block j))).re ≤
      (C_div * M_a) * ‖(u τ).block j‖ ^ 2 := by
    rw [← hu₀_blk]
    have h1 := hdrift (a τ) (ha_real τ hτ) (u₀ τ) j
    have hdiv_le : (∑ i : Fin n, ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1 (b i) (a τ i)‖) ≤
        M_a := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (ha_bdd τ hτ)
      dsimp only [b]
      exact Finset.single_le_sum (f := fun k : Fin n ↦
        ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
          (EuclideanSpace.basisFun (Fin n) ℝ k) (a τ i)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv_le hC_div) (sq_nonneg _))
  have hrem_le : (inner ℂ ((u τ).block j) ((F_src τ).block j + (T_c τ).block j + cm τ)).re ≤
      F_j τ * ‖(u τ).block j‖ := by
    have hcs := ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm ((u τ).block j) ((F_src τ).block j + (T_c τ).block j + cm τ))))
    have htri : ‖(F_src τ).block j + (T_c τ).block j + cm τ‖ ≤ F_j τ := by
      dsimp only [F_j]
      linarith [norm_add_le ((F_src τ).block j + (T_c τ).block j) (cm τ),
        norm_add_le ((F_src τ).block j) ((T_c τ).block j)]
    exact hcs.trans ((mul_le_mul_of_nonneg_left htri (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [hblk_eq, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  linarith

/-- **Full short-window Schauder Besov energy theorem for linear transport–reaction–diffusion
PDEs.**
Given `0 < s < 1 + n / 2`, viscosity `ν > 0`, drift-gradient bound `M_a ≥ 0`, and paraproduct
potential bound `M_c ≥ 0`, there exist a positive time-window threshold `T_max > 0`, dissipation
rate `c_ν > 0`, and growth rate `M ≥ 0` (depending only on `n, φ, s, ν, M_a, M_c`) such that on
every interval `[t₁, t₂]` with `t₁ ≤ t₂` and `t₂ - t₁ ≤ T_max`, every distributional PDE solution
satisfying `IsParabolicBesovSolutionOn` obeys
`‖u(t)‖_{B^s_{2, 1}} + ∫_{t₁}^{t₂} ‖u(τ)‖_{B^{s + 2}_{2, 1}} dτ ≤ 2 * schauderDyadicConstant
c_ν M t₁ t₂ * (‖u(t₁)‖_{B^s_{2, 1}} + ∫_{t₁}^{t₂} ‖F_src(τ)‖_{B^s_{2, 1}} dτ)`. -/
theorem parabolic_besov_pde_energy {s ν M_a M_c : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2)
    (hν : 0 < ν) (hM_a : 0 ≤ M_a) (hM_c : 0 ≤ M_c) :
    ∃ T_max : ℝ, 0 < T_max ∧ ∃ c_ν : ℝ, 0 < c_ν ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ - t₁ ≤ T_max →
      ∀ (u : ℝ → BesovSpace ℂ φ (s + 2) 2 1)
        (dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1)
        (a : ℝ → Fin n → BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1)
        (c_para : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (F_src : ℝ → BesovSpace ℂ φ s 2 1),
        IsParabolicBesovSolutionOn φ hs_pos hs_lt ν t₁ t₂ u dt_u a c_para F_src →
        (∀ τ ∈ Icc t₁ t₂, (∑ i : Fin n, ∑ k : Fin n,
          ‖lineDerivOpCLM ℂ φ ((n : ℝ) / 2 + 1) 2 1
            (EuclideanSpace.basisFun (Fin n) ℝ k) (a τ i)‖) ≤ M_a) →
        (∀ τ ∈ Icc t₁ t₂, ‖c_para τ‖ ≤ M_c) →
        ∀ t ∈ Icc t₁ t₂,
          ‖inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u t)‖ +
            (∫ τ in t₁..t₂, ‖u τ‖) ≤
            2 * schauderDyadicConstant c_ν M t₁ t₂ *
              (‖inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u t₁)‖ +
                ∫ τ in t₁..t₂, ‖F_src τ‖) := by
  obtain ⟨c_ν, hc_ν, M, hM, hduhamel_gen⟩ :=
    parabolic_besov_pde_block_duhamel φ hs_pos hs_lt hν hM_a
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_tsum_euclideanTransportCommutatorBlock_le φ hs_pos hs_lt
  let T_op := paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ)
  set C_low : ℝ := C_comm * M_a + ‖T_op‖ * M_c
  have hC_low_nn : 0 ≤ C_low := by positivity
  set K_abs : ℝ := (C_low + 1) * Real.exp M
  have hK_abs : 0 < K_abs := mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨min 1 (2 * K_abs)⁻¹, lt_min one_pos (by positivity), c_ν, hc_ν, M, hM,
    fun {t₁ t₂} ht hT_le u dt_u a c_para F_src hsol ha_bdd hc_bdd ↦ ?_⟩
  have hduhamel := hduhamel_gen ht u dt_u a c_para F_src hsol ha_bdd
  obtain ⟨hderiv, hu_int, hF_int, _, hF_blk, hc_blk, hcm_blk, _, _⟩ := hsol
  have hT_1 : t₂ - t₁ ≤ 1 := hT_le.trans (min_le_left _ _)
  have hT_K : t₂ - t₁ ≤ (2 * K_abs)⁻¹ := hT_le.trans (min_le_right _ _)
  let u₀ (τ : ℝ) := inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)
  let T_c (τ : ℝ) := T_op (c_para τ) (u₀ τ)
  let err (j : ℕ) (τ : ℝ) :=
    ‖(T_c τ).block j‖ + ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ) (u₀ τ) j‖
  let F_tot (j : ℕ) (τ : ℝ) := ‖(F_src τ).block j‖ + err j τ
  have hu_blk (j : ℕ) : IntervalIntegrable (fun τ ↦ ‖(u τ).block j‖) volume t₁ t₂ := by
    have hcont : ContinuousOn (fun τ ↦ ‖(u τ).block j‖) (uIcc t₁ t₂) := by
      rw [uIcc_of_le ht]
      exact continuous_norm.comp_continuousOn fun τ hτ ↦ (hderiv j τ hτ).continuousWithinAt
    exact hcont.intervalIntegrable
  have herr_blk (j : ℕ) : IntervalIntegrable (err j) volume t₁ t₂ := (hc_blk j).add (hcm_blk j)
  have hU_ton := intervalIntegral_besovTwoOne_tsum ht u hu_int hu_blk
  have hF_ton := intervalIntegral_besovTwoOne_tsum ht F_src hF_int hF_blk
  have herr_pt (τ : ℝ) (hτ : τ ∈ Icc t₁ t₂) :
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * err j τ) ∧
        (∑' j : ℕ, (2 : ℝ) ^ (s * j) * err j τ) ≤ C_low * ‖u₀ τ‖ := by
    have hTc_sum := besovTwoOne_summable_blocks φ (T_c τ)
    have hcm_s := (hcomm (a τ) (u₀ τ)).1
    have hsum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * err j τ) :=
      (hTc_sum.add hcm_s).congr fun j ↦ by dsimp only [err]; ring
    refine ⟨hsum, ?_⟩
    have hts : (∑' j : ℕ, (2 : ℝ) ^ (s * j) * err j τ) =
        ‖T_c τ‖ + ∑' j : ℕ, (2 : ℝ) ^ (s * j) *
          ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ) (u₀ τ) j‖ := by
      rw [show (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * err j τ) =
          fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖(T_c τ).block j‖ +
            (2 : ℝ) ^ (s * j) * ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ) (u₀ τ) j‖
          from funext fun j ↦ by dsimp only [err]; ring,
        hTc_sum.tsum_add hcm_s, ← besovTwoOne_norm_tsum φ (T_c τ)]
    have hTc_le : ‖T_c τ‖ ≤ ‖T_op‖ * M_c * ‖u₀ τ‖ := by
      exact (T_op.le_opNorm₂ (c_para τ) (u₀ τ)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc_bdd τ hτ) (norm_nonneg T_op)) (norm_nonneg _))
    have hcm_le : (∑' j : ℕ, (2 : ℝ) ^ (s * j) *
        ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt (a τ) (u₀ τ) j‖) ≤
        C_comm * M_a * ‖u₀ τ‖ :=
      (hcomm (a τ) (u₀ τ)).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha_bdd τ hτ) hC_comm) (norm_nonneg _))
    rw [hts]
    exact (add_le_add hTc_le hcm_le).trans_eq (by dsimp only [C_low]; ring)
  have herr_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, err j τ) :=
    (tsum_intervalIntegral_le_and_eq ht (fun j ↦ (2 : ℝ) ^ (s * j)) (fun _ ↦ by positivity) err
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) herr_blk
      (fun τ ↦ C_low * ‖u τ‖) (fun _ ↦ by positivity) (hu_int.const_mul C_low) fun τ hτ ↦
        ⟨(herr_pt τ ⟨hτ.1.le, hτ.2⟩).1, (herr_pt τ ⟨hτ.1.le, hτ.2⟩).2.trans
          (mul_le_mul_of_nonneg_left (norm_inclusion_le (by linarith) le_rfl (u τ))
            hC_low_nn)⟩).1
  have hF_tot_split (j : ℕ) : (2 : ℝ) ^ (s * j) * (∫ τ in t₁..t₂, F_tot j τ) =
      (2 : ℝ) ^ (s * j) * (∫ τ in t₁..t₂, ‖(F_src τ).block j‖) +
        (2 : ℝ) ^ (s * j) * (∫ τ in t₁..t₂, err j τ) := by
    dsimp only [F_tot]
    rw [intervalIntegral.integral_add (hF_blk j) (herr_blk j)]
    ring
  have hF_tot_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F_tot j τ) :=
    (hF_ton.1.add herr_sum).congr fun j ↦ (hF_tot_split j).symm
  set I₀ : ℝ := ‖u₀ t₁‖
  set G_src : ℝ := ∫ τ in t₁..t₂, ‖F_src τ‖
  set I_err : ℝ := ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, err j τ
  have hF_tot_eq : (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F_tot j τ) = G_src + I_err := by
    rw [tsum_congr hF_tot_split, hF_ton.1.tsum_add herr_sum, ← hF_ton.2]
  have hnorm_u₀ (τ : ℝ) : ‖u₀ τ‖ = ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ‖(u τ).block j‖ := by
    rw [besovTwoOne_norm_tsum φ (u₀ τ)]
    exact tsum_congr fun j ↦ by simp [u₀, block_inclusion]
  have hduhamel' : ∀ j : ℕ, ∀ t ∈ Icc t₁ t₂,
      ‖(u t).block j‖ ≤ Real.exp (M * (t - t₁)) *
        (Real.exp (-dyadicHeatRate c_ν j * (t - t₁)) * ‖(u t₁).block j‖ +
          ∫ τ in t₁..t, Real.exp (-dyadicHeatRate c_ν j * (t - τ)) * F_tot j τ) := by
    intro j t ht_mem
    simpa only [F_tot, err, T_c, T_op, u₀, add_assoc] using hduhamel j t ht_mem
  have hsm := schauder_dyadic_smoothing (s := s) ht hc_ν hM (fun _ _ _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
    (fun _ _ _ ↦ add_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    hu_blk (fun j ↦ (hF_blk j).add (herr_blk j))
    (by simpa [u₀, block_inclusion] using besovTwoOne_summable_blocks φ (u₀ t₁))
    hF_tot_sum hduhamel'
  have hI₀_nn : 0 ≤ I₀ := norm_nonneg _
  have hG_nn : 0 ≤ G_src := intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
  have hI_err_nn : 0 ≤ I_err := tsum_nonneg fun j ↦ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  set R_top : ℝ := C_low * (Real.exp (M * (t₂ - t₁)) * (I₀ + (G_src + I_err)))
  have hR_nn : 0 ≤ R_top := by positivity
  have herr_const := (tsum_intervalIntegral_le_and_eq ht (fun j ↦ (2 : ℝ) ^ (s * j))
    (fun _ ↦ by positivity) err (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) herr_blk
    (fun _ ↦ R_top) (fun _ ↦ hR_nn) intervalIntegrable_const fun τ hτ ↦ by
      refine ⟨(herr_pt τ ⟨hτ.1.le, hτ.2⟩).1, (herr_pt τ ⟨hτ.1.le, hτ.2⟩).2.trans ?_⟩
      have huτ_le : ‖u₀ τ‖ ≤ Real.exp (M * (t₂ - t₁)) * (I₀ + (G_src + I_err)) := by
        dsimp only [I₀]
        rw [hnorm_u₀ τ, ← hF_tot_eq, hnorm_u₀ t₁]
        exact (hsm.1 τ ⟨hτ.1.le, hτ.2⟩).2
      exact mul_le_mul_of_nonneg_left huτ_le hC_low_nn).2.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at herr_const
  have hhalf : (t₂ - t₁) * (C_low * Real.exp (M * (t₂ - t₁))) ≤ 1 / 2 := by
    have hexp : Real.exp (M * (t₂ - t₁)) ≤ Real.exp M :=
      Real.exp_le_exp.2 (by nlinarith)
    have h1 : C_low * Real.exp (M * (t₂ - t₁)) ≤ K_abs :=
      mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    calc (t₂ - t₁) * (C_low * Real.exp (M * (t₂ - t₁)))
        ≤ (t₂ - t₁) * K_abs := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht)
      _ ≤ (2 * K_abs)⁻¹ * K_abs := mul_le_mul_of_nonneg_right hT_K hK_abs.le
      _ = 1 / 2 := by field_simp [hK_abs.ne']
  have hI_err_le : I_err ≤ (1 / 2 : ℝ) * (I₀ + (G_src + I_err)) :=
    herr_const.trans ((by dsimp only [R_top]; ring : (t₂ - t₁) * R_top =
      ((t₂ - t₁) * (C_low * Real.exp (M * (t₂ - t₁)))) * (I₀ + (G_src + I_err))) ▸
      mul_le_mul_of_nonneg_right hhalf (by positivity))
  have htot : I₀ + (G_src + I_err) ≤ 2 * (I₀ + G_src) := by linarith
  intro t ht_mem
  have hcomb := hsm.2.2 t ht_mem
  rw [← hnorm_u₀ t, ← hU_ton.2, ← hnorm_u₀ t₁, hF_tot_eq] at hcomb
  exact hcomb.trans <| (mul_le_mul_of_nonneg_left htot
    (schauderDyadicConstant_nonneg ht)).trans_eq (by dsimp only [G_src]; ring)

end ParabolicBesovPDE

/-! ### 5. Active Non-Vacuity Witness on `ℝ¹` -/

section Witness

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma fourierInv_even_real_im_zero (χ : ContDiffBump (0 : E1)) :
    let g : 𝓢(E1, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
    ∀ x : E1, ((𝓕⁻ g) x).im = 0 := by
  intro g x
  have hg_coe (ξ : E1) : g ξ = (χ ξ : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hint : Integrable (fun ξ : E1 ↦ Real.fourierChar (inner ℝ ξ x) • g ξ) volume := by
    simpa [Real.fourierInv_eq] using
      (g.integrable_pow_mul volume 0 |> fun h ↦ g.integrable (μ := volume)).norm.mono'
        ((by fun_prop : Continuous fun ξ : E1 ↦
          Real.fourierChar (inner ℝ ξ x) • g ξ).aestronglyMeasurable)
        (.of_forall fun ξ ↦ by simp [Circle.smul_def])
  have him := (Complex.imCLM.integral_comp_comm hint).symm
  simp only [Complex.imCLM_apply] at him
  rw [him]
  have hodd : ∀ ξ : E1, (Real.fourierChar (inner ℝ (-ξ) x) • g (-ξ)).im =
      - (Real.fourierChar (inner ℝ ξ x) • g ξ).im := fun ξ ↦ by
    rw [hg_coe, hg_coe, χ.neg ξ, inner_neg_left, Circle.smul_def, Circle.smul_def,
      smul_eq_mul, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply]
    simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, mul_neg, Real.sin_neg, neg_mul]
  have hneg := integral_neg_eq_self (fun ξ : E1 ↦ (Real.fourierChar (inner ℝ ξ x) • g ξ).im) volume
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma exists_besov_lift_of_euclideanBonyActionCLM {n : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 + (n : ℝ) / 2)
    (a : BesovSpace ℂ φ ((n : ℝ) / 2 + 1) 2 1) (u : BesovSpace ℂ φ (s + 2) 2 1) (i : Fin n) :
    ∃ w : BesovSpace ℂ φ s 2 1,
      w.toDistr = (euclideanBonyActionCLM φ hs_pos hs_lt a
        (lineDerivOpCLM ℂ φ s 2 1 (EuclideanSpace.basisFun (Fin n) ℝ i)
          (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u))).toDistr := by
  let e_i := EuclideanSpace.basisFun (Fin n) ℝ i
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  set σ : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (2 : ℝ≥0∞).toReal⁻¹
  have hsup : σ < σ + 1 ∨ σ + 1 = σ ∧ (1 : ℝ≥0∞) = 1 := Or.inl (by linarith)
  let a' : BesovSpace ℂ φ (σ + 1) 2 1 := copyEquiv ℂ φ 2 1 (by linarith) a
  let v : BesovSpace ℂ φ (s - 1) 2 1 :=
    lineDerivOpCLM ℂ φ s 2 1 e_i (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u)
  let v_s : BesovSpace ℂ φ s 2 1 :=
    lineDerivOpAddOneCLM ℂ φ s 2 1 e_i (inclusion ℂ φ 2 (by linarith : s + 1 ≤ s + 2) le_rfl u)
  have hv_blk : v_s.block = v.block :=
    funext (block_eq_of_toDistr_eq (by simp [v_s, v, toDistr_lineDerivOpAddOneCLM]))
  let a_one : BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
      (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1
        (show (σ + 1) - (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
          ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 1 by simp [σ])
        (inclusionOfExponentLE ℂ φ 1 (le_top : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) a'))
  let v_neg : BesovSpace ℂ φ (s - 1 - σ) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    inclusion ℂ φ (∞ : ℝ≥0∞) le_rfl (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
      (copyEquiv ℂ φ (∞ : ℝ≥0∞) 1
        (show (s - 1) - (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
          ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = s - 1 - σ by simp [σ])
        (inclusionOfExponentLE ℂ φ 1 (le_top : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) v))
  let a_inf := toLinftyOfSupercriticalCLM ℂ φ hsup a'
  let w₁ : BesovSpace ℂ φ s 2 1 := paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.lsmul ℂ ℂ)
    a_inf v_s
  let w₂ : BesovSpace ℂ φ s 2 1 := copyEquiv ℂ φ 2 1 (show (σ + 1) + (s - 1 - σ) = s by ring)
    (paraproductNegCLM φ (show s - 1 - σ < 0 by dsimp only [σ]; linarith) (σ + 1)
      (∞ : ℝ≥0∞) 2 2 (∞ : ℝ≥0∞) 1 1 (ContinuousLinearMap.lsmul ℂ ℂ).flip v_neg a')
  let w₃ : BesovSpace ℂ φ s 2 1 := copyEquiv ℂ φ 2 1 (show 1 + (s - 1) = s by ring)
    (resonantRemainderCLM φ (show 0 < 1 + (s - 1) by linarith) (∞ : ℝ≥0∞) 2 2 (∞ : ℝ≥0∞) 1 1
      (ContinuousLinearMap.lsmul ℂ ℂ) a_one v)
  refine ⟨w₁ + w₂ + w₃, ?_⟩
  rw [euclideanBonyActionCLM_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  change (w₁ + w₂ + w₃).toDistr = (bonyActionCLM ℂ φ hs_pos (by linarith) a' v).toDistr
  rw [bonyActionCLM_apply, toDistr_add, toDistr_add, toDistr_add, toDistr_add,
    toDistr_inclusion, toDistr_inclusion]
  congr 2
  have hlim₁ := tendsto_sum_paraproductBlock_linfty (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ))
    a_inf v_s
  have hlim₂ := tendsto_sum_paraproductBlock_linfty (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ))
    a_inf v
  rw [← hv_blk] at hlim₂
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- **Active 1D non-vacuity witness for `IsParabolicBesovSolutionOn` and
`parabolic_besov_pde_energy`.**
For every bump `φ : ContDiffBump (0 : ℝ¹)`, `0 < s < 3 / 2`, and viscosity `ν > 0`, there exist a
positive short-window threshold `T > 0` and an explicit non-degenerate PDE solution tuple
`(u, dt_u, a, c_para, F_src)` on `[0, T]` with `u(0) ≠ 0`, non-constant real-valued drift
`∂_0 (a 0 0) ≠ 0`, nonzero potential `c_para 0 ≠ 0`, genuine distributional PDE satisfaction
`IsParabolicBesovSolutionOn`, and the closed Schauder Besov energy bound. -/
theorem exists_nontrivial_isParabolicBesovSolutionOn_1D
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) {s ν : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1 + ((1 : ℕ) : ℝ) / 2) (hν : 0 < ν) :
    ∃ (T c_ν M : ℝ) (u : ℝ → BesovSpace ℂ φ (s + 2) 2 1)
      (dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1)
      (a : ℝ → Fin 1 → BesovSpace ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1)
      (c_para : ℝ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (F_src : ℝ → BesovSpace ℂ φ s 2 1),
      0 < T ∧ 0 < c_ν ∧ 0 ≤ M ∧ u 0 ≠ 0 ∧
      lineDerivOpCLM ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) (a 0 0) ≠ 0 ∧
      c_para 0 ≠ 0 ∧ Continuous u ∧ Continuous F_src ∧
      (∀ t : ℝ, a t = a 0) ∧ (∀ t : ℝ, c_para t = c_para 0) ∧
      (∀ t₁ t₂ : ℝ, IsParabolicBesovSolutionOn φ hs_pos hs_lt ν t₁ t₂ u dt_u a c_para F_src) ∧
      ∀ t ∈ Icc 0 T,
        ‖inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u t)‖ + (∫ τ in (0 : ℝ)..T, ‖u τ‖) ≤
          2 * schauderDyadicConstant c_ν M 0 T *
            (‖inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u 0)‖ +
              ∫ τ in (0 : ℝ)..T, ‖F_src τ‖) := by
  let e0 : E1 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let χ : ContDiffBump (0 : E1) :=
    ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩
  let g_sch : 𝓢(E1, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hg_coe (ξ : E1) : g_sch ξ = (χ ξ : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  let f₀ : 𝓢(E1, ℂ) := 𝓕⁻ g_sch
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
  have hg_ne : g_sch ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h10 : g_sch 0 = 0 := by rw [h0]; rfl
    rwa [hg_coe, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
      Complex.ofReal_one] at h10
  have hdg_ne : SchwartzMap.smulLeftCLM ℂ (fun ξ : E1 ↦ inner ℝ ξ e0) g_sch ≠ 0 := fun h0 ↦ by
    let ξ₁ : E1 := (χ.rIn / 2) • e0
    have hξ₁_mem : ξ₁ ∈ closedBall (0 : E1) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos χ.rIn_pos).le,
        he0_norm, mul_one]
      linarith [χ.rIn_pos]
    have heval : (SchwartzMap.smulLeftCLM ℂ (fun ξ : E1 ↦ inner ℝ ξ e0) g_sch) ξ₁ = 0 := by
      rw [h0]; rfl
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (by fun_prop : Function.HasTemperateGrowth (fun ξ : E1 ↦ inner ℝ ξ e0)),
      hg_coe, χ.one_of_mem_closedBall hξ₁_mem, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one, Complex.real_smul,
      Complex.ofReal_one, mul_one, Complex.ofReal_eq_zero] at heval
    linarith [χ.rIn_pos]
  let u_base : BesovSpace ℂ φ (s + 2) 2 1 := SchwartzMap.toBesovSpaceCLM ℂ φ (s + 2) 2 1 f₀
  let u₀_base := inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u_base
  let u_m1_base := inclusion ℂ φ 2 (by linarith : s - 1 ≤ s + 2) le_rfl u_base
  let a₀ : Fin 1 → BesovSpace ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1 :=
    fun _ ↦ SchwartzMap.toBesovSpaceCLM ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1 f₀
  let c₀ : Lp ℂ ∞ (volume : Measure E1) := (memLp_top_const (1 : ℂ)).toLp _
  have hu_base_ne : u_base ≠ 0 := fun h0 ↦ hg_ne <| by
    have hf0_lp : f₀.toLp 2 (volume : Measure E1) = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero,
          Lp.toTemperedDistribution_toLp_eq,
          ← SchwartzMap.toDistr_toBesovSpaceCLM φ (s + 2) 2 1 f₀,
          show SchwartzMap.toBesovSpaceCLM ℂ φ (s + 2) 2 1 f₀ = 0 from h0, toDistr_zero]
    have hae := (f₀.coeFn_toLp 2 volume).symm.trans (hf0_lp ▸ Lp.coeFn_zero ℂ 2 volume)
    have hf0_eq : f₀ = 0 :=
      SchwartzMap.ext (congrFun ((f₀.continuous.ae_eq_iff_eq volume continuous_zero).1 hae))
    calc g_sch = 𝓕 f₀ := (FourierTransform.fourier_fourierInv_eq g_sch).symm
      _ = 𝓕 (0 : 𝓢(E1, ℂ)) := by rw [hf0_eq]
      _ = 0 := by simp
  have hda₀_ne : lineDerivOpCLM ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1 e0 (a₀ 0) ≠ 0 := fun h0 ↦ by
    have hdf_zero : ∂_{e0} f₀ = 0 := by
      have hlp : (∂_{e0} f₀).toLp 2 (volume : Measure E1) = 0 :=
        LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
          rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero,
            Lp.toTemperedDistribution_toLp_eq, ← lineDerivOp_toTemperedDistributionCLM_eq,
            ← SchwartzMap.toDistr_toBesovSpaceCLM φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1 f₀,
            ← toDistr_lineDerivOpCLM, h0, toDistr_zero]
      have hae := ((∂_{e0} f₀).coeFn_toLp 2 volume).symm.trans (hlp ▸ Lp.coeFn_zero ℂ 2 volume)
      exact SchwartzMap.ext
        (congrFun (((∂_{e0} f₀).continuous.ae_eq_iff_eq volume continuous_zero).1 hae))
    have hF : 𝓕 (∂_{e0} f₀) = 0 := by rw [hdf_zero]; simp
    rw [SchwartzMap.fourier_lineDerivOp_eq,
      show 𝓕 f₀ = g_sch from FourierTransform.fourier_fourierInv_eq g_sch] at hF
    exact hdg_ne ((smul_eq_zero.1 hF).resolve_left (by simp [Real.pi_ne_zero]))
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hc0_ae : (c₀ : E1 → ℂ) =ᵐ[volume] (0 : E1 → ℂ) := by
      rw [h0]; exact Lp.coeFn_zero ℂ ∞ volume
    have hae := ((memLp_top_const (1 : ℂ)).coeFn_toLp).symm.trans hc0_ae
    exact one_ne_zero (congrFun ((continuous_const.ae_eq_iff_eq volume continuous_zero).1 hae) 0)
  have ha₀_real : ∀ i : Fin 1, ∀ᵐ x ∂volume,
      (euclideanSupercriticalToLinftyCLM φ (a₀ i) x).im = 0 := fun i ↦ by
    have hdistr : ((euclideanSupercriticalToLinftyCLM φ (a₀ i) : Lp ℂ ∞ volume) : 𝓢'(E1, ℂ)) =
        ((f₀.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(E1, ℂ)) := by
      rw [coe_euclideanSupercriticalToLinftyCLM, Lp.toTemperedDistribution_toLp_eq]; simp [a₀]
    have hae := (Lp.ae_eq_of_toTemperedDistribution_apply_eq
      (euclideanSupercriticalToLinftyCLM φ (a₀ i))
      ((Lp.memLp (f₀.toLp 2 volume)).locallyIntegrable Fact.out)
      fun ψ ↦ by rw [hdistr, Lp.toTemperedDistribution_apply]).trans (f₀.coeFn_toLp 2 volume)
    filter_upwards [hae] with x hx; rw [hx]; exact fourierInv_even_real_im_zero χ x
  obtain ⟨w_dr, hw_dr⟩ := exists_besov_lift_of_euclideanBonyActionCLM φ hs_pos hs_lt (a₀ 0) u_base 0
  let F_base : BesovSpace ℂ φ s 2 1 := - u₀_base - (ν : ℂ) • euclideanBesovLaplacianCLM φ s u_base -
    w_dr - paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) c₀ u₀_base
  obtain ⟨T_max, hT_max, c_ν, hc_ν, M, hM, henergy⟩ :=
    parabolic_besov_pde_energy φ hs_pos hs_lt hν (M_a := ∑ i : Fin 1, ∑ k : Fin 1,
      ‖lineDerivOpCLM ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1
        (EuclideanSpace.basisFun (Fin 1) ℝ k) (a₀ i)‖)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg c₀)
  let u : ℝ → BesovSpace ℂ φ (s + 2) 2 1 := fun t ↦ (Real.exp (-t) : ℂ) • u_base
  let dt_u : ℝ → BesovSpace ℂ φ (s - 1) 2 1 := fun t ↦ (-(Real.exp (-t)) : ℂ) • u_m1_base
  let a : ℝ → Fin 1 → BesovSpace ℂ φ (((1 : ℕ) : ℝ) / 2 + 1) 2 1 := fun _ ↦ a₀
  let c_para : ℝ → Lp ℂ ∞ (volume : Measure E1) := fun _ ↦ c₀
  let F_src : ℝ → BesovSpace ℂ φ s 2 1 := fun t ↦ (Real.exp (-t) : ℂ) • F_base
  have hsol (t₁ t₂ : ℝ) :
      IsParabolicBesovSolutionOn φ hs_pos hs_lt ν t₁ t₂ u dt_u a c_para F_src := by
    refine ⟨fun j τ _ ↦ ?_, (by fun_prop : Continuous fun τ : ℝ ↦ ‖u τ‖).intervalIntegrable t₁ t₂,
      (by fun_prop : Continuous fun τ : ℝ ↦ ‖F_src τ‖).intervalIntegrable t₁ t₂,
      fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ _ ↦ ha₀_real, fun τ _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id' τ).neg.exp
      have hexp_d : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-(Real.exp (-τ)) : ℂ) τ :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h1).congr_deriv (by simp)
      have hsm := hexp_d.smul_const (u_base.block j)
      rw [show (fun t : ℝ ↦ (Real.exp (-t) : ℂ) • u_base.block j) = fun t ↦ (u t).block j from
          funext fun t ↦ (block_smul _ u_base j).symm,
        show (-(Real.exp (-τ)) : ℂ) • u_base.block j = (dt_u τ).block j by
          simp [dt_u, u_m1_base, block_smul, block_inclusion]] at hsm
      exact hsm.hasDerivWithinAt
    · refine Continuous.intervalIntegrable ?_ t₁ t₂
      rw [show (fun τ : ℝ ↦ ‖(dt_u τ).block j‖) =
          fun τ ↦ ‖(-(Real.exp (-τ)) : ℂ) • u_m1_base.block j‖ from
        funext fun τ ↦ by simp [dt_u, block_smul]]; fun_prop
    · refine Continuous.intervalIntegrable ?_ t₁ t₂
      rw [show (fun τ : ℝ ↦ ‖(F_src τ).block j‖) =
          fun τ ↦ ‖(Real.exp (-τ) : ℂ) • F_base.block j‖ from
        funext fun τ ↦ by simp [F_src, block_smul]]; fun_prop
    · refine Continuous.intervalIntegrable ?_ t₁ t₂
      rw [show (fun τ : ℝ ↦ ‖(paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) c₀
          (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ))).block j‖) =
          fun τ ↦ ‖(Real.exp (-τ) : ℂ) •
            (paraproductLinftyCLM φ s 2 1 (ContinuousLinearMap.mul ℂ ℂ) c₀ u₀_base).block j‖ from
        funext fun τ ↦ by simp [u, u₀_base, map_smul, block_smul]]; fun_prop
    · refine Continuous.intervalIntegrable ?_ t₁ t₂
      rw [show (fun τ : ℝ ↦ ‖euclideanTransportCommutatorBlock φ hs_pos hs_lt a₀
          (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl (u τ)) j‖) =
          fun τ ↦ ‖(Real.exp (-τ) : ℂ) •
            euclideanTransportCommutatorBlock φ hs_pos hs_lt a₀ u₀_base j‖ from
        funext fun τ ↦ by simp [u, u₀_base, map_smul, euclideanTransportCommutatorBlock_smul_right]]
      fun_prop
    · dsimp only [u, dt_u, a, c_para, F_src, F_base, u₀_base]; rw [Fin.sum_univ_one]
      simp only [map_smul, toDistr_smul, toDistr_sub, toDistr_neg, ← hw_dr]
      rw [show (u_m1_base).toDistr =
          (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u_base).toDistr by simp [u_m1_base],
        show (-(Real.exp (-τ) : ℂ)) •
          (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u_base).toDistr =
          (Real.exp (-τ) : ℂ) •
            (- (inclusion ℂ φ 2 (by linarith : s ≤ s + 2) le_rfl u_base).toDistr) by
          rw [neg_smul, smul_neg],
        smul_comm (ν : ℂ) (Real.exp (-τ) : ℂ)]
      simp only [smul_sub]
  exact ⟨T_max, c_ν, M, u, dt_u, a, c_para, F_src, hT_max, hc_ν, hM,
    by simpa [u] using hu_base_ne, hda₀_ne, hc₀_ne, by fun_prop, by fun_prop,
    fun _ ↦ rfl, fun _ ↦ rfl, hsol,
    henergy hT_max.le (by linarith) u dt_u a c_para F_src (hsol 0 T_max)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)⟩

end Witness

end TauCeti.BesovSpace

end
