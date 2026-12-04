module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPE

/-!
# Global $L^2$ Uniqueness of Periodic Strong Velocity Solutions of the 3D Primitive Equations

This module proves global almost-everywhere uniqueness of the velocity field $(\mathbf{u}_h, u_3)$
for any two parity-symmetric periodic strong velocity solutions of the 3D viscous primitive
equations sharing the same initial datum `uh₀`, via the spectral $L^2$ difference energy identity
(`weighted_tsum_norm_sq_sub_eq`) and integral Grönwall (`gronwall_integral_with_dissipation`).

## Main declarations

* `TauCeti.PDE.isPeriodicPEVelocityStrongSolution_unique`: global a.e. uniqueness of
  `uh` and `u3` for any two `IsPeriodicPEVelocityStrongSolution`s with identical initial data.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section PEVelocityUniqueness

private lemma pe_fourier_eq_of_residual_ae_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh dtUh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hdt : MemPeriodicHorizHk L₁ L₂ h 2 dtUh)
    (hps : MemPeriodicDomainHk L₁ L₂ h 1 ps) (hps_per : IsBoxPeriodic L₁ L₂ h ps)
    (hps_dz : weakPartialDeriv (periodicBox L₁ L₂ h) 2 ps
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0)
    (hres : ∀ i : Fin 2, peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h)
      uh dtUh u3 ps i =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    (∀ k : Mode3, k 2 ≠ 0 → perFourierCoeff L₁ L₂ h ps k = 0) ∧
    ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ dtUh x i) k =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k -
          coriolisCoeff γ (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) i k -
          convect3DCoeff L₁ L₂ h (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j))
            (perFourierCoeff L₁ L₂ h u3) (perFourierCoeff L₁ L₂ h (fun x ↦ uh x i)) k -
          Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * perFourierCoeff L₁ L₂ h ps k := by
  have hp_baro : ∀ k : Mode3, k 2 ≠ 0 → perFourierCoeff L₁ L₂ h ps k = 0 := fun k hk2 ↦ by
    have h0 : perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) 2 ps) k = 0 := by
      rw [perFourierCoeff_congr_ae hps_dz, perFourierCoeff_zero]
    rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hps.2 hps_per.isBoxPeriodicAE 2 k] at h0
    have hξ2 : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, modeFreq_two]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne'
    have hI : Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hξ2
    exact (mul_eq_zero.mp h0).resolve_left hI
  refine ⟨hp_baro, fun i k ↦ ?_⟩
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have huh_lp : ∀ j : Fin 2, MemLp (fun x ↦ uh x j) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun j ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((huh.1 j).mono (by decide))
  have hdt_lp : MemLp (fun x ↦ dtUh x i) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp ((hdt.1 i).mono (by decide))
  have hconv_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y i)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per ((huh.1 i).mono (by decide))
  have hlap_lp : MemLp (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h)
      (fun y ↦ uh y i)) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakAnisotropicLaplacian (huh.1 i)
  have hcor_lp : MemLp (fun x ↦ horizCoriolisVec γ (uh x) i) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    fin_cases i
    · have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 0) = fun x ↦ (-γ) * uh x 1 := by
        ext x; exact horizCoriolisVec_zero γ (uh x)
      change MemLp (fun x ↦ horizCoriolisVec γ (uh x) 0) 2 _
      rw [hfun]; exact (huh_lp 1).const_mul (-γ)
    · have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 1) = fun x ↦ γ * uh x 0 := by
        ext x; exact horizCoriolisVec_one γ (uh x)
      change MemLp (fun x ↦ horizCoriolisVec γ (uh x) 1) 2 _
      rw [hfun]; exact (huh_lp 0).const_mul γ
  have hdp_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) i.castSucc ps) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hps.1.weakPartialDeriv_mem i.castSucc)
  have hres_eq : peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) uh dtUh u3 ps i =
      (((fun x ↦ dtUh x i) + weakConvect3D (periodicBox L₁ L₂ h) uh u3 (fun y ↦ uh y i)) -
        weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) (fun y ↦ uh y i) +
        (fun x ↦ horizCoriolisVec γ (uh x) i)) +
        weakPartialDeriv (periodicBox L₁ L₂ h) i.castSucc ps := by
    ext x; simp [peHorizMomentumResidual_apply]
  have h0 : perFourierCoeff L₁ L₂ h
      (peHorizMomentumResidual ν₁ ν₂ ν₃ γ (periodicBox L₁ L₂ h) uh dtUh u3 ps i) k = 0 := by
    rw [perFourierCoeff_congr_ae (hres i), perFourierCoeff_zero]
  rw [hres_eq, perFourierCoeff_add (((hdt_lp.add hconv_lp).sub hlap_lp).add hcor_lp) hdp_lp,
    perFourierCoeff_add ((hdt_lp.add hconv_lp).sub hlap_lp) hcor_lp,
    perFourierCoeff_sub (hdt_lp.add hconv_lp) hlap_lp,
    perFourierCoeff_add hdt_lp hconv_lp] at h0
  have hconv_fc := perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
    ⟨(huh.1 i).mono (by decide), (huh.2 i).mono (by decide)⟩ (isBoxPeriodic_comp huh_per i) k
  have hlap_fc := perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh (ν₁ := ν₁) (ν₂ := ν₂)
    (ν₃ := ν₃) ⟨huh.1 i, huh.2 i⟩ (isBoxPeriodic_comp huh_per i) k
  have hcor_fc : perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) i) k =
      coriolisCoeff γ (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) i k := by
    fin_cases i
    · change perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) 0) k =
          coriolisCoeff γ (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) 0 k
      have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 0) = fun x ↦ (-γ) * uh x 1 := by
        ext x; exact horizCoriolisVec_zero γ (uh x)
      rw [hfun, perFourierCoeff_const_mul (-γ), coriolisCoeff_zero]; push_cast; ring
    · change perFourierCoeff L₁ L₂ h (fun x ↦ horizCoriolisVec γ (uh x) 1) k =
          coriolisCoeff γ (fun j ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) 1 k
      have hfun : (fun x ↦ horizCoriolisVec γ (uh x) 1) = fun x ↦ γ * uh x 0 := by
        ext x; exact horizCoriolisVec_one γ (uh x)
      rw [hfun, perFourierCoeff_const_mul γ, coriolisCoeff_one]
  have hdp_fc := perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hps.2 hps_per.isBoxPeriodicAE
    i.castSucc k
  rw [hconv_fc, hlap_fc, hcor_fc, hdp_fc] at h0
  linear_combination h0

private lemma pe_diff_inner_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h B₃ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB₃ : 0 ≤ B₃)
    {a₁ a₂ bd : Fin 2 → Mode3 → ℂ} {p₁ p₂ : Mode3 → ℂ}
    (ha₁_herm : ∀ i k, a₁ i (-k) = starRingEnd ℂ (a₁ i k))
    (ha₁_div : ∀ k, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₁ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₁ 1 k = 0)
    (ha₂_div : ∀ k, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₂ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₂ 1 k = 0)
    (ha₁_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₁ i k‖ ^ 2)
    (ha₂_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₂ i k‖ ^ 2)
    (ha₂_B₃ : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ i k‖ ^ 2) ≤ B₃)
    (hp₁ : ∀ k, k 2 ≠ 0 → p₁ k = 0) (hp₂ : ∀ k, k 2 ≠ 0 → p₂ k = 0)
    (hbd_sum : ∀ i, Summable fun k ↦ (bd i k * starRingEnd ℂ (a₁ i k - a₂ i k)).re)
    (hbd_eq : ∀ i k, bd i k =
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * (a₁ i k - a₂ i k) -
        coriolisCoeff γ (a₁ - a₂) i k -
        (convect3DCoeff L₁ L₂ h a₁ (baroclinicCoeff L₁ L₂ h a₁) (a₁ i) k -
          convect3DCoeff L₁ L₂ h a₂ (baroclinicCoeff L₁ L₂ h a₂) (a₂ i) k) -
        Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ k - p₂ k)) :
    let νmin := min ν₁ (min ν₂ ν₃)
    let S := sobolevConst L₁ L₂ h
    let η := νmin / (3 * S * B₃ * h ^ 2 + 1)
    2 * (∑ i : Fin 2, ∑' k : Mode3, (bd i k * starRingEnd ℂ (a₁ i k - a₂ i k)).re) ≤
      (3 * η * S * B₃ + 1 / η) * ∑ i : Fin 2, ∑' k : Mode3, ‖a₁ i k - a₂ i k‖ ^ 2 := by
  intro νmin S η
  have hνmin_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hη_pos : 0 < η := div_pos hνmin_pos (by positivity)
  set d : Fin 2 → Mode3 → ℂ := a₁ - a₂
  set w₁ := baroclinicCoeff L₁ L₂ h a₁
  set w₂ := baroclinicCoeff L₁ L₂ h a₂
  set wd := baroclinicCoeff L₁ L₂ h d
  have hd_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖d i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
      (fun k ↦ by
        have hsub := norm_sub_sq_le_two_add (a₁ i k) (a₂ i k)
        dsimp only [d]; simp only [Pi.sub_apply]
        nlinarith [mul_le_mul_of_nonneg_left hsub
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le])
      (((ha₁_h3 i).mul_left 2).add ((ha₂_h3 i).mul_left 2))
  have ha₁_l2 : ∀ i, Summable fun k ↦ ‖a₁ i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) (ha₁_h3 i)
  have ha₂_l2 : ∀ i, Summable fun k ↦ ‖a₂ i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) (ha₂_h3 i)
  have hd_l2 : ∀ i, Summable fun k ↦ ‖d i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) (hd_h3 i)
  have hfreq_of_h3 : ∀ {u : Mode3 → ℂ},
      (Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u k‖ ^ 2) →
      Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖u k‖ ^ 2 := fun hu ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 3) k)) (sq_nonneg _)) hu
  have ha₁_f1 : ∀ i, Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a₁ i k‖ ^ 2 :=
    fun i ↦ hfreq_of_h3 (ha₁_h3 i)
  have ha₂_f1 : ∀ i, Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a₂ i k‖ ^ 2 :=
    fun i ↦ hfreq_of_h3 (ha₂_h3 i)
  have hd_f1 : ∀ i, Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖d i k‖ ^ 2 :=
    fun i ↦ hfreq_of_h3 (hd_h3 i)
  have hw₁_l2 : Summable fun k ↦ ‖w₁ k‖ ^ 2 := (baroclinic_l2_le_freq hh ha₁_f1).1
  have hw₂_l2 : Summable fun k ↦ ‖w₂ k‖ ^ 2 := (baroclinic_l2_le_freq hh ha₂_f1).1
  have hwd_pair := baroclinic_l2_le_freq hh hd_f1
  have ha₁_eq : a₁ = a₂ + d := by ext i k; simp [d]
  have hw₁_eq : w₁ = w₂ + wd := by
    ext k; dsimp only [w₁, w₂, wd]; rw [ha₁_eq, baroclinicCoeff_add]; rfl
  have hconv_split : ∀ i k,
      convect3DCoeff L₁ L₂ h a₁ w₁ (a₁ i) k - convect3DCoeff L₁ L₂ h a₂ w₂ (a₂ i) k =
        convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k + convect3DCoeff L₁ L₂ h d wd (a₂ i) k := by
    intro i k
    have ha₁i : a₁ i = a₂ i + d i := by ext m; simp [d]
    have h1 := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h) ha₁_l2 hw₁_l2
      (ha₂_f1 i) (hd_f1 i) k
    have h2 := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h) ha₂_l2 hd_l2
      hw₂_l2 hwd_pair.1 (ha₂_f1 i) k
    rw [ha₁i, h1]
    have h2' : convect3DCoeff L₁ L₂ h a₁ w₁ (a₂ i) k =
        convect3DCoeff L₁ L₂ h a₂ w₂ (a₂ i) k + convect3DCoeff L₁ L₂ h d wd (a₂ i) k := by
      rw [hw₁_eq, ha₁_eq]; exact h2
    rw [h2']; ring
  have hpt : ∀ k : Mode3,
      (∑ i : Fin 2, (bd i k * starRingEnd ℂ (d i k)).re) =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2)) -
          (∑ i : Fin 2, (convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k * starRingEnd ℂ (d i k)).re) -
          (∑ i : Fin 2, (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re) := by
    intro k
    have hcor := coriolisCoeff_inner_re_eq_zero γ d k
    have hpres : (∑ i : Fin 2,
        (Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ k - p₂ k) *
          starRingEnd ℂ (d i k)).re) = 0 := by
      by_cases hk2 : k 2 = 0
      · have hd_div : (modeFreq L₁ L₂ h k 0 : ℂ) * d 0 k +
            (modeFreq L₁ L₂ h k 1 : ℂ) * d 1 k = 0 := by
          dsimp only [d]; simp only [Pi.sub_apply]
          linear_combination ha₁_div k hk2 - ha₂_div k hk2
        have hd_div_conj : (modeFreq L₁ L₂ h k 0 : ℂ) * starRingEnd ℂ (d 0 k) +
            (modeFreq L₁ L₂ h k 1 : ℂ) * starRingEnd ℂ (d 1 k) = 0 := by
          simpa only [map_add, map_mul, Complex.conj_ofReal, map_zero] using
            congrArg (starRingEnd ℂ) hd_div
        have hsumC : (∑ i : Fin 2,
            Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ k - p₂ k) *
              starRingEnd ℂ (d i k)) = 0 := by
          rw [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]
          linear_combination Complex.I * (p₁ k - p₂ k) * hd_div_conj
        simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hsumC
      · simp [hp₁ k hk2, hp₂ k hk2]
    have hmul : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hterm : ∀ i : Fin 2, (bd i k * starRingEnd ℂ (d i k)).re =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖d i k‖ ^ 2) -
          (coriolisCoeff γ d i k * starRingEnd ℂ (d i k)).re -
          (convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k * starRingEnd ℂ (d i k)).re -
          (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re -
          (Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ k - p₂ k) *
            starRingEnd ℂ (d i k)).re := fun i ↦ by
      have h1 := hbd_eq i k
      rw [hconv_split i k] at h1
      have h2 : bd i k * starRingEnd ℂ (d i k) =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * (d i k * starRingEnd ℂ (d i k)) -
            coriolisCoeff γ d i k * starRingEnd ℂ (d i k) -
            convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k * starRingEnd ℂ (d i k) -
            convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k) -
            Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ k - p₂ k) *
              starRingEnd ℂ (d i k) := by
        dsimp only [d, w₁, w₂, wd] at h1 ⊢; simp only [Pi.sub_apply] at h1 ⊢
        rw [h1]; ring
      rw [h2]
      simp only [Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hmul, neg_zero, zero_mul, sub_zero]; ring
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1]
    rw [Fin.sum_univ_two] at hcor hpres
    linarith only [hcor, hpres]
  have hvisc_s : Summable fun k : Mode3 ↦
      anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2) := by
    let νmax := max ν₁ (max ν₂ ν₃)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k) (by positivity))
      (fun k ↦ by
        have hhi := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
        have h1 := mul_le_mul_of_nonneg_right hhi
          (add_nonneg (sq_nonneg ‖d 0 k‖) (sq_nonneg ‖d 1 k‖))
        dsimp only [νmax]
        have heq : max ν₁ (max ν₂ ν₃) * modeFreqSq L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2) =
            max ν₁ (max ν₂ ν₃) *
              (modeFreqSq L₁ L₂ h k * ‖d 0 k‖ ^ 2 + modeFreqSq L₁ L₂ h k * ‖d 1 k‖ ^ 2) := by ring
        linarith only [h1, heq])
      (((hd_f1 0).add (hd_f1 1)).mul_left νmax)
  have hc1_l2 : ∀ i : Fin 2, Summable fun k ↦ ‖convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k‖ ^ 2 := fun i ↦
    (convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha₁_h3 j))
      (baroclinic_h2_le_h3 hh ha₁_h3 le_rfl).1 (hd_f1 i)).1
  have hc2_pair := fun i : Fin 2 ↦
    convect3DCoeff_l2_bound_grad_h2 hL₁ hL₂ hh hd_l2 hwd_pair.1 (ha₂_h3 i)
  have hprod_sum : ∀ (f g : Mode3 → ℂ), (Summable fun k ↦ ‖f k‖ ^ 2) →
      (Summable fun k ↦ ‖g k‖ ^ 2) → Summable fun k ↦ (f k * starRingEnd ℂ (g k)).re := by
    intro f g hf hg
    refine Summable.of_norm_bounded (g := fun k ↦ (‖f k‖ ^ 2 + ‖g k‖ ^ 2) / 2)
      ((hf.add hg).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(f k * starRingEnd ℂ (g k)).re| ≤ ‖f k‖ * ‖g k‖ := by
      calc |(f k * starRingEnd ℂ (g k)).re|
          ≤ ‖f k * starRingEnd ℂ (g k)‖ := Complex.abs_re_le_norm _
        _ = ‖f k‖ * ‖g k‖ := by rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
  have hc1_s : ∀ i : Fin 2,
      Summable fun k ↦ (convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k * starRingEnd ℂ (d i k)).re :=
    fun i ↦ hprod_sum _ _ (hc1_l2 i) (hd_l2 i)
  have hc2_s : ∀ i : Fin 2,
      Summable fun k ↦ (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re :=
    fun i ↦ hprod_sum _ _ (hc2_pair i).1 (hd_l2 i)
  have hc1_zero : ∀ i : Fin 2,
      (∑' k : Mode3, (convect3DCoeff L₁ L₂ h a₁ w₁ (d i) k * starRingEnd ℂ (d i k)).re) = 0 :=
    fun i ↦ tsum_convect3DCoeff_re_mul_conj_eq_zero ha₁_herm (baroclinicCoeff_herm ha₁_herm)
      (baroclinic_div3D_eq_zero hh ha₁_div)
      (fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_mono (by decide : 2 ≤ 3) (ha₁_h3 j)))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (baroclinic_h2_le_h3 hh ha₁_h3 le_rfl).1)
      (hd_l2 i) (hd_f1 i)
  have hsum_bd : (∑ i : Fin 2, ∑' k : Mode3, (bd i k * starRingEnd ℂ (d i k)).re) =
      -(∑' k : Mode3, anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2)) -
        ∑ i : Fin 2, ∑' k : Mode3,
          (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re := by
    have hbd_sum_d : ∀ i, Summable fun k ↦ (bd i k * starRingEnd ℂ (d i k)).re := hbd_sum
    rw [Fin.sum_univ_two, ← (hbd_sum_d 0).tsum_add (hbd_sum_d 1)]
    have hcongr : (fun k ↦ (bd 0 k * starRingEnd ℂ (d 0 k)).re +
          (bd 1 k * starRingEnd ℂ (d 1 k)).re) =
        fun k ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2)) -
          ((convect3DCoeff L₁ L₂ h a₁ w₁ (d 0) k * starRingEnd ℂ (d 0 k)).re +
            (convect3DCoeff L₁ L₂ h a₁ w₁ (d 1) k * starRingEnd ℂ (d 1 k)).re) -
          ((convect3DCoeff L₁ L₂ h d wd (a₂ 0) k * starRingEnd ℂ (d 0 k)).re +
            (convect3DCoeff L₁ L₂ h d wd (a₂ 1) k * starRingEnd ℂ (d 1 k)).re) :=
      funext fun k ↦ by simpa only [Fin.sum_univ_two] using hpt k
    rw [hcongr,
      ((hvisc_s.neg.sub ((hc1_s 0).add (hc1_s 1))).tsum_sub ((hc2_s 0).add (hc2_s 1))),
      hvisc_s.neg.tsum_sub ((hc1_s 0).add (hc1_s 1)), tsum_neg,
      (hc1_s 0).tsum_add (hc1_s 1), hc1_zero 0, hc1_zero 1, add_zero, sub_zero,
      (hc2_s 0).tsum_add (hc2_s 1), Fin.sum_univ_two]
  set E := ∑ i : Fin 2, ∑' k : Mode3, ‖d i k‖ ^ 2
  set D := ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖d i k‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ D :=
    Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  have hvisc_ge : νmin * D ≤
      ∑' k : Mode3, anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2) := by
    have hlow : Summable fun k : Mode3 ↦
        νmin * (modeFreqSq L₁ L₂ h k * ‖d 0 k‖ ^ 2 + modeFreqSq L₁ L₂ h k * ‖d 1 k‖ ^ 2) :=
      ((hd_f1 0).add (hd_f1 1)).mul_left νmin
    calc νmin * D
        = ∑' k : Mode3, νmin *
            (modeFreqSq L₁ L₂ h k * ‖d 0 k‖ ^ 2 + modeFreqSq L₁ L₂ h k * ‖d 1 k‖ ^ 2) := by
          dsimp only [D]; rw [tsum_mul_left, (hd_f1 0).tsum_add (hd_f1 1), Fin.sum_univ_two]
      _ ≤ ∑' k : Mode3, anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (‖d 0 k‖ ^ 2 + ‖d 1 k‖ ^ 2) :=
          hlow.tsum_le_tsum (fun k ↦ by
            have hge := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
              L₁ L₂ h k
            have h1 := mul_le_mul_of_nonneg_right hge
              (add_nonneg (sq_nonneg ‖d 0 k‖) (sq_nonneg ‖d 1 k‖))
            dsimp only [νmin]; linarith only [h1]) hvisc_s
  have hc2_le : ∀ i : Fin 2,
      -(∑' k : Mode3, (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re) ≤
        (η / 2) * (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h d wd (a₂ i) k‖ ^ 2) +
          (1 / (2 * η)) * (∑' k : Mode3, ‖d i k‖ ^ 2) := fun i ↦ by
    have hdom := ((hc2_pair i).1.mul_left (η / 2)).add ((hd_l2 i).mul_left (1 / (2 * η)))
    rw [← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← ((hc2_pair i).1.mul_left _).tsum_add
      ((hd_l2 i).mul_left _)]
    refine (hc2_s i).neg.tsum_le_tsum (fun k ↦ ?_) hdom
    set z := convect3DCoeff L₁ L₂ h d wd (a₂ i) k
    have hre : -(z * starRingEnd ℂ (d i k)).re ≤ ‖z‖ * ‖d i k‖ := by
      have h1 : |(z * starRingEnd ℂ (d i k)).re| ≤ ‖z‖ * ‖d i k‖ := by
        calc |(z * starRingEnd ℂ (d i k)).re|
            ≤ ‖z * starRingEnd ℂ (d i k)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ * ‖d i k‖ := by rw [norm_mul, RCLike.norm_conj]
      linarith [(neg_le_abs _).trans h1]
    have hsq : 0 ≤ (Real.sqrt η * ‖z‖ - ‖d i k‖ / Real.sqrt η) ^ 2 := sq_nonneg _
    have hsq_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
    have hexp : (Real.sqrt η * ‖z‖ - ‖d i k‖ / Real.sqrt η) ^ 2 =
        η * ‖z‖ ^ 2 - 2 * (‖z‖ * ‖d i k‖) + ‖d i k‖ ^ 2 / η := by
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt hη_pos.le]; ring
    have hdiv : 1 / (2 * η) * ‖d i k‖ ^ 2 = ‖d i k‖ ^ 2 / η / 2 := by
      field_simp [hη_pos.ne']
    linarith only [hre, hsq, hexp, hdiv]
  have hconv_tot : (∑ i : Fin 2, ∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h d wd (a₂ i) k‖ ^ 2) ≤
      3 * S * (E + h ^ 2 * D) * B₃ := by
    have hsum_dw : (∑' k : Mode3, ‖d 0 k‖ ^ 2) + (∑' k : Mode3, ‖d 1 k‖ ^ 2) +
        (∑' k : Mode3, ‖wd k‖ ^ 2) ≤ E + h ^ 2 * D := by
      dsimp only [E]; rw [Fin.sum_univ_two]; linarith only [hwd_pair.2]
    have h1 := (hc2_pair 0).2
    have h2 := (hc2_pair 1).2
    have hsum_a₂ : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 1 k‖ ^ 2) ≤ B₃ := by
      rwa [Fin.sum_univ_two] at ha₂_B₃
    have hnn_a₂ : 0 ≤ (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 1 k‖ ^ 2) :=
      add_nonneg (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
    rw [Fin.sum_univ_two]
    have hadd : (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h d wd (a₂ 0) k‖ ^ 2) +
        (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h d wd (a₂ 1) k‖ ^ 2) ≤
        3 * S * ((∑' k : Mode3, ‖d 0 k‖ ^ 2) + (∑' k : Mode3, ‖d 1 k‖ ^ 2) +
          (∑' k : Mode3, ‖wd k‖ ^ 2)) *
        ((∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ 1 k‖ ^ 2)) := by
      linarith only [h1, h2]
    exact hadd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum_dw (by positivity))
      hsum_a₂ hnn_a₂ (by positivity))
  have hη_bd : 3 * η * S * B₃ * h ^ 2 ≤ νmin := by
    dsimp only [η]
    have hden_pos : 0 < 3 * S * B₃ * h ^ 2 + 1 := by positivity
    rw [show 3 * (νmin / (3 * S * B₃ * h ^ 2 + 1)) * S * B₃ * h ^ 2 =
      νmin * (3 * S * B₃ * h ^ 2 / (3 * S * B₃ * h ^ 2 + 1)) by ring]
    have hfrac : 3 * S * B₃ * h ^ 2 / (3 * S * B₃ * h ^ 2 + 1) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hfrac hνmin_pos.le]
  have hc2_sum : -(∑ i : Fin 2, ∑' k : Mode3,
      (convect3DCoeff L₁ L₂ h d wd (a₂ i) k * starRingEnd ℂ (d i k)).re) ≤
      (η / 2) * (3 * S * (E + h ^ 2 * D) * B₃) + (1 / (2 * η)) * E := by
    have h01 := add_le_add (hc2_le 0) (hc2_le 1)
    rw [Fin.sum_univ_two] at hconv_tot ⊢
    have hmul := mul_le_mul_of_nonneg_left hconv_tot (by positivity : 0 ≤ η / 2)
    have hE_eq : (∑' k : Mode3, ‖d 0 k‖ ^ 2) + (∑' k : Mode3, ‖d 1 k‖ ^ 2) = E := by
      dsimp only [E]
      exact (Fin.sum_univ_two (fun i : Fin 2 ↦ ∑' k : Mode3, ‖d i k‖ ^ 2)).symm
    have hE_mul : (1 / (2 * η)) * (∑' k : Mode3, ‖d 0 k‖ ^ 2) +
        (1 / (2 * η)) * (∑' k : Mode3, ‖d 1 k‖ ^ 2) = (1 / (2 * η)) * E := by
      rw [← mul_add, hE_eq]
    rw [mul_add] at hmul
    linarith only [h01, hmul, hE_mul]
  have halg : 2 * ((η / 2) * (3 * S * (E + h ^ 2 * D) * B₃) + (1 / (2 * η)) * E) =
      (3 * η * S * B₃ + 1 / η) * E + (3 * η * S * B₃ * h ^ 2) * D := by
    field_simp [hη_pos.ne']; ring
  have hD_term : (3 * η * S * B₃ * h ^ 2 - 2 * νmin) * D ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hη_bd, hνmin_pos]) hD_nn
  have hL : (∑ i : Fin 2, ∑' k : Mode3, (bd i k * starRingEnd ℂ (a₁ i k - a₂ i k)).re) =
      ∑ i : Fin 2, ∑' k : Mode3, (bd i k * starRingEnd ℂ (d i k)).re := rfl
  have hR : (∑ i : Fin 2, ∑' k : Mode3, ‖a₁ i k - a₂ i k‖ ^ 2) = E := rfl
  rw [hL, hR]; linarith only [hsum_bd, hvisc_ge, hc2_sum, halg, hD_term]

private lemma pe_l2_diff_energy_id {T : ℝ} {d bd : ℝ → Mode3 → ℂ} {g : ℝ → ℝ}
    (hd_l2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ ‖d t k‖ ^ 2)
    (hd_bd : ∀ t ∈ Icc 0 T, (∑' k : Mode3, ‖d t k‖ ^ 2) ≤ 4 * g 0)
    (hbd_int : ∀ k, IntegrableOn (fun s ↦ bd s k) (Icc 0 T) volume)
    (hd_eq : ∀ k, ∀ t ∈ Icc 0 T, d t k = d 0 k + ∫ s in Ioo 0 t, bd s k)
    (hd0 : ∀ k, d 0 k = 0)
    (hbd_l2 : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Summable (fun k ↦ ‖bd s k‖ ^ 2) ∧ (∑' k : Mode3, ‖bd s k‖ ^ 2) ≤ 2 * g s)
    (hg_int : IntegrableOn g (Icc 0 T) volume) :
    ContinuousOn (fun t ↦ ∑' k : Mode3, ‖d t k‖ ^ 2) (Icc 0 T) ∧
    IntegrableOn (fun s ↦ ∑' k : Mode3, (bd s k * starRingEnd ℂ (d s k)).re) (Icc 0 T) volume ∧
    ∀ t ∈ Icc 0 T, (∑' k : Mode3, ‖d t k‖ ^ 2) =
      2 * ∫ s in Ioo 0 t, ∑' k : Mode3, (bd s k * starRingEnd ℂ (d s k)).re := by
  have hdom_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Summable fun k : Mode3 ↦ (1 : ℝ) * ‖bd s k‖ * ‖d s k‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbd_l2] with s hs hbd_s
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hbd_s.1.add (hd_l2 s hs)).div_const 2)
    nlinarith [sq_nonneg (‖bd s k‖ - ‖d s k‖)]
  have hdom_meas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, (1 : ℝ) * ‖bd s k‖ * ‖d s k‖) (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N s ↦
        ∑ k ∈ modeBox N, (1 : ℝ) * ‖bd s k‖ * ‖d s k‖) (fun N ↦ ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ ?_
      have hd_c := continuousOn_of_eq_add_integral (hbd_int k) (hd_eq k)
      exact ((hbd_int k).aestronglyMeasurable.norm.const_mul 1).mul
        (hd_c.aestronglyMeasurable measurableSet_Icc).norm
    · filter_upwards [hdom_sum] with s hs; exact tendsto_sum_modeBox hs
  have hdom_le : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∑' k : Mode3, (1 : ℝ) * ‖bd s k‖ * ‖d s k‖) ≤ g s + 2 * g 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbd_l2, hdom_sum] with s hs hbd_s hds
    have hle1 : (∑' k : Mode3, (1 : ℝ) * ‖bd s k‖ * ‖d s k‖) ≤
        (∑' k : Mode3, ‖bd s k‖ ^ 2) / 2 + (∑' k : Mode3, ‖d s k‖ ^ 2) / 2 := by
      have h := hds.tsum_le_tsum (fun k ↦ by nlinarith [sq_nonneg (‖bd s k‖ - ‖d s k‖)])
        ((hbd_s.1.add (hd_l2 s hs)).div_const 2)
      rwa [tsum_div_const, hbd_s.1.tsum_add (hd_l2 s hs), add_div] at h
    linarith only [hle1, hbd_s.2, hd_bd s hs]
  have hmaj_int : IntegrableOn (fun s ↦ g s + 2 * g 0) (Icc 0 T) volume :=
    hg_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hdom_int : IntegrableOn (fun s ↦ ∑' k : Mode3, (1 : ℝ) * ‖bd s k‖ * ‖d s k‖)
      (Icc 0 T) volume := by
    refine Integrable.mono' hmaj_int hdom_meas ?_
    filter_upwards [hdom_le] with s hs
    rwa [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  have hF_meas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, (bd s k * starRingEnd ℂ (d s k)).re) (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N s ↦
        ∑ k ∈ modeBox N, (bd s k * starRingEnd ℂ (d s k)).re) (fun N ↦ ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ ?_
      have hd_c := continuousOn_of_eq_add_integral (hbd_int k) (hd_eq k)
      exact Complex.continuous_re.comp_aestronglyMeasurable
        ((hbd_int k).aestronglyMeasurable.mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (hd_c.aestronglyMeasurable measurableSet_Icc)))
    · filter_upwards [hdom_sum] with s hs
      refine tendsto_sum_modeBox (Summable.of_norm_bounded hs fun k ↦ ?_)
      rw [Real.norm_eq_abs, one_mul]
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
  have hF_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, (bd s k * starRingEnd ℂ (d s k)).re) (Icc 0 T) volume := by
    refine Integrable.mono' hdom_int hF_meas ?_
    filter_upwards [hdom_sum] with s hs
    have habs : Summable fun k ↦ ‖(bd s k * starRingEnd ℂ (d s k)).re‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs, one_mul]
        exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])) hs
    exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])) hs)
  have hw := weighted_tsum_norm_sq_sub_eq (W := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun t ht ↦ by simpa only [one_mul] using hd_l2 t ht)
    hbd_int hd_eq hdom_sum hdom_int
  refine ⟨by simpa only [one_mul] using hw.1, hF_int, fun t ht ↦ ?_⟩
  have h0t := hw.2 t ht
  have hzero : (∑' k : Mode3, ‖d 0 k‖ ^ 2) = 0 := by simp [hd0]
  simpa only [one_mul, hzero, sub_zero] using h0t

/-- Global almost-everywhere uniqueness of the velocity field $(\mathbf{u}_h, u_3)$ for any two
parity-symmetric periodic strong velocity solutions of the 3D viscous primitive equations sharing
the same initial horizontal velocity `uh₀`. -/
theorem isPeriodicPEVelocityStrongSolution_unique {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {uh₁ dtUh₁ uh₂ dtUh₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₁ ps₁ u3₂ ps₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV₁ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₁ dtUh₁ u3₁ ps₁)
    (hV₂ : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh₂ dtUh₂ u3₂ ps₂) :
    ∀ t : ℝ, 0 ≤ t →
      uh₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uh₂ t ∧
      u3₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3₂ t := by
  intro T hT
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hvol_pos := boxVolume_pos hL₁ hL₂ hh
  obtain ⟨h0₁, huh_pe₁, hu3_pe₁, hps_pe₁, huh3₁, ⟨M₃₁, hM₃₁_nn, hM₃₁⟩, _, _, hdt2₁, hdt_int₁,
    hwt₁, hu3_2₁, _, _, hbar₁, hps1₁, hps_dz₁, hres₁⟩ :=
    (isPeriodicPEVelocityStrongSolution_iff).mp hV₁
  obtain ⟨h0₂, huh_pe₂, hu3_pe₂, hps_pe₂, huh3₂, ⟨M₃₂, hM₃₂_nn, hM₃₂⟩, _, _, hdt2₂, hdt_int₂,
    hwt₂, hu3_2₂, _, _, hbar₂, hps1₂, hps_dz₂, hres₂⟩ :=
    (isPeriodicPEVelocityStrongSolution_iff).mp hV₂
  let a₁ : ℝ → Fin 2 → Mode3 → ℂ := fun t i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₁ t x i)
  let a₂ : ℝ → Fin 2 → Mode3 → ℂ := fun t i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh₂ t x i)
  let d : ℝ → Fin 2 → Mode3 → ℂ := fun t i k ↦ a₁ t i k - a₂ t i k
  let b₁ : ℝ → Fin 2 → Mode3 → ℂ := fun t i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ dtUh₁ t x i)
  let b₂ : ℝ → Fin 2 → Mode3 → ℂ := fun t i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ dtUh₂ t x i)
  let bd : ℝ → Fin 2 → Mode3 → ℂ := fun t i k ↦ b₁ t i k - b₂ t i k
  let p₁ : ℝ → Mode3 → ℂ := fun t ↦ perFourierCoeff L₁ L₂ h (ps₁ t)
  let p₂ : ℝ → Mode3 → ℂ := fun t ↦ perFourierCoeff L₁ L₂ h (ps₂ t)
  have hsubIcc : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
  have ha₁_h3 : ∀ t, 0 ≤ t → ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₁ t i k‖ ^ 2 :=
    fun t ht i ↦ summable_modeWeight_perFourierCoeff hL₁ hL₂ hh ⟨(huh3₁ t ht).1 i, (huh3₁ t ht).2 i⟩
      (isBoxPeriodic_comp (huh_pe₁ t ht).1 i).isBoxPeriodicAE
  have ha₂_h3 : ∀ t, 0 ≤ t → ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₂ t i k‖ ^ 2 :=
    fun t ht i ↦ summable_modeWeight_perFourierCoeff hL₁ hL₂ hh ⟨(huh3₂ t ht).1 i, (huh3₂ t ht).2 i⟩
      (isBoxPeriodic_comp (huh_pe₂ t ht).1 i).isBoxPeriodicAE
  let B₃ : ℝ := (6 : ℝ) ^ 3 * (M₃₁ + M₃₂) / boxVolume L₁ L₂ h
  have hB₃_nn : 0 ≤ B₃ := by positivity
  have ha_B₃ : ∀ t, 0 ≤ t →
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₁ t i k‖ ^ 2) ≤ B₃ ∧
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₂ t i k‖ ^ 2) ≤ B₃ := by
    intro t ht
    have haux : ∀ {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)} {M : ℝ},
        MemPeriodicHorizHk L₁ L₂ h 3 uh → IsBoxPeriodic L₁ L₂ h uh →
        horizHkNormSq (periodicBox L₁ L₂ h) 3 uh ≤ M → M ≤ M₃₁ + M₃₂ →
        (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2) ≤ B₃ := by
      intro uh M hm hp hM hMle
      have hs : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2 := fun i ↦
        summable_modeWeight_perFourierCoeff hL₁ hL₂ hh ⟨hm.1 i, hm.2 i⟩
          (isBoxPeriodic_comp hp i).isBoxPeriodicAE
      have hlow := (horizHkNormSq_fourier_bounds hL₁ hL₂ hh hm
        (fun i ↦ (isBoxPeriodic_comp hp i).isBoxPeriodicAE)).2
      have hsum : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * horizModeNormSq L₁ L₂ h uh k) =
          ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k *
            ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2 := by
        rw [Fin.sum_univ_two, ← (hs 0).tsum_add (hs 1)]
        exact tsum_congr fun k ↦ by rw [horizModeNormSq_def]; ring
      rw [hsum] at hlow
      have hle : boxVolume L₁ L₂ h * (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2) ≤ (6 : ℝ) ^ 3 * (M₃₁ + M₃₂) :=
        hlow.trans (mul_le_mul_of_nonneg_left (hM.trans hMle) (by positivity))
      exact (le_div_iff₀ hvol_pos).mpr (by linarith only [hle])
    exact ⟨haux (huh3₁ t ht) (huh_pe₁ t ht).1 (hM₃₁ t ht) (by linarith),
      haux (huh3₂ t ht) (huh_pe₂ t ht).1 (hM₃₂ t ht) (by linarith)⟩
  have hbar_fc : ∀ t, 0 ≤ t →
      (∀ k, k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * a₁ t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * a₁ t 1 k = 0) ∧
      (∀ k, k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * a₂ t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * a₂ t 1 k = 0) ∧
      (∀ k, perFourierCoeff L₁ L₂ h (u3₁ t) k = baroclinicCoeff L₁ L₂ h (a₁ t) k) ∧
      (∀ k, perFourierCoeff L₁ L₂ h (u3₂ t) k = baroclinicCoeff L₁ L₂ h (a₂ t) k) := by
    intro t ht
    have hb₁ := perFourierCoeff_baroclinic_eq hL₁ hL₂ hh
      ⟨fun i ↦ ((huh3₁ t ht).1 i).mono (by decide), fun i ↦ ((huh3₁ t ht).2 i).mono (by decide)⟩
      (fun i ↦ (isBoxPeriodic_comp (huh_pe₁ t ht).1 i).isBoxPeriodicAE)
      ⟨(hu3_2₁ t ht).1.mono (by decide), (hu3_2₁ t ht).2.mono (by decide)⟩
      (hu3_pe₁ t ht).1.isBoxPeriodicAE (hu3_pe₁ t ht).2 (hbar₁ t ht)
    have hb₂ := perFourierCoeff_baroclinic_eq hL₁ hL₂ hh
      ⟨fun i ↦ ((huh3₂ t ht).1 i).mono (by decide), fun i ↦ ((huh3₂ t ht).2 i).mono (by decide)⟩
      (fun i ↦ (isBoxPeriodic_comp (huh_pe₂ t ht).1 i).isBoxPeriodicAE)
      ⟨(hu3_2₂ t ht).1.mono (by decide), (hu3_2₂ t ht).2.mono (by decide)⟩
      (hu3_pe₂ t ht).1.isBoxPeriodicAE (hu3_pe₂ t ht).2 (hbar₂ t ht)
    refine ⟨fun k hk ↦ (hb₁.1 k hk).2, fun k hk ↦ (hb₂.1 k hk).2, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [baroclinicCoeff_def]; split_ifs with hk2
      · exact (hb₁.1 k hk2).1
      · exact hb₁.2 k hk2
    · rw [baroclinicCoeff_def]; split_ifs with hk2
      · exact (hb₂.1 k hk2).1
      · exact hb₂.2 k hk2
  have hmode₁ := fun i k ↦ perFourierCoeff_sub_eq_integral_of_hasHorizWeakTimeDerivOn hT
    (fun s hs φ hφ ↦ hwt₁ s hs.1 φ hφ)
    (fun s hs j ↦ (memDomainHk_zero_iff_memLp hΩ).mp (((huh3₁ s hs.1).1 j).mono (by decide)))
    ((ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₁).mono fun s hs j ↦
      (memDomainHk_zero_iff_memLp hΩ).mp ((hs.1 j).mono (by decide))) i k
  have hmode₂ := fun i k ↦ perFourierCoeff_sub_eq_integral_of_hasHorizWeakTimeDerivOn hT
    (fun s hs φ hφ ↦ hwt₂ s hs.1 φ hφ)
    (fun s hs j ↦ (memDomainHk_zero_iff_memLp hΩ).mp (((huh3₂ s hs.1).1 j).mono (by decide)))
    ((ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₂).mono fun s hs j ↦
      (memDomainHk_zero_iff_memLp hΩ).mp ((hs.1 j).mono (by decide))) i k
  have hbd_int : ∀ i k, IntegrableOn (fun s ↦ bd s i k) (Icc 0 T) volume :=
    fun i k ↦ (hmode₁ i k).1.sub (hmode₂ i k).1
  have hd_eq : ∀ i k, ∀ t ∈ Icc 0 T, d t i k = d 0 i k + ∫ s in Ioo 0 t, bd s i k := by
    intro i k t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have h1 := (hmode₁ i k).2 t ht
    have h2 := (hmode₂ i k).2 t ht
    dsimp only [d, bd, a₁, a₂, b₁, b₂]
    rw [integral_sub ((hmode₁ i k).1.mono_set hsub) ((hmode₂ i k).1.mono_set hsub)]
    linear_combination h1 - h2
  have hd0 : ∀ i k, d 0 i k = 0 := fun i k ↦ by dsimp only [d, a₁, a₂]; rw [h0₁, h0₂, sub_self]
  have hd_l2 : ∀ t, 0 ≤ t → ∀ i, Summable fun k ↦ ‖d t i k‖ ^ 2 := fun t ht i ↦ by
    have h1 : Summable fun k ↦ ‖a₁ t i k‖ ^ 2 := by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 3) (ha₁_h3 t ht i)
    have h2 : Summable fun k ↦ ‖a₂ t i k‖ ^ 2 := by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 3) (ha₂_h3 t ht i)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ norm_sub_sq_le_two_add _ _)
      ((h1.mul_left 2).add (h2.mul_left 2))
  have hd_le_B₃ : ∀ t, 0 ≤ t → ∀ i, (∑' k : Mode3, ‖d t i k‖ ^ 2) ≤ 4 * B₃ := fun t ht i ↦ by
    have hle_a : ∀ {u : Fin 2 → Mode3 → ℂ},
        (∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2) →
        (∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2) ≤ B₃ →
        (∑' k : Mode3, ‖u i k‖ ^ 2) ≤ B₃ := fun {u} hu hB ↦ by
      have hl2 : Summable fun k ↦ ‖u i k‖ ^ 2 := by
        simpa only [modeWeight_def, pow_zero, one_mul] using
          summable_modeWeight_mono (Nat.zero_le 3) (hu i)
      exact (hl2.tsum_le_tsum (fun k ↦ by
        have hge : 1 ≤ modeWeight L₁ L₂ h 3 k := by
          simpa only [modeWeight_def, pow_zero] using
            modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (Nat.zero_le 3) k
        nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖u i k‖)]) (hu i)).trans
        ((Finset.single_le_sum
          (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
          (Finset.mem_univ i)).trans hB)
    have h1 : Summable fun k ↦ ‖a₁ t i k‖ ^ 2 := by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 3) (ha₁_h3 t ht i)
    have h2 : Summable fun k ↦ ‖a₂ t i k‖ ^ 2 := by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 3) (ha₂_h3 t ht i)
    have htr := (hd_l2 t ht i).tsum_le_tsum (fun k ↦ norm_sub_sq_le_two_add _ _)
      ((h1.mul_left 2).add (h2.mul_left 2))
    rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left] at htr
    linarith only [htr, hle_a (ha₁_h3 t ht) (ha_B₃ t ht).1, hle_a (ha₂_h3 t ht) (ha_B₃ t ht).2]
  let gDom : ℝ → ℝ := fun s ↦ (1 / boxVolume L₁ L₂ h) *
    (horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₁ s) +
      horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₂ s)) + B₃
  have hdt_l2_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i : Fin 2,
      Summable (fun k ↦ ‖bd s i k‖ ^ 2) ∧ (∑' k : Mode3, ‖bd s i k‖ ^ 2) ≤ 2 * gDom s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₁,
      ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₂] with s hs₁ hs₂ i
    have hl2₁ : Summable fun k ↦ ‖b₁ s i k‖ ^ 2 :=
      (hasSum_sq_perFourierCoeff hL₁ hL₂ hh
        ((memDomainHk_zero_iff_memLp hΩ).mp ((hs₁.1 i).mono (by decide)))).summable
    have hl2₂ : Summable fun k ↦ ‖b₂ s i k‖ ^ 2 :=
      (hasSum_sq_perFourierCoeff hL₁ hL₂ hh
        ((memDomainHk_zero_iff_memLp hΩ).mp ((hs₂.1 i).mono (by decide)))).summable
    have hbd_s : Summable fun k ↦ ‖bd s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ norm_sub_sq_le_two_add _ _)
        ((hl2₁.mul_left 2).add (hl2₂.mul_left 2))
    refine ⟨hbd_s, ?_⟩
    have hle_b : ∀ {dt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)},
        MemPeriodicHorizHk L₁ L₂ h 2 dt →
        (∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dt x i) k‖ ^ 2) ≤
          horizHkNormSq (periodicBox L₁ L₂ h) 2 dt / boxVolume L₁ L₂ h := by
      intro dt hdt
      have h0eq := domainHkNormSq_zero_eq_fourierHkSq hL₁ hL₂ hh ((hdt.1 i).mono (by decide))
      rw [fourierHkSq_def] at h0eq
      have hmw0 : (∑' k : Mode3, modeWeight L₁ L₂ h 0 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ dt x i) k‖ ^ 2) =
          ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dt x i) k‖ ^ 2 :=
        tsum_congr fun k ↦ by simp [modeWeight_def]
      rw [hmw0] at h0eq
      have hmono : domainHkNormSq (periodicBox L₁ L₂ h) 0 (fun x ↦ dt x i) ≤
          horizHkNormSq (periodicBox L₁ L₂ h) 2 dt := by
        have hm := domainHkNormSq_mono (Nat.zero_le 2) (hdt.1 i)
        rw [horizHkNormSq_def, Fin.sum_univ_two]
        fin_cases i
        · exact le_add_of_le_of_nonneg hm (domainHkNormSq_nonneg _ _ _)
        · exact le_add_of_nonneg_of_le (domainHkNormSq_nonneg _ _ _) hm
      exact (le_div_iff₀ hvol_pos).mpr (by linarith only [h0eq, hmono])
    have hsum_le : (∑' k : Mode3, ‖bd s i k‖ ^ 2) ≤
        2 * (∑' k : Mode3, ‖b₁ s i k‖ ^ 2) + 2 * (∑' k : Mode3, ‖b₂ s i k‖ ^ 2) := by
      calc ∑' k : Mode3, ‖bd s i k‖ ^ 2
          ≤ ∑' k : Mode3, (2 * ‖b₁ s i k‖ ^ 2 + 2 * ‖b₂ s i k‖ ^ 2) :=
            hbd_s.tsum_le_tsum (fun k ↦ norm_sub_sq_le_two_add _ _)
              ((hl2₁.mul_left 2).add (hl2₂.mul_left 2))
        _ = 2 * (∑' k : Mode3, ‖b₁ s i k‖ ^ 2) + 2 * (∑' k : Mode3, ‖b₂ s i k‖ ^ 2) := by
            rw [(hl2₁.mul_left 2).tsum_add (hl2₂.mul_left 2), tsum_mul_left, tsum_mul_left]
    have h1 := hle_b hs₁
    have h2 := hle_b hs₂
    have heq : 2 * (horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₁ s) / boxVolume L₁ L₂ h) +
        2 * (horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₂ s) / boxVolume L₁ L₂ h) =
        2 * ((1 / boxVolume L₁ L₂ h) * (horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₁ s) +
          horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₂ s))) := by ring
    dsimp only [gDom]; linarith only [hsum_le, h1, h2, heq, hB₃_nn]
  have hg_int : IntegrableOn gDom (Icc 0 T) volume :=
    (((hdt_int₁ T hT).add (hdt_int₂ T hT)).const_mul _).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hg0_ge : B₃ ≤ gDom 0 := by
    have hnn1 : 0 ≤ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₁ 0) :=
      Finset.sum_nonneg fun _ _ ↦ domainHkNormSq_nonneg _ _ _
    have hnn2 : 0 ≤ horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₂ 0) :=
      Finset.sum_nonneg fun _ _ ↦ domainHkNormSq_nonneg _ _ _
    have hpos : 0 ≤ (1 / boxVolume L₁ L₂ h) * (horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₁ 0) +
        horizHkNormSq (periodicBox L₁ L₂ h) 2 (dtUh₂ 0)) := by positivity
    dsimp only [gDom]; linarith only [hpos]
  have hwts := fun i : Fin 2 ↦ pe_l2_diff_energy_id
    (fun t ht ↦ hd_l2 t ht.1 i)
    (fun t ht ↦ (hd_le_B₃ t ht.1 i).trans (by linarith only [hg0_ge]))
    (hbd_int i) (hd_eq i) (hd0 i)
    (hdt_l2_ae.mono fun s hs ↦ hs i) hg_int
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, ‖d t i k‖ ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hE_fun : E = fun t ↦ (∑' k : Mode3, ‖d t 0 k‖ ^ 2) + ∑' k : Mode3, ‖d t 1 k‖ ^ 2 :=
      funext fun t ↦ Fin.sum_univ_two _
    rw [hE_fun]; exact (hwts 0).1.add (hwts 1).1
  have hE0 : E 0 = 0 := by dsimp only [E]; simp [hd0]
  have hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ ↦
    Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hE_bdd : ∀ t ∈ Icc 0 T, E t ≤ ME := fun t ht ↦ by
    have := hME t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hE_nn t ht)] at this
  let νmin := min ν₁ (min ν₂ ν₃)
  let S := sobolevConst L₁ L₂ h
  let η := νmin / (3 * S * B₃ * h ^ 2 + 1)
  let C_uniq : ℝ := 3 * η * S * B₃ + 1 / η
  have hνmin_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hη_pos : 0 < η := div_pos hνmin_pos (by positivity)
  have hC_nn : 0 ≤ C_uniq := by positivity
  have hineq : ∀ t ∈ Icc 0 T,
      E t + (∫ s in Ioo 0 t, (0 : ℝ)) ≤
        E 0 + (∫ s in Ioo 0 t, (0 : ℝ)) + ∫ s in Ioo 0 t, C_uniq * E s := by
    intro t ht
    rw [integral_zero, add_zero, hE0, add_zero, zero_add]
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hF_int : ∀ i : Fin 2, IntegrableOn
        (fun s ↦ ∑' k : Mode3, (bd s i k * starRingEnd ℂ (d s i k)).re) (Ioo 0 t) volume :=
      fun i ↦ (hwts i).2.1.mono_set hsub
    have hE_eq : E t = ∫ s in Ioo 0 t,
        2 * ∑ i : Fin 2, ∑' k : Mode3, (bd s i k * starRingEnd ℂ (d s i k)).re := by
      dsimp only [E]
      rw [Fin.sum_univ_two, (hwts 0).2.2 t ht, (hwts 1).2.2 t ht, ← mul_add,
        ← integral_add (hF_int 0) (hF_int 1), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only; rw [Fin.sum_univ_two])
    rw [hE_eq]
    have hF_sum_int : IntegrableOn
        (fun s ↦ 2 * ∑ i : Fin 2, ∑' k : Mode3, (bd s i k * starRingEnd ℂ (d s i k)).re)
        (Ioo 0 t) volume :=
      (((hF_int 0).add (hF_int 1)).congr
        (ae_of_all _ fun s ↦ by
          rw [Pi.add_apply]
          exact (Fin.sum_univ_two (fun i : Fin 2 ↦
            ∑' k : Mode3, (bd s i k * starRingEnd ℂ (d s i k)).re)).symm)).const_mul 2
    have hE_int_Ioo : IntegrableOn (fun s ↦ C_uniq * E s) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (hE_cont.integrableOn_Icc.const_mul C_uniq) hsub
    refine setIntegral_mono_ae_restrict hF_sum_int hE_int_Ioo ?_
    have hae_Icc : ∀ {P : ℝ → Prop}, (∀ᵐ s ∂volume.restrict (Icc 0 T), P s) →
        ∀ᵐ s ∂volume.restrict (Ioo 0 t), P s :=
      fun h ↦ ae_restrict_of_ae_restrict_of_subset hsub h
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₁),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hdt2₂),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hps1₁),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hps1₂),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hps_dz₁),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hps_dz₂),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hres₁),
      hae_Icc (ae_restrict_of_ae_restrict_of_subset hsubIcc hres₂),
      hae_Icc hdt_l2_ae] with s hs hs_dt₁ hs_dt₂ hs_p₁ hs_p₂ hs_dz₁ hs_dz₂ hs_r₁ hs_r₂ hs_l2
    have hfe₁ := pe_fourier_eq_of_residual_ae_zero hL₁ hL₂ hh
      ⟨fun i ↦ ((huh3₁ s hs.1.le).1 i).mono (by decide),
       fun i ↦ ((huh3₁ s hs.1.le).2 i).mono (by decide)⟩ (huh_pe₁ s hs.1.le).1
      (hu3_2₁ s hs.1.le) (hu3_pe₁ s hs.1.le).1 hs_dt₁ hs_p₁ (hps_pe₁ s hs.1.le).1 hs_dz₁ hs_r₁
    have hfe₂ := pe_fourier_eq_of_residual_ae_zero hL₁ hL₂ hh
      ⟨fun i ↦ ((huh3₂ s hs.1.le).1 i).mono (by decide),
       fun i ↦ ((huh3₂ s hs.1.le).2 i).mono (by decide)⟩ (huh_pe₂ s hs.1.le).1
      (hu3_2₂ s hs.1.le) (hu3_pe₂ s hs.1.le).1 hs_dt₂ hs_p₂ (hps_pe₂ s hs.1.le).1 hs_dz₂ hs_r₂
    have hbar_s := hbar_fc s hs.1.le
    have hbd_sum_s : ∀ i, Summable fun k ↦ (bd s i k * starRingEnd ℂ (d s i k)).re := fun i ↦ by
      refine Summable.of_norm_bounded (((hs_l2 i).1.add (hd_l2 s hs.1.le i)).div_const 2) fun k ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |(bd s i k * starRingEnd ℂ (d s i k)).re| ≤ ‖bd s i k‖ * ‖d s i k‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
      nlinarith [sq_nonneg (‖bd s i k‖ - ‖d s i k‖)]
    have hbd_eq_s : ∀ i k, bd s i k =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * (a₁ s i k - a₂ s i k) -
          coriolisCoeff γ (a₁ s - a₂ s) i k -
          (convect3DCoeff L₁ L₂ h (a₁ s) (baroclinicCoeff L₁ L₂ h (a₁ s)) (a₁ s i) k -
            convect3DCoeff L₁ L₂ h (a₂ s) (baroclinicCoeff L₁ L₂ h (a₂ s)) (a₂ s i) k) -
          Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * (p₁ s k - p₂ s k) := by
      intro i k
      have h1 := hfe₁.2 i k
      have h2 := hfe₂.2 i k
      have hu31_eq : perFourierCoeff L₁ L₂ h (u3₁ s) = baroclinicCoeff L₁ L₂ h (a₁ s) :=
        funext hbar_s.2.2.1
      have hu32_eq : perFourierCoeff L₁ L₂ h (u3₂ s) = baroclinicCoeff L₁ L₂ h (a₂ s) :=
        funext hbar_s.2.2.2
      rw [hu31_eq] at h1; rw [hu32_eq] at h2
      have hcor_sub : coriolisCoeff γ (a₁ s) i k - coriolisCoeff γ (a₂ s) i k =
          coriolisCoeff γ (a₁ s - a₂ s) i k := by
        fin_cases i
        · change coriolisCoeff γ (a₁ s) 0 k - coriolisCoeff γ (a₂ s) 0 k =
            coriolisCoeff γ (a₁ s - a₂ s) 0 k
          rw [coriolisCoeff_zero, coriolisCoeff_zero, coriolisCoeff_zero, Pi.sub_apply,
            Pi.sub_apply]; ring
        · change coriolisCoeff γ (a₁ s) 1 k - coriolisCoeff γ (a₂ s) 1 k =
            coriolisCoeff γ (a₁ s - a₂ s) 1 k
          rw [coriolisCoeff_one, coriolisCoeff_one, coriolisCoeff_one, Pi.sub_apply,
            Pi.sub_apply]; ring
      dsimp only [bd, b₁, b₂, a₁, a₂, p₁, p₂] at h1 h2 hcor_sub ⊢
      linear_combination h1 - h2 - hcor_sub
    exact pe_diff_inner_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hB₃_nn
      (fun i k ↦ perFourierCoeff_neg (fun x ↦ uh₁ s x i) k)
      hbar_s.1 hbar_s.2.1 (ha₁_h3 s hs.1.le) (ha₂_h3 s hs.1.le) (ha_B₃ s hs.1.le).2
      hfe₁.1 hfe₂.1 hbd_sum_s hbd_eq_s
  have hgron := gronwall_integral_with_dissipation hE_bdd (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ hC_nn) (fun _ _ ↦ le_rfl)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    integrableOn_zero (hE_cont.integrableOn_Icc.const_mul C_uniq) hineq T ⟨hT, le_rfl⟩
  rw [hE0, integral_zero, add_zero, add_zero, zero_mul] at hgron
  have hET_zero : E T = 0 := le_antisymm hgron (hE_nn T ⟨hT, le_rfl⟩)
  have hdT_zero : ∀ i k, d T i k = 0 := by
    intro i k
    have hsi : (∑' m : Mode3, ‖d T i m‖ ^ 2) = 0 := by
      have h0 : 0 ≤ ∑' m : Mode3, ‖d T i m‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      have hle : (∑' m : Mode3, ‖d T i m‖ ^ 2) ≤ E T :=
        Finset.single_le_sum (f := fun j ↦ ∑' m : Mode3, ‖d T j m‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith only [h0, hle, hET_zero]
    have hmk : ‖d T i k‖ ^ 2 ≤ 0 :=
      ((hd_l2 T hT i).le_tsum k fun _ _ ↦ sq_nonneg _).trans_eq hsi
    have hnorm : ‖d T i k‖ = 0 := by nlinarith [sq_nonneg ‖d T i k‖, norm_nonneg (d T i k)]
    exact norm_eq_zero.mp hnorm
  have haT_eq : ∀ i k, a₁ T i k = a₂ T i k := fun i k ↦ sub_eq_zero.mp (hdT_zero i k)
  have huh_ae : uh₁ T =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uh₂ T := by
    have hc : ∀ i : Fin 2, (fun x ↦ uh₁ T x i) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        (fun x ↦ uh₂ T x i) := fun i ↦
      ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
        ((memDomainHk_zero_iff_memLp hΩ).mp (((huh3₁ T hT).1 i).mono (by decide)))
        ((memDomainHk_zero_iff_memLp hΩ).mp (((huh3₂ T hT).1 i).mono (by decide)))
        (haT_eq i)
    filter_upwards [hc 0, hc 1] with x hx0 hx1
    ext i; fin_cases i <;> [exact hx0; exact hx1]
  have hu3_ae : u3₁ T =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3₂ T := by
    refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh
      ((memDomainHk_zero_iff_memLp hΩ).mp ((hu3_2₁ T hT).1.mono (by decide)))
      ((memDomainHk_zero_iff_memLp hΩ).mp ((hu3_2₂ T hT).1.mono (by decide))) fun k ↦ ?_
    rw [(hbar_fc T hT).2.2.1 k, (hbar_fc T hT).2.2.2 k]
    have ha_fun : a₁ T = a₂ T := funext fun i ↦ funext (haT_eq i)
    rw [ha_fun]
  exact ⟨huh_ae, hu3_ae⟩

end PEVelocityUniqueness

end TauCeti.PDE

end

end
