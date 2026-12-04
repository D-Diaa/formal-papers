/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.LatticeBounds
public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.PeterssonRationality

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Holomorphic Continuation and Zero Evaluation of the Damped Coset Integral

Under standard Lean axioms, this submodule proves uniform cuspidal exponential decay and modular
boundedness on `ModularGroup.fd`, establishes holomorphic continuation of the coset-summed
Rankin–Selberg integral `dampedCosetIntegral` across `dampedDom`, and evaluates it at $s = 0$ as
`peterssonCuspMod` (`\label{sec:esk-coset-continuation}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate ENNReal MatrixGroups ModularForm NNReal Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-- Uniform exponential decay `‖(F ∣[k] γ) τ‖ ≤ C_F * exp(-c * τ.im)` on `ModularGroup.fd` for
any $\mathrm{SL}_2(\mathbb{Z})$-translate of an arithmetic cusp form. -/
theorem cuspForm_slash_fd_exp_decay {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (F : CuspForm Γ k) (γ : SL(2, ℤ)) :
    ∃ C_F > 0, ∃ c > 0, ∀ τ ∈ ModularGroup.fd,
      ‖(⇑F ∣[k] γ) τ‖ ≤ C_F * Real.exp (-c * τ.im) := by
  let Γ' := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have _ : Γ'.IsArithmetic := by
    simpa [Γ', (show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL] using
      Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹
  let F' := CuspForm.translate F (mapGL ℝ γ)
  obtain ⟨c, hc, hO⟩ := CuspFormClass.exp_decay_atImInfty' F'
  obtain ⟨D, hD, hOD⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff, UpperHalfPlane.atImInfty, eventually_comap,
    eventually_atTop] at hOD
  obtain ⟨y₀, hy₀⟩ := hOD
  have hcont : Continuous (fun τ : ℍ ↦ ‖F' τ‖ / Real.exp (-c * τ.im)) :=
    (ModularFormClass.continuous F').norm.div
      (Real.continuous_exp.comp (continuous_const.mul UpperHalfPlane.continuous_im))
      fun _ ↦ (Real.exp_pos _).ne'
  obtain ⟨E, hE⟩ :=
    (ModularGroup.isCompact_truncatedFundamentalDomain y₀).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max D (max E 1), by positivity, c, hc, fun τ hτ ↦ ?_⟩
  have hcoe : (⇑F ∣[k] γ) τ = F' τ := rfl
  rw [hcoe]
  rcases le_total y₀ τ.im with hy | hy
  · have hb := hy₀ τ.im hy τ rfl
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hb := hE τ ⟨hτ, hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      div_le_iff₀ (Real.exp_pos _)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left E 1).trans (le_max_right D _)) (Real.exp_pos _).le)

/-- Uniform boundedness `‖(H ∣[k] γ) τ‖ ≤ C_H` on `ModularGroup.fd` for any
$\mathrm{SL}_2(\mathbb{Z})$-translate of an arithmetic modular form. -/
theorem modularForm_slash_fd_bounded {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (H : ModularForm Γ k) (γ : SL(2, ℤ)) :
    ∃ C_H > 0, ∀ τ ∈ ModularGroup.fd, ‖(⇑H ∣[k] γ) τ‖ ≤ C_H := by
  let Γ' := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have _ : Γ'.IsArithmetic := by
    simpa [Γ', (show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL] using
      Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹
  let H' := ModularForm.translate H (mapGL ℝ γ)
  have hO : (⇑H' : ℍ → ℂ) =O[UpperHalfPlane.atImInfty] fun z : ℍ ↦ z.im ^ (0 : ℝ) := by
    refine (ModularFormClass.bdd_at_infty H').congr' EventuallyEq.rfl
      (Eventually.of_forall fun z ↦ ?_)
    simp
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_fundamental_domain_of_isBigO
    (ModularFormClass.continuous H') hO
  refine ⟨max C 1, by positivity, fun τ hτ ↦ ?_⟩
  have hb := hC τ hτ
  rw [Real.rpow_zero, mul_one] at hb
  exact hb.trans (le_max_left C 1)

/-- Elementary bound $y^N e^{-c y} \le N! / c^N$ for $c > 0$ and $y \ge 0$. -/
theorem pow_mul_exp_neg_le {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (N : ℕ) :
    y ^ N * Real.exp (-c * y) ≤ (N.factorial : ℝ) / c ^ N := by
  have hfac := Real.pow_div_factorial_le_exp (c * y) (mul_nonneg hc.le hy) N
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr N.factorial_pos)] at hfac
  rw [le_div_iff₀ (pow_pos hc N)]
  have h1 : y ^ N * Real.exp (-c * y) * c ^ N * Real.exp (c * y) = c ^ N * y ^ N := by
    calc y ^ N * Real.exp (-c * y) * c ^ N * Real.exp (c * y)
        = c ^ N * y ^ N * (Real.exp (c * y) * Real.exp (-(c * y))) := by
            rw [show -c * y = -(c * y) by ring]
            ring
      _ = c ^ N * y ^ N := by rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  exact le_of_mul_le_mul_right (by linarith [hfac, h1]) (Real.exp_pos (c * y))

/-- Coset-summed Rankin–Selberg integral pairing a cusp form $F \in S_k(\Gamma_1(M))$ against the
product of `dampedEisenstein W j` and a holomorphic modular form $H_2 \in M_{k-j}(\Gamma_1(M))$. -/
@[expose] def dampedCosetIntegral {M : ℕ} [NeZero M] {k : ℕ}
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ)) (s : ℂ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter,
    ∫ τ in ModularGroup.fd,
      UpperHalfPlane.petersson (k : ℤ) (⇑F ∣[(k : ℤ)] (q.out)⁻¹)
        (fun z ↦ dampedEisenstein (shiftedWeight W (q.out)⁻¹) j z s *
          (⇑H₂ ∣[((k - j : ℕ) : ℤ)] (q.out)⁻¹) z) τ

/-- Definitional unfolding of `dampedCosetIntegral`. -/
theorem dampedCosetIntegral_def {M : ℕ} [NeZero M] {k : ℕ}
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ)) (s : ℂ) :
    dampedCosetIntegral F W j H₂ s =
      ∑ q : SL(2, ℤ) ⧸ (Gamma1 M).withCenter,
        ∫ τ in ModularGroup.fd,
          UpperHalfPlane.petersson (k : ℤ) (⇑F ∣[(k : ℤ)] (q.out)⁻¹)
            (fun z ↦ dampedEisenstein (shiftedWeight W (q.out)⁻¹) j z s *
              (⇑H₂ ∣[((k - j : ℕ) : ℤ)] (q.out)⁻¹) z) τ :=
  rfl

private theorem aestronglyMeasurable_deriv_of_ball {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℂ → α → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (Φ s) μ)
    (hdiff : ∀ a, DifferentiableAt ℂ (Φ · a) s₀) :
    AEStronglyMeasurable (fun a ↦ deriv (Φ · a) s₀) μ := by
  set h : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * (r / 2) : ℝ)
  have hh_pos : ∀ n, 0 < ((n + 1 : ℕ) : ℝ)⁻¹ * (r / 2) := fun n ↦ by positivity
  have hh_ne : ∀ n, h n ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (hh_pos n).ne'
  have hh_mem : ∀ n, s₀ + h n ∈ Metric.ball s₀ r := fun n ↦ by
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hh_pos n)]
    have h1 : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    nlinarith
  have hh_lim : Tendsto (fun n ↦ s₀ + h n) atTop (𝓝[≠] s₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * (r / 2))) atTop (𝓝 0) := by
        simpa [zero_mul] using
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).mul
            tendsto_const_nhds
      have h0C : Tendsto h atTop (𝓝 (0 : ℂ)) := by
        have hc := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at hc
        exact (hc.comp h0).congr fun n ↦ by rfl
      simpa only [add_zero] using (tendsto_const_nhds (x := s₀)).add h0C
    · simp [hh_ne n]
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a ↦ slope (Φ · a) s₀ (s₀ + h n)) (fun n ↦ ?_) (ae_of_all _ fun a ↦ ?_)
  · simp_rw [slope_def_module]
    exact ((hmeas _ (hh_mem n)).sub (hmeas s₀ (Metric.mem_ball_self hr))).const_smul
      ((s₀ + h n - s₀)⁻¹ : ℂ)
  · exact (hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt).comp hh_lim

/-- Holomorphic continuation of `dampedCosetIntegral F W j H₂` across the open half-plane
`dampedDom = {s : ℂ | -1 / 5 < s.re}`. -/
theorem differentiableOn_dampedCosetIntegral {M : ℕ} [NeZero M] {k : ℕ}
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (hj : 1 ≤ j)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ)) :
    DifferentiableOn ℂ (dampedCosetIntegral F W j H₂) dampedDom := by
  refine DifferentiableOn.fun_sum fun q _ ↦ ?_
  set γ : SL(2, ℤ) := (q.out)⁻¹
  set W' := shiftedWeight W γ
  set Φ : ℂ → ℍ → ℂ := fun s τ ↦
    UpperHalfPlane.petersson (k : ℤ) (⇑F ∣[(k : ℤ)] γ)
      (fun z ↦ dampedEisenstein W' j z s * (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) z) τ
  have hΦ_cont : ∀ {s : ℂ}, s ∈ dampedDom → Continuous (Φ s) := fun {s} hs ↦ by
    let Γ' := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Gamma1 M).map (mapGL ℝ)
    have _ : Γ'.IsArithmetic := by
      simpa [Γ', (show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL] using
        Subgroup.IsArithmetic.conj ((Gamma1 M).map (mapGL ℝ)) (mapGL ℚ γ)⁻¹
    have hF_c : Continuous (⇑F ∣[(k : ℤ)] γ) :=
      ModularFormClass.continuous (CuspForm.translate F (mapGL ℝ γ))
    have hH_c : Continuous (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) :=
      ModularFormClass.continuous (ModularForm.translate H₂ (mapGL ℝ γ))
    exact UpperHalfPlane.petersson_continuous (k : ℤ) hF_c
      ((continuous_dampedEisenstein_left W' j hj hs).mul hH_c)
  have hΦ_diff : ∀ τ : ℍ, DifferentiableOn ℂ (Φ · τ) dampedDom := fun τ ↦ by
    have heq : (Φ · τ) = fun s ↦
        (conj ((⇑F ∣[(k : ℤ)] γ) τ) * (⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) τ * (τ.im : ℂ) ^ (k : ℤ)) *
          dampedEisenstein W' j τ s := funext fun s ↦ by
      simp only [Φ, UpperHalfPlane.petersson]
      ring
    rw [heq]
    exact (differentiableOn_dampedEisenstein W' j hj τ).const_mul _
  obtain ⟨C_F, hCF_pos, c_exp, hc_exp, hF_bd⟩ := cuspForm_slash_fd_exp_decay F γ
  obtain ⟨C_H, hCH_pos, hH_bd⟩ := modularForm_slash_fd_bounded H₂ γ
  intro s₀ hs₀
  obtain ⟨r, hr, hsub, C_E, hCE_pos, d, hE_bd⟩ := dampedEisenstein_fd_poly_bound W' j hj hs₀
  set M₀ : ℝ := C_F * C_E * C_H * (((d + k).factorial : ℝ) / c_exp ^ (d + k))
  have hΦ_bound : ∀ τ ∈ ModularGroup.fd, ∀ s ∈ Metric.closedBall s₀ (2 * r), ‖Φ s τ‖ ≤ M₀ :=
    fun τ hτ s hs ↦ by
      simp only [Φ, UpperHalfPlane.petersson, norm_mul, RCLike.norm_conj, zpow_natCast,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos τ.im_pos]
      have h1 := hF_bd τ hτ
      have h2 := hE_bd τ hτ s hs
      have h3 := hH_bd τ hτ
      have hp := pow_mul_exp_neg_le hc_exp τ.im_pos.le (d + k)
      calc ‖(⇑F ∣[(k : ℤ)] γ) τ‖ * (‖dampedEisenstein W' j τ s‖ *
            ‖(⇑H₂ ∣[((k - j : ℕ) : ℤ)] γ) τ‖) * τ.im ^ k
          ≤ (C_F * Real.exp (-c_exp * τ.im)) * ((C_E * τ.im ^ d) * C_H) * τ.im ^ k :=
            mul_le_mul (mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)) (le_refl _) (by positivity) (by positivity)
        _ = C_F * C_E * C_H * (τ.im ^ (d + k) * Real.exp (-c_exp * τ.im)) := by
            rw [pow_add]
            ring
        _ ≤ M₀ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hderiv_le : ∀ τ ∈ ModularGroup.fd, ∀ s ∈ Metric.ball s₀ r,
      ‖deriv (Φ · τ) s‖ ≤ M₀ / r := fun τ hτ s hs ↦ by
    have hcb : Metric.closedBall s r ⊆ Metric.closedBall s₀ (2 * r) := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz ⊢
      have hs' := Metric.mem_ball.mp hs
      linarith [dist_triangle z s s₀]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hΦ_diff τ).mono (Metric.closure_ball_subset_closedBall.trans (hcb.trans hsub))).diffContOnCl
      fun z hz ↦ ?_
    exact hΦ_bound τ hτ z (hcb (Metric.sphere_subset_closedBall hz))
  have hball_dom : ∀ s ∈ Metric.ball s₀ r, s ∈ dampedDom := fun s hs ↦
    hsub (Metric.ball_subset_closedBall hs |>
      (Metric.closedBall_subset_closedBall (by linarith) ·))
  have hmeas : ∀ s ∈ Metric.ball s₀ r,
      AEStronglyMeasurable (Φ s) (volume.restrict ModularGroup.fd) := fun s hs ↦
    (hΦ_cont (hball_dom s hs)).aestronglyMeasurable.restrict
  have hint0 : Integrable (Φ s₀) (volume.restrict ModularGroup.fd) :=
    IntegrableOn.of_bound ModularGroup.volume_fd_lt_top (hmeas s₀ (Metric.mem_ball_self hr)) M₀
      (ae_restrict_of_forall_mem ModularGroup.isClosed_fd.measurableSet fun τ hτ ↦
        hΦ_bound τ hτ s₀ (Metric.mem_closedBall_self (by linarith)))
  have hmeas' : AEStronglyMeasurable (fun τ ↦ deriv (Φ · τ) s₀)
      (volume.restrict ModularGroup.fd) :=
    aestronglyMeasurable_deriv_of_ball hr hmeas fun τ ↦
      (hΦ_diff τ).differentiableAt (isOpen_dampedDom.mem_nhds hs₀)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ r) (F := Φ) (F' := fun s τ ↦ deriv (Φ · τ) s)
    (bound := fun _ ↦ M₀ / r) (Metric.ball_mem_nhds s₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds s₀ hr) hmeas) hint0 hmeas'
    (ae_restrict_of_forall_mem ModularGroup.isClosed_fd.measurableSet hderiv_le)
    (integrableOn_const ModularGroup.volume_fd_lt_top.ne)
    (ae_restrict_of_forall_mem ModularGroup.isClosed_fd.measurableSet fun τ _ s hs ↦
      ((hΦ_diff τ).differentiableAt (isOpen_dampedDom.mem_nhds (hball_dom s hs))).hasDerivAt)
  exact hdom.2.differentiableAt.differentiableWithinAt

/-- Specialization of `dampedCosetIntegral` at $s = 0$ to the holomorphic Petersson pairing
`peterssonCuspMod F ((rawCharEisenstein φ j hj).mul H₂)`. -/
theorem dampedCosetIntegral_zero {M : ℕ} [NeZero M] {k : ℕ}
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    (φ : DirichletCharacter ℂ M) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k - 1)
    (H₂ : ModularForm ((Gamma1 M).map (mapGL ℝ)) ((k - j : ℕ) : ℤ)) :
    dampedCosetIntegral F (TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ)
        j H₂ 0 =
      peterssonCuspMod F
        (((rawCharEisenstein φ j hj).mul H₂).mcast (by omega) rfl) := by
  set W₀ := TauCeti.EisensteinSeries.charWeight M (1 : DirichletCharacter ℂ 1) φ
  have hE0 : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      dampedEisenstein (shiftedWeight W₀ γ) j τ 0 = (⇑(rawCharEisenstein φ j hj) ∣[(j : ℤ)] γ) τ :=
    fun γ τ ↦ by
      rw [dampedEisenstein_zero (shiftedWeight W₀ γ) j hj τ]
      match j, hj with
      | 1, hj1 =>
        rw [rawCharEisenstein_one φ hj1]
        change TauCeti.EisensteinSeries.weightedE1 (shiftedWeight W₀ γ) τ =
          (⇑(TauCeti.EisensteinSeries.charE1MF (1 : DirichletCharacter ℂ 1) φ (by simp))
            ∣[(1 : ℤ)] γ) τ
        rw [TauCeti.EisensteinSeries.coe_charE1MF,
          TauCeti.EisensteinSeries.weightedE1_slash_apply]
        rfl
      | 2, hj2 =>
        rw [rawCharEisenstein_two φ hj2]
        change TauCeti.EisensteinSeries.weightedG2 (shiftedWeight W₀ γ) τ =
          (⇑(TauCeti.EisensteinSeries.charG2MF (1 : DirichletCharacter ℂ 1) φ (by simp))
            ∣[(2 : ℤ)] γ) τ
        rw [TauCeti.EisensteinSeries.coe_charG2MF,
          TauCeti.EisensteinSeries.weightedG2_slash_apply]
        rfl
      | m + 3, hj3 =>
        rw [rawCharEisenstein_add_three φ m hj3,
          TauCeti.EisensteinSeries.coe_charEisensteinSeriesMF,
          TauCeti.EisensteinSeries.weightedEisensteinSeries_slash_apply]
        rfl
  rw [dampedCosetIntegral_def, peterssonCuspMod_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [UpperHalfPlane.peterssonInner_def]
  refine congrArg (fun g : ℍ → ℂ ↦ ∫ τ in ModularGroup.fd, g τ) (funext fun τ ↦ ?_)
  have hmul : (⇑(rawCharEisenstein φ j hj) ∣[(j : ℤ)] (q.out)⁻¹) τ *
      (⇑H₂ ∣[((k - j : ℕ) : ℤ)] (q.out)⁻¹) τ =
      (⇑(((rawCharEisenstein φ j hj).mul H₂).mcast (by omega : (j : ℤ) + ((k - j : ℕ) : ℤ) = k)
        rfl) ∣[(k : ℤ)] (q.out)⁻¹) τ := by
    have hk_eq : (k : ℤ) = (j : ℤ) + ((k - j : ℕ) : ℤ) := by omega
    simp only [ModularForm.SL_slash_apply, ModularForm.coe_mcast, ModularForm.coe_mul,
      Pi.mul_apply]
    conv_rhs => rw [hk_eq, neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _)]
    ring
  simp only [UpperHalfPlane.petersson]
  rw [hE0 (q.out)⁻¹ τ, hmul]


end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
