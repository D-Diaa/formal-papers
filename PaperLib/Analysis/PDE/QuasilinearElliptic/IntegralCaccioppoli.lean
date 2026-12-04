/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.Caccioppoli

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# D'Ambrosio–Mitidieri Integral Caccioppoli Estimate

This module proves the D'Ambrosio–Mitidieri integral Caccioppoli inequality
(`PDE.dAmbrosioMitidieri_caccioppoli`) for nonnegative weak divergence supersolutions
`-div A(x, ∇u) ≥ a(x)` (`a ≥ 0`) of Carathéodory `p`-elliptic inequalities (`1 < p`), controlling
`⨍_{B(x₀, r)} a` by `C r^(-p) (⨍_{B(x₀, 2r) \ B(x₀, r)} u^λ)^((p - 1)/λ)` for any `λ > p - 1`.

## Main declarations

* `PDE.dAmbrosioMitidieri_caccioppoli`: D'Ambrosio–Mitidieri `L^λ` annular source bound
  (`λ > p - 1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

section IntegralCaccioppoli

private lemma setIntegral_eq_of_zero_outside {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x, x ∉ S₁ → f x = 0) :
    ∫ x in S₂, f x ∂volume = ∫ x in S₁, f x ∂volume := by
  rw [← integral_indicator hS₂, ← integral_indicator hS₁]
  congr 1; ext x
  by_cases hx₁ : x ∈ S₁
  · simp [indicator_of_mem hx₁, indicator_of_mem (hsub hx₁)]
  · simp [indicator_of_notMem hx₁, hf x hx₁]

private lemma integrableOn_iff_zero_outside {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x, x ∉ S₁ → f x = 0) :
    IntegrableOn f S₂ volume ↔ IntegrableOn f S₁ volume := by
  rw [← integrable_indicator_iff hS₂, ← integrable_indicator_iff hS₁]
  have heq : S₂.indicator f = S₁.indicator f := by
    ext x
    by_cases hx₁ : x ∈ S₁
    · simp [indicator_of_mem hx₁, indicator_of_mem (hsub hx₁)]
    · simp [indicator_of_notMem hx₁, hf x hx₁]
  rw [heq]

private lemma rpow_add_le_pow_add_one {u δ α lam : ℝ} (hu : 0 ≤ u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α) (hα_lt : α < lam) :
    (u + δ) ^ α ≤ 2 ^ lam * (u ^ lam + 1) := by
  have hlam : 0 < lam := hα0.trans hα_lt
  have h1 : (u + δ) ^ α ≤ (u + 1) ^ α :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
  have h2 : (u + 1) ^ α ≤ (u + 1) ^ lam :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hα_lt.le
  have hm1 : u + 1 ≤ 2 * max u 1 := by linarith [le_max_left u 1, le_max_right u 1]
  have h3 : (u + 1) ^ lam ≤ 2 ^ lam * (u ^ lam + 1) := by
    calc (u + 1) ^ lam ≤ (2 * max u 1) ^ lam :=
          Real.rpow_le_rpow (by linarith) hm1 hlam.le
      _ = 2 ^ lam * (max u 1) ^ lam :=
          Real.mul_rpow zero_le_two (le_max_of_le_right zero_le_one)
      _ ≤ 2 ^ lam * (u ^ lam + 1) := by
          gcongr
          rcases le_total u 1 with hux | hux
          · rw [max_eq_right hux, Real.one_rpow]; linarith [Real.rpow_nonneg hu lam]
          · rw [max_eq_left hux]; linarith
  exact h1.trans (h2.trans h3)

private lemma dAmbrosioMitidieri_annulus_cutoffs {n : ℕ}
    {c : ℝ} (_hc : 0 ≤ c)
    (hcut : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        Set.range ψ ⊆ Set.Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall x₀ r) ∧ tsupport ψ ⊆ Metric.closedBall x₀ R ∧
        (∀ x, ‖∇ ψ x‖ ≤ c / (R - r)) ∧
        ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c / (R - r) ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ ψ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Set.Icc 0 1) ∧
      EqOn ψ 1 (Metric.closedBall x₀ (5 * r / 4)) ∧ tsupport ψ ⊆ Metric.closedBall x₀ (3 * r / 2) ∧
      (∀ x, ‖∇ ψ x‖ ≤ 4 * c / r) ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Set.Icc 0 1) ∧
      EqOn χ 1 (Metric.closedBall x₀ (3 * r / 2) \ Metric.ball x₀ (5 * r / 4)) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (7 * r / 4) \ Metric.ball x₀ r ∧
      ∀ x, ‖∇ χ x‖ ≤ 12 * c / r := by
  obtain ⟨ψ, hψ, hψ_rng, hψ_one, hψ_supp, hψ_grad, -⟩ :=
    hcut x₀ (by positivity : 0 ≤ 5 * r / 4) (by linarith : 5 * r / 4 < 3 * r / 2)
  obtain ⟨φ₁, hφ₁, hφ₁_rng, hφ₁_one, hφ₁_supp, hφ₁_grad, -⟩ :=
    hcut x₀ (by positivity : 0 ≤ 3 * r / 2) (by linarith : 3 * r / 2 < 7 * r / 4)
  obtain ⟨φ₂, hφ₂, hφ₂_rng, hφ₂_one, hφ₂_supp, hφ₂_grad, -⟩ :=
    hcut x₀ hr.le (by linarith : r < 9 * r / 8)
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ₁ x * (1 - φ₂ x)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r / 2))
      ((subset_tsupport ψ).trans hψ_supp)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := hφ₁.mul (contDiff_const.sub hφ₂)
  have hχ_supp : tsupport χ ⊆ Metric.closedBall x₀ (7 * r / 4) \ Metric.ball x₀ r := by
    intro x hx
    refine ⟨hφ₁_supp (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport φ₁) hx), ?_⟩
    · exact subset_tsupport φ₁ (fun h0 ↦ hy (by simp [χ, h0]))
    · intro hxB
      have h_eq : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with y hy
        simp [χ, hφ₂_one (Metric.ball_subset_closedBall hy)]
      exact (notMem_tsupport_iff_eventuallyEq.2 h_eq) hx
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (7 * r / 4))
      ((subset_tsupport χ).trans (hχ_supp.trans sdiff_subset))
  have hχ01 : ∀ x, χ x ∈ Set.Icc 0 1 := fun x ↦ by
    have h1 := hφ₁_rng ⟨x, rfl⟩
    have h2 := hφ₂_rng ⟨x, rfl⟩
    refine ⟨mul_nonneg h1.1 (sub_nonneg.2 h2.2), ?_⟩
    calc φ₁ x * (1 - φ₂ x) ≤ 1 * (1 - φ₂ x) := mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.2 h2.2)
      _ = 1 - φ₂ x := one_mul _
      _ ≤ 1 := sub_le_self 1 h2.1
  have hχ_one : EqOn χ 1 (Metric.closedBall x₀ (3 * r / 2) \ Metric.ball x₀ (5 * r / 4)) := by
    rintro x ⟨hx1, hx2⟩
    have hnot : x ∉ Metric.closedBall x₀ (9 * r / 8) := fun h ↦ by
      rw [Metric.mem_closedBall] at h
      rw [Metric.mem_ball] at hx2
      linarith
    have hφ₂0 : φ₂ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hφ₂_supp h)
    simp [χ, hφ₁_one hx1, hφ₂0]
  have hψg : ∀ x, ‖∇ ψ x‖ ≤ 4 * c / r := fun x ↦ by
    have h' := hψ_grad x
    have hgap : 3 * r / 2 - 5 * r / 4 = r / 4 := by ring
    rw [hgap] at h'
    calc ‖∇ ψ x‖ ≤ c / (r / 4) := h'
      _ = 4 * c / r := by ring
  have hχg : ∀ x, ‖∇ χ x‖ ≤ 12 * c / r := fun x ↦ by
    have hfd1 := (hφ₁.differentiable (by simp) x).hasFDerivAt
    have hfd2 : HasFDerivAt (fun y ↦ 1 - φ₂ y) (fderiv ℝ (fun y ↦ 1 - φ₂ y) x) x :=
      (((contDiff_const (c := (1 : ℝ))).sub hφ₂).differentiable (by simp) x).hasFDerivAt
    have hfd_sub : fderiv ℝ (fun y ↦ 1 - φ₂ y) x = -fderiv ℝ φ₂ x :=
      (((hasFDerivAt_const (1 : ℝ) x).sub
        (hφ₂.differentiable (by simp) x).hasFDerivAt).fderiv).trans (zero_sub _)
    have h_grad_eq : ∇ χ x = (1 - φ₂ x) • ∇ φ₁ x - φ₁ x • ∇ φ₂ x := by
      have hmul : fderiv ℝ χ x = φ₁ x • fderiv ℝ (fun y ↦ 1 - φ₂ y) x +
          (1 - φ₂ x) • fderiv ℝ φ₁ x := (hfd1.mul hfd2).fderiv
      rw [gradient, hmul, hfd_sub, map_add, map_smul, map_smul, map_neg, ← gradient, ← gradient]
      module
    have h1 := hφ₁_rng ⟨x, rfl⟩
    have h2 := hφ₂_rng ⟨x, rfl⟩
    have hg1 : ‖∇ φ₁ x‖ ≤ 4 * c / r := by
      have h' := hφ₁_grad x
      have hgap : 7 * r / 4 - 3 * r / 2 = r / 4 := by ring
      rw [hgap] at h'
      calc ‖∇ φ₁ x‖ ≤ c / (r / 4) := h'
        _ = 4 * c / r := by ring
    have hg2 : ‖∇ φ₂ x‖ ≤ 8 * c / r := by
      have h' := hφ₂_grad x
      have hgap : 9 * r / 8 - r = r / 8 := by ring
      rw [hgap] at h'
      calc ‖∇ φ₂ x‖ ≤ c / (r / 8) := h'
        _ = 8 * c / r := by ring
    rw [h_grad_eq]
    calc ‖(1 - φ₂ x) • ∇ φ₁ x - φ₁ x • ∇ φ₂ x‖
        ≤ ‖(1 - φ₂ x) • ∇ φ₁ x‖ + ‖φ₁ x • ∇ φ₂ x‖ := norm_sub_le _ _
      _ = |1 - φ₂ x| * ‖∇ φ₁ x‖ + |φ₁ x| * ‖∇ φ₂ x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (4 * c / r) + 1 * (8 * c / r) := by
          gcongr
          · rw [abs_of_nonneg (sub_nonneg.2 h2.2)]; linarith [h2.1]
          · rw [abs_of_nonneg h1.1]; exact h1.2
      _ = 12 * c / r := by ring
  exact ⟨ψ, χ, hψ, hψc, fun x ↦ hψ_rng ⟨x, rfl⟩, hψ_one, hψ_supp, hψg,
    hχ, hχc, hχ01, hχ_one, hχ_supp, hχg⟩

private lemma setIntegral_rpow_le_rpow_setAverage {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS0 : volume S ≠ 0) (hStop : volume S ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_sm : AEStronglyMeasurable f (volume.restrict S))
    (hf_nn : 0 ≤ᵐ[volume.restrict S] f)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hfβ : IntegrableOn (fun x ↦ f x ^ β) S volume) :
    IntegrableOn (fun x ↦ f x ^ α) S volume ∧
      (∫ x in S, f x ^ α ∂volume) ≤
        (⨍ x in S, f x ^ β ∂volume) ^ (α / β) * volume.real S := by
  have hβ : 0 < β := hα.trans hαβ
  have hS_pos : 0 < volume.real S := ENNReal.toReal_pos hS0 hStop
  have hfα_sm : AEStronglyMeasurable (fun x ↦ f x ^ α) (volume.restrict S) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).comp_aestronglyMeasurable hf_sm
  have hfα_int : IntegrableOn (fun x ↦ f x ^ α) S volume := by
    refine (hfβ.add (integrableOn_const (C := (1 : ℝ)) hStop)).mono' hfα_sm ?_
    filter_upwards [hf_nn] with x hx
    have hx0 : 0 ≤ f x := hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    change f x ^ α ≤ f x ^ β + 1
    rcases le_total (f x) 1 with h1 | h1
    · exact (Real.rpow_le_one hx0 h1 hα.le).trans (by linarith [Real.rpow_nonneg hx0 β])
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hαβ.le).trans (by linarith)
  refine ⟨hfα_int, ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x ^ β)
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun _ ↦ 1
  have hF_am : AEMeasurable F (volume.restrict S) :=
    hfβ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hG_am : AEMeasurable G (volume.restrict S) := aemeasurable_const
  have h_hold := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict S) hF_am hG_am
    (p := α / β) (q := 1 - α / β) (by positivity)
    (sub_nonneg.2 ((div_le_one hβ).2 hαβ.le)) (add_sub_cancel _ _)
  have h_lhs :
      (∫⁻ x in S, ENNReal.ofReal (f x ^ α) ∂volume) =
        ∫⁻ x in S, F x ^ (α / β) * G x ^ (1 - α / β) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn] with x hx
    have hx0 : 0 ≤ f x := hx
    dsimp only [F, G]
    rw [ENNReal.one_rpow, mul_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx0 _) (div_pos hα hβ).le,
      ← Real.rpow_mul hx0, mul_div_cancel₀ _ hβ.ne']
  have h_enn :
      ENNReal.ofReal (∫ x in S, f x ^ α ∂volume) ≤
        ENNReal.ofReal ((⨍ x in S, f x ^ β ∂volume) ^ (α / β) * volume.real S) := by
    have h_norm_α : (∫ x in S, f x ^ α ∂volume) = ∫ x in S, ‖f x ^ α‖ ∂volume :=
      integral_congr_ae (hf_nn.mono fun _ hx ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg hx _)).symm)
    rw [h_norm_α, ofReal_integral_norm_eq_lintegral_eNorm hfα_int]
    have h_l_eq : (∫⁻ x in S, ‖f x ^ α‖ₑ ∂volume) =
        ∫⁻ x in S, ENNReal.ofReal (f x ^ α) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf_nn] with x hx
      have hx0 : 0 ≤ f x := hx
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    rw [h_l_eq, h_lhs]
    refine h_hold.trans_eq ?_
    have h_rhs1 : (∫⁻ x in S, F x ∂volume) = ENNReal.ofReal (∫ x in S, f x ^ β ∂volume) := by
      have h_norm_β : (∫ x in S, f x ^ β ∂volume) = ∫ x in S, ‖f x ^ β‖ ∂volume :=
        integral_congr_ae (hf_nn.mono fun _ hx ↦
          (Real.norm_of_nonneg (Real.rpow_nonneg hx _)).symm)
      rw [h_norm_β, ofReal_integral_norm_eq_lintegral_eNorm hfβ]
      refine lintegral_congr_ae ?_
      filter_upwards [hf_nn] with x hx
      have hx0 : 0 ≤ f x := hx
      dsimp only [F]
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
    have h_rhs2 : (∫⁻ x in S, G x ∂volume) = ENNReal.ofReal (volume.real S) := by
      simp only [G, lintegral_one, Measure.restrict_apply_univ, Measure.real,
        ENNReal.ofReal_toReal hStop]
    have hI_nn : 0 ≤ ∫ x in S, f x ^ β ∂volume :=
      integral_nonneg_of_ae (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    rw [h_rhs1, h_rhs2, ENNReal.ofReal_rpow_of_nonneg hI_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
        (sub_nonneg.2 ((div_le_one hβ).2 hαβ.le)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_nn _)]
    congr 1
    have h_avg : ⨍ x in S, f x ^ β ∂volume = (∫ x in S, f x ^ β ∂volume) / volume.real S := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real]
    rw [h_avg, Real.div_rpow hI_nn hS_pos.le, Real.rpow_sub hS_pos (1 : ℝ) (α / β),
      Real.rpow_one]
    ring
  have hS_int_nn : 0 ≤ (⨍ x in S, f x ^ β ∂volume) ^ (α / β) * volume.real S := by
    refine mul_nonneg (Real.rpow_nonneg ?_ _) measureReal_nonneg
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _))
  exact (ENNReal.ofReal_le_ofReal_iff hS_int_nn).1 h_enn

private lemma dAmbrosioMitidieri_delta_bound {n : ℕ} {p C₁ C₂ γ δ : ℝ} {m : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u)
    (ha_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a)
    (hγ : 0 < γ) (hδ : 0 < δ) (hm : p < (m : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hBΩ : Metric.closedBall x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ01 : ∀ x, ψ x ∈ Set.Icc 0 1)
    (hψ_one : EqOn ψ 1 (Metric.closedBall x₀ (5 * r / 4)))
    (hψ_supp : tsupport ψ ⊆ Metric.closedBall x₀ (3 * r / 2))
    (hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ 4 * c / r)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ01 : ∀ x, χ x ∈ Set.Icc 0 1)
    (hχ_one : EqOn χ 1 (Metric.closedBall x₀ (3 * r / 2) \ Metric.ball x₀ (5 * r / 4)))
    (hχ_supp : tsupport χ ⊆ Metric.closedBall x₀ (7 * r / 4) \ Metric.ball x₀ r)
    (hχ_grad : ∀ x, ‖∇ χ x‖ ≤ 12 * c / r)
    (hν_int : IntegrableOn (fun x ↦ (u x + δ) ^ (p - 1 - γ))
      (Metric.ball x₀ (2 * r) \ Metric.ball x₀ r) volume)
    (hμ_int : IntegrableOn (fun x ↦ (u x + δ) ^ ((γ + 1) * (p - 1)))
      (Metric.ball x₀ (2 * r) \ Metric.ball x₀ r) volume) :
    let q : ℝ := p / (p - 1)
    let C_np : ℝ := (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) / (C₁ * γ / 2)
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ (2 * r) \ Metric.ball x₀ r
    (∫ x in Metric.ball x₀ r, a x ∂volume) ≤
      ((m : ℝ) * C₂ * (4 * c / r)) *
        (C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) ^ ((p - 1) / p) *
        (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) ^ (1 / p) := by
  intro q C_np S
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := hu.elliptic.one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hC₁ : 0 < C₁ := hu.elliptic.c1_pos
  have hC₂ : 0 < C₂ := hu.elliptic.c2_pos
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  let K : Set E := Metric.closedBall x₀ (3 * r / 2) \ Metric.ball x₀ (5 * r / 4)
  have hK_meas : MeasurableSet K := measurableSet_closedBall.diff measurableSet_ball
  have hK_sub_S : K ⊆ S := fun x ⟨h1, h2⟩ ↦ ⟨Metric.closedBall_subset_ball (by linarith) h1,
    fun hx ↦ h2 (Metric.ball_subset_ball (by linarith) hx)⟩
  have hS_sub_Ω : S ⊆ (Ω : Set E) := sdiff_subset.trans
    (Metric.ball_subset_closedBall.trans hBΩ)
  have hψΩ : tsupport ψ ⊆ (Ω : Set E) :=
    hψ_supp.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hBΩ)
  have hχ_sub_S : tsupport χ ⊆ S := fun x hx ↦
    let ⟨h1, h2⟩ := hχ_supp hx
    ⟨Metric.closedBall_subset_ball (by linarith) h1, h2⟩
  have hχΩ : tsupport χ ⊆ (Ω : Set E) := hχ_sub_S.trans hS_sub_Ω
  let η : E → ℝ := fun x ↦ ψ x ^ m
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hψ.pow m
  have hm_ne : m ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) := hp1.trans hm
    exact_mod_cast (by linarith : (0 : ℝ) < m).ne'
  have hηc : HasCompactSupport η := HasCompactSupport.intro hψc.isCompact fun x hx ↦ by
    simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]
  have hηΩ : tsupport η ⊆ (Ω : Set E) :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (by simp [η, image_eq_zero_of_notMem_tsupport hnot, zero_pow hm_ne]))
      hψc.isCompact.isClosed).trans hψΩ
  have htest := hu.test_contDiff_nonneg (hη.of_le (by simp)) hηc hηΩ
    fun x ↦ pow_nonneg (hψ01 x).1 m
  have hB_sub_Ω : Metric.ball x₀ r ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hBΩ)
  have ha_L_int : IntegrableOn (fun x ↦ a x * η x) (Ω : Set E) volume := by
    have hL : IntegrableOn (fun x ↦ a x * η x) (tsupport ψ) volume :=
      (hu.source_locInt.integrableOn_compact_subset hψΩ hψc.isCompact).mul_continuousOn
        hη.continuous.continuousOn hψc.isCompact
    exact (integrableOn_iff_zero_outside hψc.isCompact.measurableSet Ω.isOpen.measurableSet hψΩ
      fun x hx ↦ by simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]).2 hL
  have ha_B_le : (∫ x in Metric.ball x₀ r, a x ∂volume) ≤
      ∫ x in (Ω : Set E), a x * η x ∂volume := by
    have h_on_B : (∫ x in Metric.ball x₀ r, a x ∂volume) =
        ∫ x in Metric.ball x₀ r, a x * η x ∂volume := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards with x hx
      have hψx : ψ x = 1 := hψ_one (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hx))
      simp [η, hψx]
    rw [h_on_B]
    refine setIntegral_mono_set ha_L_int ?_ hB_sub_Ω.eventuallySubset
    filter_upwards [ha_nn] with x hax
    have hax0 : 0 ≤ a x := hax
    exact mul_nonneg hax0 (pow_nonneg (hψ01 x).1 _)
  have hgrad_η_eq : ∀ x, ∇ η x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := fun x ↦ by
    have hfd := ((hψ.differentiable (by simp) x).hasFDerivAt).pow m
    rw [gradient, hfd.fderiv, map_smul, ← gradient, nsmul_eq_mul]
  have hgrad_zero_off_K : ∀ x, x ∉ K → ∇ η x = 0 := fun x hxK ↦ by
    rw [hgrad_η_eq]
    by_cases hx1 : x ∈ Metric.ball x₀ (5 * r / 4)
    · have h1 : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hx1) fun y hy ↦ hψ_one (Metric.ball_subset_closedBall hy)
      rw [gradient, h1.fderiv_eq, fderiv_const_apply]; simp
    · have hx2 : x ∉ Metric.closedBall x₀ (3 * r / 2) := fun h ↦ hxK ⟨h, hx1⟩
      rw [gradient_of_notMem_tsupport fun h ↦ hx2 (hψ_supp h), smul_zero]
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ (3 * r / 2)).diff Metric.isOpen_ball
  have hgrad_mem : MemLp gradU (ENNReal.ofReal p) (volume.restrict K) :=
    (hu.w1pLoc.memLp_of_isCompact hK_cpt (hK_sub_S.trans hS_sub_Ω)).2
  have hg_p1_int : IntegrableOn (fun x ↦ ‖gradU x‖ ^ (p - 1)) K volume := by
    have hpE_p1 : ENNReal.ofReal (p - 1) ≤ ENNReal.ofReal p :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hmem : MemLp gradU (ENNReal.ofReal (p - 1)) (volume.restrict K) :=
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK_cpt.measure_lt_top.ne
      hgrad_mem.mono_exponent hpE_p1
    rcases le_or_gt 1 (p - 1) with h1 | _
    · have h0 : ENNReal.ofReal (p - 1) ≠ 0 := (ENNReal.ofReal_pos.2 hp1_pos).ne'
      change Integrable (fun x ↦ ‖gradU x‖ ^ (p - 1)) (volume.restrict K)
      simpa only [ENNReal.toReal_ofReal hp1_pos.le] using
        hmem.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
    · have hg_p : IntegrableOn (fun x ↦ ‖gradU x‖ ^ p) K volume := by
        change Integrable (fun x ↦ ‖gradU x‖ ^ p) (volume.restrict K)
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using
          hgrad_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top
      refine (hg_p.add (integrableOn_const (C := (1 : ℝ)) hK_cpt.measure_lt_top.ne)).mono'
        ((hgrad_mem.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      change ‖gradU x‖ ^ (p - 1) ≤ ‖gradU x‖ ^ p + 1
      rcases le_total ‖gradU x‖ 1 with hle | hge
      · exact (Real.rpow_le_one (norm_nonneg _) hle hp1_pos.le).trans
          (by linarith [Real.rpow_nonneg (norm_nonneg (gradU x)) p])
      · exact (Real.rpow_le_rpow_of_exponent_le hge (by linarith : p - 1 ≤ p)).trans (by linarith)
  have h_R_le : (∫ x in (Ω : Set E), ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume) ≤
      ((m : ℝ) * C₂ * (4 * c / r)) * ∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume := by
    have hR_eq : (∫ x in (Ω : Set E), ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume) =
        ∫ x in K, ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume :=
      setIntegral_eq_of_zero_outside hK_meas Ω.isOpen.measurableSet
        (hK_sub_S.trans hS_sub_Ω) fun x hx ↦ by simp [hgrad_zero_off_K x hx]
    have hgradη_mem : MemLp (∇ η) (ENNReal.ofReal p) (volume.restrict K) :=
      ((hasWeakW1pLoc_of_contDiffOn (p := p) (Ω := ⊤)
        (hη.of_le (by simp)).contDiffOn).memLp_of_isCompact hK_cpt (fun _ _ ↦ trivial)).2
    have h_lhs_int := hu.elliptic.integrableOn_inner hgrad_mem hgradη_mem
    rw [hR_eq, ← integral_const_mul]
    refine integral_mono_ae h_lhs_int (hg_p1_int.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae hu.elliptic.growth] with x hgrw
    have hcs : ⟪A x (gradU x), ∇ η x⟫_ℝ ≤ ‖A x (gradU x)‖ * ‖∇ η x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h_gη_le : ‖∇ η x‖ ≤ (m : ℝ) * (4 * c / r) := by
      rw [hgrad_η_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m)
        (pow_nonneg (hψ01 x).1 _))]
      calc (m : ℝ) * ψ x ^ (m - 1) * ‖∇ ψ x‖
          ≤ (m : ℝ) * 1 * (4 * c / r) := by
            gcongr
            · exact pow_le_one₀ (hψ01 x).1 (hψ01 x).2
            · exact hψ_grad x
        _ = (m : ℝ) * (4 * c / r) := by ring
    calc ⟪A x (gradU x), ∇ η x⟫_ℝ ≤ ‖A x (gradU x)‖ * ‖∇ η x‖ := hcs
      _ ≤ (C₂ * ‖gradU x‖ ^ (p - 1)) * ((m : ℝ) * (4 * c / r)) :=
          mul_le_mul (hgrw (gradU x)) h_gη_le (norm_nonneg _) (mul_nonneg hC₂.le
            (Real.rpow_nonneg (norm_nonneg _) _))
      _ = (m : ℝ) * C₂ * (4 * c / r) * ‖gradU x‖ ^ (p - 1) := by ring
  obtain ⟨_, hgχ_int, hrhsχ_int⟩ :=
    negPow_caccioppoli_integrableOn hu hu_nn hγ hδ m hχ hχc hχΩ hχ01
  have hnp_χ := negPow_caccioppoli_supersol hu hu_nn hγ hδ hm hχ hχc hχΩ hχ01
  have haχ_ge0 : 0 ≤ ∫ x in tsupport χ, a x * (χ x ^ m * (u x + δ) ^ (-γ)) ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hχΩ ha_nn,
      ae_restrict_of_ae_restrict_of_subset hχΩ hu_nn] with x hax hux
    have hax0 : 0 ≤ a x := hax
    have hux0 : 0 ≤ u x := hux
    exact mul_nonneg hax0 (mul_nonneg (pow_nonneg (hχ01 x).1 _)
      (Real.rpow_nonneg (by linarith) _))
  have hχ_ener_le : (∫ x in tsupport χ, χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) ≤
      C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume := by
    have hden : 0 < C₁ * γ / 2 := by positivity
    have h1 : (C₁ * γ / 2) *
          (∫ x in tsupport χ, χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) ≤
        (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) *
          ∫ x in tsupport χ, ‖∇ χ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume := by
      linarith [hnp_χ]
    have h2 : (∫ x in tsupport χ, ‖∇ χ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume) ≤
        (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume := by
      have h_int_const : IntegrableOn
          (fun x ↦ (12 * c / r) ^ p * (u x + δ) ^ (p - 1 - γ)) (tsupport χ) volume :=
        (hν_int.mono_set hχ_sub_S).const_mul _
      have h_le1 : (∫ x in tsupport χ, ‖∇ χ x‖ ^ p * (u x + δ) ^ (p - 1 - γ) ∂volume) ≤
          (12 * c / r) ^ p * ∫ x in tsupport χ, (u x + δ) ^ (p - 1 - γ) ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono_ae hrhsχ_int h_int_const ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hχΩ hu_nn] with x hux
        have hux0 : 0 ≤ u x := hux
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hχ_grad x) hp_pos.le)
          (Real.rpow_nonneg (by linarith) _)
      have h_le2 : (∫ x in tsupport χ, (u x + δ) ^ (p - 1 - γ) ∂volume) ≤
          ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume := by
        refine setIntegral_mono_set hν_int ?_ hχ_sub_S.eventuallySubset
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn] with x hux
        have hux0 : 0 ≤ u x := hux
        exact Real.rpow_nonneg (by linarith) _
      exact h_le1.trans (mul_le_mul_of_nonneg_left h_le2 (Real.rpow_nonneg (by positivity) _))
    have h3 := (le_div_iff₀' hden).2 (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    calc (∫ x in tsupport χ, χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume)
        ≤ _ := h3
      _ = C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume := by
          dsimp only [C_np]; ring
  let F : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p)
  let G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((u x + δ) ^ ((γ + 1) * (p - 1)))
  have hF_am : AEMeasurable F (volume.restrict K) := (hgχ_int.mono_set fun x hx ↦
    subset_tsupport χ (by rw [Function.mem_support, hχ_one hx]; norm_num)).aestronglyMeasurable
      |>.aemeasurable.ennreal_ofReal
  have hG_am : AEMeasurable G (volume.restrict K) :=
    (hμ_int.mono_set hK_sub_S).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h_hold := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict K) hF_am hG_am
    (p := (p - 1) / p) (q := 1 / p) (by positivity) (by positivity) (by field_simp; ring)
  have h_K_eq :
      (∫⁻ x in K, ‖gradU x‖ₑ ^ (p - 1) ∂volume) =
        ∫⁻ x in K, F x ^ ((p - 1) / p) * G x ^ (1 / p) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hK_meas,
      ae_restrict_of_ae_restrict_of_subset (hK_sub_S.trans hS_sub_Ω) hu_nn] with x hxK hux
    have hux0 : 0 ≤ u x := hux
    have hpos : 0 < u x + δ := by linarith
    have hχx : χ x = 1 := hχ_one hxK
    dsimp only [F, G]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1_pos.le,
      hχx, one_pow, one_mul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _)
        (Real.rpow_nonneg (norm_nonneg _) _)) _)]
    congr 1
    have h_e1 : (-γ - 1) * ((p - 1) / p) + (γ + 1) * (p - 1) * (1 / p) = 0 := by
      field_simp [hp_pos.ne']; ring
    have h_e2 : p * ((p - 1) / p) = p - 1 := by field_simp [hp_pos.ne']
    rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hpos.le, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hpos.le, h_e2]
    calc ‖gradU x‖ ^ (p - 1)
        = (u x + δ) ^ (0 : ℝ) * ‖gradU x‖ ^ (p - 1) := by
            rw [Real.rpow_zero (u x + δ), one_mul]
      _ = ((u x + δ) ^ ((-γ - 1) * ((p - 1) / p)) * (u x + δ) ^ ((γ + 1) * (p - 1) * (1 / p))) *
            ‖gradU x‖ ^ (p - 1) := by rw [← Real.rpow_add hpos, h_e1]
      _ = (u x + δ) ^ ((-γ - 1) * ((p - 1) / p)) * ‖gradU x‖ ^ (p - 1) *
            (u x + δ) ^ ((γ + 1) * (p - 1) * (1 / p)) := by ring
  have hK_sub_χ : K ⊆ tsupport χ := fun x hx ↦
    subset_tsupport χ (by rw [Function.mem_support, hχ_one hx]; norm_num)
  have h_hold_real :
      (∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume) ≤
        (C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) ^ ((p - 1) / p) *
          (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) ^ (1 / p) := by
    have h_l_real : ENNReal.ofReal (∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume) =
        ∫⁻ x in K, ‖gradU x‖ₑ ^ (p - 1) ∂volume := by
      have h_eq : (∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume) =
          ∫ x in K, ‖‖gradU x‖ ^ (p - 1)‖ ∂volume :=
        integral_congr_ae (ae_of_all _ fun x ↦
          (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm)
      rw [h_eq, ofReal_integral_norm_eq_lintegral_eNorm hg_p1_int]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1_pos.le]
    have hF_bound : (∫⁻ x in K, F x ∂volume) ≤
        ENNReal.ofReal (C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) := by
      have h1 : (∫⁻ x in K, F x ∂volume) ≤ ∫⁻ x in tsupport χ, F x ∂volume :=
        lintegral_mono_set hK_sub_χ
      have h2 : (∫⁻ x in tsupport χ, F x ∂volume) =
          ENNReal.ofReal (∫ x in tsupport χ, χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p
            ∂volume) := by
        have h_eq : (∫ x in tsupport χ, χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) =
            ∫ x in tsupport χ, ‖χ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p‖ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hχΩ hu_nn] with x hux
          have hux0 : 0 ≤ u x := hux
          exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hχ01 x).1 _)
            (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (norm_nonneg _) _))).symm
        rw [h_eq, ofReal_integral_norm_eq_lintegral_eNorm hgχ_int]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hχΩ hu_nn] with x hux
        have hux0 : 0 ≤ u x := hux
        dsimp only [F]
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
          (pow_nonneg (hχ01 x).1 _) (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (norm_nonneg _) _))]
      exact h1.trans (h2 ▸ ENNReal.ofReal_le_ofReal hχ_ener_le)
    have hG_bound : (∫⁻ x in K, G x ∂volume) ≤
        ENNReal.ofReal (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) := by
      have h1 : (∫⁻ x in K, G x ∂volume) ≤ ∫⁻ x in S, G x ∂volume := lintegral_mono_set hK_sub_S
      have h2 : (∫⁻ x in S, G x ∂volume) =
          ENNReal.ofReal (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) := by
        have h_eq : (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) =
            ∫ x in S, ‖(u x + δ) ^ ((γ + 1) * (p - 1))‖ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn] with x hux
          have hux0 : 0 ≤ u x := hux
          exact (Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)).symm
        rw [h_eq, ofReal_integral_norm_eq_lintegral_eNorm hμ_int]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn] with x hux
        have hux0 : 0 ≤ u x := hux
        dsimp only [G]
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact h1.trans_eq h2
    have hSν_nn : 0 ≤ C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume := by
      refine mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) ?_
      exact integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn).mono
        fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _)
    have hSμ_nn : 0 ≤ ∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume :=
      integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn).mono
        fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _)
    have h_enn : ENNReal.ofReal (∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume) ≤
        ENNReal.ofReal ((C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) ^
            ((p - 1) / p) *
          (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) ^ (1 / p)) := by
      calc ENNReal.ofReal (∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume)
          = ∫⁻ x in K, F x ^ ((p - 1) / p) * G x ^ (1 / p) ∂volume := by rw [h_l_real, h_K_eq]
        _ ≤ (∫⁻ x in K, F x ∂volume) ^ ((p - 1) / p) * (∫⁻ x in K, G x ∂volume) ^ (1 / p) :=
            h_hold
        _ ≤ (ENNReal.ofReal (C_np * (12 * c / r) ^ p *
                ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume)) ^ ((p - 1) / p) *
              (ENNReal.ofReal (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume)) ^ (1 / p) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hF_bound (by positivity))
              (ENNReal.rpow_le_rpow hG_bound (by positivity))
        _ = ENNReal.ofReal ((C_np * (12 * c / r) ^ p *
                ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) ^ ((p - 1) / p) *
              (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) ^ (1 / p)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hSν_nn (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hSμ_nn (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hSν_nn _)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hSν_nn _)
      (Real.rpow_nonneg hSμ_nn _))).1 h_enn
  refine (ha_B_le.trans (htest.trans h_R_le)).trans ?_
  calc (m : ℝ) * C₂ * (4 * c / r) * ∫ x in K, ‖gradU x‖ ^ (p - 1) ∂volume
      ≤ (m : ℝ) * C₂ * (4 * c / r) *
          ((C_np * (12 * c / r) ^ p * ∫ x in S, (u x + δ) ^ (p - 1 - γ) ∂volume) ^ ((p - 1) / p) *
            (∫ x in S, (u x + δ) ^ ((γ + 1) * (p - 1)) ∂volume) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left h_hold_real (by positivity)
    _ = _ := by ring

/-- **D'Ambrosio–Mitidieri integral Caccioppoli estimate**: for `1 < p`, `C₁, C₂ > 0`, and
`λ > p - 1`, there exists `C > 0` depending only on `(n, p, C₁, C₂, λ)` such that for every
nonnegative weak divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω`, if `r > 0`,
`closedBall x₀ (2 * r) ⊆ Ω`, and `u^λ` is integrable on `ball x₀ (2 * r)`, then
`⨍_{B(x₀, r)} a ≤ C r^(-p) (⨍_{B(x₀, 2r) \ B(x₀, r)} u^λ)^((p - 1)/λ)`. -/
theorem dAmbrosioMitidieri_caccioppoli {n : ℕ} {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hlam : p - 1 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → Metric.closedBall x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball x₀ (2 * r)) volume →
        (⨍ x in Metric.ball x₀ r, a x ∂volume) ≤
          C * r ^ (-p) *
            (⨍ x in Metric.ball x₀ (2 * r) \ Metric.ball x₀ r, u x ^ lam ∂volume) ^
              ((p - 1) / lam) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A Ω u gradU a x₀ r hu hu_nn ha_nn hr hBΩ _
    obtain ⟨c, _, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
    obtain ⟨ψ, hψ, hψ_rng, hψ_one, hψ_supp, -⟩ :=
      hcut x₀ hr.le (by linarith : r < 2 * r)
    have hψΩ : tsupport ψ ⊆ (Ω : Set E) := hψ_supp.trans hBΩ
    have hψc : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * r))
        ((subset_tsupport ψ).trans hψ_supp)
    have htest := hu.weak_ineq ψ hψ hψc hψΩ fun x ↦ (hψ_rng ⟨x, rfl⟩).1
    have hgrad0 : ∀ x, ∇ ψ x = 0 := fun x ↦ Subsingleton.elim _ _
    have hBΩ' : Metric.ball x₀ r ⊆ (Ω : Set E) :=
      Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hBΩ)
    have ha_int : IntegrableOn (fun x ↦ a x * ψ x) (Ω : Set E) volume :=
      (integrableOn_iff_zero_outside hψc.isCompact.measurableSet Ω.isOpen.measurableSet hψΩ
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]).2
        ((hu.source_locInt.integrableOn_compact_subset hψΩ hψc.isCompact).mul_continuousOn
          hψ.continuous.continuousOn hψc.isCompact)
    have ha_le0 : (∫ x in Metric.ball x₀ r, a x ∂volume) ≤ 0 := by
      have h1 : (∫ x in Metric.ball x₀ r, a x ∂volume) =
          ∫ x in Metric.ball x₀ r, a x * ψ x ∂volume := by
        refine setIntegral_congr_ae measurableSet_ball ?_
        filter_upwards with x hx
        have hψx : ψ x = 1 := hψ_one (Metric.ball_subset_closedBall hx)
        simp [hψx]
      rw [h1]
      refine (setIntegral_mono_set ha_int ?_ hBΩ'.eventuallySubset).trans (htest.trans_eq ?_)
      · filter_upwards [ha_nn] with x hax
        have hax0 : 0 ≤ a x := hax
        exact mul_nonneg hax0 (hψ_rng ⟨x, rfl⟩).1
      · simp [hgrad0]
    have ha_ge0 : 0 ≤ ∫ x in Metric.ball x₀ r, a x ∂volume :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hBΩ' ha_nn)
    have h_avg0 : ⨍ x in Metric.ball x₀ r, a x ∂volume = 0 := by
      rw [setAverage_eq, le_antisymm ha_le0 ha_ge0, smul_zero]
    rw [h_avg0]
    have hS_emp : Metric.ball x₀ (2 * r) \ Metric.ball x₀ r = ∅ := by
      ext x; simp [Subsingleton.elim x x₀, hr, mul_pos zero_lt_two hr]
    rw [hS_emp]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (by simp) _)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hlam_pos : 0 < lam := hp1_pos.trans hlam
  let γ : ℝ := (1 / 2) * min (p - 1) (lam / (p - 1) - 1)
  have hγ_pos : 0 < γ :=
    mul_pos (by norm_num) (lt_min hp1_pos (sub_pos.2 ((one_lt_div hp1_pos).2 hlam)))
  have hγ_le1 : γ ≤ (p - 1) / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring)
  have hγ_le2 : γ ≤ (lam / (p - 1) - 1) / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
  set ν : ℝ := p - 1 - γ
  set μ : ℝ := (γ + 1) * (p - 1)
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith
  have hν_lt : ν < lam := by dsimp only [ν]; linarith
  have hμ_pos : 0 < μ := mul_pos (by linarith) hp1_pos
  have hμ_lt : μ < lam := by
    have : γ + 1 < lam / (p - 1) := by linarith [(one_lt_div hp1_pos).2 hlam]
    exact (lt_div_iff₀ hp1_pos).1 this
  obtain ⟨c, hc_nn, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set m : ℕ := Nat.floor p + 1
  have hm : p < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one p
  set q : ℝ := p / (p - 1)
  set C_np : ℝ := (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q * C₁ * γ)) ^ (p - 1) / (C₁ * γ / 2)
  set C : ℝ := ((m : ℝ) * C₂ * (4 * c)) * (C_np * (12 * c) ^ p) ^ ((p - 1) / p) *
    ((2 : ℝ) ^ n - 1)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A Ω u gradU a x₀ r hu hu_nn ha_nn hr hBΩ hu_lam
  let S : Set E := Metric.ball x₀ (2 * r) \ Metric.ball x₀ r
  have hS_sub_Ω : S ⊆ (Ω : Set E) := sdiff_subset.trans (Metric.ball_subset_closedBall.trans hBΩ)
  have hB_pos : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hB_top : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  have hB_real_pos : 0 < volume.real (Metric.ball x₀ r) := ENNReal.toReal_pos hB_pos hB_top
  have hS_top : volume S ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hpow_ge : (2 : ℝ) ^ n ≥ 2 := by
    have : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_pos
    exact_mod_cast this
  have hS_real_eq : volume.real S = ((2 : ℝ) ^ n - 1) * volume.real (Metric.ball x₀ r) := by
    rw [Measure.real, measure_sdiff (Metric.ball_subset_ball (by linarith : r ≤ 2 * r))
      measurableSet_ball.nullMeasurableSet hB_top,
      ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith : r ≤ 2 * r)))
        measure_ball_lt_top.ne,
      ← Measure.real_def, ← Measure.real_def, volume_real_ball_mul_pos x₀ zero_lt_two hr]
    ring
  have hS_real_pos : 0 < volume.real S := by
    rw [hS_real_eq]; exact mul_pos (by linarith) hB_real_pos
  have hS0 : volume S ≠ 0 := fun h ↦ by simp [Measure.real, h] at hS_real_pos
  obtain ⟨ψ, χ, hψ, hψc, hψ01, hψ_one, hψ_supp, hψ_grad,
    hχ, hχc, hχ01, hχ_one, hχ_supp, hχ_grad⟩ :=
    dAmbrosioMitidieri_annulus_cutoffs hc_nn hcut x₀ hr
  have huS_sm : AEStronglyMeasurable u (volume.restrict S) :=
    hu.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hS_sub_Ω le_rfl)
  have huS_nn : 0 ≤ᵐ[volume.restrict S] u := ae_restrict_of_ae_restrict_of_subset hS_sub_Ω hu_nn
  have hu_lam_S : IntegrableOn (fun x ↦ u x ^ lam) S volume := hu_lam.mono_set sdiff_subset
  have h_bound_δ : ∀ k : ℕ,
      (∫ x in Metric.ball x₀ r, a x ∂volume) ≤
        ((m : ℝ) * C₂ * (4 * c / r)) *
          (C_np * (12 * c / r) ^ p * ∫ x in S, (u x + ((k : ℝ) + 1)⁻¹) ^ ν ∂volume) ^
            ((p - 1) / p) *
          (∫ x in S, (u x + ((k : ℝ) + 1)⁻¹) ^ μ ∂volume) ^ (1 / p) := by
    intro k
    have hδ : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hδ1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h_int_pow : ∀ {α : ℝ}, 0 < α → α < lam →
        IntegrableOn (fun x ↦ (u x + ((k : ℝ) + 1)⁻¹) ^ α) S volume := fun {α} hα hα_lt ↦ by
      have hsm : AEStronglyMeasurable (fun x ↦ (u x + ((k : ℝ) + 1)⁻¹) ^ α) (volume.restrict S) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).comp_aestronglyMeasurable
          (huS_sm.add aestronglyMeasurable_const)
      refine ((hu_lam_S.add (integrableOn_const (C := (1 : ℝ)) hS_top)).const_mul
        (2 ^ lam)).mono' hsm ?_
      filter_upwards [huS_nn] with x hx
      have hx0 : 0 ≤ u x := hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact rpow_add_le_pow_add_one hx0 hδ.le hδ1 hα hα_lt
    exact dAmbrosioMitidieri_delta_bound hu hu_nn ha_nn hγ_pos hδ hm hc_nn hr hBΩ
      hψ hψc hψ01 hψ_one hψ_supp hψ_grad hχ hχc hχ01 hχ_one hχ_supp hχ_grad
      (h_int_pow hν_pos hν_lt) (h_int_pow hμ_pos hμ_lt)
  have h_lim_pow : ∀ {α : ℝ}, 0 < α → α < lam →
      Tendsto (fun k : ℕ ↦ ∫ x in S, (u x + ((k : ℝ) + 1)⁻¹) ^ α ∂volume)
        atTop (nhds (∫ x in S, u x ^ α ∂volume)) := fun {α} hα hα_lt ↦ by
    have hdom_int : IntegrableOn (fun x ↦ 2 ^ lam * (u x ^ lam + 1)) S volume :=
      (hu_lam_S.add (integrableOn_const (C := (1 : ℝ)) hS_top)).const_mul _
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 ^ lam * (u x ^ lam + 1))
      (fun k ↦ (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).comp_aestronglyMeasurable
        (huS_sm.add aestronglyMeasurable_const)) hdom_int (fun k ↦ ?_) ?_
    · filter_upwards [huS_nn] with x hx
      have hx0 : 0 ≤ u x := hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact rpow_add_le_pow_add_one hx0 (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        hα hα_lt
    · filter_upwards [huS_nn] with x _
      have h_add : Tendsto (fun k : ℕ ↦ u x + ((k : ℝ) + 1)⁻¹) atTop (nhds (u x)) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop := by
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
              (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
          exact tendsto_inv_atTop_zero.comp h1
        simpa using (tendsto_const_nhds (x := u x)).add h0
      exact ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousAt.tendsto).comp h_add
  have h_rhs_tend :
      Tendsto (fun k : ℕ ↦ ((m : ℝ) * C₂ * (4 * c / r)) *
          (C_np * (12 * c / r) ^ p * ∫ x in S, (u x + ((k : ℝ) + 1)⁻¹) ^ ν ∂volume) ^
            ((p - 1) / p) *
          (∫ x in S, (u x + ((k : ℝ) + 1)⁻¹) ^ μ ∂volume) ^ (1 / p))
        atTop
        (nhds (((m : ℝ) * C₂ * (4 * c / r)) *
          (C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume) ^ ((p - 1) / p) *
          (∫ x in S, u x ^ μ ∂volume) ^ (1 / p))) :=
    ((((h_lim_pow hν_pos hν_lt).const_mul (C_np * (12 * c / r) ^ p)).rpow_const
      (Or.inr (by positivity : 0 ≤ (p - 1) / p))).const_mul ((m : ℝ) * C₂ * (4 * c / r))).mul
      ((h_lim_pow hμ_pos hμ_lt).rpow_const (Or.inr (by positivity : 0 ≤ 1 / p)))
  have h_delta0 := le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_tend
    (Eventually.of_forall h_bound_δ)
  have h_jensen1 := (setIntegral_rpow_le_rpow_setAverage hS0 hS_top
    huS_sm huS_nn hν_pos hν_lt hu_lam_S).2
  have h_jensen2 := (setIntegral_rpow_le_rpow_setAverage hS0 hS_top
    huS_sm huS_nn hμ_pos hμ_lt hu_lam_S).2
  set A_lam : ℝ := ⨍ x in S, u x ^ lam ∂volume
  have hA_nn : 0 ≤ A_lam := by
    dsimp only [A_lam]
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (huS_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _))
  have h_pow1 :
      (C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume) ^ ((p - 1) / p) ≤
        (C_np * (12 * c) ^ p) ^ ((p - 1) / p) * r ^ (-(p - 1)) *
          A_lam ^ (ν * (p - 1) / (lam * p)) * volume.real S ^ ((p - 1) / p) := by
    have h_bd : C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume ≤
        (C_np * (12 * c) ^ p * r ^ (-p)) * (A_lam ^ (ν / lam) * volume.real S) := by
      calc C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume
          = C_np * ((12 * c) ^ p * (r⁻¹) ^ p) * ∫ x in S, u x ^ ν ∂volume := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.2 hr.le)]
        _ = C_np * (12 * c) ^ p * r ^ (-p) * ∫ x in S, u x ^ ν ∂volume := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hr.le, neg_one_mul, ← mul_assoc]
        _ ≤ (C_np * (12 * c) ^ p * r ^ (-p)) * (A_lam ^ (ν / lam) * volume.real S) :=
            mul_le_mul_of_nonneg_left h_jensen1 (by positivity)
    calc (C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume) ^ ((p - 1) / p)
        ≤ ((C_np * (12 * c) ^ p * r ^ (-p)) * (A_lam ^ (ν / lam) * volume.real S)) ^
            ((p - 1) / p) := by
          refine Real.rpow_le_rpow (mul_nonneg (by positivity) (integral_nonneg_of_ae
            (huS_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _))) h_bd (by positivity)
      _ = (C_np * (12 * c) ^ p) ^ ((p - 1) / p) * (r ^ (-p)) ^ ((p - 1) / p) *
            ((A_lam ^ (ν / lam)) ^ ((p - 1) / p) * volume.real S ^ ((p - 1) / p)) := by
          rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _))
              (mul_nonneg (Real.rpow_nonneg hA_nn _) measureReal_nonneg),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
            Real.mul_rpow (Real.rpow_nonneg hA_nn _) measureReal_nonneg]
      _ = (C_np * (12 * c) ^ p) ^ ((p - 1) / p) * r ^ (-(p - 1)) *
            A_lam ^ (ν * (p - 1) / (lam * p)) * volume.real S ^ ((p - 1) / p) := by
          rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hA_nn]
          have he1 : -p * ((p - 1) / p) = -(p - 1) := by field_simp [hp_pos.ne']
          have he2 : ν / lam * ((p - 1) / p) = ν * (p - 1) / (lam * p) := by ring
          rw [he1, he2]; ring
  have h_pow2 :
      (∫ x in S, u x ^ μ ∂volume) ^ (1 / p) ≤
        A_lam ^ (μ / (lam * p)) * volume.real S ^ (1 / p) := by
    calc (∫ x in S, u x ^ μ ∂volume) ^ (1 / p)
        ≤ (A_lam ^ (μ / lam) * volume.real S) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg_of_ae (huS_nn.mono fun _ hx ↦
            Real.rpow_nonneg hx _)) h_jensen2 (by positivity)
      _ = (A_lam ^ (μ / lam)) ^ (1 / p) * volume.real S ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hA_nn _) measureReal_nonneg
      _ = A_lam ^ (μ / (lam * p)) * volume.real S ^ (1 / p) := by
          rw [← Real.rpow_mul hA_nn]
          have he : μ / lam * (1 / p) = μ / (lam * p) := by ring
          rw [he]
  have h_final_int :
      (∫ x in Metric.ball x₀ r, a x ∂volume) ≤
        C * r ^ (-p) * A_lam ^ ((p - 1) / lam) * volume.real (Metric.ball x₀ r) := by
    have hr_comb : r⁻¹ * r ^ (-(p - 1)) = r ^ (-p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      congr 1; ring
    have hA_comb :
        A_lam ^ (ν * (p - 1) / (lam * p)) * A_lam ^ (μ / (lam * p)) = A_lam ^ ((p - 1) / lam) := by
      have hexp : ν * (p - 1) / (lam * p) + μ / (lam * p) = (p - 1) / lam := by
        dsimp only [ν, μ]
        field_simp [hlam_pos.ne', hp_pos.ne']
        ring
      rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · rw [← hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero,
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_add hA_pos, hexp]
    have hV_comb :
        volume.real S ^ ((p - 1) / p) * volume.real S ^ (1 / p) =
          ((2 : ℝ) ^ n - 1) * volume.real (Metric.ball x₀ r) := by
      have h_one : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
      rw [← Real.rpow_add hS_real_pos, h_one, Real.rpow_one, hS_real_eq]
    have h_g_nn : 0 ≤ (∫ x in S, u x ^ μ ∂volume) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg_of_ae (huS_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)) _
    have h_f_bd_nn : 0 ≤ (C_np * (12 * c) ^ p) ^ ((p - 1) / p) * r ^ (-(p - 1)) *
        A_lam ^ (ν * (p - 1) / (lam * p)) * volume.real S ^ ((p - 1) / p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hA_nn _))
        (Real.rpow_nonneg measureReal_nonneg _)
    calc (∫ x in Metric.ball x₀ r, a x ∂volume)
        ≤ ((m : ℝ) * C₂ * (4 * c / r)) *
            (C_np * (12 * c / r) ^ p * ∫ x in S, u x ^ ν ∂volume) ^ ((p - 1) / p) *
            (∫ x in S, u x ^ μ ∂volume) ^ (1 / p) := h_delta0
      _ ≤ ((m : ℝ) * C₂ * (4 * c / r)) *
            ((C_np * (12 * c) ^ p) ^ ((p - 1) / p) * r ^ (-(p - 1)) *
              A_lam ^ (ν * (p - 1) / (lam * p)) * volume.real S ^ ((p - 1) / p)) *
            (A_lam ^ (μ / (lam * p)) * volume.real S ^ (1 / p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_pow1 (by positivity)) h_pow2 h_g_nn
            (mul_nonneg (by positivity) h_f_bd_nn)
      _ = ((m : ℝ) * C₂ * (4 * c)) * (C_np * (12 * c) ^ p) ^ ((p - 1) / p) *
            (r⁻¹ * r ^ (-(p - 1))) *
            (A_lam ^ (ν * (p - 1) / (lam * p)) * A_lam ^ (μ / (lam * p))) *
            (volume.real S ^ ((p - 1) / p) * volume.real S ^ (1 / p)) := by ring
      _ = C * r ^ (-p) * A_lam ^ ((p - 1) / lam) * volume.real (Metric.ball x₀ r) := by
          rw [hr_comb, hA_comb, hV_comb]
          dsimp only [C]; ring
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  calc (∫ x in Metric.ball x₀ r, a x ∂volume) / volume.real (Metric.ball x₀ r)
      ≤ (C * r ^ (-p) * A_lam ^ ((p - 1) / lam) * volume.real (Metric.ball x₀ r)) /
          volume.real (Metric.ball x₀ r) := by gcongr
    _ = C * r ^ (-p) * A_lam ^ ((p - 1) / lam) := mul_div_cancel_right₀ _ hB_real_pos.ne'
    _ ≤ max 1 C * r ^ (-p) * A_lam ^ ((p - 1) / lam) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg hA_nn _)

end IntegralCaccioppoli

end PDE
