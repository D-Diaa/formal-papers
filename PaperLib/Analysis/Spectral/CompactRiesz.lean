/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.AnalyticGramSchmidt
public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import PaperLib.Analysis.OperatorIdeal.DiagonalOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Compact Self-Adjoint Riesz Projections and Isolated Spectral Geometry

Self-adjointness of Riesz circle projections of self-adjoint operators, Hilbert-space orthogonal
projection norm bounds and rank stability under `‖P - P₀‖ < 1`, isolation of nonzero spectral
values of compact operators, finite dimensionality of Riesz ranges away from zero, and full
spectral identification `range (circleRieszProjection K μ R) = eigenspace K μ` for compact
self-adjoint operators `K` on a complex Hilbert space `H`.

## Main declarations

* `ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle`: spectral-cycle certification for
  `circleCycle c R` when `Metric.sphere c R ⊆ resolventSet ℂ T`.
* `ContinuousLinearMap.star_circleRieszProjection_of_isSelfAdjoint`,
  `ContinuousLinearMap.isSelfAdjoint_circleRieszProjection`,
  `ContinuousLinearMap.isStarProjection_circleRieszProjection`,
  `ContinuousLinearMap.circleRieszProjection_eq_starProjection_range`: contour-conjugation proof of
  `star (circleRieszProjection K c R) = circleRieszProjection K (star c) R =
  circleRieszProjection K c R` and orthogonal-projection identification for self-adjoint `K`.
* `ContinuousLinearMap.norm_le_one_of_isStarProjection`,
  `ContinuousLinearMap.norm_eq_one_of_isStarProjection_ne_zero`,
  `ContinuousLinearMap.norm_two_smul_sub_one_le_one_of_isStarProjection`,
  `ContinuousLinearMap.finrank_range_eq_of_isStarProjection_norm_sub_lt`: operator-norm bounds
  and Kato two-projection rank invariance under `‖P - P₀‖ < 1`.
* `IsCompactOperator.exists_circle_isIsolated_of_mem_spectrum_ne_zero`,
  `IsCompactOperator.isIsolatedSpectralPoint_of_mem_spectrum_ne_zero`,
  `IsCompactOperator.finiteDimensional_range_circleRieszProjection`,
  `IsCompactOperator.cluster_spectral_of_isSelfAdjoint_circleRieszProjection`,
  `IsCompactOperator.range_circleRieszProjection_eq_eigenspace_of_isSelfAdjoint`: isolation of
  nonzero eigenvalues, finite dimensionality of Riesz ranges away from zero, self-adjoint cluster
  reduction, and equality `range P = eigenspace K μ` for compact self-adjoint operators.
* Witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℂ (Fin 2)` illustrating compact
  self-adjoint Riesz projections and non-self-adjoint Jordan failure.
-/

public section

noncomputable section

open Complex Filter Metric Set Submodule Topology
open scoped InnerProductSpace Real

namespace ContinuousLinearMap

section SelfAdjointRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Certification that `TauCeti.Contour.circleCycle c R` is a spectral cycle for
`T.toLinearMap.toPMap ⊤` enclosing `spectrum ℂ T ∩ Metric.ball c R`. -/
theorem isSpectralCycle_toPMap_circleCycle {T : E →L[ℂ] E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (_root_.spectrum ℂ T ∩ Metric.ball c R) (TauCeti.Contour.circleCycle c R) := by
  have hcl : Metric.closedBall c R ∩ _root_.spectrum ℂ T =
      _root_.spectrum ℂ T ∩ Metric.ball c R := by
    ext z
    refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
        (_root_.spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
      fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
  have hspec_closed : IsClosed (_root_.spectrum ℂ T) := _root_.spectrum.isClosed T
  have hsdiff : _root_.spectrum ℂ T \ (_root_.spectrum ℂ T ∩ Metric.ball c R) =
      _root_.spectrum ℂ T ∩ (Metric.ball c R)ᶜ := by ext z; simp [and_comm]
  refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall c R).inter_right hspec_closed, ?_,
    fun w hw ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp hw.2), ?_⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
    exact fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ _).mpr (hres hz)
  · rw [ContinuousLinearMap.spectrum_toPMap_top]; exact inter_subset_left
  · rw [ContinuousLinearMap.spectrum_toPMap_top, hsdiff]
    exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
  · intro w hw
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hw
    have hnot : w ∉ Metric.closedBall c R := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))

private def adjointRealCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  let _ : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ (H →L[ℂ] H)
  LinearMap.mkContinuous
    { toFun := star
      map_add' := fun A B ↦ star_add A B
      map_smul' := fun r A ↦ by
        change star (r • A) = r • star A
        rw [← algebraMap_smul ℂ r A, star_smul, Complex.coe_algebraMap]
        simp only [star_def, Complex.conj_ofReal]
        rw [← Complex.coe_algebraMap, algebraMap_smul] }
    1 fun A ↦ by simp [star_eq_adjoint]

private lemma adjointRealCLM_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : adjointRealCLM H T = star T := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma star_resolvent_of_isSelfAdjoint {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ K) :
    star z ∈ _root_.resolventSet ℂ K ∧
      star (_root_.resolvent K z) = _root_.resolvent K (star z) := by
  have hz' : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - K) := hz
  let u := hz'.unit
  have hsu : (algebraMap ℂ (H →L[ℂ] H) (star z) - K) = star (u : H →L[ℂ] H) := by
    rw [IsUnit.unit_spec, star_sub, hK.star_eq]
    simp [Algebra.algebraMap_eq_smul_one, star_smul]
  have hs_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) (star z) - K) := by
    refine ⟨⟨star (u : H →L[ℂ] H),
        star ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H), ?_, ?_⟩, hsu.symm⟩
    · rw [← star_mul, Units.inv_mul, star_one]
    · rw [← star_mul, Units.mul_inv, star_one]
  refine ⟨hs_unit, ?_⟩
  rw [_root_.spectrum.resolvent_eq hz', _root_.spectrum.resolvent_eq hs_unit]
  exact hs_unit.unit.eq_inv_of_mul_eq_one_left
    (by rw [IsUnit.unit_spec, hsu, ← star_mul, Units.inv_mul, star_one])

private lemma continuousOn_resolvent_sphere {K : H →L[ℂ] H} {c : ℂ} {R : ℝ}
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    ContinuousOn (_root_.resolvent K) (Metric.sphere c R) := fun z hz ↦ by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - K) := hres hz
  have hca : ContinuousAt Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - K) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hca
    (((algebraMapCLM ℂ (H →L[ℂ] H)).continuous.sub continuous_const).continuousWithinAt)

/-- Conjugating a circle Riesz projection of a self-adjoint operator reflects the circle center
across the real axis: `star (circleRieszProjection K c R) = circleRieszProjection K (star c) R`. -/
theorem star_circleRieszProjection_of_isSelfAdjoint {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    star (circleRieszProjection K c R) = circleRieszProjection K (star c) R := by
  let _ : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ (H →L[ℂ] H)
  let _ : IsScalarTower ℝ ℂ (H →L[ℂ] H) := RestrictScalars.isScalarTower ℝ ℂ (H →L[ℂ] H)
  have hcont_deriv : Continuous (fun θ : ℝ ↦ deriv (circleMap c R) θ) := by
    simp_rw [deriv_circleMap]
    fun_prop
  have hcont_res : Continuous (fun θ : ℝ ↦ _root_.resolvent K (circleMap c R θ)) :=
    (continuousOn_resolvent_sphere hres).comp_continuous (continuous_circleMap c R) fun θ ↦ by
      simp [abs_of_nonneg hR]
  have hint : IntervalIntegrable
      (fun θ ↦ deriv (circleMap c R) θ • _root_.resolvent K (circleMap c R θ))
      MeasureTheory.volume 0 (2 * π) :=
    (hcont_deriv.smul hcont_res).intervalIntegrable 0 (2 * π)
  have hstar_comm : star (∫ θ in 0..2 * π,
      deriv (circleMap c R) θ • _root_.resolvent K (circleMap c R θ)) =
      ∫ θ in 0..2 * π,
        star (deriv (circleMap c R) θ • _root_.resolvent K (circleMap c R θ)) := by
    rw [← adjointRealCLM_apply]
    exact ((adjointRealCLM H).intervalIntegral_comp_comm hint).symm
  rw [circleRieszProjection_def, circleRieszProjection_def, star_smul,
    circleIntegral, circleIntegral, hstar_comm]
  have hpre : star ((2 * (π : ℂ) * Complex.I)⁻¹) = -(2 * (π : ℂ) * Complex.I)⁻¹ := by
    rw [star_inv₀]
    simp [mul_comm]
  have h_integrand : ∀ θ : ℝ,
      star (deriv (circleMap c R) θ • _root_.resolvent K (circleMap c R θ)) =
        -(deriv (circleMap (star c) R) (-θ) •
          _root_.resolvent K (circleMap (star c) R (-θ))) := by
    intro θ
    have hmem : circleMap c R θ ∈ Metric.sphere c R := by simp [abs_of_nonneg hR]
    have hres_θ := (star_resolvent_of_isSelfAdjoint hK (hres hmem)).2
    have hcm : star (circleMap c R θ) = circleMap (star c) R (-θ) := by
      simp [circleMap, ← Complex.exp_conj]
    have hd : star (deriv (circleMap c R) θ) = -deriv (circleMap (star c) R) (-θ) := by
      rw [deriv_circleMap, deriv_circleMap]
      simp [circleMap, ← Complex.exp_conj]
    rw [star_smul, hres_θ, hcm, hd, neg_smul]
  rw [hpre]
  simp_rw [h_integrand, intervalIntegral.integral_neg, smul_neg, neg_smul, neg_neg]
  congr 1
  rw [intervalIntegral.integral_comp_neg (fun θ ↦
    deriv (circleMap (star c) R) θ • _root_.resolvent K (circleMap (star c) R θ)), neg_zero]
  have hper : Function.Periodic (fun θ ↦
      deriv (circleMap (star c) R) θ • _root_.resolvent K (circleMap (star c) R θ)) (2 * π) := by
    intro θ
    dsimp only
    rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 R θ,
      periodic_circleMap (star c) R θ]
  have hshift := intervalIntegral.integral_comp_add_right (fun θ ↦
    deriv (circleMap (star c) R) θ • _root_.resolvent K (circleMap (star c) R θ)) (2 * π)
      (a := -(2 * π)) (b := 0)
  simp only [neg_add_cancel, zero_add] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  exact (hper θ).symm

/-- **Self-adjointness of circle Riesz projections**: if `K : H →L[ℂ] H` is self-adjoint and
`Metric.sphere c R ⊆ resolventSet ℂ K` (`R > 0`), then `circleRieszProjection K c R` is
self-adjoint (even when `c ∉ ℝ`). -/
theorem isSelfAdjoint_circleRieszProjection {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    IsSelfAdjoint (circleRieszProjection K c R) := by
  change star (circleRieszProjection K c R) = circleRieszProjection K c R
  rw [star_circleRieszProjection_of_isSelfAdjoint hK hR.le hres]
  have hres_star : Metric.sphere (star c) R ⊆ _root_.resolventSet ℂ K := by
    intro z hz
    have hzs : star z ∈ Metric.sphere c R := by
      rw [Metric.mem_sphere, Complex.dist_eq] at hz ⊢
      rw [← Complex.norm_conj (star z - c), ← star_def, star_sub, star_star]
      exact hz
    have h1 := (star_resolvent_of_isSelfAdjoint hK (hres hzs)).1
    rwa [star_star] at h1
  have hspec_eq : _root_.spectrum ℂ K ∩ Metric.ball (star c) R =
      _root_.spectrum ℂ K ∩ Metric.ball c R := by
    ext μ
    simp only [Set.mem_inter_iff, Metric.mem_ball, Complex.dist_eq]
    refine and_congr_right fun hμ ↦ ?_
    have hμ_star : star μ = μ := by
      simpa using Complex.conj_eq_iff_im.mpr (hK.im_eq_zero_of_mem_spectrum hμ)
    have hnorm : ‖μ - star c‖ = ‖μ - c‖ := by
      calc ‖μ - star c‖ = ‖starRingEnd ℂ (μ - star c)‖ := (Complex.norm_conj _).symm
        _ = ‖star (μ - star c)‖ := rfl
        _ = ‖μ - c‖ := by rw [star_sub, star_star, hμ_star]
    rw [hnorm]
  rw [circleRieszProjection_eq_rieszProjection hR.le hres_star,
    circleRieszProjection_eq_rieszProjection hR.le hres]
  have hC1 := isSpectralCycle_toPMap_circleCycle hR hres_star
  rw [hspec_eq] at hC1
  exact LinearPMap.rieszProjection_eq_of_isSpectralCycle hC1
    (isSpectralCycle_toPMap_circleCycle hR hres)

/-- Nonnegative-radius variant of `isSelfAdjoint_circleRieszProjection`. -/
theorem isSelfAdjoint_circleRieszProjection_of_nonneg {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hres : 0 < R → Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    IsSelfAdjoint (circleRieszProjection K c R) := by
  rcases eq_or_lt_of_le hR with rfl | hpos
  · simp
  · exact isSelfAdjoint_circleRieszProjection hK hpos (hres hpos)

/-- For self-adjoint `K` and a circle `sphere c R ⊆ resolventSet ℂ K` (`R > 0`), the circle
Riesz projection `circleRieszProjection K c R` is a star projection (idempotent and
self-adjoint). -/
theorem isStarProjection_circleRieszProjection {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    IsStarProjection (circleRieszProjection K c R) :=
  ⟨circleRieszProjection_mul_self hR hres, isSelfAdjoint_circleRieszProjection hK hR hres⟩

/-- For self-adjoint `K`, `circleRieszProjection K c R` equals the orthogonal projection onto its
closed range. -/
theorem circleRieszProjection_eq_starProjection_range {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) :
    ∃ (_ : (LinearMap.range (circleRieszProjection K c R).toLinearMap).HasOrthogonalProjection),
      circleRieszProjection K c R =
        (LinearMap.range (circleRieszProjection K c R).toLinearMap).starProjection :=
  isStarProjection_iff_eq_starProjection_range.mp
    (isStarProjection_circleRieszProjection hK hR hres)

/-- Every star projection on a complex Hilbert space has operator norm at most `1`. -/
theorem norm_le_one_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) : ‖P‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsymm : (P : H →ₗ[ℂ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint
  have hidem : ∀ y, P (P y) = P y := fun y ↦ by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP.isIdempotentElem y
  have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
    change ⟪(P : H →ₗ[ℂ] H) x, x - P x⟫_ℂ = 0
    rw [hsymm x (x - P x)]
    change ⟪x, P (x - P x)⟫_ℂ = 0
    rw [P.map_sub, hidem x, sub_self, inner_zero_right]
  have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
    have heq : x = P x + (x - P x) := (add_sub_cancel _ _).symm
    conv_lhs => rw [heq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x - P x‖]
  simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A nonzero star projection on a complex Hilbert space has operator norm `1`. -/
theorem norm_eq_one_of_isStarProjection_ne_zero {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (hne : P ≠ 0) : ‖P‖ = 1 := by
  refine le_antisymm (norm_le_one_of_isStarProjection hP) ?_
  have hex : ∃ x, P x ≠ 0 := by
    by_contra! hall
    exact hne (ext hall)
  obtain ⟨x, hx⟩ := hex
  have hidem : P (P x) = P x := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP.isIdempotentElem x
  have hle : ‖P x‖ ≤ ‖P‖ * ‖P x‖ := by
    calc ‖P x‖ = ‖P (P x)‖ := by rw [hidem]
      _ ≤ ‖P‖ * ‖P x‖ := P.le_opNorm (P x)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (norm_pos_iff.mpr hx)

/-- For any star projection `P₀`, the reflection `2 • P₀ - 1` has operator norm at most `1`. -/
theorem norm_two_smul_sub_one_le_one_of_isStarProjection {P₀ : H →L[ℂ] H}
    (hP₀ : IsStarProjection P₀) : ‖(2 : ℂ) • P₀ - 1‖ ≤ 1 := by
  let S : H →L[ℂ] H := (2 : ℂ) • P₀ - 1
  have hP₀_idem : ∀ x, P₀ (P₀ x) = P₀ x := fun x ↦ by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP₀.isIdempotentElem x
  have hS_sq : S * S = 1 := by
    dsimp only [S]
    rw [two_smul, sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add,
      hP₀.isIdempotentElem, one_mul, mul_one]
    abel
  have hS_sa : IsSelfAdjoint S := by
    have h2 : IsSelfAdjoint ((2 : ℂ) • P₀) := by
      simpa [IsSelfAdjoint, star_smul] using congrArg ((2 : ℂ) • ·) hP₀.isSelfAdjoint
    exact h2.sub (IsSelfAdjoint.one (R := H →L[ℂ] H))
  have hsymm := isSelfAdjoint_iff_isSymmetric.mp hS_sa
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖S x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hre : ∀ y : H, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := fun y ↦ by
      simpa [RCLike.re] using (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [← hre, ← hre]
    have hin : ⟪S x, S x⟫_ℂ = ⟪x, x⟫_ℂ := by
      change ⟪(S : H →ₗ[ℂ] H) x, S x⟫_ℂ = ⟪x, x⟫_ℂ
      rw [hsymm]
      have happ : S (S x) = x := by
        simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hS_sq x
      change ⟪x, S (S x)⟫_ℂ = ⟪x, x⟫_ℂ
      rw [happ]
    rw [hin]
  simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

/-- **Hilbert-space Kato two-projection rank invariance**: if `P₀` is a star projection and `P` is
an idempotent satisfying `‖P - P₀‖ < 1`, then `range P` and `range P₀` have the same `finrank`. -/
theorem finrank_range_eq_of_isStarProjection_norm_sub_lt {P P₀ : H →L[ℂ] H}
    (hP : P * P = P) (hP₀ : IsStarProjection P₀) (h : ‖P - P₀‖ < 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) =
      Module.finrank ℂ (LinearMap.range P₀.toLinearMap) := by
  let U : H →L[ℂ] H := P * P₀ + (1 - P) * (1 - P₀)
  have hP₀_sq : P₀ * P₀ = P₀ := hP₀.isIdempotentElem
  have hU_eq : U = 1 - (P₀ - P) * ((2 : ℂ) • P₀ - 1) := by
    dsimp only [U]
    rw [two_smul]
    simp only [mul_sub, sub_mul, mul_add, one_mul, mul_one, hP₀_sq]
    abel
  have hnorm_lt : ‖(P₀ - P) * ((2 : ℂ) • P₀ - 1)‖ < 1 := by
    refine (opNorm_comp_le _ _).trans_lt ?_
    rw [norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_two_smul_sub_one_le_one_of_isStarProjection hP₀)).trans_lt h
  let u : (H →L[ℂ] H)ˣ := Units.oneSub ((P₀ - P) * ((2 : ℂ) • P₀ - 1)) hnorm_lt
  have hu : (u : H →L[ℂ] H) = U := by rw [Units.val_oneSub, hU_eq]
  let V : H →L[ℂ] H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
  have hUV : U * V = 1 := by rw [← hu, Units.mul_inv]
  have hVU : V * U = 1 := by rw [← hu, Units.inv_mul]
  have hPU : P * U = P * P₀ := by
    dsimp only [U]
    have h0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
    have h1 : P * ((1 - P) * (1 - P₀)) = 0 := by rw [← mul_assoc, h0, zero_mul]
    rw [mul_add, ← mul_assoc, hP, h1, add_zero]
  have hUP0 : U * P₀ = P * P₀ := by
    dsimp only [U]
    have h0 : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hP₀_sq, sub_self]
    have h1 : (1 - P) * (1 - P₀) * P₀ = 0 := by rw [mul_assoc, h0, mul_zero]
    rw [add_mul, mul_assoc, hP₀_sq, h1, add_zero]
  have hUP : P * U = U * P₀ := hPU.trans hUP0.symm
  have hVP : P₀ * V = V * P := by
    calc P₀ * V = (V * U) * P₀ * V := by rw [hVU, one_mul]
      _ = V * (U * P₀) * V := by simp only [mul_assoc]
      _ = V * (P * U) * V := by rw [hUP]
      _ = V * P := by simp only [mul_assoc, hUV, mul_one]
  let e : LinearMap.range P₀.toLinearMap ≃ₗ[ℂ] LinearMap.range P.toLinearMap :=
    { toFun := fun x ↦ ⟨U x.1, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨U y, by change (P * U) y = U x.1; rw [hUP, mul_apply_eq_comp]; exact congrArg U hy⟩⟩
      invFun := fun x ↦ ⟨V x.1, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨V y, by change (P₀ * V) y = V x.1; rw [hVP, mul_apply_eq_comp]; exact congrArg V hy⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (U.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (U.map_smul _ _)
      left_inv := fun x ↦ Subtype.ext <| by change (V * U) x.1 = x.1; rw [hVU]; rfl
      right_inv := fun x ↦ Subtype.ext <| by change (U * V) x.1 = x.1; rw [hUV]; rfl }
  exact e.finrank_eq.symm

end SelfAdjointRiesz

end ContinuousLinearMap

namespace IsCompactOperator

section CompactSpectralGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Every nonzero spectral point `μ` of a compact operator `K` is isolated: there exists `R > 0`
such that `Metric.sphere μ R ⊆ resolventSet ℂ K`, `spectrum ℂ K ∩ Metric.ball μ R = {μ}`, and
`0 ∉ Metric.closedBall μ R`. -/
theorem exists_circle_isIsolated_of_mem_spectrum_ne_zero {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {μ : ℂ} (hμ : μ ∈ spectrum ℂ K) (hne : μ ≠ 0) :
    ∃ R > 0, Metric.sphere μ R ⊆ _root_.resolventSet ℂ K ∧
      spectrum ℂ K ∩ Metric.ball μ R = {μ} ∧ (0 : ℂ) ∉ Metric.closedBall μ R := by
  let S : Set ℂ := {ν : ℂ | ν ∈ spectrum ℂ K ∧ ‖μ‖ / 2 ≤ ‖ν‖}
  have hS : S.Finite := hK.finite_spectrum_norm_ge (half_pos (norm_pos_iff.mpr hne))
  have hopen1 : IsOpen {ν : ℂ | ‖μ‖ / 2 < ‖ν‖} := isOpen_lt continuous_const continuous_norm
  have hopen2 : IsOpen (S \ {μ})ᶜ := (hS.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hμ_mem : μ ∈ {ν : ℂ | ‖μ‖ / 2 < ‖ν‖} ∩ (S \ {μ})ᶜ :=
    ⟨half_lt_self (norm_pos_iff.mpr hne), by simp⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hopen1.inter hopen2) μ hμ_mem
  refine ⟨r / 2, half_pos hr_pos, fun z hz ↦ ?_, ?_, ?_⟩
  · by_contra hmem
    have hsp : z ∈ spectrum ℂ K := hmem
    have hzb : z ∈ Metric.ball μ r :=
      Metric.mem_ball.mpr (by rw [Metric.mem_sphere] at hz; linarith)
    have hzd := hr_sub hzb
    have hzne : z ≠ μ := fun h ↦ by
      rw [h, Metric.mem_sphere, dist_self] at hz
      linarith [half_pos hr_pos]
    exact hzd.2 ⟨⟨hsp, hzd.1.le⟩, hzne⟩
  · refine Set.Subset.antisymm (fun z ⟨hzs, hzb⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨hμ, Metric.mem_ball_self (half_pos hr_pos)⟩)
    have hzd := hr_sub (Metric.ball_subset_ball (half_lt_self hr_pos).le hzb)
    by_contra hzne
    exact hzd.2 ⟨⟨hzs, hzd.1.le⟩, hzne⟩
  · intro hcb
    have hzb := Metric.closedBall_subset_ball (half_lt_self hr_pos) hcb
    have hzd := (hr_sub hzb).1
    simp only [Set.mem_ofPred_eq, norm_zero] at hzd
    linarith [norm_nonneg μ]

/-- Every nonzero spectral point of a compact operator is an isolated spectral point of
`K.toLinearMap.toPMap ⊤`. -/
theorem isIsolatedSpectralPoint_of_mem_spectrum_ne_zero {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {μ : ℂ} (hμ : μ ∈ spectrum ℂ K) (hne : μ ≠ 0) :
    (K.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  obtain ⟨R, hR, _, hiso, _⟩ := hK.exists_circle_isIsolated_of_mem_spectrum_ne_zero hμ hne
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  refine ⟨R, hR, ?_⟩
  rw [ContinuousLinearMap.spectrum_toPMap_top, Set.inter_comm, hiso]

/-- For a compact operator `K` and any circle `sphere c R ⊆ resolventSet ℂ K` not enclosing `0`
(`0 ∉ ball c R`), the range of `circleRieszProjection K c R` is finite-dimensional. -/
theorem finiteDimensional_range_circleRieszProjection {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) (h0 : (0 : ℂ) ∉ Metric.ball c R) :
    FiniteDimensional ℂ
      (LinearMap.range (ContinuousLinearMap.circleRieszProjection K c R).toLinearMap) := by
  let hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR hres
  let P := (K.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle c R)
  let M := LinearMap.range P.toLinearMap
  have hM_eq :
      LinearMap.range (ContinuousLinearMap.circleRieszProjection K c R).toLinearMap = M := by
    rw [ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres]
  rw [hM_eq]
  have hclosed : IsClosed (M : Set E) := LinearPMap.isClosed_range_rieszProjection hC
  have : CompleteSpace M := hclosed.completeSpace_coe
  let K_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have hspec_M : spectrum ℂ K_M = spectrum ℂ K ∩ Metric.ball c R := by
    simpa [K_M] using (ContinuousLinearMap.spectrum_toPMap_top K_M).symm.trans
      (LinearPMap.spectrum_toPMap_spectralPartOnRange hC)
  have h0_res : (0 : ℂ) ∈ _root_.resolventSet ℂ K_M := by
    rw [resolventSet, Set.mem_ofPred_eq, ← spectrum.notMem_iff, hspec_M]
    exact fun h ↦ h0 h.2
  have hunit : IsUnit K_M := by
    simpa [resolventSet, sub_zero] using h0_res.neg
  have hK_inv : ∀ v ∈ M, K v ∈ M := fun v hv ↦ by
    have hval : K v = (LinearPMap.spectralPartOnRange hC ⟨v, hv⟩ : E) :=
      (LinearPMap.coe_spectralPartOnRange_apply hC ⟨v, hv⟩).symm
    exact hval ▸ (LinearPMap.spectralPartOnRange hC ⟨v, hv⟩).2
  have hKM_compact : IsCompactOperator (K_M : M →ₗ[ℂ] M) := by
    have hrest : K_M.toLinearMap = K.toLinearMap.restrict hK_inv := by
      ext v
      exact LinearPMap.coe_spectralPartOnRange_apply hC v
    rw [hrest]
    exact hK.restrict' hK_inv
  have hid_compact : IsCompactOperator (id : M → M) := by
    have hid_eq : (LinearMap.id : M →ₗ[ℂ] M) =
        K_M.toLinearMap.comp ((hunit.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M).toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.id_coe, id_eq, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact (DFunLike.congr_fun hunit.mul_val_inv v).symm
    change IsCompactOperator (LinearMap.id : M →ₗ[ℂ] M)
    rw [hid_eq]
    exact hKM_compact.comp_clm _
  exact FiniteDimensional.of_isCompactOperator_id hid_compact

end CompactSpectralGeometry

section CompactSelfAdjointGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Compact self-adjoint spectral cluster reduction**: on the finite-dimensional Riesz subspace
`M = range (circleRieszProjection K c R)` away from `0` (`0 ∉ Metric.ball c R`), the restricted
operator `K_M := spectralPartOnRange hC` is self-adjoint, has `spectrum ℂ K_M = spectrum ℂ K ∩
ball c R`, and preserves all eigenspaces and geometric multiplicities inside `ball c R`. -/
theorem cluster_spectral_of_isSelfAdjoint_circleRieszProjection {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hKsa : IsSelfAdjoint K) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ K) (h0 : (0 : ℂ) ∉ Metric.ball c R) :
    let hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR hres
    let P := ContinuousLinearMap.circleRieszProjection K c R
    let M := LinearMap.range P.toLinearMap
    let K_M : _ →L[ℂ] _ := LinearPMap.spectralPartOnRange hC
    let _ : CompleteSpace
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection
          (TauCeti.Contour.circleCycle c R)).toLinearMap) :=
      (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
    IsStarProjection P ∧ P * K = K * P ∧ FiniteDimensional ℂ M ∧ IsSelfAdjoint K_M ∧
      spectrum ℂ K_M = spectrum ℂ K ∩ Metric.ball c R ∧
      (∀ ν ∈ Metric.ball c R,
        Module.End.eigenspace K.toLinearMap ν =
          (Module.End.eigenspace K_M.toLinearMap ν).map
            (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection
              (TauCeti.Contour.circleCycle c R)).toLinearMap).subtype) ∧
      (∀ ν ∈ Metric.ball c R,
        Module.finrank ℂ (Module.End.eigenspace K.toLinearMap ν) =
          Module.finrank ℂ (Module.End.eigenspace K_M.toLinearMap ν)) := by
  intro hC P M K_M _
  have hstar : IsStarProjection P :=
    ContinuousLinearMap.isStarProjection_circleRieszProjection hKsa hR hres
  have hcomm : P * K = K * P := ContinuousLinearMap.circleRieszProjection_mul_comm hR hres
  have hfin : FiniteDimensional ℂ M := hK.finiteDimensional_range_circleRieszProjection hR hres h0
  have hsymm : (K : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hKsa
  have hKM_sa : IsSelfAdjoint K_M := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(K_M x : H), (y : H)⟫_ℂ = ⟪(x : H), (K_M y : H)⟫_ℂ
    rw [LinearPMap.coe_spectralPartOnRange_apply, LinearPMap.coe_spectralPartOnRange_apply]
    exact hsymm (x : H) (y : H)
  have hspec_eq : spectrum ℂ K_M = spectrum ℂ K ∩ Metric.ball c R := by
    simpa [K_M] using (ContinuousLinearMap.spectrum_toPMap_top K_M).symm.trans
      (LinearPMap.spectrum_toPMap_spectralPartOnRange hC)
  have heig : ∀ ν ∈ Metric.ball c R,
      Module.End.eigenspace K.toLinearMap ν =
        (Module.End.eigenspace K_M.toLinearMap ν).map
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection
            (TauCeti.Contour.circleCycle c R)).toLinearMap).subtype := by
    intro ν hν
    ext x
    simp only [Module.End.mem_eigenspace_iff, Submodule.mem_map, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      let Q := (K.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle c R)
      let N := LinearMap.ker Q.toLinearMap
      have hQx : x - Q x ∈ N := by
        change Q (x - Q x) = 0
        rw [Q.map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
      let K_N := LinearPMap.spectralPartOnKer hC.isIn_resolventSet
      let y : K_N.domain := ⟨⟨x - Q x, hQx⟩, (LinearPMap.mem_spectralPartOnKer_domain _).2 trivial⟩
      have hKy : K_N y = ν • (y : N) := Subtype.ext <| by
        change ((K_N y : N) : H) = ν • (x - Q x)
        rw [LinearPMap.coe_spectralPartOnKer_apply]
        have hPQ : Q = P := (ContinuousLinearMap.circleRieszProjection_eq_rieszProjection
          hR.le hres).symm
        have hQK : Q (K x) = K (Q x) := by
          rw [hPQ]
          simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
        change K (x - Q x) = ν • (x - Q x)
        rw [K.map_sub, hx, ← hQK, hx, map_smul, smul_sub]
      have hν_res : ν ∈ K_N.resolventSet := by
        by_contra hnot
        have hsp : ν ∈ K_N.spectrum := (K_N.mem_spectrum_iff ν).mpr hnot
        rw [LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]
          at hsp
        exact hsp.2 ⟨hsp.1, hν⟩
      have hy0 : (y : N) = 0 := by
        have hsub : ν • (y : N) - K_N y = 0 := by rw [hKy, sub_self]
        have hres0 := congrArg (K_N.resolvent ν) hsub
        rw [LinearPMap.resolvent_smul_sub_apply hν_res y, map_zero] at hres0
        exact hres0
      have hxQ : x ∈ LinearMap.range Q.toLinearMap := ⟨x, by
        have h0' : x - Q x = 0 := congrArg (fun u : N ↦ (u : H)) hy0
        exact (sub_eq_zero.mp h0').symm⟩
      refine ⟨⟨x, hxQ⟩, Subtype.ext ?_, rfl⟩
      change (K_M ⟨x, hxQ⟩ : H) = ν • x
      rw [LinearPMap.coe_spectralPartOnRange_apply]
      exact hx
    · rintro ⟨w, hKw, rfl⟩
      have h1 : (K_M w : H) = (ν • w : H) := congrArg Subtype.val hKw
      rwa [LinearPMap.coe_spectralPartOnRange_apply] at h1
  have hfin_eq : ∀ ν ∈ Metric.ball c R,
      Module.finrank ℂ (Module.End.eigenspace K.toLinearMap ν) =
        Module.finrank ℂ (Module.End.eigenspace K_M.toLinearMap ν) := fun ν hν ↦ by
    rw [heig ν hν]
    exact (Submodule.equivMapOfInjective _ Subtype.coe_injective _).symm.finrank_eq
  exact ⟨hstar, hcomm, hfin, hKM_sa, hspec_eq, heig, hfin_eq⟩

/-- **Isolated nonzero eigenvalue of a compact self-adjoint operator**: for compact self-adjoint
`K`, any isolated nonzero spectral value `μ ∈ spectrum ℂ K` is real (`μ.im = 0`), its circle Riesz
projection `P = circleRieszProjection K μ R` is a finite-rank orthogonal projection onto
`Module.End.eigenspace K.toLinearMap μ`, and `K` acts on `range P` strictly as `μ • id` (zero
nilpotent part). -/
theorem range_circleRieszProjection_eq_eigenspace_of_isSelfAdjoint {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hKsa : IsSelfAdjoint K) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ K) (hne : μ ≠ 0) {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere μ R ⊆ _root_.resolventSet ℂ K)
    (hiso : spectrum ℂ K ∩ Metric.ball μ R = {μ}) :
    let P := ContinuousLinearMap.circleRieszProjection K μ R
    μ.im = 0 ∧ IsStarProjection P ∧ P * K = K * P ∧
      FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      LinearMap.range P.toLinearMap = Module.End.eigenspace K.toLinearMap μ ∧
      0 < Module.finrank ℂ (LinearMap.range P.toLinearMap) ∧
      ∀ x ∈ LinearMap.range P.toLinearMap, K x = μ • x := by
  intro P
  have him : μ.im = 0 := hKsa.im_eq_zero_of_mem_spectrum hμ
  have hstar : IsStarProjection P :=
    ContinuousLinearMap.isStarProjection_circleRieszProjection hKsa hR hres
  have hcomm : P * K = K * P := ContinuousLinearMap.circleRieszProjection_mul_comm hR hres
  let hC := ContinuousLinearMap.isSpectralCycle_toPMap_circleCycle hR hres
  let M0 := LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection
    (TauCeti.Contour.circleCycle μ R)).toLinearMap
  have hM_eq : LinearMap.range P.toLinearMap = M0 := by
    dsimp only [P, M0]
    rw [ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres]
  have hclosed : IsClosed (M0 : Set H) := LinearPMap.isClosed_range_rieszProjection hC
  have : CompleteSpace M0 := hclosed.completeSpace_coe
  let K_M : M0 →L[ℂ] M0 := LinearPMap.spectralPartOnRange hC
  have hspec_M : spectrum ℂ K_M = {μ} := by
    have hs : spectrum ℂ K_M = spectrum ℂ K ∩ Metric.ball μ R := by
      simpa [K_M] using (ContinuousLinearMap.spectrum_toPMap_top K_M).symm.trans
        (LinearPMap.spectrum_toPMap_spectralPartOnRange hC)
    rwa [hiso] at hs
  have h0_res : (0 : ℂ) ∈ _root_.resolventSet ℂ K_M := by
    rw [resolventSet, Set.mem_ofPred_eq, ← spectrum.notMem_iff, hspec_M]
    exact ne_comm.mp hne
  have hunit : IsUnit K_M := by simpa [resolventSet, sub_zero] using h0_res.neg
  have hK_inv : ∀ v ∈ M0, K v ∈ M0 := fun v hv ↦ by
    have hval : K v = (LinearPMap.spectralPartOnRange hC ⟨v, hv⟩ : H) :=
      (LinearPMap.coe_spectralPartOnRange_apply hC ⟨v, hv⟩).symm
    exact hval ▸ (LinearPMap.spectralPartOnRange hC ⟨v, hv⟩).2
  have hKM_compact : IsCompactOperator (K_M : M0 →ₗ[ℂ] M0) := by
    have hrest : K_M.toLinearMap = K.toLinearMap.restrict hK_inv := by
      ext v
      exact LinearPMap.coe_spectralPartOnRange_apply hC v
    rw [hrest]
    exact hK.restrict' hK_inv
  have hfin0 : FiniteDimensional ℂ M0 := by
    refine FiniteDimensional.of_isCompactOperator_id (E := M0) ?_
    have hid_eq : (LinearMap.id : M0 →ₗ[ℂ] M0) =
        K_M.toLinearMap.comp ((hunit.unit⁻¹ : (M0 →L[ℂ] M0)ˣ) : M0 →L[ℂ] M0).toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.id_coe, id_eq, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact (DFunLike.congr_fun hunit.mul_val_inv v).symm
    change IsCompactOperator (LinearMap.id : M0 →ₗ[ℂ] M0)
    rw [hid_eq]
    exact hKM_compact.comp_clm _
  have hfin : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) := hM_eq ▸ hfin0
  have hsymm : (K : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hKsa
  have hKM_sa : IsSelfAdjoint K_M := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(K_M x : H), (y : H)⟫_ℂ = ⟪(x : H), (K_M y : H)⟫_ℂ
    rw [LinearPMap.coe_spectralPartOnRange_apply, LinearPMap.coe_spectralPartOnRange_apply]
    exact hsymm (x : H) (y : H)
  have hshift_sa : IsSelfAdjoint (K_M - μ • (1 : M0 →L[ℂ] M0)) := by
    have hμ_sa : IsSelfAdjoint (μ • (1 : M0 →L[ℂ] M0)) := by
      have hst : star μ = μ := by
        simpa [star_def] using Complex.conj_eq_iff_im.mpr him
      simp [IsSelfAdjoint, star_smul, hst]
    exact hKM_sa.sub hμ_sa
  have hshift_spec : spectrum ℂ (K_M - μ • (1 : M0 →L[ℂ] M0)) ⊆ {0} := by
    intro ν hν
    by_contra hν0
    rw [Set.mem_singleton_iff] at hν0
    have hmem_KM : ν + μ ∈ spectrum ℂ K_M := by
      rw [spectrum.mem_iff] at hν ⊢
      intro hu
      apply hν
      have heq : algebraMap ℂ (M0 →L[ℂ] M0) ν - (K_M - μ • 1) =
          algebraMap ℂ (M0 →L[ℂ] M0) (ν + μ) - K_M := by
        rw [map_add, Algebra.algebraMap_eq_smul_one]
        abel
      rwa [heq]
    rw [hspec_M, Set.mem_singleton_iff] at hmem_KM
    exact hν0 (add_eq_right.mp hmem_KM)
  have hrad0 : spectralRadius ℂ (K_M - μ • (1 : M0 →L[ℂ] M0)) = 0 := by
    rw [spectralRadius]
    refine ENNReal.iSup_eq_zero.mpr fun ν ↦ ENNReal.iSup_eq_zero.mpr fun hν ↦ ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hν
    rcases hν with hν' | h0
    · have hs := hshift_spec hν'
      rw [Set.mem_singleton_iff] at hs
      simp [hs]
    · rw [Set.mem_singleton_iff] at h0
      simp [h0]
  have hKM_eq : K_M = μ • (1 : M0 →L[ℂ] M0) := by
    have hnn : ‖K_M - μ • (1 : M0 →L[ℂ] M0)‖₊ = 0 := by
      rw [← ENNReal.coe_eq_zero, ← hshift_sa.spectralRadius_eq_nnNorm, hrad0]
    exact sub_eq_zero.mp (norm_eq_zero.mp (congrArg NNReal.toReal hnn))
  have hact : ∀ x ∈ LinearMap.range P.toLinearMap, K x = μ • x := by
    intro x hx
    rw [hM_eq] at hx
    have h1 := congrArg (fun f : M0 →L[ℂ] M0 ↦ (f ⟨x, hx⟩ : H)) hKM_eq
    rw [LinearPMap.coe_spectralPartOnRange_apply] at h1
    simpa using h1
  have heig_eq : LinearMap.range P.toLinearMap = Module.End.eigenspace K.toLinearMap μ := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [Module.End.mem_eigenspace_iff]
      exact hact x hx
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hiso_pt : (K.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
        rw [LinearPMap.isIsolatedSpectralPoint_iff]
        exact ⟨R, hR, by rw [ContinuousLinearMap.spectrum_toPMap_top, Set.inter_comm, hiso]⟩
      have hC_iso : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ}
          (TauCeti.Contour.circleCycle μ R) := by
        simpa [ContinuousLinearMap.spectrum_toPMap_top, hiso] using hC
      have hmem := LinearPMap.eigenspace_subset_range_pointRieszProjection hiso_pt
        (x := ⟨x, trivial⟩) hx
      rw [LinearPMap.pointRieszProjection_eq_rieszProjection hiso_pt hC_iso] at hmem
      rwa [hM_eq]
  have hpos_dim : 0 < Module.finrank ℂ (LinearMap.range P.toLinearMap) := by
    rw [hM_eq]
    have hnt : Nontrivial M0 := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have : spectrum ℂ K_M = ∅ := by simp
      rw [hspec_M] at this
      exact Set.singleton_ne_empty μ this
    exact Module.finrank_pos
  exact ⟨him, hstar, hcomm, hfin, heig_eq, hpos_dim, hact⟩

end CompactSelfAdjointGeometry

end IsCompactOperator

section Witnesses

open PaperLib.OperatorTheory

private lemma isSelfAdjoint_recip_diagOp :
    let w : ℕ → ℂ := fun n ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)
    have hw : Tendsto w atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    let K := diagOp w (memℓp_infty_of_tendsto_zero hw)
    IsCompactOperator K ∧ IsSelfAdjoint K ∧ (1 : ℂ) ∈ spectrum ℂ K ∧
      Metric.sphere (1 : ℂ) (1 / 3 : ℝ) ⊆ _root_.resolventSet ℂ K ∧
      spectrum ℂ K ∩ Metric.ball (1 : ℂ) (1 / 3 : ℝ) = {1} ∧
      LinearMap.range
          (ContinuousLinearMap.circleRieszProjection K 1 (1 / 3 : ℝ)).toLinearMap =
        Module.End.eigenspace K.toLinearMap 1 ∧
      Module.finrank ℂ (LinearMap.range
        (ContinuousLinearMap.circleRieszProjection K 1 (1 / 3 : ℝ)).toLinearMap) = 1 := by
  intro w hw K
  have hK : IsCompactOperator K := isCompactOperator_diagOp_of_tendsto_zero hw
  have hKsa : IsSelfAdjoint K := isSelfAdjoint_diagOp_ofReal (memℓp_infty_of_tendsto_zero hw)
  have hspec : spectrum ℂ K = insert 0 (Set.range w) :=
    spectrum_diagOp_of_tendsto_zero hw
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ K := by
    rw [hspec]
    refine Or.inr ⟨0, ?_⟩
    simp [w]
  have hdist : ∀ n : ℕ, n ≠ 0 → ‖w n - 1‖ ≥ 1 / 2 := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hsub : w n - 1 = (((1 / (n + 1 : ℝ) - 1 : ℝ)) : ℂ) := by
      simp [w]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by
      have : (1 / (n + 1 : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith)]
    have : (1 / (n + 1 : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hres : Metric.sphere (1 : ℂ) (1 / 3 : ℝ) ⊆ _root_.resolventSet ℂ K := by
    intro z hz
    rw [resolventSet, Set.mem_ofPred_eq, ← spectrum.notMem_iff, hspec]
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    rintro (rfl | ⟨n, rfl⟩)
    · norm_num at hz
    · by_cases hn : n = 0
      · subst hn; simp [w] at hz
      · have hd := hdist n hn
        have hz' : ‖w n - 1‖ = 1 / 3 := hz
        linarith
  have hiso : spectrum ℂ K ∩ Metric.ball (1 : ℂ) (1 / 3 : ℝ) = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨h1_mem, by norm_num⟩)
    rintro z ⟨hzs, hzb⟩
    rw [hspec] at hzs
    rw [Metric.mem_ball, Complex.dist_eq] at hzb
    rcases hzs with rfl | ⟨n, rfl⟩
    · norm_num at hzb
    · by_cases hn : n = 0
      · subst hn; simp [w]
      · exfalso; linarith [hdist n hn]
  have hgeom := hK.range_circleRieszProjection_eq_eigenspace_of_isSelfAdjoint hKsa h1_mem
    one_ne_zero (by norm_num : (0 : ℝ) < 1 / 3) hres hiso
  have heig1 : Module.End.eigenspace K.toLinearMap 1 = Submodule.span ℂ {stdBasisVec 0} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [one_smul] at hx
      have hcoord : ∀ n : ℕ, n ≠ 0 → x n = 0 := fun n hn ↦ by
        have hxn : K x n = x n := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u n) hx
        rw [diagOp_apply] at hxn
        have hne1 : w n - 1 ≠ 0 := by
          intro h0
          have := hdist n hn
          rw [h0, norm_zero] at this
          norm_num at this
        have hmul0 : (w n - 1) * x n = 0 := by linear_combination hxn
        exact (mul_eq_zero.mp hmul0).resolve_left hne1
      have hx_eq : x = x 0 • stdBasisVec 0 := by
        ext n
        by_cases hn : n = 0
        · subst hn; simp [stdBasisVec_apply_self]
        · simp [hcoord n hn, stdBasisVec_apply_ne hn]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rintro _ rfl
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      change K (stdBasisVec 0) = (1 : ℂ) • stdBasisVec 0
      rw [diagOp_stdBasisVec, one_smul]
      simp [w]
  have hfin1 : Module.finrank ℂ (LinearMap.range
      (ContinuousLinearMap.circleRieszProjection K 1 (1 / 3 : ℝ)).toLinearMap) = 1 := by
    rw [hgeom.2.2.2.2.1, heig1]
    exact finrank_span_singleton (stdBasisVec_ne_zero 0)
  exact ⟨hK, hKsa, h1_mem, hres, hiso, hgeom.2.2.2.2.1, hfin1⟩

/-- **Positive infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2`**: the compact self-adjoint
diagonal operator `K = diagOp (1 / (n + 1))` has isolated eigenvalue `1` of multiplicity `1`, with
`range (circleRieszProjection K 1 (1/3)) = eigenspace K 1`. -/
theorem compact_selfAdjoint_riesz_l2_witness :
    ∃ (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      IsCompactOperator K ∧ IsSelfAdjoint K ∧ (1 : ℂ) ∈ spectrum ℂ K ∧
      Metric.sphere (1 : ℂ) (1 / 3 : ℝ) ⊆ _root_.resolventSet ℂ K ∧
      spectrum ℂ K ∩ Metric.ball (1 : ℂ) (1 / 3 : ℝ) = {1} ∧
      LinearMap.range
          (ContinuousLinearMap.circleRieszProjection K 1 (1 / 3 : ℝ)).toLinearMap =
        Module.End.eigenspace K.toLinearMap 1 ∧
      Module.finrank ℂ (LinearMap.range
        (ContinuousLinearMap.circleRieszProjection K 1 (1 / 3 : ℝ)).toLinearMap) = 1 :=
  ⟨_, isSelfAdjoint_recip_diagOp⟩

/-- **Sharpness witness (non-self-adjoint compact Jordan block)**: on `EuclideanSpace ℂ (Fin 2)`,
the upper-triangular Jordan operator `K = Matrix.toEuclideanCLM !![1, 1; 0, 1]` is compact with
isolated spectral point `1 ∈ spectrum ℂ K`, yet `IsSelfAdjoint K` fails and
`range (circleRieszProjection K 1 (1/2)) ≠ eigenspace K 1` (the Riesz range has dimension `2`,
whereas the eigenspace has dimension `1`). -/
theorem compact_nonSelfAdjoint_jordan_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A
    IsCompactOperator K ∧ ¬ IsSelfAdjoint K ∧ (1 : ℂ) ∈ spectrum ℂ K ∧
      Metric.sphere (1 : ℂ) (1 / 2 : ℝ) ⊆ _root_.resolventSet ℂ K ∧
      spectrum ℂ K ∩ Metric.ball (1 : ℂ) (1 / 2 : ℝ) = {1} ∧
      LinearMap.range
          (ContinuousLinearMap.circleRieszProjection K 1 (1 / 2 : ℝ)).toLinearMap ≠
        Module.End.eigenspace K.toLinearMap 1 := by
  intro A K
  have hK : IsCompactOperator K := isCompactOperator_of_locallyCompactSpace_dom K
  have hnot_sa : ¬ IsSelfAdjoint K := by
    intro hsa
    have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have h01 := hsymm (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
    simp only [K, A, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, PiLp.inner_apply, RCLike.inner_apply,
      Fin.sum_univ_two, Fin.isValue] at h01
    have hL : (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis !![1, 1; 0, 1] !₂[1, 0]) = !₂[1, 0] := by
      ext i; fin_cases i <;>
        simp [Matrix.toLin_apply, Matrix.mulVec, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
    have hR : (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis !![1, 1; 0, 1] !₂[0, 1]) = !₂[1, 1] := by
      ext i; fin_cases i <;>
        simp [Matrix.toLin_apply, Matrix.mulVec, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
    rw [hL, hR] at h01
    norm_num at h01
  have hK_eval : ∀ v : EuclideanSpace ℂ (Fin 2),
      K v = WithLp.toLp 2 ![v 0 + v 1, v 1] := fun v ↦ by
    ext i
    rw [show K v = A.toEuclideanLin v from by
      simpa [K] using congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v)
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (n := Fin 2) (𝕜 := ℂ) A)]
    fin_cases i <;>
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have heig_sub : ∀ μ : ℂ, μ ∈ _root_.spectrum ℂ K ↔ μ = 1 := by
    intro μ
    have hspec_iff : μ ∈ _root_.spectrum ℂ K ↔ Module.End.HasEigenvalue K.toLinearMap μ := by
      have hsub : _root_.spectrum ℂ K = _root_.spectrum ℂ K.toLinearMap := by
        ext z
        simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
        rfl
      rw [hsub, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    rw [hspec_iff, Module.End.hasEigenvalue_iff]
    constructor
    · intro hne
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hKv := hK_eval v
      change K v = μ • v at hv_mem
      rw [hKv] at hv_mem
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hv_mem
      have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) hv_mem
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.smul_apply, smul_eq_mul] at h0 h1
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hz ↦ hv_ne (by ext i; fin_cases i <;> simp [hz, hv1])
        rw [hv1, add_zero] at h0
        have heq : μ * v 0 = 1 * v 0 := by linear_combination -h0
        exact mul_right_cancel₀ hv0 heq
      · have heq : μ * v 1 = 1 * v 1 := by linear_combination -h1
        exact mul_right_cancel₀ hv1 heq
    · rintro rfl
      intro hbot
      have hmem : WithLp.toLp 2 ![1, 0] ∈ Module.End.eigenspace K.toLinearMap 1 := by
        rw [Module.End.mem_eigenspace_iff]
        change K (WithLp.toLp 2 ![1, 0]) = (1 : ℂ) • WithLp.toLp 2 ![1, 0]
        rw [hK_eval]
        ext i; fin_cases i <;> simp
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hmem
      simp at h0
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ K := (heig_sub 1).mpr rfl
  have hres : Metric.sphere (1 : ℂ) (1 / 2 : ℝ) ⊆ _root_.resolventSet ℂ K := by
    intro z hz
    rw [resolventSet, Set.mem_ofPred_eq, ← spectrum.notMem_iff, heig_sub]
    rintro rfl
    rw [Metric.mem_sphere, dist_self] at hz
    norm_num at hz
  have hiso : spectrum ℂ K ∩ Metric.ball (1 : ℂ) (1 / 2 : ℝ) = {1} := by
    ext z
    simp only [Set.mem_inter_iff, heig_sub, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl; norm_num
  have heig1 : Module.End.eigenspace K.toLinearMap 1 =
      Submodule.span ℂ {WithLp.toLp 2 ![1, 0]} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      change K v = (1 : ℂ) • v at hv
      rw [hK_eval v, one_smul] at hv
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hv
      simp only [Matrix.cons_val_zero] at h0
      have hv1 : v 1 = 0 := by linear_combination h0
      have hv_eq : v = v 0 • WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> simp [hv1]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rintro _ rfl
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      change K (WithLp.toLp 2 ![1, 0]) = (1 : ℂ) • WithLp.toLp 2 ![1, 0]
      rw [hK_eval]
      ext i; fin_cases i <;> simp
  have hfin_eig : Module.finrank ℂ (Module.End.eigenspace K.toLinearMap 1) = 1 := by
    rw [heig1]
    exact finrank_span_singleton (fun h0 ↦ by
      simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0)
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [A, Matrix.charmatrix, sq]
  have hfin_riesz : Module.finrank ℂ (LinearMap.range
      (ContinuousLinearMap.circleRieszProjection K 1 (1 / 2 : ℝ)).toLinearMap) = 2 := by
    classical
    rw [Matrix.finrank_range_circleRieszProjection_eq_card_roots A
      (by norm_num : (0 : ℝ) < 1 / 2) hres, hchar, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C]
    rw [Multiset.filter_eq_self.mpr (fun x hx ↦ ?_)]
    · simp
    · simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hx
      rw [hx.2]
      exact Metric.mem_ball_self (by norm_num)
  have hneq : LinearMap.range
      (ContinuousLinearMap.circleRieszProjection K 1 (1 / 2 : ℝ)).toLinearMap ≠
      Module.End.eigenspace K.toLinearMap 1 := by
    intro heq
    have h2 : (2 : ℕ) = 1 := by rw [← hfin_riesz, heq, hfin_eig]
    omega
  exact ⟨hK, hnot_sa, h1_mem, hres, hiso, hneq⟩

end Witnesses

end
