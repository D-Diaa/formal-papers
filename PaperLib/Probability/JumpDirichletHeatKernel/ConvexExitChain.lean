module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex Exit-Time Discrete Chain Bounds

Discrete-time chain bounds for isotropic $\alpha$-stable and Brownian exit processes on open convex
domains $D \subseteq B(0, B)$ in $\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 2]$): supporting
half-spaces via geometric Hahn–Banach, uniform one-dimensional projected tail lower bounds via
Bochner subordination, the symmetric Sparre Andersen fluctuation bound, Chapman–Kolmogorov time
coarsening, and uniform ball geometric decay.

## Main declarations

* `ProbabilityTheory.IsIsotropicStableExitProcess.exists_convex_chain_bounds`: uniform dyadic
  half-space survival decay ($\lesssim \delta_D(y)^{\alpha / 2} t^{-1/2}$) and geometric
  large-time ball decay for `multiTimeChainIntegral`.

## Source correspondence

* Helper module for `ProbabilityTheory.kulczyckiSiudeja_convex_exitMomentBound` in
  `PaperLib/Probability/JumpDirichletHeatKernel/StableExitTime.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Geometric Hahn–Banach Supporting Half-Space and Householder Isometry -/

section GeometryAndIsometry

private lemma compl_nonempty_of_subset_ball {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hsub : D ⊆ Metric.ball 0 B) : Dᶜ.Nonempty := by
  let v : EuclideanSpace ℝ (Fin d) := B • EuclideanSpace.single ⟨0, hd⟩ 1
  refine ⟨v, fun hvD ↦ ?_⟩
  have hlt : ‖v‖ < B := by simpa only [Metric.mem_ball, dist_zero_right] using hsub hvD
  have hnorm : ‖v‖ = B := by
    simp [v, norm_smul, Real.norm_of_nonneg hB.le]
  linarith

private lemma exists_supporting_halfspace_convex {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hsub : D ⊆ Metric.ball 0 B)
    (hconv : Convex ℝ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∃ Q ν : EuclideanSpace ℝ (Fin d),
      ‖ν‖ = 1 ∧ (∀ y ∈ D, 0 < ⟪y - Q, ν⟫) ∧
      ⟪x - Q, ν⟫ = boundaryDist D x := by
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_subset_ball hd hB hsub
  obtain ⟨Q, hQ_compl, hQ_dist⟩ := hD.isClosed_compl.exists_infDist_eq_dist hDc x
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hD hQ_compl
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hw_apply : ∀ v : EuclideanSpace ℝ (Fin d), ⟪w, v⟫ = f v := fun v ↦ by
    simp [w, InnerProductSpace.toDual_symm_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
    have h1 := hw_apply x; have h2 := hw_apply Q
    rw [hw0, inner_zero_left] at h1 h2
    exact (hf x hx).ne (by linarith)
  let ν : EuclideanSpace ℝ (Fin d) := -(‖w‖⁻¹ • w)
  have hν_norm : ‖ν‖ = 1 := by
    simp [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hν_pos : ∀ y ∈ D, 0 < ⟪y - Q, ν⟫ := fun y hy ↦ by
    rw [show ⟪y - Q, ν⟫ = ‖w‖⁻¹ * (f Q - f y) by
      dsimp only [ν]
      rw [inner_neg_right, inner_smul_right, real_inner_comm w (y - Q), hw_apply, map_sub]
      ring]
    exact mul_pos (inv_pos.mpr hw_pos) (sub_pos.mpr (hf y hy))
  have hinner_eq : ⟪x - Q, ν⟫ = boundaryDist D x := by
    refine le_antisymm ?_ ?_
    · calc ⟪x - Q, ν⟫ ≤ ‖x - Q‖ * ‖ν‖ := real_inner_le_norm (x - Q) ν
        _ = dist x Q := by rw [hν_norm, mul_one, dist_eq_norm]
        _ = boundaryDist D x := by rw [boundaryDist_def, hQ_dist]
    · refine le_of_forall_lt fun r hr ↦ ?_
      rcases le_or_gt r 0 with hr0 | hr0
      · exact hr0.trans_lt (hν_pos x hx)
      · have hy_ball : x - r • ν ∈ Metric.ball x (boundaryDist D x) := by
          rw [Metric.mem_ball, dist_eq_norm, show x - r • ν - x = -(r • ν) by abel, norm_neg,
            norm_smul, Real.norm_of_nonneg hr0.le, hν_norm, mul_one]
          exact hr
        have hpos := hν_pos (x - r • ν) (ball_subset_of_le_boundaryDist le_rfl hy_ball)
        have hcalc : ⟪x - r • ν - Q, ν⟫ = ⟪x - Q, ν⟫ - r := by
          rw [show x - r • ν - Q = (x - Q) - r • ν by abel, inner_sub_left, inner_smul_left,
            real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, RCLike.conj_to_real]
        linarith
  exact ⟨Q, ν, hν_norm, hν_pos, hinner_eq⟩

private noncomputable def householderEquiv {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if huv : u = v then LinearIsometryEquiv.refl ℝ _
  else
    let w : EuclideanSpace ℝ (Fin d) := u - v
    have hw_ne : ‖w‖ ≠ 0 := (norm_sub_pos_iff.mpr huv).ne'
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap).smulRight w
    have hf_apply : ∀ x, f x = x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w := fun x ↦ by
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_comm w x, smul_eq_mul]
      ring_nf
    have hf_invol : ∀ x, f (f x) = x := fun x ↦ by
      rw [hf_apply, hf_apply, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        RCLike.conj_to_real]
      have hcoeff : 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by field_simp [hw_ne]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_ne]; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol, norm_map' := hf_norm }

private lemma householderEquiv_apply_left {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householderEquiv u v u = v := by
  unfold householderEquiv
  split_ifs with huv
  · exact huv
  · change u - ((2 / ‖u - v‖ ^ 2) * ⟪u - v, u⟫) • (u - v) = v
    have hw_ne : ‖u - v‖ ≠ 0 := (norm_sub_pos_iff.mpr huv).ne'
    have hinner : ⟪u - v, u⟫ = ‖u - v‖ ^ 2 / 2 := by
      have h1 : ‖u - v‖ ^ 2 = 2 - 2 * ⟪u, v⟫ := by rw [norm_sub_sq_real, hu, hv]; ring
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm u v]; linarith
    rw [hinner]
    have hcoeff : 2 / ‖u - v‖ ^ 2 * (‖u - v‖ ^ 2 / 2) = 1 := by field_simp [hw_ne]
    rw [hcoeff, one_smul, sub_sub_cancel]

end GeometryAndIsometry

/-! ### 2. One-Dimensional Projected Step Measure, Symmetry, and Uniform Tail Lower Bound -/

section ProjectedStepMeasure

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private noncomputable def stepMeasure
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (p dt 0 y))

private noncomputable def projMeasure
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  Measure.map (fun y ↦ ⟪y, ν⟫) (stepMeasure p dt)

private lemma isProbabilityMeasure_stepMeasure
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) : IsProbabilityMeasure (stepMeasure p dt) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  refine ⟨?_⟩
  rw [stepMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp.integrable hdt 0)
      (ae_of_all _ fun y ↦ hp.nonneg hdt 0 y)]
  have hcons := hsys.killedFamily.conservative hdt 0
  rw [survivalProb_apply, setIntegral_univ] at hcons
  rw [hcons, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_projMeasure
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (ν : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (projMeasure p dt ν) := by
  have : IsProbabilityMeasure (stepMeasure p dt) := isProbabilityMeasure_stepMeasure hsys hdt
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, ν⟫) :=
    (continuous_id.inner continuous_const).measurable
  refine ⟨?_⟩
  rw [projMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma stepMeasure_map_linearIsometryEquiv
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure.map L (stepMeasure p dt) = stepMeasure p dt := by
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs, stepMeasure,
    withDensity_apply _ (L.continuous.measurable hs), withDensity_apply _ hs]
  have hmp := L.measurePreserving
  rw [← hmp.setLIntegral_comp_preimage_emb L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y ↦ ENNReal.ofReal (p dt 0 y)) s]
  refine setLIntegral_congr_fun (L.continuous.measurable hs) fun y _ ↦ ?_
  have hinv := hsys.linearIsometryEquiv hdt L 0 y
  rw [map_zero] at hinv
  rw [hinv]

private lemma projMeasure_map_neg
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (ν : EuclideanSpace ℝ (Fin d)) :
    Measure.map Neg.neg (projMeasure p dt ν) = projMeasure p dt ν := by
  have hlin : Measure.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
      (stepMeasure p dt) = stepMeasure p dt :=
    stepMeasure_map_linearIsometryEquiv hsys hdt (LinearIsometryEquiv.neg ℝ)
  have hmeas_in : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, ν⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [projMeasure, Measure.map_map measurable_neg hmeas_in]
  have hcomp : (Neg.neg ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, ν⟫) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, ν⟫) ∘
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [inner_neg_left]
  rw [hcomp, ← Measure.map_map hmeas_in (LinearIsometryEquiv.neg ℝ).continuous.measurable, hlin]

private lemma projMeasure_eq_coord
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    projMeasure p dt ν = projMeasure p dt (EuclideanSpace.single ⟨0, hsys.one_le_dim⟩ 1) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hsys.one_le_dim⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let L := householderEquiv ν e₀
  have hLν : L ν = e₀ := householderEquiv_apply_left ν e₀ hν he₀
  have hmapL := stepMeasure_map_linearIsometryEquiv hsys hdt L
  have hmeas_e₀ : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, e₀⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [projMeasure, projMeasure, ← hmapL, Measure.map_map hmeas_e₀ L.continuous.measurable]
  congr 1; ext y; simp only [Function.comp_apply, ← hLν, L.inner_map_map]

private lemma projMeasure_real_apply
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (ν : EuclideanSpace ℝ (Fin d))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (projMeasure p dt ν).real S = ∫ y in {y | ⟪y, ν⟫ ∈ S}, p dt 0 y := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hmeas_in : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, ν⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [measureReal_def, projMeasure, Measure.map_apply hmeas_in hS, stepMeasure,
    withDensity_apply _ (hmeas_in hS),
    ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_set hdt 0 _)
      (ae_of_all _ fun y ↦ hp.nonneg hdt 0 y),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hp.nonneg hdt 0 y)]
  rfl

private noncomputable def gaussTailConst : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-2)

private noncomputable def tailLowerConst : ℝ :=
  gaussTailConst * (1 - Real.exp (-(1 / 2 : ℝ)))

private lemma gaussTailConst_pos : 0 < gaussTailConst := by
  unfold gaussTailConst; positivity

private lemma tailLowerConst_pos : 0 < tailLowerConst := by
  unfold tailLowerConst
  have h1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos gaussTailConst_pos (sub_pos.mpr h1)

private lemma tailLowerConst_lt_one : tailLowerConst < 1 := by
  unfold tailLowerConst gaussTailConst
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h1 : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hpi (by norm_num)
  have h2 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h3 : 1 - Real.exp (-(1 / 2 : ℝ)) < 1 := by linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have h12_nn : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-2) := by positivity
  have h12_lt : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-2) < 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans_lt h2
  calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-2) * (1 - Real.exp (-(1 / 2 : ℝ)))
      ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-2) * 1 :=
        mul_le_mul_of_nonneg_left h3.le h12_nn
    _ < 1 := by linarith

private lemma gaussian_halfspace_integral_eq_1d {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 < s) :
    (∫ y in {y : EuclideanSpace ℝ (Fin d) |
        δ ≤ ⟪y, EuclideanSpace.single ⟨0, hd⟩ 1⟫},
        gaussianWholeSpaceKernel (2 * s) 0 y) =
      ∫ r in Ici δ, TauCeti.heatKernel s r := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, e₀⟫ = y i₀ := fun y ↦ by
    simp [e₀, EuclideanSpace.inner_single_right]
  have h2s : 0 < 2 * s := mul_pos two_pos hs
  have hvol := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | δ ≤ ⟪y, e₀⟫}
  have hS_meas : MeasurableSet S :=
    isClosed_le continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  rw [← integral_indicator hS_meas]
  have hpre : ∫ y : EuclideanSpace ℝ (Fin d),
        S.indicator (gaussianWholeSpaceKernel (2 * s) 0) y =
      ∫ x : Fin d → ℝ, ∏ i : Fin d,
        (if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) (x i)
          else TauCeti.heatKernel s (x i)) := by
    rw [← hvol.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d,
        (if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) (x i)
          else TauCeti.heatKernel s (x i)))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hhk_prod : gaussianWholeSpaceKernel (2 * s) 0 y =
        ∏ i : Fin d, TauCeti.heatKernel s (y i) := by
      rw [gaussianWholeSpaceKernel_of_pos h2s, show (2 * s) / 2 = s by ring, zero_sub,
        TauCeti.heatKernel_neg, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      simp_rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs,
        sq_abs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← hnorm_sq,
        ← Real.rpow_natCast ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2)) d,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi * s)]
      congr 2; ring
    have hmem : y ∈ S ↔ y i₀ ∈ Ici δ := by simp [S, hcoord]
    by_cases hy : y i₀ ∈ Ici δ
    · rw [Set.indicator_of_mem (hmem.mpr hy), hhk_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change _ = if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) (y i)
        else TauCeti.heatKernel s (y i)
      split_ifs with hi
      · subst hi; exact (Set.indicator_of_mem hy _).symm
      · rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hy)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      change (if i₀ = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) (y i₀)
        else TauCeti.heatKernel s (y i₀)) = 0
      simp [Set.indicator_of_notMem hy]
  rw [hpre, integral_fintype_prod_volume_eq_prod
    (f := fun i x ↦ if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) x
      else TauCeti.heatKernel s x)]
  have hprod_eq : (∏ i : Fin d, ∫ x : ℝ,
      if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) x else TauCeti.heatKernel s x) =
      ∫ x : ℝ, (Ici δ).indicator (TauCeti.heatKernel s) x := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, ∫ x : ℝ,
        if i = i₀ then (Ici δ).indicator (TauCeti.heatKernel s) x
        else TauCeti.heatKernel s x) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [hne, ↓reduceIte]
      exact TauCeti.integral_heatKernel hs
    simp [hrest]
  rw [hprod_eq, integral_indicator measurableSet_Ici]

private lemma heatKernel_1d_tail_ge {s δ : ℝ} (hδ : 0 < δ) (hs : δ ^ 2 / 2 ≤ s) :
    gaussTailConst ≤ ∫ r in Ici δ, TauCeti.heatKernel s r := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hσ_pos : 0 < Real.sqrt (2 * s) := Real.sqrt_pos.mpr (mul_pos two_pos hs_pos)
  have hδ_le_σ : δ ≤ Real.sqrt (2 * s) := by
    rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hsub : Icc (Real.sqrt (2 * s)) (2 * Real.sqrt (2 * s)) ⊆ Ici δ := fun r hr ↦
    hδ_le_σ.trans hr.1
  have hint_s : IntegrableOn (TauCeti.heatKernel s) (Ici δ) volume :=
    (TauCeti.integrable_heatKernel hs_pos).integrableOn
  calc gaussTailConst
      = ∫ _ in Icc (Real.sqrt (2 * s)) (2 * Real.sqrt (2 * s)),
          (Real.sqrt (2 * s))⁻¹ * gaussTailConst := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), show 2 * Real.sqrt (2 * s) - Real.sqrt (2 * s) =
            Real.sqrt (2 * s) by ring, mul_inv_cancel_left₀ hσ_pos.ne']
    _ ≤ ∫ r in Icc (Real.sqrt (2 * s)) (2 * Real.sqrt (2 * s)), TauCeti.heatKernel s r := by
        refine setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
          (TauCeti.integrable_heatKernel hs_pos).integrableOn measurableSet_Icc fun r hr ↦ ?_
        rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
        have hpref : (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) =
            (Real.sqrt (2 * s))⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
          rw [show 4 * Real.pi * s = (2 * s) * (2 * Real.pi) by ring,
            Real.mul_rpow (by positivity) (by positivity),
            Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
        have hexp : Real.exp (-2) ≤ Real.exp (-r ^ 2 / (4 * s)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [le_div_iff₀ (by positivity)]
          have hsq : r ^ 2 ≤ 4 * (2 * s) := by
            have hr_nn : 0 ≤ r := hσ_pos.le.trans hr.1
            have h1 : r ^ 2 ≤ (2 * Real.sqrt (2 * s)) ^ 2 := by nlinarith [hr.2]
            rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; linarith
          linarith
        rw [hpref, gaussTailConst, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (inv_nonneg.mpr hσ_pos.le)
    _ ≤ ∫ r in Ici δ, TauCeti.heatKernel s r :=
        setIntegral_mono_set hint_s (ae_of_all _ fun r ↦ (TauCeti.heatKernel_pos hs_pos r).le)
          hsub.eventuallySubset

private lemma projMeasure_Ici_ge
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {δ Δ : ℝ} (hδ : 0 < δ) (hΔ_ge : δ ^ α ≤ Δ)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    tailLowerConst ≤ (projMeasure p Δ ν).real (Ici δ) := by
  have hd : 1 ≤ d := hsys.one_le_dim
  have hΔ : 0 < Δ := (Real.rpow_pos_of_pos hδ α).trans_le hΔ_ge
  rw [projMeasure_eq_coord hsys hΔ hν, projMeasure_real_apply hsys hΔ _ measurableSet_Ici]
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  rcases hsys.bochner_or_brownian with ⟨hα2, hp_eq, _⟩ | ⟨_, _, _, hsub_all⟩
  · have hΔ2 : δ ^ 2 / 2 ≤ Δ / 2 := by
      rw [hα2, Real.rpow_two] at hΔ_ge; linarith
    have h2 : 2 * (Δ / 2) = Δ := by ring
    have hpeq : (∫ y in {y : EuclideanSpace ℝ (Fin d) | ⟪y, e₀⟫ ∈ Ici δ}, p Δ 0 y) =
        ∫ y in {y : EuclideanSpace ℝ (Fin d) | δ ≤ ⟪y, e₀⟫},
          gaussianWholeSpaceKernel Δ 0 y := by
      rw [hp_eq]; rfl
    change tailLowerConst ≤
      ∫ y in {y : EuclideanSpace ℝ (Fin d) | ⟪y, e₀⟫ ∈ Ici δ}, p Δ 0 y
    rw [hpeq]
    calc tailLowerConst
        ≤ gaussTailConst := by
          unfold tailLowerConst
          exact mul_le_of_le_one_right gaussTailConst_pos.le
            (by linarith [Real.exp_pos (-(1 / 2 : ℝ))])
      _ ≤ ∫ r in Ici δ, TauCeti.heatKernel (Δ / 2) r := heatKernel_1d_tail_ge hδ hΔ2
      _ = ∫ y in {y : EuclideanSpace ℝ (Fin d) | δ ≤ ⟪y, e₀⟫},
            gaussianWholeSpaceKernel Δ 0 y := by
          conv_rhs => rw [← h2]
          exact (gaussian_halfspace_integral_eq_1d hd (half_pos hΔ)).symm
  · obtain ⟨hη_meas, hη_nn, hη_int, hη_one, hη_lap, hp_sub⟩ := hsub_all Δ hΔ
    let S : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪y, e₀⟫ ∈ Ici δ}
    have hS_meas : MeasurableSet S :=
      (continuous_id.inner continuous_const).measurable measurableSet_Ici
    have hgauss := (isConservativeKilledHeatKernelFamily_gaussian
      hsys.one_le_dim).isSymmetricSubMarkovDensity_ambient
    have hprod_meas : Measurable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * sy.1) 0 sy.2 * subDensity Δ sy.1) :=
      (hgauss.measurable.comp
        ((measurable_const.mul measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).mul
        (hη_meas.comp measurable_fst)
    have hprod_int : Integrable (fun sy : ℝ × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * sy.1) 0 sy.2 * subDensity Δ sy.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) := by
      rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (hgauss.integrableOn_set (mul_pos two_pos hs) 0 S).mul_const (subDensity Δ s)
      · refine hη_int.mono' hprod_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ y in S, ‖gaussianWholeSpaceKernel (2 * s) 0 y * subDensity Δ s‖
            = ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y * subDensity Δ s :=
              setIntegral_congr_fun hS_meas fun y _ ↦
                Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (hη_nn s))
          _ = (∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y) * subDensity Δ s :=
              integral_mul_const _ _
          _ ≤ 1 * subDensity Δ s := mul_le_mul_of_nonneg_right
              ((setIntegral_le_integral (hgauss.integrable (mul_pos two_pos hs) 0)
                (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)).trans_eq
                (integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs) 0)) (hη_nn s)
          _ = subDensity Δ s := one_mul _
    have htonelli : (∫ y in S, p Δ 0 y) =
        ∫ s in Ioi 0, subDensity Δ s * ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y := by
      calc ∫ y in S, p Δ 0 y
          = ∫ y in S, ∫ s in Ioi 0, gaussianWholeSpaceKernel (2 * s) 0 y * subDensity Δ s := by
            simp_rw [hp_sub 0]
        _ = ∫ s in Ioi 0, ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y * subDensity Δ s :=
            (integral_integral_swap hprod_int).symm
        _ = ∫ s in Ioi 0, subDensity Δ s * ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y :=
            setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
              rw [integral_mul_const, mul_comm]
    have hsub_mass :
        1 - Real.exp (-(1 / 2 : ℝ)) ≤ ∫ s in Ici (δ ^ 2 / 2), subDensity Δ s := by
      let u : ℝ := (δ ^ 2)⁻¹
      have hu_nn : 0 ≤ u := by positivity
      have hlap := hη_lap u hu_nn
      have hu_rpow : Δ * u ^ (α / 2) ≥ 1 := by
        have h1 : u ^ (α / 2) = δ ^ (-α) := by
          rw [show u = δ ^ (-(2 : ℝ)) by
            rw [Real.rpow_neg hδ.le, Real.rpow_two], ← Real.rpow_mul hδ.le]
          congr 1; ring
        rw [h1]
        have hpos : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ (-α)
        calc (1 : ℝ) = δ ^ α * δ ^ (-α) := by
              rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
          _ ≤ Δ * δ ^ (-α) := mul_le_mul_of_nonneg_right hΔ_ge hpos.le
      have hexp_le : Real.exp (-(Δ * u ^ (α / 2))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hint_exp :
          IntegrableOn (fun s ↦ Real.exp (-(u * s)) * subDensity Δ s) (Ioi 0) volume := by
        refine hη_int.mono' ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).measurable.mul hη_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hη_nn s))]
        exact mul_le_of_le_one_left (hη_nn s)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu_nn hs.out.le)))
      have hsmall_le :
          ∫ s in Ioo 0 (δ ^ 2 / 2), subDensity Δ s ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have hstep : Real.exp (-(1 / 2 : ℝ)) * ∫ s in Ioo 0 (δ ^ 2 / 2), subDensity Δ s ≤
            Real.exp (-1) := by
          calc Real.exp (-(1 / 2 : ℝ)) * ∫ s in Ioo 0 (δ ^ 2 / 2), subDensity Δ s
              = ∫ s in Ioo 0 (δ ^ 2 / 2), Real.exp (-(1 / 2 : ℝ)) * subDensity Δ s :=
                (integral_const_mul _ _).symm
            _ ≤ ∫ s in Ioo 0 (δ ^ 2 / 2), Real.exp (-(u * s)) * subDensity Δ s := by
                refine setIntegral_mono_on
                  ((hη_int.mono_set Ioo_subset_Ioi_self).const_mul _)
                  (hint_exp.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun s hs ↦ ?_
                refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hη_nn s)
                have hus : u * s < 1 / 2 := by
                  have hmul := mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr (sq_pos_of_pos hδ))
                  have heq : (δ ^ 2)⁻¹ * (δ ^ 2 / 2) = 1 / 2 := by
                    field_simp [hδ.ne']
                  exact hmul.trans_eq heq
                linarith
            _ ≤ ∫ s in Ioi 0, Real.exp (-(u * s)) * subDensity Δ s :=
                setIntegral_mono_set hint_exp
                  (ae_of_all _ fun s ↦ mul_nonneg (Real.exp_pos _).le (hη_nn s))
                  Ioo_subset_Ioi_self.eventuallySubset
            _ = Real.exp (-(Δ * u ^ (α / 2))) := hlap
            _ ≤ Real.exp (-1) := hexp_le
        have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
        have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have hunion : Ioi (0 : ℝ) = Ioo 0 (δ ^ 2 / 2) ∪ Ici (δ ^ 2 / 2) := by
        ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun hs ↦ (lt_or_ge s _).imp (⟨hs, ·⟩) id,
          fun h ↦ h.elim And.left (lt_of_lt_of_le (by positivity))⟩
      have hdisj : Disjoint (Ioo (0 : ℝ) (δ ^ 2 / 2)) (Ici (δ ^ 2 / 2)) :=
        Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_le_of_gt hs1.2 hs2
      have hsplit : (1 : ℝ) = (∫ s in Ioo 0 (δ ^ 2 / 2), subDensity Δ s) +
          (∫ s in Ici (δ ^ 2 / 2), subDensity Δ s) := by
        rw [← hη_one, hunion, setIntegral_union hdisj measurableSet_Ici
          (hη_int.mono_set Ioo_subset_Ioi_self)
          (hη_int.mono_set (Ici_subset_Ioi.mpr (by positivity)))]
      linarith
    have houter_int : IntegrableOn
        (fun s ↦ subDensity Δ s * ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y)
        (Ioi 0) volume := by
      have hm := hprod_int.integral_prod_left.aestronglyMeasurable
      refine hη_int.mono' ?_ ?_
      · refine hm.congr (ae_of_all _ fun s ↦ ?_)
        dsimp only; rw [integral_mul_const, mul_comm]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hnn : 0 ≤ ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y :=
          integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _
        have hle1 : (∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y) ≤ 1 :=
          (setIntegral_le_integral (hgauss.integrable (mul_pos two_pos hs) 0)
            (Eventually.of_forall fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)).trans_eq
            (integral_gaussianWholeSpaceKernel_eq_one (mul_pos two_pos hs) 0)
        rw [Real.norm_of_nonneg (mul_nonneg (hη_nn s) hnn)]
        exact mul_le_of_le_one_right (hη_nn s) hle1
    have hIci_sub : Ici (δ ^ 2 / 2) ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr (by positivity)
    rw [htonelli]
    calc tailLowerConst
        = gaussTailConst * (1 - Real.exp (-(1 / 2 : ℝ))) := rfl
      _ ≤ gaussTailConst * ∫ s in Ici (δ ^ 2 / 2), subDensity Δ s :=
          mul_le_mul_of_nonneg_left hsub_mass gaussTailConst_pos.le
      _ = ∫ s in Ici (δ ^ 2 / 2), subDensity Δ s * gaussTailConst := by
          rw [integral_mul_const, mul_comm]
      _ ≤ ∫ s in Ici (δ ^ 2 / 2),
            subDensity Δ s * ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y := by
          refine setIntegral_mono_on ((hη_int.mono_set hIci_sub).mul_const _)
            (houter_int.mono_set hIci_sub) measurableSet_Ici fun s hs ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hη_nn s)
          have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
          change gaussTailConst ≤ ∫ y in {y : EuclideanSpace ℝ (Fin d) |
              δ ≤ ⟪y, EuclideanSpace.single ⟨0, hsys.one_le_dim⟩ 1⟫},
              gaussianWholeSpaceKernel (2 * s) 0 y
          rw [gaussian_halfspace_integral_eq_1d hsys.one_le_dim hs_pos]
          exact heatKernel_1d_tail_ge hδ hs
      _ ≤ ∫ s in Ioi 0, subDensity Δ s * ∫ y in S, gaussianWholeSpaceKernel (2 * s) 0 y :=
          setIntegral_mono_set houter_int
            (ae_of_all _ fun s ↦ mul_nonneg (hη_nn s)
              (integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _))
            hIci_sub.eventuallySubset

end ProjectedStepMeasure

/-! ### 3. Sparre Andersen Fluctuation Bound, Coarsening, and Convex / Ball Chain Bounds -/

section SparreAndersenAndChains

private def partialSum {n : ℕ} (z : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j : Fin n, if j.val < k.val then z j else 0

private lemma measurable_partialSum {n : ℕ} (k : Fin (n + 1)) :
    Measurable (fun z : Fin n → ℝ ↦ partialSum z k) := by
  unfold partialSum
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  by_cases h : j.val < k.val
  · simp [h, measurable_pi_apply]
  · simp [h, measurable_const]

private lemma partialSum_sub {n : ℕ} (z : Fin n → ℝ)
    {a b : Fin (n + 1)} (hab : a.val ≤ b.val) :
    partialSum z b - partialSum z a =
      ∑ j : Fin n, if a.val ≤ j.val ∧ j.val < b.val then z j else 0 := by
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : j.val < a.val
  · have h2 : j.val < b.val := lt_of_lt_of_le h1 hab
    simp [h1, h2]
  · by_cases h2 : j.val < b.val
    · simp [h1, h2, not_lt.mp h1]
    · simp [h1, h2]

private lemma partialSum_piFinSuccAbove_zero_head {N : ℕ} (x : ℝ) (z : Fin N → ℝ) :
    partialSum ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm (x, z))
      (Fin.succ (0 : Fin (N + 1))) = x := by
  unfold partialSum
  rw [Fin.sum_univ_succ]
  have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm (x, z) 0 = x := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp [h0]

private lemma partialSum_piFinSuccAbove_zero_succ {N : ℕ} (x : ℝ) (z : Fin N → ℝ)
    (j : Fin N) :
    partialSum ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm (x, z))
      j.succ.succ = x + partialSum z j.succ := by
  unfold partialSum
  rw [Fin.sum_univ_succ]
  have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm (x, z) 0 = x := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h0lt : (0 : Fin (N + 1)).val < j.succ.succ.val := by simp
  simp only [h0lt, ↓reduceIte, h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm (x, z) i.succ =
      z i := by
    have hs : (0 : Fin (N + 1)).succAbove i = i.succ := congrFun Fin.succAbove_zero i
    rw [← hs]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp [hi]

private def shiftStaySet (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ k : Fin n, c < partialSum z k.succ}

private def posStaySet (n : ℕ) : Set (Fin n → ℝ) := shiftStaySet n 0

private noncomputable def posStayProb (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ μ).real (posStaySet n)

private lemma measurableSet_shiftStaySet (n : ℕ) (c : ℝ) :
    MeasurableSet (shiftStaySet n c) := by
  have heq : shiftStaySet n c = ⋂ k : Fin n, {z : Fin n → ℝ | c < partialSum z k.succ} := by
    ext z; simp [shiftStaySet]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_lt measurable_const (measurable_partialSum k.succ)

private lemma measurableSet_posStaySet (n : ℕ) : MeasurableSet (posStaySet n) :=
  measurableSet_shiftStaySet n 0

private lemma posStayProb_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (posStayProb μ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
  let U : Set (ℝ × (Fin n → ℝ)) := (Set.univ : Set ℝ) ×ˢ posStaySet n
  have hsub : posStaySet (n + 1) ⊆ e ⁻¹' U := by
    intro z hz
    refine ⟨Set.mem_univ _, fun k ↦ ?_⟩
    have hsum : partialSum (e z).2 k.succ = partialSum z k.castSucc.succ := by
      unfold partialSum
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last n).val < k.castSucc.succ.val) := by
        simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc]; omega
      simp only [hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (e z).2 j = z j.castSucc := by
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]
      simp [hj]
    rw [hsum]
    exact hz k.castSucc
  have hmeas_prod : MeasurableSet U := MeasurableSet.univ.prod (measurableSet_posStaySet n)
  have hle : (Measure.pi fun _ : Fin (n + 1) ↦ μ) (posStaySet (n + 1)) ≤
      (Measure.pi fun _ : Fin n ↦ μ) (posStaySet n) :=
    calc (Measure.pi fun _ : Fin (n + 1) ↦ μ) (posStaySet (n + 1))
        ≤ (Measure.pi fun _ : Fin (n + 1) ↦ μ) (e ⁻¹' U) := measure_mono hsub
      _ = (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) U :=
          hmp.measure_preimage hmeas_prod.nullMeasurableSet
      _ = μ Set.univ * (Measure.pi fun _ : Fin n ↦ μ) (posStaySet n) := Measure.prod_prod _ _
      _ = (Measure.pi fun _ : Fin n ↦ μ) (posStaySet n) := by rw [measure_univ, one_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

private def splitIndexEquiv (n : ℕ) (k : Fin (n + 1)) :
    Fin k.val ⊕ Fin (n - k.val) ≃ Fin n where
  toFun := fun s ↦ match s with
    | .inl i => ⟨k.val - 1 - i.val, by omega⟩
    | .inr j => ⟨k.val + j.val, by omega⟩
  invFun := fun r ↦
    if h : r.val < k.val then .inl ⟨k.val - 1 - r.val, by omega⟩
    else .inr ⟨r.val - k.val, by omega⟩
  left_inv := fun s ↦ by
    cases s with
    | inl i =>
        have h : k.val - 1 - i.val < k.val := by omega
        simp only [h, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    | inr j =>
        have h : ¬ (k.val + j.val < k.val) := by omega
        simp only [h, ↓reduceDIte]; congr 1; ext; dsimp only; omega
  right_inv := fun r ↦ by
    by_cases h : r.val < k.val
    · simp only [h, ↓reduceDIte]; ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp only; omega

private lemma sum_posStayProb_mul_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_neg : Measure.map Neg.neg μ = μ) (n : ℕ) :
    ∑ k : Fin (n + 1), posStayProb μ k.val * posStayProb μ (n - k.val) ≤ 1 := by
  let maxSet : Fin (n + 1) → Set (Fin n → ℝ) := fun k ↦
    {z | ∀ j : Fin (n + 1), j ≠ k → partialSum z j < partialSum z k}
  have hmax_meas : ∀ k, MeasurableSet (maxSet k) := fun k ↦ by
    have heq : maxSet k = ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ k),
        {z : Fin n → ℝ | partialSum z j < partialSum z k} := by
      ext z; simp [maxSet]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_partialSum j) (measurable_partialSum k)
  have hmax_disj : Pairwise fun k₁ k₂ ↦ Disjoint (maxSet k₁) (maxSet k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
      lt_asymm (hz1 k₂ hne.symm) (hz2 k₁ hne)
  have hterm : ∀ k : Fin (n + 1),
      posStayProb μ k.val * posStayProb μ (n - k.val) =
        (Measure.pi fun _ : Fin n ↦ μ).real (maxSet k) := fun k ↦ by
    let e := splitIndexEquiv n k
    let flip : (Fin k.val → ℝ) × (Fin (n - k.val) → ℝ) →
        (Fin k.val → ℝ) × (Fin (n - k.val) → ℝ) := fun ab ↦ (ab.1, fun j ↦ -ab.2 j)
    let eSum :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k.val ⊕ Fin (n - k.val) ↦ ℝ)).symm
    let eCong := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
    let Φ : (Fin k.val → ℝ) × (Fin (n - k.val) → ℝ) → (Fin n → ℝ) :=
      fun ab ↦ eCong (eSum (flip ab))
    have hmp_neg :
        MeasurePreserving (fun (b : Fin (n - k.val) → ℝ) (j : Fin (n - k.val)) ↦ -b j)
          (Measure.pi fun _ : Fin (n - k.val) ↦ μ) (Measure.pi fun _ : Fin (n - k.val) ↦ μ) :=
      measurePreserving_pi _ _ fun _ ↦ ⟨measurable_neg, hμ_neg⟩
    have hmp_Φ : MeasurePreserving Φ
        ((Measure.pi fun _ : Fin k.val ↦ μ).prod (Measure.pi fun _ : Fin (n - k.val) ↦ μ))
        (Measure.pi fun _ : Fin n ↦ μ) :=
      ((measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) e).comp
        (measurePreserving_sumPiEquivProdPi_symm
          (fun _ : Fin k.val ⊕ Fin (n - k.val) ↦ μ))).comp
        ((MeasurePreserving.id _).prod hmp_neg)
    have hΦ_lt : ∀ (a : Fin k.val → ℝ) (b : Fin (n - k.val) → ℝ)
        (r : Fin n) (hr : r.val < k.val),
        Φ (a, b) r = a ⟨k.val - 1 - r.val, by omega⟩ := fun a b r hr ↦ by
      dsimp only [Φ, eCong, eSum, flip]
      conv_lhs => rw [← e.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      have hs : e.symm r = .inl ⟨k.val - 1 - r.val, by omega⟩ := by
        simp [e, splitIndexEquiv, hr]
      rw [hs]; rfl
    have hΦ_ge : ∀ (a : Fin k.val → ℝ) (b : Fin (n - k.val) → ℝ)
        (r : Fin n) (hr : ¬ r.val < k.val),
        Φ (a, b) r = -b ⟨r.val - k.val, by omega⟩ := fun a b r hr ↦ by
      dsimp only [Φ, eCong, eSum, flip]
      conv_lhs => rw [← e.apply_symm_apply r]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      have hs : e.symm r = .inr ⟨r.val - k.val, by omega⟩ := by
        simp [e, splitIndexEquiv, hr]
      rw [hs]; rfl
    have hdiff_left : ∀ (a : Fin k.val → ℝ) (b : Fin (n - k.val) → ℝ)
        (j : Fin (n + 1)) (hjk : j.val < k.val),
        partialSum (Φ (a, b)) k - partialSum (Φ (a, b)) j =
          partialSum a (Fin.succ ⟨k.val - 1 - j.val, by omega⟩) := fun a b j hjk ↦ by
      rw [partialSum_sub _ hjk.le]
      unfold partialSum
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun r : Fin n ↦ ⟨k.val - 1 - r.val, by omega⟩)
        (fun i : Fin k.val ↦ ⟨k.val - 1 - i.val, by omega⟩)
        (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hr ⊢; omega)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hi ⊢; omega)
        (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                       ext; dsimp only; omega)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hi; ext; dsimp only; omega)
        (fun r hr ↦ hΦ_lt a b r (Finset.mem_filter.mp hr).2.2)
    have hdiff_right : ∀ (a : Fin k.val → ℝ) (b : Fin (n - k.val) → ℝ)
        (j : Fin (n + 1)) (hkj : k.val < j.val),
        partialSum (Φ (a, b)) k - partialSum (Φ (a, b)) j =
          partialSum b (Fin.succ ⟨j.val - k.val - 1, by omega⟩) := fun a b j hkj ↦ by
      rw [show partialSum (Φ (a, b)) k - partialSum (Φ (a, b)) j =
            -(partialSum (Φ (a, b)) j - partialSum (Φ (a, b)) k) by ring,
          partialSum_sub _ hkj.le]
      unfold partialSum
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun r : Fin n ↦ ⟨r.val - k.val, by omega⟩)
        (fun i : Fin (n - k.val) ↦ ⟨k.val + i.val, by omega⟩)
        (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hr ⊢; omega)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hi ⊢; omega)
        (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                       ext; dsimp only; omega)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at hi; ext; dsimp only; omega)
        (fun r hr ↦ by rw [hΦ_ge a b r (not_lt.mpr (Finset.mem_filter.mp hr).2.1), neg_neg])
    have hpre : Φ ⁻¹' maxSet k = posStaySet k.val ×ˢ posStaySet (n - k.val) := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_prod, maxSet, posStaySet, shiftStaySet,
        Set.mem_ofPred_eq]
      constructor
      · intro hmax; refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
        · let j : Fin (n + 1) := ⟨k.val - 1 - m.val, by omega⟩
          have hjk : j.val < k.val := by dsimp [j]; omega
          have hm : (⟨k.val - 1 - j.val, by omega⟩ : Fin k.val) = m := by ext; dsimp [j]; omega
          have hsub := hdiff_left a b j hjk; rw [hm] at hsub
          linarith [hmax j (Fin.ne_of_lt hjk)]
        · let j : Fin (n + 1) := ⟨k.val + m.val + 1, by omega⟩
          have hkj : k.val < j.val := by dsimp [j]; omega
          have hm : (⟨j.val - k.val - 1, by omega⟩ : Fin (n - k.val)) = m := by
            ext; dsimp [j]; omega
          have hsub := hdiff_right a b j hkj; rw [hm] at hsub
          linarith [hmax j (Fin.ne_of_gt hkj)]
      · rintro ⟨ha, hb⟩ j hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hjk | hkj
        · linarith [hdiff_left a b j hjk, ha ⟨k.val - 1 - j.val, by omega⟩]
        · linarith [hdiff_right a b j hkj, hb ⟨j.val - k.val - 1, by omega⟩]
    have hmeas_eq : (Measure.pi fun _ : Fin n ↦ μ) (maxSet k) =
        (Measure.pi fun _ : Fin k.val ↦ μ) (posStaySet k.val) *
          (Measure.pi fun _ : Fin (n - k.val) ↦ μ) (posStaySet (n - k.val)) := by
      rw [← hmp_Φ.measure_preimage (hmax_meas k).nullMeasurableSet, hpre, Measure.prod_prod]
    rw [posStayProb, posStayProb, measureReal_def, measureReal_def, measureReal_def, hmeas_eq,
      ENNReal.toReal_mul]
  simp_rw [hterm, measureReal_def]
  rw [← ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _,
    ← measure_biUnion_finset (s := Finset.univ)
      (fun k₁ _ k₂ _ hne ↦ hmax_disj hne) (fun k _ ↦ hmax_meas k)]
  have hle : (Measure.pi fun _ : Fin n ↦ μ)
      (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), maxSet k) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma posStayProb_le_inv_sqrt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_neg : Measure.map Neg.neg μ = μ) (n : ℕ) :
    posStayProb μ n ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have hant := posStayProb_antitone μ
  have hnn : 0 ≤ posStayProb μ n := measureReal_nonneg
  have hsq : ((n : ℝ) + 1) * (posStayProb μ n) ^ 2 ≤ 1 := by
    calc ((n : ℝ) + 1) * (posStayProb μ n) ^ 2
        = ∑ _k : Fin (n + 1), posStayProb μ n * posStayProb μ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
          push_cast; rfl
      _ ≤ ∑ k : Fin (n + 1), posStayProb μ k.val * posStayProb μ (n - k.val) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul (hant (Nat.le_of_lt_succ k.isLt)) (hant (Nat.sub_le n k.val))
            hnn measureReal_nonneg
      _ ≤ 1 := sum_posStayProb_mul_le_one μ hμ_neg n
  have hpos_n : 0 < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos_n
  rw [← one_div, le_div_iff₀ hsqrt_pos]
  have hmul_sq : (posStayProb μ n * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos_n.le, one_pow, mul_comm]; exact hsq
  nlinarith [mul_nonneg hnn hsqrt_pos.le]

private lemma shiftStayProb_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_neg : Measure.map Neg.neg μ = μ) {δ p₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p₀)
    (hμ_tail : p₀ ≤ μ.real (Ici δ)) (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ)) ≤
      p₀⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) 0).symm
  have hsub : Ici δ ×ˢ shiftStaySet N (-δ) ⊆ e ⁻¹' posStaySet (N + 1) := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩ k
    change 0 < partialSum (e (x, z)) k.succ
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [partialSum_piFinSuccAbove_zero_head]; exact hδ.trans_le hx
    · rw [partialSum_piFinSuccAbove_zero_succ]
      have hzj := hz j; have hx' : δ ≤ x := hx; linarith
  have hprod_le :
      μ.real (Ici δ) * (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ)) ≤
        posStayProb μ (N + 1) := by
    have hmeas_le : μ (Ici δ) * (Measure.pi fun _ : Fin N ↦ μ) (shiftStaySet N (-δ)) ≤
        (Measure.pi fun _ : Fin (N + 1) ↦ μ) (posStaySet (N + 1)) :=
      calc μ (Ici δ) * (Measure.pi fun _ : Fin N ↦ μ) (shiftStaySet N (-δ))
          = (μ.prod (Measure.pi fun _ : Fin N ↦ μ)) (Ici δ ×ˢ shiftStaySet N (-δ)) :=
            (Measure.prod_prod _ _).symm
        _ ≤ (μ.prod (Measure.pi fun _ : Fin N ↦ μ)) (e ⁻¹' posStaySet (N + 1)) :=
            measure_mono hsub
        _ = (Measure.pi fun _ : Fin (N + 1) ↦ μ) (posStaySet (N + 1)) :=
            hmp.measure_preimage (measurableSet_posStaySet (N + 1)).nullMeasurableSet
    rw [posStayProb, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
  have hsqrt_le :
      (Real.sqrt (((N + 1 : ℕ) : ℝ) + 1))⁻¹ ≤ (Real.sqrt ((N : ℝ) + 1))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    push_cast; linarith
  have hchain : p₀ * (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ)) ≤
      (Real.sqrt ((N : ℝ) + 1))⁻¹ :=
    calc p₀ * (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ))
        ≤ μ.real (Ici δ) * (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ)) :=
          mul_le_mul_of_nonneg_right hμ_tail measureReal_nonneg
      _ ≤ posStayProb μ (N + 1) := hprod_le
      _ ≤ (Real.sqrt (((N + 1 : ℕ) : ℝ) + 1))⁻¹ :=
          posStayProb_le_inv_sqrt μ hμ_neg (N + 1)
      _ ≤ (Real.sqrt ((N : ℝ) + 1))⁻¹ := hsqrt_le
  calc (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ))
      = p₀⁻¹ * (p₀ * (Measure.pi fun _ : Fin N ↦ μ).real (shiftStaySet N (-δ))) := by
        rw [inv_mul_cancel_left₀ hp₀.ne']
    _ ≤ p₀⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hp₀.le)

section ChainBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private lemma ambient_integral_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, p s x y ≤ 1 := by
  have h := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.survivalProb_le_one hs x
  simpa [survivalProb_apply, setIntegral_univ] using h

private lemma ambient_chain_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral p U ss x volume ≤ 1 :=
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  multiTimeChainIntegral_le_one hp.measurable (fun _ ht a b ↦ hp.nonneg ht a b)
    (fun _ ht a ↦ hp.integrable ht a) (fun _ ht a ↦ ambient_integral_le_one hsys ht a)
    hU hss x

private lemma ambient_discrete_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {dt : ℝ} (hdt : 0 < dt) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral p U dt k x volume ≤ 1 :=
  ambient_chain_le_one hsys hU (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x

private lemma integrableOn_mul_chain_ambient
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {s : ℝ} (hs : 0 < s) {ss : List ℝ} (hss : ∀ r ∈ ss, 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ p s x y * multiTimeChainIntegral p U ss y volume) U volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hgm := measurable_multiTimeChainIntegral (μ := volume) hp.measurable U ss
  refine (hp.integrableOn_set hs x U).mono'
    ((hp.integrableOn_set hs x U).aestronglyMeasurable.mul hgm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU] with y _
  have hnn := multiTimeChainIntegral_nonneg (fun _ ht a b ↦ hp.nonneg ht a b) U volume hss y
  rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hs x y) hnn)]
  exact mul_le_of_le_one_right (hp.nonneg hs x y) (ambient_chain_le_one hsys hU hss y)

private lemma discreteChainIntegral_halfspace_eq_ennreal
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (c : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (discreteChainIntegral p {w | c < ⟪w, ν⟫} dt N y volume) =
      (Measure.pi fun _ : Fin N ↦ projMeasure p dt ν) (shiftStaySet N (c - ⟪y, ν⟫)) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have : IsProbabilityMeasure (stepMeasure p dt) := isProbabilityMeasure_stepMeasure hsys hdt
  have : IsProbabilityMeasure (projMeasure p dt ν) := isProbabilityMeasure_projMeasure hsys hdt ν
  let H : Set (EuclideanSpace ℝ (Fin d)) := {w | c < ⟪w, ν⟫}
  have hH_meas : MeasurableSet H :=
    measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable
  induction N generalizing y with
  | zero =>
      rw [discreteChainIntegral_zero, ENNReal.ofReal_one]
      have huniv : shiftStaySet 0 (c - ⟪y, ν⟫) = Set.univ := by ext z; simp [shiftStaySet]
      rw [huniv, measure_univ]
  | succ N ih =>
      let μ := projMeasure p dt ν
      let b : ℝ := c - ⟪y, ν⟫
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) 0).symm
      let Sb : Set (ℝ × (Fin N → ℝ)) := e ⁻¹' shiftStaySet (N + 1) b
      have hSb_meas : MeasurableSet Sb := e.measurable (measurableSet_shiftStaySet (N + 1) b)
      let f : ℝ → ℝ≥0∞ :=
        fun r ↦ (Measure.pi fun _ : Fin N ↦ μ) (Prod.mk r ⁻¹' Sb)
      have hf_meas : Measurable f := measurable_measure_prodMk_left hSb_meas
      have hfiber : ∀ r : ℝ,
          Prod.mk r ⁻¹' Sb = if b < r then shiftStaySet N (b - r) else ∅ := fun r ↦ by
        ext z
        have hmem_Sb : (r, z) ∈ Sb ↔ b < r ∧ z ∈ shiftStaySet N (b - r) := by
          simp only [Sb, Set.mem_preimage, shiftStaySet, Set.mem_ofPred_eq]
          constructor
          · intro h
            refine ⟨?_, fun j ↦ ?_⟩
            · have h0 := h 0; rwa [partialSum_piFinSuccAbove_zero_head] at h0
            · have hj := h j.succ; rw [partialSum_piFinSuccAbove_zero_succ] at hj; linarith
          · rintro ⟨hbr, hz⟩ k
            refine Fin.cases ?_ (fun j ↦ ?_) k
            · rwa [partialSum_piFinSuccAbove_zero_head]
            · rw [partialSum_piFinSuccAbove_zero_succ]; have hzj := hz j; linarith
        change (r, z) ∈ Sb ↔ z ∈ if b < r then shiftStaySet N (b - r) else ∅
        rw [hmem_Sb]; split_ifs with hbr <;> simp [hbr]
      have hint : IntegrableOn
          (fun w ↦ p dt y w * discreteChainIntegral p H dt N w volume) H volume :=
        integrableOn_mul_chain_ambient hsys hH_meas hdt
          (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) y
      have hmeas_p :
          Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (p dt 0 u)) :=
        ENNReal.measurable_ofReal.comp
          (hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      have hmeas_in : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, ν⟫) :=
        (continuous_id.inner continuous_const).measurable
      let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦
        H.indicator (fun w ↦ ENNReal.ofReal (p dt y w *
          discreteChainIntegral p H dt N w volume)) w
      rw [discreteChainIntegral_succ,
        ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun w ↦ mul_nonneg (hp.nonneg hdt y w)
            (discreteChainIntegral_nonneg (fun _ hs a b ↦ hp.nonneg hs a b) H hdt N w volume)),
        ← lintegral_indicator hH_meas, ← lintegral_add_left_eq_self F y]
      have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦ F (y + u)) =
          fun u ↦ ENNReal.ofReal (p dt 0 u) * f ⟪u, ν⟫ := by
        ext u
        have hmem_iff : y + u ∈ H ↔ b < ⟪u, ν⟫ := by
          simp only [H, b, Set.mem_ofPred_eq, inner_add_left]
          constructor <;> intro h <;> linarith
        by_cases hbu : b < ⟪u, ν⟫
        · dsimp only [F]
          rw [Set.indicator_of_mem (hmem_iff.mpr hbu),
            ENNReal.ofReal_mul (hp.nonneg hdt y (y + u))]
          have htrans : p dt y (y + u) = p dt 0 u := by
            have ht := hsys.translate hdt 0 u y
            rw [zero_add, add_comm u y] at ht; exact ht
          rw [htrans, ih (y + u)]
          have hf_eq : f ⟪u, ν⟫ =
              (Measure.pi fun _ : Fin N ↦ μ) (shiftStaySet N (c - ⟪y + u, ν⟫)) := by
            dsimp only [f]
            simp only [hfiber ⟪u, ν⟫, hbu, ↓reduceIte, inner_add_left]
            congr 2; dsimp only [b]; ring
          rw [hf_eq]
        · dsimp only [F]
          rw [Set.indicator_of_notMem (mt hmem_iff.mp hbu)]
          have hf0 : f ⟪u, ν⟫ = 0 := by
            dsimp only [f]; simp only [hfiber ⟪u, ν⟫, hbu, ↓reduceIte, measure_empty]
          rw [hf0, mul_zero]
      rw [hcongr]
      change ∫⁻ u,
        ((fun u ↦ ENNReal.ofReal (p dt 0 u)) * (f ∘ fun u ↦ ⟪u, ν⟫)) u ∂volume = _
      rw [← lintegral_withDensity_eq_lintegral_mul volume hmeas_p (hf_meas.comp hmeas_in)]
      change ∫⁻ u, f ⟪u, ν⟫ ∂(stepMeasure p dt) = _
      rw [← lintegral_map hf_meas hmeas_in]
      change ∫⁻ r, (Measure.pi fun _ : Fin N ↦ μ) (Prod.mk r ⁻¹' Sb) ∂μ = _
      rw [← Measure.prod_apply hSb_meas,
        hmp.measure_preimage (measurableSet_shiftStaySet (N + 1) b).nullMeasurableSet]

private lemma discreteChainIntegral_halfspace_eq
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {dt : ℝ} (hdt : 0 < dt) (c : ℝ) (ν : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral p {w | c < ⟪w, ν⟫} dt N y volume =
      (Measure.pi fun _ : Fin N ↦ projMeasure p dt ν).real
        (shiftStaySet N (c - ⟪y, ν⟫)) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hnn := discreteChainIntegral_nonneg (fun _ hs a b ↦ hp.nonneg hs a b)
    {w | c < ⟪w, ν⟫} hdt N y volume
  rw [measureReal_def, ← discreteChainIntegral_halfspace_eq_ennreal hsys hdt c ν N y,
    ENNReal.toReal_ofReal hnn]

private lemma multiTimeChainIntegral_append_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {ss₁ ss₂ : List ℝ} (hss₁ : ∀ s ∈ ss₁, 0 < s) (hss₂ : ∀ s ∈ ss₂, 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral p U (ss₁ ++ ss₂) x volume ≤
      multiTimeChainIntegral p U ss₁ x volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  induction ss₁ generalizing x with
  | nil =>
      rw [List.nil_append, multiTimeChainIntegral_nil]
      exact ambient_chain_le_one hsys hU hss₂ x
  | cons s ss₁ ih =>
      have hs : 0 < s := hss₁ s List.mem_cons_self
      have hss₁' : ∀ r ∈ ss₁, 0 < r := fun r hr ↦ hss₁ r (List.mem_cons_of_mem s hr)
      have hss_all' : ∀ r ∈ ss₁ ++ ss₂, 0 < r := fun r hr ↦ by
        rcases List.mem_append.mp hr with h1 | h2
        · exact hss₁' r h1
        · exact hss₂ r h2
      rw [List.cons_append, multiTimeChainIntegral_cons, multiTimeChainIntegral_cons]
      refine setIntegral_mono_on
        (integrableOn_mul_chain_ambient hsys hU hs hss_all' x)
        (integrableOn_mul_chain_ambient hsys hU hs hss₁' x) hU fun y _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (ih hss₁' y) (hp.nonneg hs x y)

private lemma multiTimeChainIntegral_merge_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral p U (s₁ :: s₂ :: ss) x volume ≤
      multiTimeChainIntegral p U ((s₁ + s₂) :: ss) x volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ multiTimeChainIntegral p U ss z volume
  have hg_meas : Measurable g := measurable_multiTimeChainIntegral (μ := volume) hp.measurable U ss
  have hg_nn : ∀ z, 0 ≤ g z :=
    fun z ↦ multiTimeChainIntegral_nonneg (fun _ ht a b ↦ hp.nonneg ht a b) U volume hss z
  have hprod_meas : Measurable
      (fun yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s₁ x yz.1 * (p s₂ yz.1 yz.2 * g yz.2)) :=
    (hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
      ((hp.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (hg_meas.comp measurable_snd))
  have hprod_int : Integrable
      (fun yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s₁ x yz.1 * (p s₂ yz.1 yz.2 * g yz.2)) (volume.prod (volume.restrict U)) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · dsimp only
      exact (integrableOn_mul_chain_ambient hsys hU hs₂ hss y).const_mul (p s₁ x y)
    · refine (hp.integrable hs₁ x).mono'
        hprod_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hss2 : ∀ r ∈ s₂ :: ss, 0 < r := fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hr'; exacts [hs₂, hss r hr']
      calc ∫ z in U, ‖p s₁ x y * (p s₂ y z * g z)‖
          = ∫ z in U, p s₁ x y * (p s₂ y z * g z) :=
            setIntegral_congr_fun hU fun z _ ↦ Real.norm_of_nonneg
              (mul_nonneg (hp.nonneg hs₁ x y) (mul_nonneg (hp.nonneg hs₂ y z) (hg_nn z)))
        _ = p s₁ x y * ∫ z in U, p s₂ y z * g z := integral_const_mul _ _
        _ ≤ p s₁ x y * 1 := mul_le_mul_of_nonneg_left
            (ambient_chain_le_one hsys hU hss2 y) (hp.nonneg hs₁ x y)
        _ = p s₁ x y := mul_one _
  have houter_int : Integrable (fun y ↦ p s₁ x y * ∫ z in U, p s₂ y z * g z) volume :=
    hprod_int.integral_prod_left.congr
      (ae_of_all _ fun y ↦ by dsimp only; exact integral_const_mul _ _)
  simp_rw [multiTimeChainIntegral_cons]
  calc ∫ y in U, p s₁ x y * ∫ z in U, p s₂ y z * g z
      ≤ ∫ y, p s₁ x y * ∫ z in U, p s₂ y z * g z :=
        setIntegral_le_integral houter_int (ae_of_all _ fun y ↦ mul_nonneg (hp.nonneg hs₁ x y)
          (integral_nonneg fun z ↦ mul_nonneg (hp.nonneg hs₂ y z) (hg_nn z)))
    _ = ∫ y, ∫ z in U, p s₁ x y * (p s₂ y z * g z) :=
        integral_congr_ae (ae_of_all _ fun y ↦ (integral_const_mul _ _).symm)
    _ = ∫ z in U, ∫ y, p s₁ x y * (p s₂ y z * g z) := integral_integral_swap hprod_int
    _ = ∫ z in U, p (s₁ + s₂) x z * g z := by
        refine setIntegral_congr_fun hU fun z _ ↦ ?_
        have hmul : (fun y ↦ p s₁ x y * (p s₂ y z * g z)) =
            fun y ↦ (p s₁ x y * p s₂ y z) * g z := by ext y; ring
        rw [hmul, integral_mul_const]
        have hck := hp.chapmanKolmogorov hs₁ hs₂ x z
        rw [setIntegral_univ] at hck
        rw [← hck]

private lemma multiTimeChainIntegral_replicate_merge_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {dt : ℝ} (hdt : 0 < dt) {K : ℕ} (hK : 1 ≤ K)
    {ss : List ℝ} (hss : ∀ s ∈ ss, 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral p U (List.replicate K dt ++ ss) x volume ≤
      multiTimeChainIntegral p U (((K : ℝ) * dt) :: ss) x volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  induction K generalizing x with
  | zero => omega
  | succ K ih =>
      rcases K with _ | K
      · simp
      · have hK1 : 1 ≤ K + 1 := by omega
        have hss_rep : ∀ r ∈ List.replicate (K + 1) dt ++ ss, 0 < r := fun r hr ↦ by
          rcases List.mem_append.mp hr with h1 | h2
          · exact (List.mem_replicate.mp h1).2.symm ▸ hdt
          · exact hss r h2
        have hKdt : 0 < ((K + 1 : ℕ) : ℝ) * dt := by positivity
        have hss_m : ∀ r ∈ (((K + 1 : ℕ) : ℝ) * dt) :: ss, 0 < r := fun r hr ↦ by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hKdt
          · exact hss r hr'
        calc multiTimeChainIntegral p U (List.replicate (K + 1 + 1) dt ++ ss) x volume
            = multiTimeChainIntegral p U (dt :: (List.replicate (K + 1) dt ++ ss)) x volume := rfl
          _ ≤ multiTimeChainIntegral p U (dt :: (((K + 1 : ℕ) : ℝ) * dt) :: ss) x volume := by
              rw [multiTimeChainIntegral_cons, multiTimeChainIntegral_cons]
              refine setIntegral_mono_on
                (integrableOn_mul_chain_ambient hsys hU hdt hss_rep x)
                (integrableOn_mul_chain_ambient hsys hU hdt hss_m x) hU fun y _ ↦
                  mul_le_mul_of_nonneg_left (ih hK1 y) (hp.nonneg hdt x y)
          _ ≤ multiTimeChainIntegral p U ((dt + ((K + 1 : ℕ) : ℝ) * dt) :: ss) x volume :=
              multiTimeChainIntegral_merge_le hsys hU hdt hKdt hss x
          _ = multiTimeChainIntegral p U ((((K + 1 + 1 : ℕ) : ℝ) * dt) :: ss) x volume := by
              congr 2; push_cast; ring

private lemma discreteChainIntegral_coarsen_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    {dt : ℝ} (hdt : 0 < dt) {K N M : ℕ} (hK : 1 ≤ K) (hKM : K * N ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral p U dt M x volume ≤
      discreteChainIntegral p U ((K : ℝ) * dt) N x volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hstep1 : discreteChainIntegral p U dt M x volume ≤
      discreteChainIntegral p U dt (K * N) x volume := by
    rw [discreteChainIntegral_def, discreteChainIntegral_def]
    have hsplit : List.replicate M dt =
        List.replicate (K * N) dt ++ List.replicate (M - K * N) dt := by
      rw [← List.replicate_add, Nat.add_sub_of_le hKM]
    rw [hsplit]
    exact multiTimeChainIntegral_append_le hsys hU
      (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt)
      (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x
  refine hstep1.trans ?_
  clear hKM hstep1 M
  have hKdt : 0 < (K : ℝ) * dt := by positivity
  induction N generalizing x with
  | zero => simp [discreteChainIntegral_zero]
  | succ N ih =>
      have hmul : List.replicate (K * (N + 1)) dt =
          List.replicate K dt ++ List.replicate (K * N) dt := by
        rw [← List.replicate_add]; congr 1; ring
      rw [discreteChainIntegral_def, hmul]
      calc multiTimeChainIntegral p U (List.replicate K dt ++ List.replicate (K * N) dt) x volume
          ≤ multiTimeChainIntegral p U (((K : ℝ) * dt) :: List.replicate (K * N) dt) x volume :=
            multiTimeChainIntegral_replicate_merge_le hsys hU hdt hK
              (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x
        _ ≤ discreteChainIntegral p U ((K : ℝ) * dt) (N + 1) x volume := by
            rw [discreteChainIntegral_succ, multiTimeChainIntegral_cons]
            refine setIntegral_mono_on
              (integrableOn_mul_chain_ambient hsys hU hKdt
                (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hdt) x)
              (integrableOn_mul_chain_ambient hsys hU hKdt
                (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hKdt) x)
              hU fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (hp.nonneg hKdt x y)

private lemma discreteChainIntegral_convex_le_of_step_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B : ℝ} (hB : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hsub : D ⊆ Metric.ball 0 B) (hconv : Convex ℝ D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D)
    {t : ℝ} (ht : 0 < t) {m : ℕ}
    (hdt_le : t / (2 : ℝ) ^ m ≤ boundaryDist D y ^ α) :
    discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) y volume ≤
      (Real.sqrt 2 / tailLowerConst) * boundaryDist D y ^ (α / 2) * t ^ (-(1 : ℝ) / 2) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hd : 1 ≤ d := hsys.one_le_dim
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_subset_ball hd hB hsub
  set δ : ℝ := boundaryDist D y
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hD hDc hy
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  set dt : ℝ := t / (2 : ℝ) ^ m
  have hdt : 0 < dt := by positivity
  rcases lt_or_ge t (2 * δ ^ α) with hsmall | hlarge
  · have hpow : (2 * δ ^ α) ^ (-(1 : ℝ) / 2) ≤ t ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht hsmall.le (by norm_num)
    have hsimp : (2 * δ ^ α) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ * δ ^ (-(α / 2)) := by
      rw [Real.mul_rpow (by positivity) hδα.le, ← Real.rpow_mul hδ.le,
        Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div,
        show α * -(1 / 2 : ℝ) = -(α / 2) by ring]
    have h1 : (Real.sqrt 2 / tailLowerConst) * δ ^ (α / 2) * (2 * δ ^ α) ^ (-(1 : ℝ) / 2) =
        tailLowerConst⁻¹ := by
      rw [hsimp, show (Real.sqrt 2 / tailLowerConst) * δ ^ (α / 2) *
          ((Real.sqrt 2)⁻¹ * δ ^ (-(α / 2))) = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) *
          tailLowerConst⁻¹ * (δ ^ (α / 2) * δ ^ (-(α / 2))) by ring,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', ← Real.rpow_add hδ, add_neg_cancel,
        Real.rpow_zero]; ring
    calc discreteChainIntegral p D dt (2 ^ m) y volume
        ≤ 1 := ambient_discrete_le_one hsys hD.measurableSet hdt (2 ^ m) y
      _ ≤ tailLowerConst⁻¹ := (one_le_inv₀ tailLowerConst_pos).mpr tailLowerConst_lt_one.le
      _ = (Real.sqrt 2 / tailLowerConst) * δ ^ (α / 2) *
            (2 * δ ^ α) ^ (-(1 : ℝ) / 2) := h1.symm
      _ ≤ (Real.sqrt 2 / tailLowerConst) * δ ^ (α / 2) * t ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) tailLowerConst_pos.le)
              (Real.rpow_nonneg hδ.le _))
  · let K : ℕ := Nat.ceil (δ ^ α / dt)
    have hratio_ge1 : 1 ≤ δ ^ α / dt := (one_le_div hdt).mpr hdt_le
    have hK_ge1 : 1 ≤ K := by exact_mod_cast hratio_ge1.trans (Nat.le_ceil _)
    have hKdt_ge : δ ^ α ≤ (K : ℝ) * dt := (div_le_iff₀ hdt).mp (Nat.le_ceil _)
    have hKdt_le : (K : ℝ) * dt ≤ 2 * δ ^ α := by
      have hle2 : (K : ℝ) ≤ 2 * (δ ^ α / dt) := by
        linarith [Nat.ceil_lt_add_one (a := δ ^ α / dt) (by positivity)]
      calc (K : ℝ) * dt ≤ 2 * (δ ^ α / dt) * dt := mul_le_mul_of_nonneg_right hle2 hdt.le
        _ = 2 * δ ^ α := by field_simp [hdt.ne']
    have hKdt_pos : 0 < (K : ℝ) * dt := hδα.trans_le hKdt_ge
    let N : ℕ := 2 ^ m / K
    have hKN_le : K * N ≤ 2 ^ m := Nat.mul_div_le (2 ^ m) K
    have hlt_succ : 2 ^ m < K * (N + 1) := by
      simpa only [mul_comm K] using Nat.lt_mul_div_succ (2 ^ m) (by omega : 0 < K)
    have hN1_gt : t / (2 * δ ^ α) < (N : ℝ) + 1 := by
      have hcast : ((2 ^ m : ℕ) : ℝ) < (K : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast hlt_succ
      have ht_eq : ((2 ^ m : ℕ) : ℝ) * dt = t := by
        simp only [dt, Nat.cast_pow, Nat.cast_ofNat]; exact mul_div_cancel₀ t (by positivity)
      have ht_lt : t < (2 * δ ^ α) * ((N : ℝ) + 1) :=
        calc t = ((2 ^ m : ℕ) : ℝ) * dt := ht_eq.symm
          _ < (K : ℝ) * ((N : ℝ) + 1) * dt := mul_lt_mul_of_pos_right hcast hdt
          _ = ((K : ℝ) * dt) * ((N : ℝ) + 1) := by ring
          _ ≤ (2 * δ ^ α) * ((N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hKdt_le (by positivity)
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨Q, ν, hν_norm, hD_half, hy_dist⟩ :=
      exists_supporting_halfspace_convex hd hB hD hsub hconv hy
    let H : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪Q, ν⟫ < ⟪w, ν⟫}
    have hH_meas : MeasurableSet H :=
      measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable
    have hD_sub_H : D ⊆ H := fun w hw ↦ by
      have hpos := hD_half w hw; rw [inner_sub_left] at hpos; exact sub_pos.mp hpos
    have hsub_eq : ⟪Q, ν⟫ - ⟪y, ν⟫ = -δ := by
      change ⟪y - Q, ν⟫ = δ at hy_dist; rw [← hy_dist, inner_sub_left]; ring
    have : IsProbabilityMeasure (projMeasure p ((K : ℝ) * dt) ν) :=
      isProbabilityMeasure_projMeasure hsys hKdt_pos ν
    have htail : tailLowerConst ≤ (projMeasure p ((K : ℝ) * dt) ν).real (Ici δ) :=
      projMeasure_Ici_ge hsys hδ hKdt_ge hν_norm
    have hsqrt_bound : (Real.sqrt ((N : ℝ) + 1))⁻¹ ≤
        Real.sqrt 2 * δ ^ (α / 2) * t ^ (-(1 : ℝ) / 2) := by
      refine (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hN1_gt.le)).trans_eq ?_
      rw [Real.sqrt_div ht.le, inv_div, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (δ ^ α), ← Real.rpow_mul hδ.le,
        Real.sqrt_eq_rpow t, div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_div,
        show α * (1 / 2) = α / 2 by ring]
    calc discreteChainIntegral p D dt (2 ^ m) y volume
        ≤ discreteChainIntegral p D ((K : ℝ) * dt) N y volume :=
          discreteChainIntegral_coarsen_le hsys hD.measurableSet hdt hK_ge1 hKN_le y
      _ ≤ discreteChainIntegral p H ((K : ℝ) * dt) N y volume :=
          discreteChainIntegral_mono_domain hp.measurable (fun _ hs a b ↦ hp.nonneg hs a b)
            (fun _ hs a ↦ hp.integrable hs a)
            (fun _ hs a ↦ ambient_integral_le_one hsys hs a)
            hD.measurableSet hH_meas hD_sub_H hKdt_pos N y
      _ = (Measure.pi fun _ : Fin N ↦ projMeasure p ((K : ℝ) * dt) ν).real
            (shiftStaySet N (-δ)) := by
          rw [discreteChainIntegral_halfspace_eq hsys hKdt_pos ⟪Q, ν⟫ ν N y, hsub_eq]
      _ ≤ tailLowerConst⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹ :=
          shiftStayProb_le (projMeasure p ((K : ℝ) * dt) ν)
            (projMeasure_map_neg hsys hKdt_pos ν) hδ tailLowerConst_pos htail N
      _ ≤ tailLowerConst⁻¹ * (Real.sqrt 2 * δ ^ (α / 2) * t ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_bound (inv_nonneg.mpr tailLowerConst_pos.le)
      _ = (Real.sqrt 2 / tailLowerConst) * δ ^ (α / 2) * t ^ (-(1 : ℝ) / 2) := by ring

private lemma oneStep_ball_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B : ℝ} (hB : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : D ⊆ Metric.ball 0 B)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ D) :
    ∫ w in D, p ((2 * B) ^ α) z w ≤ 1 - tailLowerConst := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hd : 1 ≤ d := hsys.one_le_dim
  set T : ℝ := (2 * B) ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) α
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪w - z, e₀⟫ < 2 * B}
  let S' : Set (EuclideanSpace ℝ (Fin d)) := {u | ⟪u, e₀⟫ ∈ Iio (2 * B)}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt ((continuous_id.sub continuous_const).inner continuous_const).measurable
      measurable_const
  have hS'_meas : MeasurableSet S' :=
    (continuous_id.inner continuous_const).measurable measurableSet_Iio
  have hD_sub_S : D ⊆ S := fun w hw ↦ by
    have hwB : ‖w‖ < B := by simpa [Metric.mem_ball, dist_zero_right] using hsub hw
    have hzB : ‖z‖ < B := by simpa [Metric.mem_ball, dist_zero_right] using hsub hz
    calc ⟪w - z, e₀⟫ ≤ ‖w - z‖ * ‖e₀‖ := real_inner_le_norm _ _
      _ = ‖w - z‖ := by rw [he₀, mul_one]
      _ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
      _ < 2 * B := by linarith
  have hshift : (∫ w in S, p T z w) = ∫ u in S', p T 0 u := by
    rw [← integral_indicator hS_meas, ← integral_indicator hS'_meas,
      ← integral_add_left_eq_self (fun w ↦ S.indicator (p T z) w) z]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hmem : z + u ∈ S ↔ u ∈ S' := by simp [S, S', add_sub_cancel_left]
    by_cases hu : u ∈ S'
    · dsimp only
      rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
      have ht := hsys.translate hT 0 u z
      rw [zero_add, add_comm u z] at ht; exact ht
    · dsimp only
      rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  have : IsProbabilityMeasure (projMeasure p T e₀) :=
    isProbabilityMeasure_projMeasure hsys hT e₀
  have hcompl : (projMeasure p T e₀).real (Iio (2 * B)) =
      1 - (projMeasure p T e₀).real (Ici (2 * B)) := by
    rw [show Iio (2 * B) = (Ici (2 * B))ᶜ from Set.compl_Ici.symm,
      probReal_compl_eq_one_sub measurableSet_Ici]
  have htail : tailLowerConst ≤ (projMeasure p T e₀).real (Ici (2 * B)) :=
    projMeasure_Ici_ge hsys (by positivity) le_rfl he₀
  calc ∫ w in D, p T z w
      ≤ ∫ w in S, p T z w :=
        setIntegral_mono_set (hp.integrableOn_set hT z S)
          (ae_of_all _ fun w ↦ hp.nonneg hT z w) hD_sub_S.eventuallySubset
    _ = (projMeasure p T e₀).real (Iio (2 * B)) := by
        rw [hshift, projMeasure_real_apply hsys hT e₀ measurableSet_Iio]
    _ = 1 - (projMeasure p T e₀).real (Ici (2 * B)) := hcompl
    _ ≤ 1 - tailLowerConst := by linarith

private lemma discreteChainIntegral_ball_decay
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B : ℝ} (hB : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : MeasurableSet D) (hsub : D ⊆ Metric.ball 0 B)
    (r : ℕ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ D) :
    discreteChainIntegral p D ((2 * B) ^ α) r z volume ≤ (1 - tailLowerConst) ^ r := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  set T : ℝ := (2 * B) ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) α
  have hθ_nn : 0 ≤ 1 - tailLowerConst := by linarith [tailLowerConst_lt_one]
  induction r generalizing z with
  | zero => simp [discreteChainIntegral_zero]
  | succ r ih =>
      rw [discreteChainIntegral_succ, pow_succ']
      calc ∫ w in D, p T z w * discreteChainIntegral p D T r w volume
          ≤ ∫ w in D, p T z w * (1 - tailLowerConst) ^ r := by
            refine setIntegral_mono_on
              (integrableOn_mul_chain_ambient hsys hD_meas hT
                (fun _ hs ↦ (List.mem_replicate.mp hs).2.symm ▸ hT) z)
              ((hp.integrableOn_set hT z D).mul_const _) hD_meas fun w hw ↦
                mul_le_mul_of_nonneg_left (ih hw) (hp.nonneg hT z w)
        _ = (∫ w in D, p T z w) * (1 - tailLowerConst) ^ r := integral_mul_const _ _
        _ ≤ (1 - tailLowerConst) * (1 - tailLowerConst) ^ r :=
            mul_le_mul_of_nonneg_right (oneStep_ball_le hsys hB hsub hz)
              (pow_nonneg hθ_nn r)

private lemma multiTimeChainIntegral_append_ball_decay
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {B : ℝ} (hB : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : MeasurableSet D) (hsub : D ⊆ Metric.ball 0 B)
    {ss : List ℝ} (hss_ne : ss ≠ []) (hss : ∀ s ∈ ss, 0 < s)
    (r : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    multiTimeChainIntegral p D (ss ++ List.replicate r ((2 * B) ^ α)) y volume ≤
      (1 - tailLowerConst) ^ r * multiTimeChainIntegral p D ss y volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  set T : ℝ := (2 * B) ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) α
  induction ss generalizing y with
  | nil => exact absurd rfl hss_ne
  | cons s rest ih =>
      have hs : 0 < s := hss s List.mem_cons_self
      have hrest : ∀ u ∈ rest, 0 < u := fun u hu ↦ hss u (List.mem_cons_of_mem s hu)
      have hrep : ∀ u ∈ List.replicate r T, 0 < u :=
        fun _ hu ↦ (List.mem_replicate.mp hu).2.symm ▸ hT
      have happ : ∀ u ∈ rest ++ List.replicate r T, 0 < u := fun u hu ↦ by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hrest u h1
        · exact hrep u h2
      cases rest with
      | nil =>
          rw [List.cons_append, List.nil_append, multiTimeChainIntegral_cons,
            multiTimeChainIntegral_singleton]
          calc ∫ z in D, p s y z * multiTimeChainIntegral p D (List.replicate r T) z volume
              ≤ ∫ z in D, p s y z * (1 - tailLowerConst) ^ r := by
                refine setIntegral_mono_on
                  (integrableOn_mul_chain_ambient hsys hD_meas hs hrep y)
                  ((hp.integrableOn_set hs y D).mul_const _) hD_meas fun z hz ↦
                    mul_le_mul_of_nonneg_left
                      (discreteChainIntegral_ball_decay hsys hB hD_meas hsub r hz)
                      (hp.nonneg hs y z)
            _ = (∫ z in D, p s y z) * (1 - tailLowerConst) ^ r := integral_mul_const _ _
            _ = (1 - tailLowerConst) ^ r * ∫ z in D, p s y z := mul_comm _ _
      | cons s' tail =>
          rw [List.cons_append, multiTimeChainIntegral_cons, multiTimeChainIntegral_cons]
          have hint_rhs : IntegrableOn (fun z ↦ p s y z *
              ((1 - tailLowerConst) ^ r *
                multiTimeChainIntegral p D (s' :: tail) z volume)) D volume :=
            ((integrableOn_mul_chain_ambient hsys hD_meas hs hrest y).const_mul
              ((1 - tailLowerConst) ^ r)).congr (ae_of_all _ fun z ↦ by ring)
          calc ∫ z in D, p s y z *
                multiTimeChainIntegral p D ((s' :: tail) ++ List.replicate r T) z volume
              ≤ ∫ z in D, p s y z *
                  ((1 - tailLowerConst) ^ r *
                    multiTimeChainIntegral p D (s' :: tail) z volume) :=
                setIntegral_mono_on (integrableOn_mul_chain_ambient hsys hD_meas hs happ y)
                  hint_rhs hD_meas fun z _ ↦
                    mul_le_mul_of_nonneg_left (ih (List.cons_ne_nil _ _) hrest z) (hp.nonneg hs y z)
            _ = ∫ z in D, (1 - tailLowerConst) ^ r *
                  (p s y z * multiTimeChainIntegral p D (s' :: tail) z volume) :=
                setIntegral_congr_fun hD_meas fun z _ ↦ by ring
            _ = (1 - tailLowerConst) ^ r *
                  ∫ z in D, p s y z * multiTimeChainIntegral p D (s' :: tail) z volume :=
                integral_const_mul _ _

/-- Uniform dyadic convex-domain chain decay and large-time ball geometric decay for any isotropic
$\alpha$-stable or Brownian exit process. -/
theorem IsIsotropicStableExitProcess.exists_convex_chain_bounds
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      (∀ {B : ℝ} (_ : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
        (_ : IsOpen D) (_ : D ⊆ Metric.ball 0 B) (_ : Convex ℝ D)
        {y : EuclideanSpace ℝ (Fin d)} (_ : y ∈ D)
        {t : ℝ} (_ : 0 < t) {m : ℕ}
        (_ : t / (2 : ℝ) ^ m ≤ boundaryDist D y ^ α),
        discreteChainIntegral p D (t / (2 : ℝ) ^ m) (2 ^ m) y volume ≤
          C * boundaryDist D y ^ (α / 2) * t ^ (-(1 : ℝ) / 2)) ∧
      (∀ {B : ℝ} (_ : 0 < B) {D : Set (EuclideanSpace ℝ (Fin d))}
        (_ : IsOpen D) (_ : D ⊆ Metric.ball 0 B)
        {ss : List ℝ} (_ : ss ≠ []) (_ : ∀ s ∈ ss, 0 < s)
        (r : ℕ) (y : EuclideanSpace ℝ (Fin d)),
        multiTimeChainIntegral p D (ss ++ List.replicate r ((2 * B) ^ α)) y volume ≤
          θ ^ r * multiTimeChainIntegral p D ss y volume) := by
  refine ⟨Real.sqrt 2 / tailLowerConst, 1 - tailLowerConst,
    div_pos (Real.sqrt_pos.mpr two_pos) tailLowerConst_pos,
    sub_pos.mpr tailLowerConst_lt_one, sub_lt_self 1 tailLowerConst_pos, ?_, ?_⟩
  · intro B hB D hD hsub hconv y hy t ht m hdt_le
    exact discreteChainIntegral_convex_le_of_step_le hsys hB hD hsub hconv hy ht hdt_le
  · intro B hB D hD hsub ss hss_ne hss r y
    exact multiTimeChainIntegral_append_ball_decay hsys hB hD.measurableSet hsub hss_ne hss r y

end ChainBounds

end SparreAndersenAndChains

end ProbabilityTheory
