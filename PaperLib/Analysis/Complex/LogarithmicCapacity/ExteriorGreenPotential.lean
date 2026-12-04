module

public import PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorCapacity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Inverse Joukowsky Map, Scaled Exterior Conformal Map, and Green's Potential

This module defines the exterior inverse Joukowsky branch `Complex.invJoukowsky`, characterizes
admissible compact planar domains `Complex.IsAdmissibleCompactDomain` (closures of planar Jordan
domains and nondegenerate Euclidean segments), and constructs both the canonical scaled exterior
conformal mapping `Complex.scaledExteriorConformalMap` and the exterior Green's potential
`Complex.exteriorGreenPotential` (establishing continuity, positivity, cobounded linear growth,
sublevel compactness, and explicit evaluations on closed discs and segments).

## Main declarations

* `Complex.invJoukowsky`, `Complex.invJoukowsky_def`, `Complex.bijOn_invJoukowsky`,
  `Complex.one_lt_norm_invJoukowsky`, `Complex.invJoukowsky_add_inv_div_two`,
  `Complex.invJoukowsky_joukowsky`, `Complex.differentiableOn_invJoukowsky`,
  `Complex.invJoukowsky_neg`, `Complex.tendsto_invJoukowsky_div_id`: exterior inverse Joukowsky
  mapping on `ℂ \ [-1, 1]`.
* `Complex.IsAdmissibleCompactDomain`, `Complex.isAdmissibleCompactDomain_def`,
  `Complex.isAdmissibleCompactDomain_iff`,
  `Complex.isAdmissibleCompactDomain_closure_of_isJordanDomain`,
  `Complex.isAdmissibleCompactDomain_closedBall`, `Complex.isAdmissibleCompactDomain_segment`,
  `Complex.isAdmissibleCompactDomain_ofReal_Icc`, `Complex.IsAdmissibleCompactDomain.isCompact`,
  `Complex.IsAdmissibleCompactDomain.isConnected`, `Complex.IsAdmissibleCompactDomain.nonempty`,
  `Complex.IsAdmissibleCompactDomain.logCapacity_pos`,
  `Complex.not_isAdmissibleCompactDomain_empty`,
  `Complex.not_isAdmissibleCompactDomain_singleton`, `Complex.not_isAdmissibleCompactDomain_pair`:
  admissible compact domains and positive/negative witnesses.
* `Complex.scaledExteriorConformalMap`, `Complex.scaledExteriorConformalMap_def`,
  `Complex.scaledExteriorConformalMap_closure_of_isJordanDomain`,
  `Complex.scaledExteriorConformalMap_segment_of_notMem`,
  `Complex.scaledExteriorConformalMap_segment_of_mem`,
  `Complex.differentiableOn_scaledExteriorConformalMap`,
  `Complex.bijOn_scaledExteriorConformalMap`, `Complex.norm_scaledExteriorConformalMap_frontier`,
  `Complex.tendsto_scaledExteriorConformalMap_div_id`,
  `Complex.tendsto_deriv_scaledExteriorConformalMap`,
  `Complex.tendsto_norm_deriv_scaledExteriorConformalMap`,
  `Complex.tendsto_norm_scaledExteriorConformalMap_div_norm`: canonical scaled exterior conformal
  mapping and infinity normalizations.
* `Complex.exteriorGreenPotential`, `Complex.exteriorGreenPotential_def`,
  `Complex.exteriorGreenPotential_of_mem`, `Complex.exteriorGreenPotential_of_notMem`,
  `Complex.logCapacity_le_exteriorGreenPotential`, `Complex.exteriorGreenPotential_pos`,
  `Complex.logCapacity_lt_exteriorGreenPotential_iff`,
  `Complex.exteriorGreenPotential_eq_logCapacity_iff`, `Complex.continuous_exteriorGreenPotential`,
  `Complex.tendsto_div_norm_exteriorGreenPotential_cobounded`,
  `Complex.tendsto_exteriorGreenPotential_cobounded_atTop`,
  `Complex.isCompact_sublevel_exteriorGreenPotential`, `Complex.exteriorGreenPotential_closedBall`,
  `Complex.exteriorGreenPotential_segment`, `Complex.exteriorGreenPotential_ofReal_Icc_neg_one_one`:
  exterior Green's potential.
-/

public section

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate Interval Real Topology

namespace Complex

/-! ### Section 1: Exterior Inverse Joukowsky Mapping -/

section Joukowsky

private lemma eventually_ne_zero_cobounded'' : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 :=
  eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0

private lemma tendsto_cobounded_of_tendsto_div_id'' {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun z ↦ f z / z) (cobounded ℂ) (𝓝 c)) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
  intro R _
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 : ∀ᶠ z in cobounded ℂ, ‖c‖ / 2 ≤ ‖f z / z‖ :=
    ht.norm.eventually (le_mem_nhds (half_lt_self hc_pos))
  have h2 : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * R / ‖c‖) 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2] with z hz1 hz2
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz2)
  rw [norm_div] at hz1
  calc R = (‖c‖ / 2) * (2 * R / ‖c‖) := by field_simp [hc_pos.ne']
    _ ≤ (‖c‖ / 2) * ‖z‖ := by gcongr; exact (le_max_left _ _).trans hz2
    _ ≤ (‖f z‖ / ‖z‖) * ‖z‖ := by gcongr
    _ = ‖f z‖ := div_mul_cancel₀ _ hz_pos.ne'

private lemma tendsto_deriv_cobounded_of_tendsto_div_id {f : ℂ → ℂ} {R : ℝ} {c : ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (ht : Tendsto (fun z ↦ f z / z) (cobounded ℂ) (𝓝 c)) :
    Tendsto (deriv f) (cobounded ℂ) (𝓝 c) := by
  let k : ℂ → ℂ := fun u ↦ if u = 0 then c else u * f u⁻¹
  have hk0 : ContinuousAt k 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hcomp := ht.comp tendsto_inv₀_nhdsNE_zero
    have hk0_eq : k 0 = c := by simp [k]
    rw [hk0_eq]
    exact hcomp.congr' (eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦ by
      simp [k, hu, mul_comm, div_eq_mul_inv])
  have hR_inv : 0 < R⁻¹ := inv_pos.mpr hR
  have hk_diff : DifferentiableOn ℂ k (ball (0 : ℂ) R⁻¹) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self hR_inv))).mp ⟨fun u ⟨hu_ball, hu_ne⟩ ↦ ?_, hk0⟩
    have hu_inv : u⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hu_ne) hR).mp (mem_ball_zero_iff.mp hu_ball)
    have hda : DifferentiableAt ℂ (fun v : ℂ ↦ v * f v⁻¹) u :=
      differentiableAt_id.mul ((hf.differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds hu_inv)).comp u (differentiableAt_id.inv hu_ne))
    have heq : k =ᶠ[𝓝 u] fun v : ℂ ↦ v * f v⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hu_ne] with v hv; simp [k, hv]
    exact (heq.differentiableAt_iff.mpr hda).differentiableWithinAt
  have hk_anal0 : AnalyticAt ℂ k 0 :=
    (hk_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self hR_inv)
  have hdk0 : ContinuousAt (deriv k) 0 := hk_anal0.deriv.continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ k z⁻¹ - z⁻¹ * deriv k z⁻¹) (cobounded ℂ) (𝓝 c) := by
    have hinv_cb : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (𝓝 0) := Filter.tendsto_inv₀_cobounded
    have hk0_eq : k 0 = c := by simp [k]
    have h1 : Tendsto (fun z : ℂ ↦ k z⁻¹) (cobounded ℂ) (𝓝 c) :=
      hk0_eq ▸ hk0.tendsto.comp hinv_cb
    have h2 : Tendsto (fun z : ℂ ↦ z⁻¹ * deriv k z⁻¹) (cobounded ℂ) (𝓝 (0 * deriv k 0)) :=
      hinv_cb.mul (hdk0.tendsto.comp hinv_cb)
    rw [zero_mul] at h2
    simpa using h1.sub h2
  refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; linarith
  have hz_inv_ball : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff, norm_inv]; exact (inv_lt_inv₀ (hR.trans hz) hR).mpr hz
  have hk_da : HasDerivAt k (deriv k z⁻¹) z⁻¹ :=
    (hk_diff.differentiableAt (isOpen_ball.mem_nhds hz_inv_ball)).hasDerivAt
  have hmul_da : HasDerivAt (fun w : ℂ ↦ w * k w⁻¹)
      (1 * k z⁻¹ + z * (deriv k z⁻¹ * -(z ^ 2)⁻¹)) z :=
    (hasDerivAt_id z).mul (hk_da.comp z (hasDerivAt_inv hz_ne))
  have heq : (fun w : ℂ ↦ w * k w⁻¹) =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
    simp [k, hw]
  have hderiv_eq : deriv (fun w : ℂ ↦ w * k w⁻¹) z = deriv f z := heq.deriv_eq
  rw [← hderiv_eq, hmul_da.deriv]
  field_simp [hz_ne]; ring

private abbrev unitSeg : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1

private lemma isCompact_unitSeg : IsCompact unitSeg :=
  isCompact_Icc.image continuous_ofReal

private lemma isCompact_segment' (z₁ z₂ : ℂ) : IsCompact (segment ℝ z₁ z₂) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma bijOn_joukowsky :
    BijOn (fun w : ℂ ↦ (w + w⁻¹) / 2) (closedBall (0 : ℂ) 1)ᶜ unitSegᶜ := by
  let J : ℂ → ℂ := fun w ↦ (w + w⁻¹) / 2
  have hquad : ∀ {w u : ℂ}, w ≠ 0 → u ≠ 0 → J w = J u → (w - u) * (w * u - 1) = 0 := by
    intro w u hw hu hJu
    dsimp only [J] at hJu
    have h1 : (w ^ 2 + 1) * u = (u ^ 2 + 1) * w := by
      field_simp [hw, hu] at hJu; linear_combination hJu
    linear_combination h1
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rintro ⟨x, hx, hJx⟩
    have hw_gt : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_gt; linarith
    let u : ℂ := Complex.exp ((Real.arccos x : ℂ) * I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hJu : J u = (x : ℂ) := by
      have hcos : Complex.cos (Real.arccos x : ℂ) = (x : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_arccos hx.1 hx.2]
      rw [Complex.cos, neg_mul, Complex.exp_neg] at hcos
      exact hcos
    have hJ_eq : J w = J u := by
      have h1 : J w = (x : ℂ) := hJx.symm
      rw [h1, hJu]
    rcases mul_eq_zero.mp (hquad hw_ne hu_ne hJ_eq) with hwu | hprod
    · rw [sub_eq_zero.mp hwu, hu_norm] at hw_gt; linarith
    · have : ‖w * u‖ = 1 := by rw [sub_eq_zero.mp hprod, norm_one]
      rw [norm_mul, hu_norm, mul_one] at this; linarith
  · have hw₁_gt : 1 < ‖w₁‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw₁
    have hw₂_gt : 1 < ‖w₂‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw₂
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw₁_gt; linarith
    have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw₂_gt; linarith
    rcases mul_eq_zero.mp (hquad hw₁_ne hw₂_ne heq) with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have h1 : 1 < ‖w₁ * w₂‖ := by rw [norm_mul]; nlinarith
      rw [sub_eq_zero.mp hprod, norm_one] at h1; linarith
  · let P : ℂ[X] := X ^ 2 - (C (2 * ζ) * X - 1)
    have hdeg_lt : (C (2 * ζ) * X - (1 : ℂ[X])).degree < ((X : ℂ[X]) ^ 2).degree := by
      refine (degree_sub_le _ _).trans_lt ?_
      rw [degree_X_pow]
      exact max_lt (degree_C_mul_X_le (2 * ζ) |>.trans_lt (by norm_num)) (by simp)
    have hdeg_pos : 0 < P.degree := by
      rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]; norm_num
    obtain ⟨w, hw_root⟩ := Complex.exists_root hdeg_pos
    have hw_eq : w ^ 2 - 2 * ζ * w + 1 = 0 := by
      have h := IsRoot.def.mp hw_root
      simp only [P, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at h
      linear_combination h
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_eq
    have hJw : J w = ζ := by
      dsimp only [J]; field_simp [hw_ne]; linear_combination hw_eq
    have hnorm_ne_one : ‖w‖ ≠ 1 := fun h1 ↦ hζ ⟨w.re, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hnorm_ne_one with hlt | hgt
      · refine ⟨w⁻¹, ?_, ?_⟩
        · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
          exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw_ne, hlt⟩
        · dsimp only [J]; rw [inv_inv, add_comm]; exact hJw
      · exact ⟨w, by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hgt, hJw⟩
    · exact abs_le.mp ((Complex.abs_re_le_norm w).trans_eq h1)
    · have hconj : w⁻¹ = conj w := by
        have hmul : w * conj w = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow, ofReal_one]
        exact inv_eq_of_mul_eq_one_right hmul
      rw [← hJw]
      dsimp only [J]
      rw [hconj, Complex.add_conj]
      push_cast; ring

/-- The canonical exterior **inverse Joukowsky mapping** sending `ζ ∈ ℂ \ [-1, 1]` to the unique
`w : ℂ` with `1 < ‖w‖` and `(w + w⁻¹) / 2 = ζ`. -/
@[expose]
noncomputable def invJoukowsky : ℂ → ℂ :=
  Function.invFunOn (fun w : ℂ ↦ (w + w⁻¹) / 2) (closedBall (0 : ℂ) 1)ᶜ

/-- Definitional formula for `Complex.invJoukowsky`. -/
theorem invJoukowsky_def :
    invJoukowsky = Function.invFunOn (fun w : ℂ ↦ (w + w⁻¹) / 2) (closedBall (0 : ℂ) 1)ᶜ := rfl

/-- `Complex.invJoukowsky` maps `(Complex.ofReal '' Set.Icc (-1) 1)ᶜ` bijectively onto
`(Metric.closedBall 0 1)ᶜ`. -/
theorem bijOn_invJoukowsky :
    BijOn invJoukowsky (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ (closedBall (0 : ℂ) 1)ᶜ := by
  have himg := bijOn_joukowsky.image_eq
  refine ⟨fun ζ hζ ↦ ?_, fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have hmem : ζ ∈ (fun w : ℂ ↦ (w + w⁻¹) / 2) '' (closedBall (0 : ℂ) 1)ᶜ := by
      rw [himg]; exact hζ
    rcases hmem with ⟨w, hw, hwζ⟩
    have hinv : invJoukowsky ((w + w⁻¹) / 2) = w := bijOn_joukowsky.invOn_invFunOn.1 hw
    rwa [← hwζ, hinv]
  · have h1 := bijOn_joukowsky.invOn_invFunOn.2 hζ₁
    have h2 := bijOn_joukowsky.invOn_invFunOn.2 hζ₂
    rw [← h1, ← h2]
    exact congrArg (fun w : ℂ ↦ (w + w⁻¹) / 2) heq
  · exact ⟨(w + w⁻¹) / 2, bijOn_joukowsky.mapsTo hw, bijOn_joukowsky.invOn_invFunOn.1 hw⟩

/-- For every `ζ ∉ Complex.ofReal '' Set.Icc (-1) 1`, `1 < ‖invJoukowsky ζ‖`. -/
theorem one_lt_norm_invJoukowsky {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    1 < ‖invJoukowsky ζ‖ := by
  simpa [mem_compl_iff, mem_closedBall_zero_iff] using bijOn_invJoukowsky.mapsTo hζ

/-- Right-inverse Joukowsky identity: `(invJoukowsky ζ + (invJoukowsky ζ)⁻¹) / 2 = ζ` outside
`[-1, 1]`. -/
@[simp, grind =]
theorem invJoukowsky_add_inv_div_two {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    (invJoukowsky ζ + (invJoukowsky ζ)⁻¹) / 2 = ζ :=
  bijOn_joukowsky.invOn_invFunOn.2 hζ

/-- Left-inverse Joukowsky identity: `invJoukowsky ((w + w⁻¹) / 2) = w` for `1 < ‖w‖`. -/
@[simp, grind =]
theorem invJoukowsky_joukowsky {w : ℂ} (hw : 1 < ‖w‖) :
    invJoukowsky ((w + w⁻¹) / 2) = w :=
  bijOn_joukowsky.invOn_invFunOn.1
    (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw)

/-- `Complex.invJoukowsky` is holomorphic on `(Complex.ofReal '' Set.Icc (-1) 1)ᶜ`. -/
theorem differentiableOn_invJoukowsky :
    DifferentiableOn ℂ invJoukowsky (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  have hJ_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (w + w⁻¹) / 2) (closedBall (0 : ℂ) 1)ᶜ := by
    refine (differentiableOn_id.add (differentiableOn_inv.mono fun w hw ↦ ?_)).div_const 2
    have h1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
    exact fun h0 ↦ by rw [mem_singleton_iff.mp h0, norm_zero] at h1; linarith
  have himg := bijOn_joukowsky.image_eq
  rw [← himg]
  exact hJ_diff.invFunOn isClosed_closedBall.isOpen_compl bijOn_joukowsky.injOn

/-- Odd symmetry of `Complex.invJoukowsky` outside `[-1, 1]`. -/
theorem invJoukowsky_neg {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    invJoukowsky (-ζ) = -invJoukowsky ζ := by
  have hw_gt : 1 < ‖-invJoukowsky ζ‖ := by rw [norm_neg]; exact one_lt_norm_invJoukowsky hζ
  have hJ : (-invJoukowsky ζ + (-invJoukowsky ζ)⁻¹) / 2 = -ζ := by
    have h := invJoukowsky_add_inv_div_two hζ
    rw [inv_neg]; linear_combination -h
  rw [← hJ]
  exact invJoukowsky_joukowsky hw_gt

/-- Asymptotic normalization at infinity of `Complex.invJoukowsky`:
`invJoukowsky ζ / ζ → 2` along `Bornology.cobounded ℂ`. -/
theorem tendsto_invJoukowsky_div_id :
    Tendsto (fun ζ ↦ invJoukowsky ζ / ζ) (cobounded ℂ) (𝓝 (2 : ℂ)) := by
  have hdiff_zero : Tendsto (fun ζ ↦ invJoukowsky ζ / ζ - 2) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_norm_cobounded_atTop.inv_tendsto_atTop (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with
      ζ hζ
    have hζ_not : ζ ∉ unitSeg := fun ⟨x, hx, hxeq⟩ ↦ by
      have h1 : ‖ζ‖ ≤ 1 := by
        rw [← hxeq, norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx
      linarith
    have hw_gt := one_lt_norm_invJoukowsky hζ_not
    have hJ : (invJoukowsky ζ + (invJoukowsky ζ)⁻¹) / 2 = ζ := invJoukowsky_add_inv_div_two hζ_not
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ; linarith
    have hid : invJoukowsky ζ / ζ - 2 = -((invJoukowsky ζ)⁻¹ / ζ) := by
      have h1 : (invJoukowsky ζ + (invJoukowsky ζ)⁻¹) = 2 * ζ := by linear_combination 2 * hJ
      field_simp [hζ_ne]; linear_combination h1
    rw [hid, norm_neg, norm_div, norm_inv]
    calc (‖invJoukowsky ζ‖)⁻¹ / ‖ζ‖ ≤ 1 / ‖ζ‖ := by
          have h1 : (‖invJoukowsky ζ‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw_gt.le
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = ‖ζ‖⁻¹ := one_div _
  have h2 := hdiff_zero.add_const (2 : ℂ)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded''] with ζ hζ
  field_simp [hζ]; ring

private lemma continuous_norm_invJoukowsky_ext :
    Continuous (fun ζ : ℂ ↦ by
      classical exact if ζ ∈ unitSeg then (1 : ℝ) else ‖invJoukowsky ζ‖) := by
  classical
  let g : ℂ → ℝ := fun ζ ↦ if ζ ∈ unitSeg then 1 else ‖invJoukowsky ζ‖
  change Continuous g
  rw [continuous_iff_continuousAt]
  intro ζ₀
  by_cases hζ₀ : ζ₀ ∈ unitSeg
  · obtain ⟨x₀, hx₀, rfl⟩ := hζ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε ^ 2 / 10), lt_min one_pos (by positivity), fun ζ hdist ↦ ?_⟩
    by_cases hζ : ζ ∈ unitSeg
    · simp only [g, ite_eq_left hζ, ite_eq_left (mem_image_of_mem _ hx₀), dist_self]; exact hε
    · simp only [g, ite_eq_right hζ, ite_eq_left (mem_image_of_mem _ hx₀)]
      set w : ℂ := invJoukowsky ζ
      have hw_gt : 1 < ‖w‖ := one_lt_norm_invJoukowsky hζ
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_gt; linarith
      set w₀ : ℂ := Complex.exp ((Real.arccos x₀ : ℂ) * I)
      have hcos : Complex.cos (Real.arccos x₀ : ℂ) = (x₀ : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_arccos hx₀.1 hx₀.2]
      have hw₀_norm : ‖w₀‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I (Real.arccos x₀)
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
      have hw₀_inv : w₀⁻¹ = conj w₀ := by
        have hmul : w₀ * conj w₀ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₀_norm, one_pow, ofReal_one]
        exact inv_eq_of_mul_eq_one_right hmul
      have hsum : w₀ + conj w₀ = 2 * (x₀ : ℂ) := by
        have h1 : (w₀ + w₀⁻¹) / 2 = (x₀ : ℂ) := by
          rw [← hcos, Complex.cos, neg_mul, Complex.exp_neg]
        rw [← hw₀_inv]; linear_combination 2 * h1
      have hprod : w₀ * conj w₀ = 1 := by rw [← hw₀_inv]; exact mul_inv_cancel₀ hw₀_ne
      have hfact : (w - w₀) * (w - conj w₀) = 2 * w * (ζ - (x₀ : ℂ)) := by
        have hJ : w ^ 2 + 1 = 2 * ζ * w := by
          have h := invJoukowsky_add_inv_div_two hζ
          change (w + w⁻¹) / 2 = ζ at h
          field_simp [hw_ne] at h; linear_combination h
        calc (w - w₀) * (w - conj w₀) = w ^ 2 - (w₀ + conj w₀) * w + w₀ * conj w₀ := by ring
          _ = (w ^ 2 + 1) - 2 * (x₀ : ℂ) * w := by rw [hsum, hprod]; ring
          _ = 2 * w * (ζ - (x₀ : ℂ)) := by rw [hJ]; ring
      have hsub1 : ‖w‖ - 1 ≤ ‖w - w₀‖ := by
        have := norm_sub_norm_le w w₀; rwa [hw₀_norm] at this
      have hsub2 : ‖w‖ - 1 ≤ ‖w - conj w₀‖ := by
        have := norm_sub_norm_le w (conj w₀); rwa [norm_conj, hw₀_norm] at this
      have hsq_le : (‖w‖ - 1) ^ 2 ≤ 2 * ‖w‖ * ‖ζ - (x₀ : ℂ)‖ := by
        calc (‖w‖ - 1) ^ 2 = (‖w‖ - 1) * (‖w‖ - 1) := sq _
          _ ≤ ‖w - w₀‖ * ‖w - conj w₀‖ :=
              mul_le_mul hsub1 hsub2 (by linarith) (norm_nonneg _)
          _ = ‖2 * w * (ζ - (x₀ : ℂ))‖ := by rw [← norm_mul, hfact]
          _ = 2 * ‖w‖ * ‖ζ - (x₀ : ℂ)‖ := by simp [mul_assoc]
      have hζ_lt1 : ‖ζ - (x₀ : ℂ)‖ < 1 :=
        dist_eq_norm ζ (x₀ : ℂ) ▸ hdist.trans_le (min_le_left _ _)
      have hζ_lt_ε : ‖ζ - (x₀ : ℂ)‖ < ε ^ 2 / 10 :=
        dist_eq_norm ζ (x₀ : ℂ) ▸ hdist.trans_le (min_le_right _ _)
      have hx₀_norm : ‖(x₀ : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx₀
      have hζ_norm : ‖ζ‖ ≤ 2 := by
        have := norm_sub_norm_le ζ (x₀ : ℂ); linarith
      have hw_le5 : ‖w‖ ≤ 5 := by
        have h1 : w = 2 * ζ - w⁻¹ := by
          have h := invJoukowsky_add_inv_div_two hζ
          change (w + w⁻¹) / 2 = ζ at h; linear_combination 2 * h
        have h2 : ‖w‖ ≤ ‖2 * ζ‖ + ‖w⁻¹‖ := by
          calc ‖w‖ = ‖2 * ζ - w⁻¹‖ := congrArg norm h1
            _ ≤ ‖2 * ζ‖ + ‖w⁻¹‖ := norm_sub_le (2 * ζ) w⁻¹
        have h3 : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw_gt.le
        rw [norm_mul, norm_ofNat] at h2; linarith
      have hsq_lt : (‖w‖ - 1) ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg (ζ - (x₀ : ℂ))]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_gt)]
      nlinarith
  · have hopen : IsOpen unitSegᶜ := isCompact_unitSeg.isClosed.isOpen_compl
    have hcont : ContinuousAt (fun ζ ↦ ‖invJoukowsky ζ‖) ζ₀ :=
      (differentiableOn_invJoukowsky.differentiableAt (hopen.mem_nhds hζ₀)).continuousAt.norm
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hζ₀] with ζ (hζ : ζ ∉ unitSeg)
    simp only [g, ite_eq_right hζ]

end Joukowsky

/-! ### Section 2: Admissible Compact Domains, Scaled Conformal Map, and Green's Potential -/

section ExteriorGreenPotential

/-- A subset `K ⊆ ℂ` is an **admissible compact domain** (in the sense of Walsh / Bonizzoni et al.)
if `K` is either the closure of a planar Jordan domain or a nondegenerate Euclidean line segment
`segment ℝ z₁ z₂` with `z₁ ≠ z₂`. -/
@[expose]
def IsAdmissibleCompactDomain (K : Set ℂ) : Prop :=
  (∃ D : Set ℂ, TauCeti.IsJordanDomain D ∧ K = closure D) ∨
    (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂)

/-- Definitional formula for `Complex.IsAdmissibleCompactDomain`. -/
theorem isAdmissibleCompactDomain_def (K : Set ℂ) :
    IsAdmissibleCompactDomain K =
      ((∃ D : Set ℂ, TauCeti.IsJordanDomain D ∧ K = closure D) ∨
        (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂)) := rfl

/-- Characterization of `Complex.IsAdmissibleCompactDomain`. -/
@[grind =]
theorem isAdmissibleCompactDomain_iff (K : Set ℂ) :
    IsAdmissibleCompactDomain K ↔
      (∃ D : Set ℂ, TauCeti.IsJordanDomain D ∧ K = closure D) ∨
        (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂) := Iff.rfl

/-- The closure of every planar Jordan domain is an admissible compact domain. -/
theorem isAdmissibleCompactDomain_closure_of_isJordanDomain {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) : IsAdmissibleCompactDomain (closure D) :=
  Or.inl ⟨D, hD, rfl⟩

/-- Every closed disc `Metric.closedBall z₀ r` of positive radius `0 < r` is an admissible compact
domain. -/
theorem isAdmissibleCompactDomain_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleCompactDomain (Metric.closedBall z₀ r) :=
  Or.inl ⟨Metric.ball z₀ r, TauCeti.isJordanDomain_ball z₀ hr, (closure_ball z₀ hr.ne').symm⟩

/-- Every nondegenerate Euclidean segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`) is an admissible compact
domain. -/
theorem isAdmissibleCompactDomain_segment {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    IsAdmissibleCompactDomain (segment ℝ z₁ z₂) :=
  Or.inr ⟨z₁, z₂, hne, rfl⟩

private lemma ofReal_image_Icc_eq_segment {a b : ℝ} (hab : a ≤ b) :
    Complex.ofReal '' Set.Icc a b = segment ℝ (a : ℂ) (b : ℂ) := by
  rw [segment_eq_image]; ext z; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases heq : a = b
    · subst heq; refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hx_eq : x = a := le_antisymm hx.2 hx.1; simp [hx_eq]
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        div_le_one_of_le₀ (sub_le_sub_right hx.2 a) hba.le⟩, ?_⟩
      simp only [Complex.real_smul]; norm_cast; field_simp [hba.ne']; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) * a + t * b, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, ?_⟩
    simp only [Complex.real_smul]; push_cast; ring

/-- Every real compact interval `Complex.ofReal '' Set.Icc a b` (`a < b`) is an admissible compact
domain. -/
theorem isAdmissibleCompactDomain_ofReal_Icc {a b : ℝ} (hab : a < b) :
    IsAdmissibleCompactDomain (Complex.ofReal '' Set.Icc a b) :=
  (ofReal_image_Icc_eq_segment hab.le).symm ▸
    isAdmissibleCompactDomain_segment (ofReal_injective.ne hab.ne)

/-- Every admissible compact domain is compact. -/
theorem IsAdmissibleCompactDomain.isCompact {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    IsCompact K := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, _, rfl⟩
  · exact hD.isCompact_closure
  · exact isCompact_segment' z₁ z₂

/-- Every admissible compact domain is connected. -/
theorem IsAdmissibleCompactDomain.isConnected {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    IsConnected K := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, _, rfl⟩
  · exact hD.isConnected.closure
  · exact (convex_segment z₁ z₂).isConnected ⟨z₁, left_mem_segment ℝ z₁ z₂⟩

/-- Every admissible compact domain is nonempty. -/
theorem IsAdmissibleCompactDomain.nonempty {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    K.Nonempty := hK.isConnected.nonempty

/-- Every admissible compact domain has strictly positive logarithmic capacity. -/
theorem IsAdmissibleCompactDomain.logCapacity_pos {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    0 < logCapacity K := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · rw [logCapacity_closure_eq_exteriorConformalCapacity hD]
    exact exteriorConformalCapacity_pos hD
  · rw [logCapacity_segment]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) (by norm_num)

/-- Negative witness: `∅` is not an admissible compact domain. -/
theorem not_isAdmissibleCompactDomain_empty : ¬ IsAdmissibleCompactDomain (∅ : Set ℂ) :=
  fun hK ↦ hK.nonempty.ne_empty rfl

/-- Negative witness: a singleton `{z}` is not an admissible compact domain. -/
theorem not_isAdmissibleCompactDomain_singleton (z : ℂ) :
    ¬ IsAdmissibleCompactDomain ({z} : Set ℂ) := by
  intro hK
  have hpos := hK.logCapacity_pos
  rw [logCapacity_singleton] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness: a two-point set `{z₁, z₂}` is not an admissible compact domain. -/
theorem not_isAdmissibleCompactDomain_pair (z₁ z₂ : ℂ) :
    ¬ IsAdmissibleCompactDomain ({z₁, z₂} : Set ℂ) := by
  intro hK
  have hpos := hK.logCapacity_pos
  have hle : logCapacity ({z₁, z₂} : Set ℂ) ≤ 0 := by
    have hfinite : ({z₁, z₂} : Set ℂ).Finite := Set.toFinite _
    rw [logCapacity_of_finite hfinite]
  exact lt_irrefl 0 (hpos.trans_le hle)

/-- Every Euclidean line segment `segment ℝ z₁ z₂` in `ℂ` has empty interior. -/
theorem interior_segment_eq_empty (z₁ z₂ : ℂ) : interior (segment ℝ z₁ z₂) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  have hw_seg : w ∈ segment ℝ z₁ z₂ := interior_subset hw
  rw [segment_eq_image] at hw_seg
  obtain ⟨s, _, rfl⟩ := hw_seg
  let v : ℂ := if z₂ = z₁ then 1 else Complex.I * (z₂ - z₁) / ‖z₂ - z₁‖
  have hv_norm : ‖v‖ = 1 := by
    by_cases hz : z₂ = z₁
    · simp [v, hz]
    · have hne : ‖z₂ - z₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
      simp [v, hz, Complex.norm_I, div_self hne]
  let w' : ℂ := ((1 - s) • z₁ + s • z₂) + ((δ / 2 : ℝ) : ℂ) * v
  have hw'_mem : w' ∈ interior (segment ℝ z₁ z₂) := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg
      (half_pos hδ_pos).le, hv_norm, mul_one]; exact half_lt_self hδ_pos)
  have hw'_seg : w' ∈ segment ℝ z₁ z₂ := interior_subset hw'_mem
  rw [segment_eq_image] at hw'_seg
  obtain ⟨t, _, hw'_eq⟩ := hw'_seg
  have hlin : ((δ / 2 : ℝ) : ℂ) * v = ((t - s : ℝ) : ℂ) * (z₂ - z₁) := by
    have h1 : (1 - t) • z₁ + t • z₂ = ((1 - s) • z₁ + s • z₂) + ((δ / 2 : ℝ) : ℂ) * v := hw'_eq
    simp only [Complex.real_smul, ofReal_sub] at h1 ⊢
    linear_combination -h1
  by_cases hz : z₂ = z₁
  · simp [v, hz, hδ_pos.ne'] at hlin
  · have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz
    have hnorm_ne : ‖z₂ - z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hsub_ne
    have hI : Complex.I * (((δ / 2 : ℝ) / ‖z₂ - z₁‖ : ℝ) : ℂ) = ((t - s : ℝ) : ℂ) := by
      have h2 : ((δ / 2 : ℝ) : ℂ) * (Complex.I * (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)) =
          ((t - s : ℝ) : ℂ) * (z₂ - z₁) := by
        simpa [v, hz] using hlin
      have h3 : (Complex.I * (((δ / 2 : ℝ) / ‖z₂ - z₁‖ : ℝ) : ℂ)) * (z₂ - z₁) =
          ((t - s : ℝ) : ℂ) * (z₂ - z₁) := by
        push_cast at h2 ⊢
        calc (Complex.I * ((δ / 2 : ℂ) / (‖z₂ - z₁‖ : ℂ))) * (z₂ - z₁)
            = (δ / 2 : ℂ) * (Complex.I * (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)) := by ring
          _ = ((t : ℂ) - (s : ℂ)) * (z₂ - z₁) := h2
      exact mul_right_cancel₀ hsub_ne h3
    have him := congrArg Complex.im hI
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, one_mul] at him
    have hpos : 0 < (δ / 2) / ‖z₂ - z₁‖ := div_pos (half_pos hδ_pos) (norm_pos_iff.mpr hsub_ne)
    linarith

/-- For every planar Jordan domain `D`, `interior (closure D) = D`. -/
theorem interior_closure_of_isJordanDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    interior (closure D) = D := by
  have h := hD.isJordanCurve_frontier.interior_closure_jordanInside
  rwa [hD.jordanInside_frontier] at h

/-- For every planar Jordan domain `D`, `frontier (closure D) = frontier D`. -/
theorem frontier_closure_of_isJordanDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    frontier (closure D) = frontier D := by
  rw [frontier, isClosed_closure.closure_eq, interior_closure_of_isJordanDomain hD,
    frontier, hD.isOpen.interior_eq]

/-- Every Euclidean line segment `segment ℝ z₁ z₂` equals its own topological frontier. -/
theorem frontier_segment_eq_self (z₁ z₂ : ℂ) :
    frontier (segment ℝ z₁ z₂) = segment ℝ z₁ z₂ := by
  rw [frontier, (isCompact_segment' z₁ z₂).isClosed.closure_eq, interior_segment_eq_empty,
    Set.sdiff_empty]

/-- If a nondegenerate Euclidean segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`) equals `segment ℝ w₁ w₂`,
then either `w₁ = z₁ ∧ w₂ = z₂` or `w₁ = z₂ ∧ w₂ = z₁`. -/
theorem segment_eq_segment_endpoints {z₁ z₂ w₁ w₂ : ℂ} (hz : z₁ ≠ z₂)
    (heq : segment ℝ z₁ z₂ = segment ℝ w₁ w₂) :
    (w₁ = z₁ ∧ w₂ = z₂) ∨ (w₁ = z₂ ∧ w₂ = z₁) := by
  have hw1 : w₁ ∈ segment ℝ z₁ z₂ := heq ▸ left_mem_segment ℝ w₁ w₂
  have hw2 : w₂ ∈ segment ℝ z₁ z₂ := heq ▸ right_mem_segment ℝ w₁ w₂
  have hz1 : z₁ ∈ segment ℝ w₁ w₂ := heq ▸ left_mem_segment ℝ z₁ z₂
  have hz2 : z₂ ∈ segment ℝ w₁ w₂ := heq ▸ right_mem_segment ℝ z₁ z₂
  rw [segment_eq_image] at hw1 hw2 hz1 hz2
  obtain ⟨t₁, ht₁, rfl⟩ := hw1
  obtain ⟨t₂, ht₂, rfl⟩ := hw2
  obtain ⟨s₁, hs₁, hs1_eq⟩ := hz1
  obtain ⟨s₂, hs₂, hs2_eq⟩ := hz2
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hs1' : (1 - s₁ : ℝ) • ((1 - t₁ : ℝ) • z₁ + t₁ • z₂) +
      s₁ • ((1 - t₂ : ℝ) • z₁ + t₂ • z₂) = z₁ := hs1_eq
  have hs2' : (1 - s₂ : ℝ) • ((1 - t₁ : ℝ) • z₁ + t₁ • z₂) +
      s₂ • ((1 - t₂ : ℝ) • z₁ + t₂ • z₂) = z₂ := hs2_eq
  simp only [Complex.real_smul, ofReal_sub, ofReal_one] at hs1' hs2'
  have hcomb1 : (((1 - s₁) * t₁ + s₁ * t₂ : ℝ) : ℂ) * (z₂ - z₁) = 0 := by
    push_cast; linear_combination hs1'
  have hcomb2 : (((1 - s₂) * t₁ + s₂ * t₂ - 1 : ℝ) : ℂ) * (z₂ - z₁) = 0 := by
    push_cast; linear_combination hs2'
  rw [mul_eq_zero, Complex.ofReal_eq_zero] at hcomb1 hcomb2
  have h1 : (1 - s₁) * t₁ + s₁ * t₂ = 0 := hcomb1.resolve_right hsub_ne
  have h2 : (1 - s₂) * t₁ + s₂ * t₂ = 1 := sub_eq_zero.mp (hcomb2.resolve_right hsub_ne)
  have hmin : min t₁ t₂ ≤ 0 := by nlinarith [hs₁.1, hs₁.2, min_le_left t₁ t₂, min_le_right t₁ t₂]
  have hmax : 1 ≤ max t₁ t₂ := by nlinarith [hs₂.1, hs₂.2, le_max_left t₁ t₂, le_max_right t₁ t₂]
  rcases le_total t₁ t₂ with hle | hle
  · have ht1_eq0 : t₁ = 0 := le_antisymm (by simpa [min_eq_left hle] using hmin) ht₁.1
    have ht2_eq1 : t₂ = 1 := le_antisymm ht₂.2 (by simpa [max_eq_right hle] using hmax)
    subst ht1_eq0; subst ht2_eq1; exact Or.inl ⟨by simp, by simp⟩
  · have ht2_eq0 : t₂ = 0 := le_antisymm (by simpa [min_eq_right hle] using hmin) ht₂.1
    have ht1_eq1 : t₁ = 1 := le_antisymm ht₁.2 (by simpa [max_eq_left hle] using hmax)
    subst ht2_eq0; subst ht1_eq1; exact Or.inr ⟨by simp, by simp⟩

/-- No Euclidean line segment `segment ℝ z₁ z₂` in `ℂ` is the closure of a planar Jordan domain
equal to its interior. -/
theorem not_jordan_of_segment {z₁ z₂ : ℂ} :
    ¬ (TauCeti.IsJordanDomain (interior (segment ℝ z₁ z₂)) ∧
        segment ℝ z₁ z₂ = closure (interior (segment ℝ z₁ z₂))) := by
  rintro ⟨hJ, _⟩
  have hne := hJ.isConnected.nonempty
  rw [interior_segment_eq_empty] at hne
  exact hne.ne_empty rfl

/-- The canonical **scaled exterior conformal mapping** `φ_K : ℂ → ℂ` on an admissible compact
domain `K` (`logCapacity K * exteriorConformalMap D` for a Jordan domain closure `K = closure D`,
and `((z₂ - z₁)/4) * invJoukowsky ((2 μ - (z₁ + z₂))/(z₂ - z₁))` outside `K = segment ℝ z₁ z₂`). -/
noncomputable def scaledExteriorConformalMap (K : Set ℂ) : ℂ → ℂ := by
  classical
  exact if TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K) then
    fun μ ↦ (logCapacity K : ℂ) * exteriorConformalMap (interior K) μ
  else if hseg : ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂ then
    let z₁ := hseg.choose
    let z₂ := hseg.choose_spec.choose
    fun μ ↦ if μ ∈ K then (logCapacity K : ℂ)
      else ((z₂ - z₁) / 4) * invJoukowsky ((2 * μ - (z₁ + z₂)) / (z₂ - z₁))
  else id

/-- Definitional formula for `Complex.scaledExteriorConformalMap`. -/
theorem scaledExteriorConformalMap_def (K : Set ℂ)
    [Decidable (TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K))]
    [Decidable (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂)] [DecidablePred (· ∈ K)] :
    scaledExteriorConformalMap K =
      if TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K) then
        fun μ ↦ (logCapacity K : ℂ) * exteriorConformalMap (interior K) μ
      else if hseg : ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂ then
        let z₁ := hseg.choose
        let z₂ := hseg.choose_spec.choose
        fun μ ↦ if μ ∈ K then (logCapacity K : ℂ)
          else ((z₂ - z₁) / 4) * invJoukowsky ((2 * μ - (z₁ + z₂)) / (z₂ - z₁))
      else id := by
  unfold scaledExteriorConformalMap
  split_ifs with h1 h2
  · rfl
  · funext μ; split_ifs <;> rfl
  · rfl

/-- On the closure of a planar Jordan domain `D`, `Complex.scaledExteriorConformalMap (closure D)`
equals `(logCapacity (closure D) : ℂ) * exteriorConformalMap D μ`. -/
theorem scaledExteriorConformalMap_closure_of_isJordanDomain {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) (μ : ℂ) :
    scaledExteriorConformalMap (closure D) μ =
      (logCapacity (closure D) : ℂ) * exteriorConformalMap D μ := by
  classical
  have hJ : TauCeti.IsJordanDomain (interior (closure D)) ∧
      closure D = closure (interior (closure D)) := by
    rw [interior_closure_of_isJordanDomain hD]; exact ⟨hD, rfl⟩
  rw [scaledExteriorConformalMap_def, ite_eq_left hJ, interior_closure_of_isJordanDomain hD]

private lemma segment_affine_mem_unitSeg_iff {z₁ z₂ μ : ℂ} (hne : z₁ ≠ z₂) :
    (2 * μ - (z₁ + z₂)) / (z₂ - z₁) ∈ unitSeg ↔ μ ∈ segment ℝ z₁ z₂ := by
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · rintro ⟨x, hx, hxeq⟩
    rw [segment_eq_image]
    refine ⟨(x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    have h1 : 2 * μ - (z₁ + z₂) = (x : ℂ) * (z₂ - z₁) := (div_eq_iff hsub_ne).mp hxeq.symm
    push_cast; linear_combination -h1 / 2
  · rw [segment_eq_image]
    rintro ⟨t, ht, rfl⟩
    refine ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    field_simp [hsub_ne]; push_cast; ring

/-- Explicit inverse-Joukowsky formula for `Complex.scaledExteriorConformalMap` outside any
nondegenerate segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`). -/
theorem scaledExteriorConformalMap_segment_of_notMem {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) {μ : ℂ}
    (hμ : μ ∉ segment ℝ z₁ z₂) :
    scaledExteriorConformalMap (segment ℝ z₁ z₂) μ =
      ((z₂ - z₁) / 4) * invJoukowsky ((2 * μ - (z₁ + z₂)) / (z₂ - z₁)) := by
  classical
  have hex : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ z₁ z₂ = segment ℝ w₁ w₂ := ⟨z₁, z₂, hne, rfl⟩
  rw [scaledExteriorConformalMap_def, ite_eq_right not_jordan_of_segment, dite_eq_left hex]
  change (if μ ∈ segment ℝ z₁ z₂ then _ else _) = _
  rw [ite_eq_right hμ]
  obtain ⟨_, hseg_eq⟩ := hex.choose_spec.choose_spec
  set w₁ := hex.choose
  set w₂ := hex.choose_spec.choose
  change ((w₂ - w₁) / 4) * invJoukowsky ((2 * μ - (w₁ + w₂)) / (w₂ - w₁)) = _
  rcases segment_eq_segment_endpoints hne hseg_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change w₁ = z₁ at h1; change w₂ = z₂ at h2
    rw [h1, h2]
  · change w₁ = z₂ at h1; change w₂ = z₁ at h2
    have hnot_u : (2 * μ - (z₁ + z₂)) / (z₂ - z₁) ∉ unitSeg :=
      mt (segment_affine_mem_unitSeg_iff hne).mp hμ
    have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have harg : (2 * μ - (z₂ + z₁)) / (z₁ - z₂) = -((2 * μ - (z₁ + z₂)) / (z₂ - z₁)) := by
      field_simp [hsub_ne, sub_ne_zero.mpr hne]; ring
    rw [h1, h2, harg, invJoukowsky_neg hnot_u]; ring

/-- On a nondegenerate segment `K = segment ℝ z₁ z₂`, `scaledExteriorConformalMap K μ` equals
`logCapacity K` for `μ ∈ K`. -/
theorem scaledExteriorConformalMap_segment_of_mem {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) {μ : ℂ}
    (hμ : μ ∈ segment ℝ z₁ z₂) :
    scaledExteriorConformalMap (segment ℝ z₁ z₂) μ = (logCapacity (segment ℝ z₁ z₂) : ℂ) := by
  classical
  have hex : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ z₁ z₂ = segment ℝ w₁ w₂ := ⟨z₁, z₂, hne, rfl⟩
  rw [scaledExteriorConformalMap_def, ite_eq_right not_jordan_of_segment, dite_eq_left hex]
  simp [hμ]

/-- `Complex.scaledExteriorConformalMap K` is holomorphic on `Kᶜ` for every admissible compact
domain `K`. -/
theorem differentiableOn_scaledExteriorConformalMap {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    DifferentiableOn ℂ (scaledExteriorConformalMap K) Kᶜ := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · have heq : EqOn (scaledExteriorConformalMap (closure D))
        (fun μ ↦ (logCapacity (closure D) : ℂ) * exteriorConformalMap D μ) (closure D)ᶜ :=
      fun μ _ ↦ scaledExteriorConformalMap_closure_of_isJordanDomain hD μ
    exact ((exteriorConformalMap_differentiableOn hD).const_mul _).congr heq
  · let aff : ℂ → ℂ := fun μ ↦ (2 * μ - (z₁ + z₂)) / (z₂ - z₁)
    have haff_diff : DifferentiableOn ℂ aff (segment ℝ z₁ z₂)ᶜ :=
      (((differentiableOn_id.const_mul 2).sub_const (z₁ + z₂)).div_const (z₂ - z₁))
    have haff_maps : MapsTo aff (segment ℝ z₁ z₂)ᶜ unitSegᶜ :=
      fun _ hμ hmem ↦ hμ ((segment_affine_mem_unitSeg_iff hne).mp hmem)
    exact ((differentiableOn_invJoukowsky.comp haff_diff haff_maps).const_mul _).congr
      fun μ hμ ↦ scaledExteriorConformalMap_segment_of_notMem hne hμ

/-- `Complex.scaledExteriorConformalMap K` maps `Kᶜ` bijectively onto
`(Metric.closedBall 0 (logCapacity K))ᶜ`. -/
theorem bijOn_scaledExteriorConformalMap {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    BijOn (scaledExteriorConformalMap K) Kᶜ (closedBall (0 : ℂ) (logCapacity K))ᶜ := by
  have hcap_pos := hK.logCapacity_pos
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · set γ := logCapacity (closure D)
    have hmul_bij : BijOn (fun w : ℂ ↦ (γ : ℂ) * w) (closedBall (0 : ℂ) 1)ᶜ
        (closedBall (0 : ℂ) γ)ᶜ := by
      refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦
        mul_left_cancel₀ (ofReal_ne_zero.mpr hcap_pos.ne') heq, fun ζ hζ ↦ ?_⟩
      · have h1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, norm_real,
          Real.norm_of_nonneg hcap_pos.le]
        exact lt_mul_of_one_lt_right hcap_pos h1
      · refine ⟨ζ / (γ : ℂ), ?_, mul_div_cancel₀ ζ (ofReal_ne_zero.mpr hcap_pos.ne')⟩
        have hγ_lt : γ < ‖ζ‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hζ
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_div, norm_real,
          Real.norm_of_nonneg hcap_pos.le]
        exact (one_lt_div hcap_pos).mpr hγ_lt
    exact (hmul_bij.comp (exteriorConformalMap_bijOn_compl_closure hD)).congr
      fun μ _ ↦ (scaledExteriorConformalMap_closure_of_isJordanDomain hD μ).symm
  · set c : ℂ := (z₂ - z₁) / 4
    have hc_norm : ‖c‖ = logCapacity (segment ℝ z₁ z₂) := by
      rw [logCapacity_segment]; simp [c]
    have hc_ne : c ≠ 0 := norm_pos_iff.mp (hc_norm.symm ▸ hcap_pos)
    have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    let aff : ℂ → ℂ := fun μ ↦ (2 * μ - (z₁ + z₂)) / (z₂ - z₁)
    have haff_bij : BijOn aff (segment ℝ z₁ z₂)ᶜ unitSegᶜ := by
      refine ⟨fun _ hμ hmem ↦ hμ ((segment_affine_mem_unitSeg_iff hne).mp hmem),
        fun μ₁ _ μ₂ _ heq ↦ ?_, fun ζ hζ ↦ ?_⟩
      · have h1 := (div_eq_div_iff hsub_ne hsub_ne).mp heq
        have h2 : 2 * μ₁ - (z₁ + z₂) = 2 * μ₂ - (z₁ + z₂) :=
          mul_right_cancel₀ hsub_ne h1
        linear_combination h2 / 2
      · let μ : ℂ := ((z₂ - z₁) * ζ + (z₁ + z₂)) / 2
        have haff_μ : aff μ = ζ := by dsimp [aff, μ]; field_simp [hsub_ne]; ring
        refine ⟨μ, fun hmem ↦ hζ (haff_μ ▸ (segment_affine_mem_unitSeg_iff hne).mpr hmem),
          haff_μ⟩
    have hmul_bij : BijOn (fun w : ℂ ↦ c * w) (closedBall (0 : ℂ) 1)ᶜ
        (closedBall (0 : ℂ) (logCapacity (segment ℝ z₁ z₂)))ᶜ := by
      refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦ mul_left_cancel₀ hc_ne heq, fun w hw ↦ ?_⟩
      · have h1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, hc_norm]
        exact lt_mul_of_one_lt_right hcap_pos h1
      · refine ⟨w / c, ?_, mul_div_cancel₀ w hc_ne⟩
        have hlt : logCapacity (segment ℝ z₁ z₂) < ‖w‖ := by
          simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_div, hc_norm]
        exact (one_lt_div hcap_pos).mpr hlt
    exact (hmul_bij.comp (bijOn_invJoukowsky.comp haff_bij)).congr
      fun μ hμ ↦ (scaledExteriorConformalMap_segment_of_notMem hne hμ).symm

/-- On `frontier K`, `‖scaledExteriorConformalMap K z‖ = logCapacity K`. -/
theorem norm_scaledExteriorConformalMap_frontier {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    {z : ℂ} (hz : z ∈ frontier K) :
    ‖scaledExteriorConformalMap K z‖ = logCapacity K := by
  have hcap_pos := hK.logCapacity_pos
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · rw [frontier_closure_of_isJordanDomain hD] at hz
    rw [scaledExteriorConformalMap_closure_of_isJordanDomain hD z, norm_mul, norm_real,
      Real.norm_of_nonneg hcap_pos.le,
      mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hz), mul_one]
  · rw [frontier_segment_eq_self] at hz
    rw [scaledExteriorConformalMap_segment_of_mem hne hz, norm_real,
      Real.norm_of_nonneg hcap_pos.le]

/-- Normalization at infinity of `Complex.scaledExteriorConformalMap`:
`scaledExteriorConformalMap K z / z → 1` along `Bornology.cobounded ℂ`. -/
theorem tendsto_scaledExteriorConformalMap_div_id {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    Tendsto (fun z ↦ scaledExteriorConformalMap K z / z) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · have hγ_pos := exteriorConformalCapacity_pos hD
    have hlim := (exteriorConformalMap_tendsto_div_id_inv_exteriorConformalCapacity hD).const_mul
      (exteriorConformalCapacity D : ℂ)
    rw [← ofReal_inv, ← ofReal_mul, mul_inv_cancel₀ hγ_pos.ne', ofReal_one] at hlim
    refine hlim.congr fun z ↦ ?_
    rw [scaledExteriorConformalMap_closure_of_isJordanDomain hD z,
      logCapacity_closure_eq_exteriorConformalCapacity hD, mul_div_assoc]
  · have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    let aff : ℂ → ℂ := fun μ ↦ (2 * μ - (z₁ + z₂)) / (z₂ - z₁)
    have haff_div : Tendsto (fun μ ↦ aff μ / μ) (cobounded ℂ) (𝓝 (2 / (z₂ - z₁))) := by
      have h0 : Tendsto (fun μ : ℂ ↦ ((z₁ + z₂) / (z₂ - z₁)) * μ⁻¹) (cobounded ℂ) (𝓝 0) := by
        simpa using Filter.tendsto_inv₀_cobounded.const_mul ((z₁ + z₂) / (z₂ - z₁))
      have h1 := (tendsto_const_nhds (x := 2 / (z₂ - z₁))).sub h0
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ne_zero_cobounded''] with μ hμ
      dsimp [aff]; field_simp [hμ, hsub_ne]
    have haff_cb := tendsto_cobounded_of_tendsto_div_id'' (div_ne_zero two_ne_zero hsub_ne) haff_div
    have hcomp := ((tendsto_invJoukowsky_div_id.comp haff_cb).mul haff_div).const_mul
      ((z₂ - z₁) / 4)
    have htarget : ((z₂ - z₁) / 4) * ((2 : ℂ) * (2 / (z₂ - z₁))) = 1 := by
      field_simp [hsub_ne]; ring
    rw [htarget] at hcomp
    obtain ⟨R, hR⟩ := (isCompact_segment' z₁ z₂).isBounded.subset_closedBall (0 : ℂ)
    refine hcomp.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (max R 1)),
      haff_cb.eventually eventually_ne_zero_cobounded''] with μ hμ haff_ne
    have hμ_not : μ ∉ segment ℝ z₁ z₂ := fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (hR hm)
      linarith [le_max_left R 1]
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; linarith [le_max_right R 1]
    have hdiv : ((z₂ - z₁) / 4) * ((invJoukowsky (aff μ) / aff μ) * (aff μ / μ)) =
        scaledExteriorConformalMap (segment ℝ z₁ z₂) μ / μ := by
      rw [scaledExteriorConformalMap_segment_of_notMem hne hμ_not]
      change ((z₂ - z₁) / 4) * ((invJoukowsky (aff μ) / aff μ) * (aff μ / μ)) =
        ((z₂ - z₁) / 4 * invJoukowsky (aff μ)) / μ
      field_simp [haff_ne, hμ_ne]
    exact hdiv

/-- Asymptotic derivative normalization at infinity:
`deriv (scaledExteriorConformalMap K) z → 1` along `Bornology.cobounded ℂ`. -/
theorem tendsto_deriv_scaledExteriorConformalMap {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    Tendsto (deriv (scaledExteriorConformalMap K)) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hsub : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ :=
    compl_subset_compl.mpr (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))
  exact tendsto_deriv_cobounded_of_tendsto_div_id hR'_pos
    ((differentiableOn_scaledExteriorConformalMap hK).mono hsub)
    (tendsto_scaledExteriorConformalMap_div_id hK)

/-- Asymptotic derivative-modulus normalization `lim_{z → ∞} ‖(φ_K)'(z)‖ = 1`. -/
theorem tendsto_norm_deriv_scaledExteriorConformalMap {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) :
    Tendsto (fun z ↦ ‖deriv (scaledExteriorConformalMap K) z‖) (cobounded ℂ) (𝓝 1) := by
  simpa using (tendsto_deriv_scaledExteriorConformalMap hK).norm

/-- Asymptotic modulus-ratio normalization `lim_{z → ∞} ‖φ_K(z)‖ / ‖z‖ = 1`. -/
theorem tendsto_norm_scaledExteriorConformalMap_div_norm {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) :
    Tendsto (fun z ↦ ‖scaledExteriorConformalMap K z‖ / ‖z‖) (cobounded ℂ) (𝓝 1) := by
  simpa [norm_div] using (tendsto_scaledExteriorConformalMap_div_id hK).norm

/-- The **exterior Green's potential** `Φ_K : ℂ → ℝ`, equal to `logCapacity K` on `K` and
`‖scaledExteriorConformalMap K μ‖` outside `K`. -/
noncomputable def exteriorGreenPotential (K : Set ℂ) (μ : ℂ) : ℝ := by
  classical
  exact if μ ∈ K then logCapacity K else ‖scaledExteriorConformalMap K μ‖

/-- Definitional formula for `Complex.exteriorGreenPotential`. -/
theorem exteriorGreenPotential_def (K : Set ℂ) (μ : ℂ) [Decidable (μ ∈ K)] :
    exteriorGreenPotential K μ =
      if μ ∈ K then logCapacity K else ‖scaledExteriorConformalMap K μ‖ := by
  unfold exteriorGreenPotential; split_ifs <;> rfl

/-- On `K`, `Complex.exteriorGreenPotential K μ = logCapacity K`. -/
@[simp, grind =]
theorem exteriorGreenPotential_of_mem {K : Set ℂ} {μ : ℂ} (hμ : μ ∈ K) :
    exteriorGreenPotential K μ = logCapacity K := by
  classical rw [exteriorGreenPotential_def, ite_eq_left hμ]

/-- Outside `K`, `Complex.exteriorGreenPotential K μ = ‖scaledExteriorConformalMap K μ‖`. -/
theorem exteriorGreenPotential_of_notMem {K : Set ℂ} {μ : ℂ} (hμ : μ ∉ K) :
    exteriorGreenPotential K μ = ‖scaledExteriorConformalMap K μ‖ := by
  classical rw [exteriorGreenPotential_def, ite_eq_right hμ]

/-- Global lower bound `logCapacity K ≤ exteriorGreenPotential K μ` for admissible `K`. -/
theorem logCapacity_le_exteriorGreenPotential {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    (μ : ℂ) : logCapacity K ≤ exteriorGreenPotential K μ := by
  by_cases hμ : μ ∈ K
  · rw [exteriorGreenPotential_of_mem hμ]
  · rw [exteriorGreenPotential_of_notMem hμ]
    have hgt : logCapacity K < ‖scaledExteriorConformalMap K μ‖ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff] using
        (bijOn_scaledExteriorConformalMap hK).mapsTo hμ
    exact hgt.le

/-- Strict positivity of `Complex.exteriorGreenPotential` everywhere on `ℂ` for admissible `K`. -/
theorem exteriorGreenPotential_pos {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (μ : ℂ) :
    0 < exteriorGreenPotential K μ :=
  hK.logCapacity_pos.trans_le (logCapacity_le_exteriorGreenPotential hK μ)

/-- `logCapacity K < exteriorGreenPotential K μ` holds if and only if `μ ∉ K`. -/
@[simp, grind =]
theorem logCapacity_lt_exteriorGreenPotential_iff {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    {μ : ℂ} : logCapacity K < exteriorGreenPotential K μ ↔ μ ∉ K := by
  by_cases hμ : μ ∈ K
  · simp [hμ]
  · rw [exteriorGreenPotential_of_notMem hμ]
    have hgt : logCapacity K < ‖scaledExteriorConformalMap K μ‖ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff] using
        (bijOn_scaledExteriorConformalMap hK).mapsTo hμ
    exact ⟨fun _ ↦ hμ, fun _ ↦ hgt⟩

/-- `exteriorGreenPotential K μ = logCapacity K` holds if and only if `μ ∈ K`. -/
@[simp, grind =]
theorem exteriorGreenPotential_eq_logCapacity_iff {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    {μ : ℂ} : exteriorGreenPotential K μ = logCapacity K ↔ μ ∈ K := by
  constructor
  · intro heq
    by_contra hnot
    have hlt := (logCapacity_lt_exteriorGreenPotential_iff hK).mpr hnot
    linarith
  · exact exteriorGreenPotential_of_mem

/-- Continuity of `Complex.exteriorGreenPotential K : ℂ → ℝ` on all of `ℂ` for admissible `K`. -/
theorem continuous_exteriorGreenPotential {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    Continuous (exteriorGreenPotential K) := by
  classical
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · have hcap_pos := (isAdmissibleCompactDomain_closure_of_isJordanDomain hD).logCapacity_pos
    rw [continuous_iff_continuousAt]
    intro μ₀
    by_cases hμ₀ : μ₀ ∈ D
    · refine (continuousAt_const (y := logCapacity (closure D))).congr ?_
      filter_upwards [hD.isOpen.mem_nhds hμ₀] with μ hμ
      exact (exteriorGreenPotential_of_mem (subset_closure hμ)).symm
    · have hDc_cont : ContinuousOn (exteriorGreenPotential (closure D)) Dᶜ := by
        have hnorm_cont : ContinuousOn
            (fun μ ↦ ‖(logCapacity (closure D) : ℂ) * exteriorConformalMap D μ‖) Dᶜ :=
          (continuousOn_const.mul (exteriorConformalMap_continuousOn hD)).norm
        refine hnorm_cont.congr fun μ hμ ↦ ?_
        by_cases hcl : μ ∈ closure D
        · have hfr : μ ∈ frontier D := by rw [frontier, hD.isOpen.interior_eq]; exact ⟨hcl, hμ⟩
          rw [exteriorGreenPotential_of_mem hcl]
          dsimp only
          rw [norm_mul, norm_real, Real.norm_of_nonneg hcap_pos.le,
            mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hfr),
            mul_one]
        · rw [exteriorGreenPotential_of_notMem hcl,
            scaledExteriorConformalMap_closure_of_isJordanDomain hD μ]
      by_cases hcl₀ : μ₀ ∈ closure D
      · rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hDc_cont μ₀ hμ₀) ε hε
        refine ⟨δ, hδ_pos, fun μ hdist ↦ ?_⟩
        by_cases hDμ : μ ∈ D
        · rw [exteriorGreenPotential_of_mem (subset_closure hDμ),
            exteriorGreenPotential_of_mem hcl₀, dist_self]; exact hε
        · exact hδ hDμ hdist
      · exact hDc_cont.continuousAt (Filter.mem_of_superset
          (isClosed_closure.isOpen_compl.mem_nhds hcl₀) (compl_subset_compl.mpr subset_closure))
  · let aff : ℂ → ℂ := fun μ ↦ (2 * μ - (z₁ + z₂)) / (z₂ - z₁)
    have haff_cont : Continuous aff :=
      ((continuous_id.const_mul 2).sub continuous_const).div_const (z₂ - z₁)
    have hcomp : Continuous (fun μ ↦ (‖z₂ - z₁‖ / 4) *
        (if aff μ ∈ unitSeg then (1 : ℝ) else ‖invJoukowsky (aff μ)‖)) :=
      continuous_const.mul (continuous_norm_invJoukowsky_ext.comp haff_cont)
    refine hcomp.congr fun μ ↦ ?_
    by_cases hμ : μ ∈ segment ℝ z₁ z₂
    · have hu : aff μ ∈ unitSeg := (segment_affine_mem_unitSeg_iff hne).mpr hμ
      rw [ite_eq_left hu, mul_one, exteriorGreenPotential_of_mem hμ, logCapacity_segment]
    · have hu : aff μ ∉ unitSeg := mt (segment_affine_mem_unitSeg_iff hne).mp hμ
      rw [ite_eq_right hu, exteriorGreenPotential_of_notMem hμ,
        scaledExteriorConformalMap_segment_of_notMem hne hμ, norm_mul, norm_div, norm_ofNat]

/-- Asymptotic linear growth of `Complex.exteriorGreenPotential` at infinity:
`exteriorGreenPotential K μ / ‖μ‖ → 1` along `Bornology.cobounded ℂ`. -/
theorem tendsto_div_norm_exteriorGreenPotential_cobounded {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) :
    Tendsto (fun μ ↦ exteriorGreenPotential K μ / ‖μ‖) (cobounded ℂ) (𝓝 1) := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine (tendsto_norm_scaledExteriorConformalMap_div_norm hK).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with μ hμ
  have hnot : μ ∉ K := fun hm ↦ by linarith [mem_closedBall_zero_iff.mp (hR hm)]
  rw [exteriorGreenPotential_of_notMem hnot]

/-- Coercivity of `Complex.exteriorGreenPotential` at infinity:
`exteriorGreenPotential K μ → +∞` along `Bornology.cobounded ℂ`. -/
theorem tendsto_exteriorGreenPotential_cobounded_atTop {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) :
    Tendsto (exteriorGreenPotential K) (cobounded ℂ) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have h1 := (tendsto_div_norm_exteriorGreenPotential_cobounded hK).eventually
    (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [h1, tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop (max (2 * B) 1))] with μ hdiv hnorm
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hnorm)
  have hge : (1 / 2) * ‖μ‖ ≤ exteriorGreenPotential K μ := (le_div_iff₀ hμ_pos).mp hdiv
  linarith [(le_max_left (2 * B) 1).trans hnorm]

/-- Every sublevel set `{μ : ℂ | exteriorGreenPotential K μ ≤ R}` of an admissible compact domain is
compact. -/
theorem isCompact_sublevel_exteriorGreenPotential {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    (R : ℝ) : IsCompact {μ : ℂ | exteriorGreenPotential K μ ≤ R} := by
  have hcob : IsCobounded {μ : ℂ | R < exteriorGreenPotential K μ} := by
    rw [isCobounded_def]
    exact (tendsto_exteriorGreenPotential_cobounded_atTop hK).eventually (eventually_gt_atTop R)
  have hbdd : IsBounded {μ : ℂ | exteriorGreenPotential K μ ≤ R} := by
    convert isBounded_compl_iff.mpr hcob using 1; ext μ; simp
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_exteriorGreenPotential hK) continuous_const) hbdd

/-- Explicit formula for `Complex.exteriorGreenPotential` on any closed disc
`Metric.closedBall z₀ r` (`0 < r`):
`exteriorGreenPotential (closedBall z₀ r) μ = max r ‖μ - z₀‖`. -/
theorem exteriorGreenPotential_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    exteriorGreenPotential (Metric.closedBall z₀ r) μ = max r ‖μ - z₀‖ := by
  have hD : TauCeti.IsJordanDomain (Metric.ball z₀ r) := TauCeti.isJordanDomain_ball z₀ hr
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ hr.ne'
  let φ₀ : ℂ → ℂ := fun z ↦ (z - z₀) / (r : ℂ)
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hnorm_φ₀ : IsNormalizedExteriorConformal (Metric.ball z₀ r) φ₀ := by
    refine ⟨((differentiableOn_id.sub_const z₀).div_const _),
      ((continuousOn_id.sub continuousOn_const).div_const _), ?_, ?_, r⁻¹, inv_pos.mpr hr, ?_⟩
    · rw [hcl]
      refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
      · have hgt : r < ‖z - z₀‖ := by simpa [mem_compl_iff, mem_closedBall, dist_eq_norm] using hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        dsimp [φ₀]
        rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
        exact (one_lt_div hr).mpr hgt
      · have := mul_right_cancel₀ hr_ne ((div_eq_div_iff hr_ne hr_ne).mp heq)
        linear_combination this
      · refine ⟨z₀ + (r : ℂ) * w, ?_, by dsimp [φ₀]; field_simp [hr_ne]; ring⟩
        have hw1 : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, add_sub_cancel_left, norm_mul,
          norm_real, Real.norm_of_nonneg hr.le]
        exact lt_mul_of_one_lt_right hr hw1
    · rw [frontier_ball z₀ hr.ne']
      refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        dsimp [φ₀]
        rw [norm_div, norm_real, Real.norm_of_nonneg hr.le,
          show ‖z - z₀‖ = r from dist_eq_norm z z₀ ▸ mem_sphere.mp hz, div_self hr.ne']
      · have := mul_right_cancel₀ hr_ne ((div_eq_div_iff hr_ne hr_ne).mp heq)
        linear_combination this
      · refine ⟨z₀ + (r : ℂ) * w, ?_, by dsimp [φ₀]; field_simp [hr_ne]; ring⟩
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hw, mul_one]
    · have h0 : Tendsto (fun z : ℂ ↦ (z₀ / (r : ℂ)) * z⁻¹) (cobounded ℂ) (𝓝 0) := by
        simpa using Filter.tendsto_inv₀_cobounded.const_mul (z₀ / (r : ℂ))
      have h1 := (tendsto_const_nhds (x := ((r⁻¹ : ℝ) : ℂ))).sub h0
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ne_zero_cobounded''] with z hz
      dsimp [φ₀]; rw [ofReal_inv]; field_simp [hz, hr_ne]
  have heq_φ := eqOn_exteriorConformalMap hD hnorm_φ₀
  by_cases hμ : μ ∈ Metric.closedBall z₀ r
  · rw [exteriorGreenPotential_of_mem hμ, logCapacity_closedBall z₀ hr.le]
    exact (max_eq_left (dist_eq_norm μ z₀ ▸ mem_closedBall.mp hμ)).symm
  · have hμ_ball : μ ∈ (Metric.ball z₀ r)ᶜ := fun hb ↦ hμ (ball_subset_closedBall hb)
    have hgt : r < ‖μ - z₀‖ := by simpa [mem_closedBall, dist_eq_norm] using hμ
    rw [exteriorGreenPotential_of_notMem hμ, ← hcl,
      scaledExteriorConformalMap_closure_of_isJordanDomain hD μ, hcl,
      logCapacity_closedBall z₀ hr.le, ← heq_φ hμ_ball]
    dsimp [φ₀]
    rw [mul_div_cancel₀ _ hr_ne, max_eq_right hgt.le]

/-- Explicit formula for `Complex.exteriorGreenPotential` on any nondegenerate segment
`segment ℝ z₁ z₂` (`z₁ ≠ z₂`). -/
theorem exteriorGreenPotential_segment {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (μ : ℂ)
    [Decidable (μ ∈ segment ℝ z₁ z₂)] :
    exteriorGreenPotential (segment ℝ z₁ z₂) μ =
      if μ ∈ segment ℝ z₁ z₂ then ‖z₂ - z₁‖ / 4
      else (‖z₂ - z₁‖ / 4) * ‖invJoukowsky ((2 * μ - (z₁ + z₂)) / (z₂ - z₁))‖ := by
  by_cases hμ : μ ∈ segment ℝ z₁ z₂
  · rw [ite_eq_left hμ, exteriorGreenPotential_of_mem hμ, logCapacity_segment]
  · rw [ite_eq_right hμ, exteriorGreenPotential_of_notMem hμ,
      scaledExteriorConformalMap_segment_of_notMem hne hμ, norm_mul, norm_div, norm_ofNat]

/-- Explicit formula for `Complex.exteriorGreenPotential` on `[-1, 1] ⊆ ℂ`. -/
theorem exteriorGreenPotential_ofReal_Icc_neg_one_one (μ : ℂ)
    [Decidable (μ ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1)] :
    exteriorGreenPotential (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) μ =
      if μ ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 then 1 / 2 else ‖invJoukowsky μ‖ / 2 := by
  have hseg : Complex.ofReal '' Set.Icc (-1 : ℝ) 1 = segment ℝ (-1 : ℂ) 1 := by
    simpa using ofReal_image_Icc_eq_segment (by norm_num : (-1 : ℝ) ≤ 1)
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  by_cases hμ : μ ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left hμ, exteriorGreenPotential_of_mem hμ, logCapacity_ofReal_Icc_neg_one_one]
  · have hμ_seg : μ ∉ segment ℝ (-1 : ℂ) 1 := hseg ▸ hμ
    rw [ite_eq_right hμ, hseg, exteriorGreenPotential_of_notMem hμ_seg,
      scaledExteriorConformalMap_segment_of_notMem hne hμ_seg]
    have harg : (2 * μ - ((-1 : ℂ) + 1)) / ((1 : ℂ) - (-1)) = μ := by ring
    have hcoef : ‖((1 : ℂ) - (-1)) / 4‖ = (1 / 2 : ℝ) := by norm_num
    rw [harg, norm_mul, hcoef]; ring

end ExteriorGreenPotential

end Complex
